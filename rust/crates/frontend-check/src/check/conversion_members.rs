use super::called_body::{TO_STRING, VALUE_OF, to_string_of};
use super::*;

/// The library identities used to prove that object text conversion can call toString directly.
#[derive(Default)]
pub struct ObjectConversion {
    value_of: Vec<P<Node>>,
    to_primitive: Option<P<Type>>,
}

impl ObjectConversion {
    pub(super) fn collect(program: &tsrs_compiler::Program, checker: &mut Checker) -> Self {
        let mut result = Self::default();
        for lib in program.get_source_files() {
            if !program.is_source_file_default_library(lib.path()) {
                continue;
            }
            collect_constructor_member(lib.as_node(), "Object", "valueOf", &mut result.value_of);
            for &interface in library_declarations(lib.as_node()).iter() {
                if interface.kind() != Kind::InterfaceDeclaration
                    || interface
                        .name()
                        .is_none_or(|name| name.text() != "SymbolConstructor")
                {
                    continue;
                }
                for &member in interface.as_interface_declaration().members().nodes() {
                    if member.kind() != Kind::PropertySignature {
                        continue;
                    }
                    let Some(name) = member.name().filter(|name| {
                        name.kind() == Kind::Identifier && name.text() == "toPrimitive"
                    }) else {
                        continue;
                    };
                    if let Some(symbol) = checker.get_symbol_at_location_exported(name)
                        && symbol.declarations() == [member]
                    {
                        let key = crate::check::element_types::symbol_type(checker, symbol);
                        if key.flags() == TypeFlags::UniqueESSymbol {
                            result.to_primitive = Some(key);
                        }
                    }
                }
            }
        }
        result
    }

    pub(super) fn allows_to_string(
        &self,
        checker: &mut Checker,
        ty: P<Type>,
        default_hint: bool,
    ) -> bool {
        // Both hints consult the well-known symbol before OrdinaryToPrimitive.
        let Some(key) = self.to_primitive else {
            return false;
        };
        let key = tsrs_checker::get_property_name_from_type_exported(key);
        if checker.get_property_of_type_exported(ty, &key).is_some() {
            return false;
        }
        // The string hint tries toString first. The default hint tries valueOf first;
        // only the authenticated Object.prototype method is known to return its receiver.
        !default_hint || self.builtin_value_of(checker, ty)
    }

    fn builtin_value_of(&self, checker: &mut Checker, ty: P<Type>) -> bool {
        checker
            .get_property_of_type_exported(ty, VALUE_OF)
            .is_some_and(|symbol| {
                !symbol.declarations().is_empty()
                    && symbol
                        .declarations()
                        .iter()
                        .all(|node| self.value_of.contains(node))
            })
    }
}

/// The `toString` that converts an instance of the project class type `ty` to text, when the
/// class table can answer it: the one method `ty` has, declared (`declared_by`) by the class or
/// one it extends, taking no argument and returning `string`, with the conversion consulted by
/// `allows_to_string` for `ty` and for every class type `below` it. Why every class below: the
/// members of the class that was built decide, not those of the declared type, so a class below
/// that declares `valueOf` (for the default hint) or `Symbol.toPrimitive` cannot be answered by
/// the method of `ty`.
pub fn to_string_method(
    checker: &mut Checker,
    conversion: &ObjectConversion,
    ty: P<Type>,
    below: &[P<Type>],
    default_hint: bool,
    declared_by: impl Fn(Option<P<Node>>) -> bool,
) -> Option<P<Node>> {
    for ty in std::iter::once(ty).chain(below.iter().copied()) {
        if !conversion.allows_to_string(checker, ty, default_hint) {
            return None;
        }
    }
    let symbol = to_string_of(checker, ty)?;
    let (declaration, result) = ordinary_method(checker, symbol, declared_by, false)?;
    (result.flags() == TypeFlags::String).then_some(declaration)
}

/// Select the first *actual* OrdinaryToPrimitive method for a concrete class.
/// A project valueOf that returns an object can have observable effects before
/// toString; it is not interchangeable with Object.prototype.valueOf.
pub fn default_primitive_method(
    checker: &mut Checker,
    conversion: &ObjectConversion,
    ty: P<Type>,
    declared_by: impl Fn(Option<P<Node>>) -> bool,
) -> Option<(P<Node>, ValueType)> {
    if !conversion.allows_to_string(checker, ty, false) {
        return None;
    }
    let symbol = if conversion.builtin_value_of(checker, ty) {
        to_string_of(checker, ty)?
    } else {
        checker.get_property_of_type_exported(ty, VALUE_OF)?
    };
    let (method, result) = ordinary_method(checker, symbol, declared_by, false)?;
    let value = super::types::value_type(result, None).ok()?;
    // A closed primitive result needs no second conversion member lookup.
    // Keep nullable, mixed-with-object, BigInt and native carriers out until
    // their ordinary ECMAScript result representation is proved.
    if value.nullable()
        || !matches!(
            value.payload,
            Some(PayloadKind::Scalar(
                ScalarKind::Number | ScalarKind::String | ScalarKind::Boolean
            ))
        )
    {
        return None;
    }
    Some((method, value))
}

fn ordinary_method(
    checker: &mut Checker,
    symbol: P<tsrs_ast::Symbol>,
    declared_by: impl Fn(Option<P<Node>>) -> bool,
    stored: bool,
) -> Option<(P<Node>, P<Type>)> {
    let (declaration, result) = conversion_method_signature(checker, symbol, declared_by)?;
    (super::method_fields::is_slot(declaration) == stored).then_some((declaration, result))
}

/// A conversion invocation's actual declaration and primitive result are
/// independent of its subsequent ordinary-method or held-slot role.
fn conversion_method_signature(
    checker: &mut Checker,
    symbol: P<tsrs_ast::Symbol>,
    declared_by: impl Fn(Option<P<Node>>) -> bool,
) -> Option<(P<Node>, P<Type>)> {
    let [declaration] = symbol.declarations()[..] else {
        return None;
    };
    let callable = super::method_fields::callable(declaration);
    // An assigned method is a field of the instance. The ordinary class
    // dispatch and the actual held callable route consume distinct roles.
    if super::method_fields::member_kind(declaration) != Kind::MethodDeclaration
        || declaration.modifier_flags().contains(ModifierFlags::Static)
        || !declared_by(declaration.parent())
        || !callable.parameters().is_empty()
    {
        return None;
    }
    let signature = checker.get_signature_from_declaration_exported(callable);
    Some((
        declaration,
        checker.get_return_type_of_signature_exported(signature),
    ))
}

/// The selected method is a held callable slot, not an ordinary class
/// dispatch. Its actual value must be read at invocation, after the operands.
pub(super) fn held_string_method(
    checker: &mut Checker,
    conversion: &ObjectConversion,
    ty: P<Type>,
    default_hint: bool,
    declared_by: impl Fn(Option<P<Node>>) -> bool,
) -> Option<P<Node>> {
    if !conversion.allows_to_string(checker, ty, default_hint) {
        return None;
    }
    let symbol = to_string_of(checker, ty)?;
    let (declaration, result) = ordinary_method(checker, symbol, declared_by, true)?;
    (result.flags() == TypeFlags::String).then_some(declaration)
}

/// String's checked built-in call invokes the actual conversion body; it
/// does not independently observe the chosen method's storage role.
pub(super) fn observes_only_conversion(
    checker: &mut Checker,
    host: &super::host_registry::HostRegistry,
    call: P<Node>,
    value: P<Node>,
    owned: &std::collections::HashSet<P<Node>>,
    members: &std::collections::HashMap<P<Node>, bool>,
) -> bool {
    if call.kind() != Kind::CallExpression
        || super::registration::in_optional_chain(call)
        || call.arguments() != [value]
        || !host.string_call(checker, call, call.as_call_expression().expression())
    {
        return false;
    }
    let ty = super::element_types::type_at(checker, value);
    let Some(class) =
        super::lexical_type_homes::source_root_class(checker, ty, |node| owned.contains(&node))
    else {
        return false;
    };
    if !host
        .library
        .object_conversion
        .allows_to_string(checker, ty, false)
    {
        return false;
    }
    let Some(symbol) = to_string_of(checker, ty) else {
        return false;
    };
    conversion_method_signature(checker, symbol, |parent| parent == Some(class)).is_some_and(
        |(method, result)| members.contains_key(&method) && result.flags() == TypeFlags::String,
    )
}

/// The checker-authenticated textual conversion operands shared by early
/// held-call separation and ordinary conversion registration.
pub struct TextOperand {
    pub operand: P<Node>,
    pub array: bool,
    pub object_hint: Option<bool>,
    pub operation: Option<P<Node>>,
}
pub fn text_operands(
    checker: &mut Checker,
    host: &super::host_registry::HostRegistry,
    node: P<Node>,
) -> Vec<TextOperand> {
    let single = |operand, operation, array| TextOperand {
        operand,
        // String's array join receipt is registered at its authenticated
        // host call, not a second time during expression registration.
        array,
        object_hint: Some(false),
        operation,
    };
    match node.kind() {
        Kind::TemplateExpression => node
            .as_template_expression()
            .template_spans()
            .nodes()
            .iter()
            .map(|span| single(span.as_template_span().expression(), None, true))
            .collect(),
        Kind::CallExpression
            if host.string_call(checker, node, node.as_call_expression().expression()) =>
        {
            node.arguments()
                .first()
                .filter(|argument| argument.kind() != Kind::SpreadElement)
                .map(|&argument| single(argument, Some(node), false))
                .into_iter()
                .collect()
        }
        Kind::BinaryExpression => {
            let binary = node.as_binary_expression();
            let (left, right) = (binary.left(), binary.right());
            match binary.operator_token().kind() {
                Kind::PlusToken => [(left, right), (right, left)]
                    .into_iter()
                    .map(|(operand, other)| {
                        let other = super::element_types::type_at(checker, other);
                        TextOperand {
                            operand,
                            array: true,
                            object_hint: other
                                .flags()
                                .intersects(TypeFlags::String | TypeFlags::StringLiteral)
                                .then_some(true),
                            operation: Some(node),
                        }
                    })
                    .collect(),
                Kind::PlusEqualsToken => vec![TextOperand {
                    operand: right,
                    array: true,
                    object_hint: None,
                    operation: Some(node),
                }],
                _ => Vec::new(),
            }
        }
        _ => Vec::new(),
    }
}

pub mod held_calls;
pub use held_calls::plan_held_calls;
/// Source candidates identify a conversion contract before HIR lowering.
/// They do not authenticate what reaches a catch: the resolved exception
/// equations verify that separately. Enumerate source throws once, so each
/// later text read does not revisit the protected body.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ClassCandidate {
    pub class: P<Node>,
    pub ty: P<Type>,
    pub shape: ShapeId,
}

#[derive(Clone, Copy, Default)]
pub enum Candidates {
    #[default]
    Empty,
    Single(ClassCandidate),
    Multiple,
}
impl Candidates {
    fn insert(&mut self, candidate: ClassCandidate) {
        match self {
            Self::Empty => *self = Self::Single(candidate),
            Self::Single(old) if *old != candidate => *self = Self::Multiple,
            _ => {}
        }
    }
    fn single(&self) -> Option<ClassCandidate> {
        match self {
            Self::Single(candidate) => Some(*candidate),
            _ => None,
        }
    }
}

#[derive(Default)]
pub struct CaughtCandidates {
    catches: HashMap<P<Node>, Candidates>,
}

fn protected_catch(node: P<Node>) -> Option<P<Node>> {
    let owner = super::value_flow::running_code(node);
    let mut child = node;
    while let Some(parent) = child.parent() {
        if Some(parent) == owner {
            return None;
        }
        if parent.kind() == Kind::TryStatement
            && parent.as_try_statement().try_block() == child
            && let Some(catch) = parent.as_try_statement().catch_clause()
        {
            return Some(catch);
        }
        child = parent;
    }
    None
}

impl CaughtCandidates {
    pub fn collect(
        checker: &mut Checker,
        nodes: &[P<Node>],
        all_nodes: &[P<Node>],
        project: &super::project_types::ProjectTypes,
        calls: &mut super::called_body::CalledBodies,
    ) -> Self {
        let mut candidates = Self::default();
        let mut bodies: HashMap<P<Node>, Candidates> = HashMap::default();
        for &node in nodes {
            if node.kind() != Kind::ThrowStatement {
                continue;
            }
            let ty = super::element_types::type_at(checker, node.as_throw_statement().expression());
            let Some(&(class, ty, shape)) = project
                .source_shapes
                .iter()
                .find(|(_, actual, _)| *actual == ty)
            else {
                continue;
            };
            let candidate = ClassCandidate { class, ty, shape };
            if let Some(catch) = protected_catch(node) {
                candidates
                    .catches
                    .entry(catch)
                    .or_default()
                    .insert(candidate);
            }
            if let Some(body) = super::value_flow::running_code(node) {
                bodies.entry(body).or_default().insert(candidate);
            }
        }
        if bodies.is_empty() {
            return candidates;
        }
        // A checked direct callee can propose the same contract for an
        // indirect throw. No global class guess or second call graph: the HIR
        // exception equations prove the actual transitive region.
        for &node in nodes {
            if node.kind() != Kind::CallExpression {
                continue;
            }
            let Some(catch) = protected_catch(node) else {
                continue;
            };
            let Some(body) = calls.of(checker, all_nodes, node) else {
                continue;
            };
            if let Some(proposed) = bodies.get(&body) {
                let held = candidates.catches.entry(catch).or_default();
                match proposed {
                    Candidates::Single(candidate) => held.insert(*candidate),
                    Candidates::Multiple => *held = Candidates::Multiple,
                    Candidates::Empty => {}
                }
            }
        }
        candidates
    }

    pub fn candidate(&self, catch: P<Node>) -> Option<ClassCandidate> {
        self.catches.get(&catch).and_then(Candidates::single)
    }
}
