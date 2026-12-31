//! The text an instance of a generic declaration is registered from: the authored text with
//! every statement its registration cannot reach blanked out, so that the registration costs what
//! the declaration reaches and not what the program holds. Blanking keeps every offset, which is
//! the identity of a fact.
//!
//! A statement is reached when the declaration or a type argument names it, or it is an interface
//! that extends a reached one. What is left out can only use what is reached, but several passes
//! decide a fact about a body from how the whole program uses the values it holds. So a text is
//! sliced only where no such use can get at them: every value that passes between a class, or a
//! function, and the rest of the program is a primitive or a value of one of its own unconstrained type parameters,
//! which the body cannot look into. What it holds beyond that is private to it.
//!
//! The instance is registered from the whole text where that does not hold, or where its body
//! depends on the program in another way:
//!
//! - a function, a public member or a constructor takes or gives anything else;
//! - the body writes a type assertion or predicate, or narrows a value of its type parameter;
//! - an element access by a key that names a private member, which TypeScript lets past `private`;
//! - a `throw` of anything but a new object, which a `catch` elsewhere receives;
//! - a parameter or field of a type the callers decide (`unknown`, `any`, a function type,
//!   `ArrayLike`, an array literal with no element or written type);
//! - a function, a method or a class that the body holds as a value, or a `RegExp`;
//! - a reached type that holds a function, whose signature the whole program shares;
//! - a reached interface or alias that a union of object types written elsewhere names: the arms
//!   share one layout. A union that no `UnionType` node spells with two object arms (`T | A` for an
//!   object `T`, `M[keyof M]`, a conditional expression) is not looked for: no program is known
//!   where it changes what a slice decides;
//! - a value of the project outside the declaration, which other statements can write;
//! - a base class or interface, or a constraint, through which the body calls project code;
//! - a reached class that derives, or an interface that a class implements;
//! - a reached type whose values the whole program holds through a view, such as one that a class
//!   instance is given to somewhere (`LayoutDecisions::is_viewed`).
//!
//! Why not carry each such pass's verdict from the registration of the whole text: most of them
//! hold types of its checker, and a pass added later would have to be found and split too.
use super::*;
use crate::files::GlobalPosition as _;
use tsrs_ast::{Kind, Node};
use tsrs_core::P;

/// The generic types of the default library whose instantiations no caller's use can re-decide.
const CONTAINERS: [&str; 4] = ["Array", "ReadonlyArray", "Map", "Set"];

/// The statements of one checked text and which of them derive from which.
struct Statements {
    file: P<Node>,
    list: Vec<P<Node>>,
    index: HashMap<P<Node>, usize>,
    /// For each statement, the classes and interfaces whose heritage clauses name it.
    derivers: Vec<Vec<usize>>,
    /// See `joined_types`.
    joined: Vec<(usize, usize)>,
}

/// The sliced text of each request, or none for a request registered from the whole text.
pub(super) fn texts(
    source: &str,
    extra_libs: &[&str],
    requests: &[InstanceRequest],
    decisions: &layout_decisions::LayoutDecisions,
) -> Vec<Option<String>> {
    if requests.is_empty() {
        return Vec::new();
    }
    let program = input_program_with_libs(source, extra_libs);
    let Some(file) = program.program.get_source_file(&crate::check::input_path()) else {
        return vec![None; requests.len()];
    };
    let mut checker = program
        .program
        .get_type_checker_for_file(&program.context, file);
    let statements = Statements::collect(&mut checker, file.as_node());
    requests
        .iter()
        .map(|request| statements.slice(&mut checker, source, request, decisions))
        .collect()
}

impl Statements {
    fn collect(checker: &mut Checker, file: P<Node>) -> Self {
        let mut list = Vec::new();
        file.for_each_child(&mut |child| {
            list.push(child);
            false
        });
        let index = list
            .iter()
            .enumerate()
            .map(|(at, node)| (*node, at))
            .collect();
        let mut statements = Self {
            file,
            derivers: vec![Vec::new(); list.len()],
            joined: Vec::new(),
            list,
            index,
        };
        for at in 0..statements.list.len() {
            let statement = statements.list[at];
            let mut nodes = Vec::new();
            for (_, entry) in super::inheritance::clause_entries(statement) {
                collect_nodes(entry, &mut nodes);
            }
            let mut bases: Vec<usize> = nodes
                .into_iter()
                .flat_map(|node| statements.named_by(checker, node))
                .collect();
            let mut seen = HashSet::default();
            while let Some(base) = bases.pop() {
                let kind = statements.list[base].kind();
                // Why not an import: every behaviour extends the imported base.
                if kind == Kind::ImportDeclaration || !seen.insert(base) {
                    continue;
                }
                statements.derivers[base].push(at);
                // A clause that names an alias derives from what the alias stands for as well.
                let mut aliased: Vec<P<Node>> = match kind {
                    Kind::TypeAliasDeclaration => {
                        statements.list[base].type_node().into_iter().collect()
                    }
                    _ => Vec::new(),
                };
                while let Some(node) = aliased.pop() {
                    match node.kind() {
                        // Why not what the members of a type literal name: a class that
                        // implements it does not derive from them.
                        Kind::TypeReference => bases.extend(
                            statements.named_by(checker, node.as_type_reference_node().type_name()),
                        ),
                        Kind::IntersectionType | Kind::ParenthesizedType => {
                            node.for_each_child(&mut |child| {
                                aliased.push(child);
                                false
                            });
                        }
                        _ => {}
                    }
                }
            }
        }
        statements.joined = statements.joined_types(checker);
        statements
    }

    /// The statements of this text that declare what the identifier `node` names.
    fn named_by(&self, checker: &mut Checker, node: P<Node>) -> Vec<usize> {
        if node.kind() != Kind::Identifier {
            return Vec::new();
        }
        let symbol = super::registration::use_symbol(checker, node);
        let Some(symbol) = symbol else {
            return Vec::new();
        };
        symbol
            .declarations()
            .iter()
            .filter_map(|&declaration| {
                let mut top = declaration;
                while let Some(parent) = top.parent()
                    && parent != self.file
                {
                    top = parent;
                }
                self.index.get(&top).copied()
            })
            .collect()
    }

    fn slice(
        &self,
        checker: &mut Checker,
        source: &str,
        request: &InstanceRequest,
        decisions: &layout_decisions::LayoutDecisions,
    ) -> Option<String> {
        // A method is part of the class that declares it, which is registered with it.
        let own = self.list.iter().position(|statement| {
            statement
                .global_pos()
                .zip(statement.global_end())
                .is_some_and(|(from, to)| (from..to).contains(&request.declaration.0))
        })?;
        let private = match request.kind {
            InstanceKind::Interface => true,
            InstanceKind::Class | InstanceKind::Method => {
                self.is_encapsulated(checker, self.list[own])
            }
            InstanceKind::Function => {
                signature_is_opaque(checker, self.list[own], true)
                    && !gives_away(checker, self.list[own])
            }
        };
        if !private || !self.is_closed(checker, own) {
            return None;
        }
        let mut keep = vec![false; self.list.len()];
        let mut pending = vec![own];
        for (at, &statement) in self.list.iter().enumerate() {
            let alias = statement.kind() == Kind::TypeAliasDeclaration
                && statement
                    .name()
                    .and_then(|name| offset_of(name, source))
                    .is_some_and(|at| request.bindings.contains(&at));
            if alias
                && let Some(argument) = statement.type_node()
                && joins_objects(checker, argument)
            {
                return None;
            }
            if alias || statement.kind() == Kind::ImportDeclaration {
                pending.push(at);
            }
        }
        while let Some(at) = pending.pop() {
            if std::mem::replace(&mut keep[at], true) {
                continue;
            }
            // Why the whole text for a reached class hierarchy or interface a class
            // implements: how its values are held follows from where the classes are
            // constructed and used.
            if self.derivers[at]
                .iter()
                .any(|&deriving| self.list[deriving].kind() == Kind::ClassDeclaration)
            {
                return None;
            }
            // Why also a type that no class names: a class whose shape fits is given to it
            // somewhere, and a slice without that place lays its values out as records.
            if decisions.is_viewed(self.list[at]) {
                return None;
            }
            pending.extend(&self.derivers[at]);
            if self.list[at].kind() == Kind::ImportDeclaration {
                continue;
            }
            let mut nodes = Vec::new();
            collect_nodes(self.list[at], &mut nodes);
            for node in nodes {
                if at != own && writes_signature(node.kind()) {
                    return None;
                }
                pending.extend(self.named_by(checker, node));
            }
        }
        if self
            .joined
            .iter()
            .any(|&(union, arm)| !keep[union] && keep[arm])
        {
            return None;
        }
        self.blanked(source, &keep)
    }

    /// Each statement that spells a union of two or more object types, with each type declaration that the
    /// union names: the arms share one layout.
    fn joined_types(&self, checker: &mut Checker) -> Vec<(usize, usize)> {
        let mut joined = Vec::new();
        for (at, &statement) in self.list.iter().enumerate() {
            let mut nodes = Vec::new();
            collect_nodes(statement, &mut nodes);
            nodes.retain(|node| node.kind() == Kind::UnionType);
            for union in nodes {
                if !joins_objects(checker, union) {
                    continue;
                }
                let mut arms = Vec::new();
                collect_nodes(union, &mut arms);
                for named in arms
                    .into_iter()
                    .flat_map(|node| self.named_by(checker, node))
                {
                    if super::lexical_type_homes::declares_only_a_type(self.list[named]) {
                        joined.push((at, named));
                    }
                }
            }
        }
        joined
    }

    fn blanked(&self, source: &str, keep: &[bool]) -> Option<String> {
        let mut bytes = source.as_bytes().to_vec();
        for (statement, _) in self.list.iter().zip(keep).filter(|(_, keep)| !**keep) {
            let from = statement.global_pos()? as usize;
            let to = statement.global_end()? as usize;
            for byte in &mut bytes[from..to] {
                if !byte.is_ascii_whitespace() {
                    *byte = b' ';
                }
            }
        }
        let mut text = String::from_utf8(bytes).ok()?;
        // A text whose only `export` was blanked is still a module.
        text.push_str("\nexport {};\n");
        Some(text)
    }

    /// Whether the rest of the program can get at nothing the instances of `class` hold (see the
    /// module documentation).
    fn is_encapsulated(&self, checker: &mut Checker, class: P<Node>) -> bool {
        let mut private = HashSet::default();
        let mut crosses = false;
        class.for_each_child(&mut |member| {
            let kind = member.kind();
            let hidden = member
                .modifier_flags()
                .intersects(ModifierFlags::Private | ModifierFlags::Protected);
            if hidden && let Some(name) = member.name() {
                match name.kind() {
                    Kind::Identifier | Kind::StringLiteral | Kind::NumericLiteral => {
                        private.insert(name.text().to_string());
                    }
                    Kind::PrivateIdentifier => {}
                    // A computed name is one no key can be compared with.
                    _ => crosses = true,
                }
            }
            crosses |= match kind {
                // Why even a private constructor: its parameter properties are members.
                Kind::Constructor => !signature_is_opaque(checker, member, false),
                Kind::MethodDeclaration | Kind::GetAccessor if !hidden => {
                    !signature_is_opaque(checker, member, true)
                }
                // Why apart from the getter: a setter may take another type.
                Kind::SetAccessor if !hidden => !signature_is_opaque(checker, member, false),
                Kind::PropertyDeclaration if !hidden => !member
                    .name()
                    .and_then(|name| checker.get_symbol_at_location_exported(name))
                    .is_some_and(|symbol| is_opaque(checker.get_type_of_symbol_exported(symbol))),
                Kind::IndexSignature => true,
                _ => false,
            };
            false
        });
        !crosses
            && !gives_away(checker, class)
            && (private.is_empty() || !self.reads_by_key(checker, &private))
    }

    /// Whether an element access anywhere takes a key that is one of `names`.
    fn reads_by_key(&self, checker: &mut Checker, names: &HashSet<String>) -> bool {
        let mut nodes = Vec::new();
        collect_nodes(self.file, &mut nodes);
        nodes.into_iter().any(|node| {
            if node.kind() != Kind::ElementAccessExpression {
                return false;
            }
            let key = node.as_element_access_expression().argument_expression();
            match key.kind() {
                Kind::StringLiteral => names.contains(key.text()),
                Kind::NumericLiteral => false,
                _ => {
                    let ty = checker.get_type_at_location(key);
                    let mut members = vec![ty];
                    if ty.flags().intersects(TypeFlags::Union) {
                        members = ty.types().to_vec();
                    }
                    members.into_iter().any(|member| {
                        member.flags().intersects(TypeFlags::StringLiteral)
                            && matches!(
                                member.as_literal_type().value(),
                                Some(LiteralValue::String(value)) if names.contains(value)
                            )
                    })
                }
            }
        })
    }

    /// Whether no use of the declaration elsewhere can change what its body means (see the module
    /// documentation). A type alias or interface it names has to hold the same.
    fn is_closed(&self, checker: &mut Checker, own: usize) -> bool {
        let mut seen = HashSet::default();
        let mut pending = vec![own];
        while let Some(at) = pending.pop() {
            if !seen.insert(at) {
                continue;
            }
            let mut nodes = Vec::new();
            collect_nodes(self.list[at], &mut nodes);
            for node in nodes {
                if decided_elsewhere(checker, self.file, node) || holds_program_value(checker, node)
                {
                    return false;
                }
                for named in self.named_by(checker, node) {
                    match self.list[named].kind() {
                        _ if named == at || named == own => {}
                        Kind::ImportDeclaration => {}
                        _ if super::lexical_type_homes::declares_only_a_type(self.list[named]) => {
                            pending.push(named);
                        }
                        _ => return false,
                    }
                }
            }
        }
        true
    }
}

/// Whether a value of `ty` is one its holder can only pass on or compare: a primitive, or a value
/// of an unconstrained type parameter (`this`, which stands for the class, is neither).
fn is_opaque(ty: P<Type>) -> bool {
    let flags = ty.flags();
    let primitive = TypeFlags::Number
        | TypeFlags::String
        | TypeFlags::Boolean
        | TypeFlags::BigInt
        | TypeFlags::NumberLiteral
        | TypeFlags::StringLiteral
        | TypeFlags::BooleanLiteral
        | TypeFlags::BigIntLiteral
        | TypeFlags::Enum
        | TypeFlags::EnumLiteral
        | TypeFlags::Undefined
        | TypeFlags::Null
        | TypeFlags::Void
        | TypeFlags::Never;
    if flags.intersects(TypeFlags::Union) {
        return ty.types().iter().all(|&member| is_opaque(member));
    }
    // A branded number is the number with a phantom object.
    if flags.intersects(TypeFlags::Intersection) {
        return ty
            .types()
            .iter()
            .any(|member| member.flags().intersects(primitive));
    }
    if flags.intersects(TypeFlags::TypeParameter) {
        return ty.symbol().is_some_and(|symbol| {
            symbol
                .declarations()
                .iter()
                .all(|declaration| declaration.kind() == Kind::TypeParameter)
        });
    }
    flags.intersects(primitive)
}

fn signature_is_opaque(checker: &mut Checker, member: P<Node>, returns: bool) -> bool {
    let signature = checker.get_signature_from_declaration_exported(member);
    let parameters = signature.parameters().to_vec();
    parameters
        .into_iter()
        .all(|parameter| is_opaque(checker.get_type_of_symbol_exported(parameter)))
        && (!returns || is_opaque(checker.get_return_type_of_signature_exported(signature)))
}

/// Whether the body of `declaration` reads into a value the rest of the program holds, or throws
/// one of its own that a `catch` elsewhere receives.
fn gives_away(checker: &mut Checker, declaration: P<Node>) -> bool {
    let mut nodes = Vec::new();
    collect_nodes(declaration, &mut nodes);
    nodes.into_iter().any(|node| {
        looks_into(checker, node)
            || node.kind() == Kind::ThrowStatement
                && node
                    .expression()
                    .is_none_or(|thrown| thrown.kind() != Kind::NewExpression)
    })
}

/// Whether `node` may read a value of a type parameter as something more: an assertion, a type
/// predicate, or a read that a guard (`typeof`, `instanceof`, `===`) narrowed. Why that keeps the
/// whole text: the body then reads into a value the caller still holds.
fn looks_into(checker: &mut Checker, node: P<Node>) -> bool {
    // Why any of these: they claim a type the value does not have to be, and one written over
    // `V[]` names no type parameter to look for.
    if matches!(
        node.kind(),
        Kind::AsExpression | Kind::TypeAssertionExpression | Kind::TypePredicate
    ) {
        return true;
    }
    if !tsrs_ast::is_expression_node(node) {
        return false;
    }
    let ty = checker.get_type_at_location(node);
    narrows_type_parameter(checker, ty)
}

fn holds_type_parameter(ty: P<Type>) -> bool {
    ty.flags().intersects(TypeFlags::TypeParameter)
        || ty
            .flags()
            .intersects(TypeFlags::Union | TypeFlags::Intersection)
            && ty
                .types()
                .iter()
                .any(|&member| holds_type_parameter(member))
}

/// Whether `ty` intersects a type parameter with more than `{}`, which is all that a test
/// against `null` or `undefined` adds.
fn narrows_type_parameter(checker: &mut Checker, ty: P<Type>) -> bool {
    if ty.flags().intersects(TypeFlags::Union) {
        let members = ty.types().to_vec();
        return members
            .into_iter()
            .any(|member| narrows_type_parameter(checker, member));
    }
    if !ty.flags().intersects(TypeFlags::Intersection) || !holds_type_parameter(ty) {
        return false;
    }
    let members = ty.types().to_vec();
    members.into_iter().any(|member| {
        !member.flags().intersects(TypeFlags::TypeParameter) && !adds_nothing(checker, member)
    })
}

fn adds_nothing(checker: &mut Checker, ty: P<Type>) -> bool {
    if ty.flags().intersects(TypeFlags::Union) {
        let members = ty.types().to_vec();
        return members
            .into_iter()
            .all(|member| adds_nothing(checker, member));
    }
    if nullability::is_nullish(ty) {
        return true;
    }
    ty.flags() == TypeFlags::Object
        && !checker.is_array_type(ty)
        && checker.get_properties_of_type_exported(ty).is_empty()
        && checker.get_index_infos_of_type_exported(ty).is_empty()
        && checker
            .get_signatures_of_type_exported(ty, tsrs_checker::SignatureKind::Call)
            .is_empty()
}

/// Whether the type argument `node` writes a union of object types, or an array of one. Why the
/// whole text then: which layout holds the members together follows from what the program does
/// with them.
fn joins_objects(checker: &mut Checker, node: P<Node>) -> bool {
    let mut pending = vec![checker.get_type_from_type_node_exported(node)];
    let mut depth = 0;
    while let Some(ty) = pending.pop() {
        depth += 1;
        if depth > 16 {
            return true;
        }
        if ty.flags().intersects(TypeFlags::Union) {
            let objects = ty
                .types()
                .iter()
                .filter(|member| member.flags().intersects(TypeFlags::Object))
                .count();
            if objects > 1 {
                return true;
            }
            pending.extend(ty.types().iter().copied());
        } else if checker.is_array_type(ty) {
            pending.extend(crate::type_arguments(checker, ty).iter().copied());
        }
    }
    false
}

/// Whether a node of `kind`, in a type that the declaration reaches, writes a function type, whose
/// signature follows from the functions that the program gives it. Why not a record or a tuple that
/// no interface declares: the registration of the program hands its layout over, and says which
/// of them it holds through a view.
fn writes_signature(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::FunctionType
            | Kind::ConstructorType
            | Kind::ArrowFunction
            | Kind::FunctionExpression
            | Kind::MethodSignature
            | Kind::CallSignature
    )
}

/// Whether the expression `node` gives a function or a class as a value, and does not call it, or
/// gives a `RegExp`. Which functions share a signature and which classes are constructed follows
/// from the whole program, and a `RegExp` is held by a helper class that the body does not name.
fn holds_program_value(checker: &mut Checker, node: P<Node>) -> bool {
    let shorthand = node
        .parent()
        .is_some_and(|parent| parent.kind() == Kind::ShorthandPropertyAssignment);
    if !shorthand && !tsrs_ast::is_expression_node(node) {
        return false;
    }
    let ty = checker.get_type_at_location(node);
    let regexp = checker.get_global_symbol_exported("RegExp", SymbolFlags::Type, None);
    if regexp.is_some() && ty.symbol() == regexp {
        return true;
    }
    // A callee, or a part of a member access, which is asked about as a whole.
    let used_in_place = node.parent().is_some_and(|parent| {
        tsrs_ast::is_access_expression(parent)
            || tsrs_ast::is_call_or_new_expression(parent) && parent.expression() == Some(node)
    });
    !used_in_place
        && [
            tsrs_checker::SignatureKind::Call,
            tsrs_checker::SignatureKind::Construct,
        ]
        .into_iter()
        .any(|kind| !checker.get_signatures_of_type_exported(ty, kind).is_empty())
}

fn decided_elsewhere(checker: &mut Checker, file: P<Node>, node: P<Node>) -> bool {
    match node.kind() {
        Kind::AnyKeyword
        | Kind::UnknownKeyword
        | Kind::FunctionType
        | Kind::ConstructorType
        | Kind::ArrowFunction
        | Kind::FunctionExpression
        | Kind::HeritageClause => true,
        Kind::TypeParameter => node.as_type_parameter_declaration().constraint().is_some(),
        Kind::ArrayLiteralExpression => {
            node.as_array_literal_expression()
                .elements()
                .nodes()
                .is_empty()
                && node
                    .parent()
                    .is_none_or(|parent| parent.type_node().is_none())
        }
        Kind::TypeReference => {
            let name = node.as_type_reference_node().type_name();
            checker
                .get_symbol_at_location_exported(name)
                .is_some_and(|symbol| {
                    CONTAINERS.iter().all(|container| {
                        checker.get_global_symbol_exported(container, SymbolFlags::Type, None)
                            != Some(symbol)
                    }) && symbol.declarations().iter().any(|declaration| {
                        tsrs_ast::get_source_file_of_node(Some(*declaration))
                            .is_some_and(|declared| declared.as_node() != file)
                    })
                })
        }
        _ => false,
    }
}
