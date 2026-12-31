pub mod error_constructors;
mod error_members;

use super::inheritance::Extends;
use super::*;
use crate::files::GlobalPosition as _;
use crate::hir::{BuiltinKind, BuiltinMember, ErrorName};
use crate::wrappers;

/// Authenticated class tags and the operand's checked Error carrier when it
/// has one. A caught unknown value uses the existing catch packet path.
#[derive(Clone, Debug)]
pub struct ErrorSubclassTest {
    pub tags: Vec<i32>,
    pub operand: Option<ValueType>,
}

/// Builtin objects are opaque capabilities, never structural record shapes.
#[derive(Clone, Default)]
pub struct Targets {
    error: Option<P<Type>>,
    /// `RangeError` and `TypeError`: their instances are Errors that carry another `name`.
    range_error: Option<P<Type>>,
    type_error: Option<P<Type>>,
    /// The project classes that extend an Error class without a member of their own.
    subclasses: Vec<P<Type>>,
    /// The generic `Promise<T>` of the default library; every instantiation is one settled cell,
    /// whatever its `T`, because the element type is carried by the await that reads it.
    promise: Option<P<Type>>,
}
impl Targets {
    pub fn kind(&self, ty: P<Type>) -> Option<BuiltinKind> {
        if ty.flags() == TypeFlags::Object
            && ty.object_flags().intersects(ObjectFlags::Reference)
            && self.promise.is_some()
            && ty.target() == self.promise
        {
            return Some(BuiltinKind::Promise);
        }
        ([self.error, self.range_error, self.type_error].contains(&Some(ty))
            || self.subclasses.contains(&ty))
        .then_some(BuiltinKind::Error)
    }
    pub fn value_type(&self, ty: P<Type>) -> Option<ValueType> {
        super::types::family_type(ty, &mut |ty| self.kind(ty).map(ValueType::builtin))
    }
}

/// What the default library declares for one Error class: the instance type, the variable that
/// names the constructor and the construct signatures.
struct Class {
    symbol: P<tsrs_ast::Symbol>,
    instance: P<Type>,
    constructors: Vec<P<Node>>,
    members: Vec<(P<Node>, BuiltinMember)>,
}

/// The generic `Promise` interface, if every declaration merged into it is from the default libraries.
fn locate_promise(checker: &mut Checker, libraries: &[P<Node>]) -> Option<P<Type>> {
    let mut declarations = Vec::new();
    for library in libraries {
        declarations.extend_from_slice(&library_declarations(*library));
    }
    // The interface and the variable that names the constructor are one merged symbol.
    let declared: Vec<_> = declarations
        .into_iter()
        .filter(|node| {
            matches!(
                node.kind(),
                Kind::InterfaceDeclaration | Kind::VariableDeclaration
            ) && node
                .name()
                .is_some_and(|name| name.kind() == Kind::Identifier && name.text() == "Promise")
        })
        .collect();
    let interface = declared
        .iter()
        .find(|node| node.kind() == Kind::InterfaceDeclaration)?;
    let symbol = checker.get_symbol_at_location_exported(interface.name()?)?;
    symbol
        .declarations()
        .iter()
        .all(|declaration| declared.contains(declaration))
        .then(|| checker.get_declared_type_of_symbol_exported(symbol))
}

/// The class `name` (`Error`, `RangeError`, ...) if all its declarations come from the default
/// libraries, which `libraries` are.
fn locate(checker: &mut Checker, libraries: &[P<Node>], name: &str) -> Option<Class> {
    let constructor_name = format!("{name}Constructor");
    let mut declarations = Vec::new();
    for library in libraries {
        declarations.extend_from_slice(&library_declarations(*library));
    }
    let declarations: Vec<_> = declarations
        .into_iter()
        .filter(|node| {
            matches!(
                node.kind(),
                Kind::InterfaceDeclaration | Kind::VariableDeclaration
            ) && node.name().is_some_and(|declared| {
                declared.kind() == Kind::Identifier
                    && (declared.text() == name || declared.text() == constructor_name)
            })
        })
        .collect();
    // All merged declarations must be from authenticated default libraries.
    if declarations.iter().any(|node| {
        node.name()
            .and_then(|declared| checker.get_symbol_at_location_exported(declared))
            .is_none_or(|symbol| {
                symbol
                    .declarations()
                    .iter()
                    .any(|decl| !declarations.contains(decl))
            })
    }) {
        return None;
    }
    let variable = declarations
        .iter()
        .find(|node| node.kind() == Kind::VariableDeclaration)
        .copied()?;
    let symbol = variable
        .name()
        .and_then(|declared| checker.get_symbol_at_location_exported(declared))?;
    if symbol.value_declaration() != Some(variable) {
        return None;
    }
    let instance = declarations.iter().find(|node| {
        node.kind() == Kind::InterfaceDeclaration
            && node.name().is_some_and(|declared| declared.text() == name)
    })?;
    let instance_symbol = instance
        .name()
        .and_then(|declared| checker.get_symbol_at_location_exported(declared))?;
    let instance = checker.get_declared_type_of_symbol_exported(instance_symbol);
    let mut constructors = Vec::new();
    let mut members = Vec::new();
    for declaration in &declarations {
        if declaration.kind() != Kind::InterfaceDeclaration {
            continue;
        }
        for member in declaration.as_interface_declaration().members().nodes() {
            if member.kind() == Kind::ConstructSignature {
                constructors.push(*member);
            } else if declaration
                .name()
                .is_some_and(|declared| declared.text() == name)
                && let Some(declared) = member.name()
            {
                let kind = match declared.text() {
                    "message" => BuiltinMember::ErrorMessage,
                    "name" => BuiltinMember::ErrorName,
                    _ => continue,
                };
                members.push((*member, kind));
            }
        }
    }
    Some(Class {
        symbol,
        instance,
        constructors,
        members,
    })
}

struct ErrorRoots {
    error: Class,
    range: Option<Class>,
    type_error: Option<Class>,
}

impl ErrorRoots {
    fn locate(checker: &mut Checker, libraries: &[P<Node>]) -> Option<Self> {
        Some(Self {
            error: locate(checker, libraries, "Error")?,
            range: locate(checker, libraries, "RangeError"),
            type_error: locate(checker, libraries, "TypeError"),
        })
    }

    fn classes(&self) -> Vec<(&Class, ErrorName)> {
        std::iter::once((&self.error, ErrorName::Error))
            .chain(
                self.range
                    .iter()
                    .map(|class| (class, ErrorName::RangeError)),
            )
            .chain(
                self.type_error
                    .iter()
                    .map(|class| (class, ErrorName::TypeError)),
            )
            .collect()
    }
}

/// Only classes accepted by the ordinary cell layout can lose their proven
/// application stack here. Helper and behaviour decorators retain their own rules.
pub fn decorated_errors(
    checker: &mut Checker,
    libraries: &[P<Node>],
    nodes: &[P<Node>],
    source: &str,
    candidates: &HashSet<P<Node>>,
) -> Option<HashSet<SourceOffset>> {
    let roots = ErrorRoots::locate(checker, libraries)?;
    let mut accepted = HashSet::default();
    find_subclasses(
        checker,
        nodes,
        source,
        &roots.classes(),
        &mut accepted,
        candidates,
    );
    Some(accepted)
}

pub(super) fn authenticate(
    checker: &mut Checker,
    libraries: &[P<Node>],
    source_nodes: &[P<Node>],
    source: &str,
    checked: &mut CheckedSource,
) -> Targets {
    let promise = locate_promise(checker, libraries);
    let Some(roots) = ErrorRoots::locate(checker, libraries) else {
        return Targets {
            promise,
            ..Targets::default()
        };
    };
    let ErrorRoots {
        error,
        range,
        type_error,
    } = &roots;
    let classes = roots.classes();
    let subclasses = find_subclasses(
        checker,
        source_nodes,
        source,
        &classes,
        &mut checked.object_facts.error_subclasses,
        &HashSet::default(),
    );
    error_members::record(checker, source_nodes, source, error, &subclasses, checked);
    let targets = Targets {
        error: Some(error.instance),
        range_error: range.as_ref().map(|class| class.instance),
        type_error: type_error.as_ref().map(|class| class.instance),
        subclasses: subclasses.iter().map(|class| class.instance).collect(),
        promise,
    };
    for node in source_nodes {
        if node.kind() == Kind::BinaryExpression {
            let binary = node.as_binary_expression();
            if binary.operator_token().kind() == Kind::InstanceOfKeyword
                && checker.get_symbol_at_location_exported(wrappers::skip_outer_expressions(
                    binary.right(),
                    wrappers::TYPED,
                )) == Some(error.symbol)
                && let Some(site) = crate::site::Site::of_tsrs_expr(source, *node)
            {
                checked.references.error_instanceof.insert(site);
            }
        }
        if node.kind() == Kind::BinaryExpression {
            let binary = node.as_binary_expression();
            if binary.operator_token().kind() == Kind::InstanceOfKeyword
                && let Some(target) = checker.get_symbol_at_location_exported(
                    wrappers::skip_outer_expressions(binary.right(), wrappers::TYPED),
                )
                && let Some(family) = instanceof_family(
                    target,
                    &subclasses,
                    [
                        (range.as_ref(), ErrorName::RangeError),
                        (type_error.as_ref(), ErrorName::TypeError),
                    ],
                )
                && let Some(site) = crate::site::Site::of_tsrs_expr(source, *node)
            {
                // A caught value is unknown until tested; any other operand must be an Error,
                // since the tag of another value cannot be read.
                let left = crate::check::element_types::type_at(checker, binary.left());
                let present = checker.get_non_nullable_type(left);
                let operand = wrappers::skip_outer_expressions(binary.left(), wrappers::TYPED);
                let caught = operand.kind() == Kind::Identifier
                    && checker
                        .get_symbol_at_location_exported(operand)
                        .is_some_and(|symbol| {
                            matches!(symbol.declarations(), [declaration]
                            if declaration.kind() == Kind::VariableDeclaration
                                && declaration.parent().is_some_and(|parent| {
                                    parent.kind() == Kind::CatchClause
                                }))
                        });
                if (caught && left.flags().intersects(TypeFlags::Unknown | TypeFlags::Any))
                    || classes.iter().any(|(class, _)| class.instance == present)
                    || subclasses.iter().any(|class| class.instance == present)
                {
                    checked.references.error_subclass_instanceof.insert(
                        site,
                        ErrorSubclassTest {
                            tags: family,
                            // Lowering reads through the same typed wrappers. In particular a
                            // non-null assertion must not erase absence from the held carrier.
                            operand: targets
                                .value_type(if operand == binary.left() {
                                    left
                                } else {
                                    crate::check::element_types::type_at(checker, operand)
                                })
                                .filter(|ty| {
                                    ty.payload
                                        == Some(crate::hir::PayloadKind::Builtin(
                                            BuiltinKind::Error,
                                        ))
                                }),
                        },
                    );
                }
            }
        }
        if node.kind() == Kind::NewExpression
            && let Some(callee) = node.expression()
            && let Some(called) = checker.get_symbol_at_location_exported(callee)
            && let Some(subclass) = subclasses.iter().find(|class| class.symbol == called)
            && let Some(start) = crate::site::Site::of_tsrs_expr(source, *node)
        {
            record_construction(source, *node, start, subclass, &subclasses, checked);
        }
        if node.kind() == Kind::NewExpression
            && let Some(callee) = node.expression()
            && let Some(called) = checker.get_symbol_at_location_exported(callee)
            && let Some((class, name)) = classes.iter().find(|(class, _)| class.symbol == called)
            && checker
                .get_resolved_signature_exported(*node)
                .declaration()
                .is_some_and(|declaration| class.constructors.contains(&declaration))
            && let Some(site) = crate::site::Site::of_tsrs_expr(source, *node)
        {
            checked
                .host_calls
                .builtin_constructors
                .insert(site, (BuiltinKind::Error, *name));
        }
        if node.kind() == Kind::PropertyAccessExpression
            && let member = node.as_property_access_expression()
            && let Some(symbol) = checker.get_symbol_at_location_exported(member.name())
            && let Some(cell) = subclasses.iter().find_map(|class| {
                class
                    .fields
                    .iter()
                    .find(|field| symbol.declarations() == [field.declaration])
                    .map(|field| BuiltinMember::ErrorField(field.slot, field.kind))
            })
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked.host_calls.builtin_members.insert(site, cell);
        }
        if node.kind() == Kind::PropertyAccessExpression {
            let member = node.as_property_access_expression();
            let receiver_type = crate::check::element_types::type_at(checker, member.expression());
            let receiver_type = super::types::without_polymorphic_this(checker, receiver_type);
            // Nullable receiver access is left for ordinary flow narrowing; no
            // structural Error lookalike or property-name match grants access.
            if !classes
                .iter()
                .any(|(class, _)| class.instance == receiver_type)
                && !subclasses
                    .iter()
                    .any(|class| class.instance == receiver_type)
            {
                continue;
            }
            if let Some(symbol) = checker.get_symbol_at_location_exported(member.name())
                && let Some((_, kind)) = error
                    .members
                    .iter()
                    .find(|(declaration, _)| symbol.declarations() == [*declaration])
                && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
            {
                // An assertion proves nothing about what was thrown; only the flow type of the
                // asserted value does, so an `unknown` or `any` operand is not an Error.
                let mut receiver = member.expression();
                let mut asserted = false;
                loop {
                    receiver = match receiver.kind() {
                        Kind::ParenthesizedExpression => {
                            receiver.as_parenthesized_expression().expression()
                        }
                        Kind::NonNullExpression => receiver.as_non_null_expression().expression(),
                        Kind::AsExpression => {
                            asserted = true;
                            receiver.as_as_expression().expression()
                        }
                        Kind::TypeAssertionExpression => {
                            asserted = true;
                            receiver.as_type_assertion().expression()
                        }
                        Kind::SatisfiesExpression => {
                            asserted = true;
                            receiver.as_satisfies_expression().expression()
                        }
                        _ => break,
                    };
                }
                let unproved = if receiver.kind() == Kind::Identifier {
                    asserted && {
                        let operand = crate::check::element_types::type_at(checker, receiver);
                        let present = checker.get_non_nullable_type(operand);
                        !classes.iter().any(|(class, _)| class.instance == present)
                            && !subclasses.iter().any(|class| class.instance == present)
                    }
                } else {
                    // Any other shape (a comma, a conditional, an assignment) can hand a caught
                    // value on as the receiver once lowering drops the wrapper, so a catch
                    // binding anywhere inside it leaves the read unproved.
                    let mut inside = Vec::new();
                    crate::check::collect_nodes(receiver, &mut inside);
                    inside.iter().any(|inner| {
                        inner.kind() == Kind::Identifier && is_catch_binding(checker, inner)
                    })
                };
                if unproved {
                    checked.references.unnarrowed_error_reads.insert(site);
                }
                checked.host_calls.builtin_members.insert(site, *kind);
            }
        }
    }
    // After the reads above: a write of `name` or `message` in a constructor takes their place.
    error_constructors::record(checker, source, &error.members, &subclasses, checked);
    targets
}

/// What `new` of an Error subclass builds: the cell, and the constructor that then runs on it.
fn record_construction(
    source: &str,
    node: P<Node>,
    site: crate::site::Site<crate::site::Expr>,
    subclass: &Subclass,
    subclasses: &[Subclass],
    checked: &mut CheckedSource,
) {
    let constructor = constructor_of(subclasses, subclass.tag);
    if let Some(constructor) = constructor {
        let Some(function) = error_constructors::identity(source, constructor) else {
            return;
        };
        if node
            .arguments()
            .iter()
            .any(|argument| argument.kind() == Kind::SpreadElement)
        {
            return;
        }
        checked
            .project_calls
            .error_init_calls
            .insert(site, InstancePosition::authored(function));
    }
    checked
        .host_calls
        .builtin_constructors
        .insert(site, (BuiltinKind::Error, subclass.base));
    checked.host_calls.error_subclass_constructions.insert(
        site,
        ErrorSubclassNew {
            tag: subclass.tag,
            message_param: constructor.is_none(),
            fields: subclass
                .fields
                .iter()
                .filter_map(ErrorField::allocated)
                .collect(),
        },
    );
}

/// The constructor the class with `tag` runs: its own, or the nearest one above it.
fn constructor_of(subclasses: &[Subclass], tag: i32) -> Option<P<Node>> {
    let class = subclasses.iter().find(|class| class.tag == tag)?;
    class
        .constructor
        .or_else(|| constructor_of(subclasses, class.parent?))
}

/// The class tags `x instanceof C` accepts for the Error class `target` names: the tag of a library
/// class and of every project class that extends it, or the family of a project subclass.
fn instanceof_family(
    target: P<tsrs_ast::Symbol>,
    subclasses: &[Subclass],
    library: [(Option<&Class>, ErrorName); 2],
) -> Option<Vec<i32>> {
    if let Some(subclass) = subclasses.iter().find(|class| class.symbol == target) {
        return Some(subclass.family(subclasses));
    }
    let (_, name) = library
        .iter()
        .find(|(class, _)| class.is_some_and(|class| class.symbol == target))?;
    let mut tags = vec![name.tag()];
    tags.extend(
        subclasses
            .iter()
            .filter(|class| class.base == *name)
            .map(|class| class.tag),
    );
    Some(tags)
}

/// A project class that extends an Error class and declares nothing: its instances are the
/// Error cells of the class it extends, told apart by `tag`.
struct Subclass {
    symbol: P<tsrs_ast::Symbol>,
    instance: P<Type>,
    tag: i32,
    parent: Option<i32>,
    base: ErrorName,
    /// The constructor its body declares.
    constructor: Option<P<Node>>,
    /// The properties of the class and of the classes above it.
    fields: Vec<ErrorField>,
    /// The methods and getters its body declares.
    methods: Vec<P<Node>>,
}

/// The most parameter properties an Error subclass may have.
const MAX_FIELDS: usize = 32;

/// A parameter property of an Error subclass: it lives in the Error cell after the class tag.
struct ErrorField {
    declaration: P<Node>,
    name: String,
    kind: ScalarKind,
    /// The cell after the class tag that holds it. It follows the property's name and kind, not
    /// its position, because structurally compatible classes may list them in another order.
    slot: u8,
    /// The constant a property declared with an initializer holds; the constructor assigns the
    /// others.
    initial: Option<Initial>,
}

impl ErrorField {
    /// The cell of the Error packet that holds the property.
    fn cell(&self) -> i32 {
        crate::hir::ERROR_FIELD_CELL_BASE + i32::from(self.slot)
    }

    /// The cell and the value it holds before the constructor runs. A property named `name`
    /// shares the cell of the name of the Error, which holds that until it is assigned.
    fn allocated(&self) -> Option<(i32, Initial)> {
        if self.slot == crate::hir::ERROR_NAME_FIELD {
            return None;
        }
        let initial = self.initial.clone().unwrap_or(match self.kind {
            ScalarKind::Number => Initial::Number(0.0),
            ScalarKind::Boolean => Initial::Boolean(false),
            _ => Initial::String(Vec::new()),
        });
        Some((self.cell(), initial))
    }
}

/// The literal a property of an Error subclass is initialized with.
#[derive(Clone)]
pub enum Initial {
    Number(f64),
    /// UTF-16 code units, since an escape can write a lone surrogate that `str` cannot hold.
    String(Vec<u16>),
    Boolean(bool),
}

/// The kind and value of a number, string or boolean literal, signed and with separators as
/// written, or `None` for any other expression.
fn literal_initial(mut value: P<Node>) -> Option<(ScalarKind, Initial)> {
    value = wrappers::skip_outer_expressions(value, wrappers::PARENTHESES);
    let mut negative = false;
    if value.kind() == Kind::PrefixUnaryExpression {
        let unary = value.as_prefix_unary_expression();
        if !matches!(unary.operator, Kind::MinusToken | Kind::PlusToken)
            || unary.operand.kind() != Kind::NumericLiteral
        {
            return None;
        }
        negative = unary.operator == Kind::MinusToken;
        value = unary.operand;
    }
    let (kind, initial) = match value.kind() {
        Kind::NumericLiteral => (
            ScalarKind::Number,
            Initial::Number(
                Some(super::integer_literals::numeric_literal_value(
                    &value.text().replace('_', ""),
                ))
                .filter(|number| number.is_finite())
                .map(|number| if negative { -number } else { number })?,
            ),
        ),
        Kind::StringLiteral | Kind::NoSubstitutionTemplateLiteral => (
            ScalarKind::String,
            Initial::String(typeudon_semantics::constant::js_string_units(
                value.text().as_bytes(),
            )),
        ),
        Kind::TrueKeyword => (ScalarKind::Boolean, Initial::Boolean(true)),
        Kind::FalseKeyword => (ScalarKind::Boolean, Initial::Boolean(false)),
        _ => return None,
    };
    Some((kind, initial))
}

/// The members of an Error subclass body: the properties, the constructor, and the methods and getters.
#[derive(Default)]
struct Members {
    fields: Vec<ErrorField>,
    constructor: Option<P<Node>>,
    methods: Vec<P<Node>>,
}

/// `None` when the class body declares a member that an Error cell and a function of it cannot
/// stand for.
fn own_members(checker: &mut Checker, error: P<Type>, members: &[P<Node>]) -> Option<Members> {
    let mut fields = Vec::new();
    let mut constructor = None;
    let mut methods = Vec::new();
    for member in members {
        match member.kind() {
            Kind::Constructor
                if constructor.is_none() && error_constructors::is_function_of_cell(*member) =>
            {
                constructor = Some(*member);
            }
            Kind::MethodDeclaration | Kind::GetAccessor
                if error_members::is_function_of_receiver(checker, error, *member) =>
            {
                methods.push(*member);
            }
            Kind::PropertyDeclaration => {
                let property = member.as_property_declaration();
                let name = member
                    .name()
                    .filter(|name| name.kind() == Kind::Identifier)?;
                if !(member.modifier_flags()
                    & !(ModifierFlags::Public
                        | ModifierFlags::Private
                        | ModifierFlags::Protected
                        | ModifierFlags::Readonly))
                    .is_empty()
                    || property
                        .postfix_token()
                        .is_some_and(|token| token.kind() == Kind::QuestionToken)
                    || matches!(name.text(), "name" | "message")
                {
                    return None;
                }
                // A decorator would run when the class is defined, which erasing it drops.
                if !member.decorators().is_empty() {
                    return None;
                }
                let initial = match property.initializer() {
                    Some(value) => Some(literal_initial(value)?),
                    None => None,
                };
                let ty = crate::check::element_types::type_at(checker, name);
                let kind = match &initial {
                    Some((kind, _)) => *kind,
                    None => scalar_kind(ty)?,
                };
                // A wider declared type (`number | string`) could later hold a value of another
                // kind than the cell was typed for.
                let narrow = super::types::value_type(ty, None).is_ok_and(|declared| {
                    declared.payload == Some(PayloadKind::Scalar(kind))
                        && !declared.null
                        && !declared.undefined
                });
                if !narrow {
                    return None;
                }
                fields.push(ErrorField {
                    declaration: *member,
                    name: name.text().to_owned(),
                    kind,
                    slot: 0,
                    initial: initial.map(|(_, initial)| initial),
                });
            }
            _ => return None,
        }
    }
    Some(Members {
        fields,
        constructor,
        methods,
    })
}

/// The kind of the cell that holds a property of type `ty`.
fn scalar_kind(ty: P<Type>) -> Option<ScalarKind> {
    if ty.flags() == TypeFlags::Number {
        Some(ScalarKind::Number)
    } else if ty.flags() == TypeFlags::String {
        Some(ScalarKind::String)
    } else if ty.flags().intersects(TypeFlags::BooleanLike) {
        Some(ScalarKind::Boolean)
    } else {
        None
    }
}

/// The parameter properties of an Error subclass constructor.
fn parameter_properties(
    checker: &mut Checker,
    error: &Class,
    constructor: P<Node>,
) -> Option<Vec<ErrorField>> {
    let mut fields = Vec::new();
    for parameter in constructor.parameters().iter().copied() {
        if !tsrs_ast::is_parameter_property_declaration(parameter, constructor) {
            // A decorator would run when the class is defined, which erasing it drops.
            if !parameter.decorators().is_empty() {
                return None;
            }
            continue;
        }
        let modifiers = parameter.modifier_flags();
        let name = parameter.name()?;
        // The member of `Error` the property redeclares.
        let inherited = checker
            .get_property_of_type_exported(error.instance, name.text())
            .and_then(|symbol| {
                error
                    .members
                    .iter()
                    .find(|(declaration, _)| symbol.declarations() == [*declaration])
                    .map(|(_, member)| *member)
            });
        // `message` would have to share the cell of the message of the Error.
        if !(modifiers
            & !(ModifierFlags::Public
                | ModifierFlags::Private
                | ModifierFlags::Protected
                | ModifierFlags::Readonly))
            .is_empty()
            || parameter.question_token().is_some()
            || inherited == Some(BuiltinMember::ErrorMessage)
        {
            return None;
        }
        let kind = scalar_kind(crate::check::element_types::type_at(checker, name))?;
        // A property named `name` shares the cell of the name of the Error.
        let slot = if inherited == Some(BuiltinMember::ErrorName) {
            if kind != ScalarKind::String {
                return None;
            }
            crate::hir::ERROR_NAME_FIELD
        } else {
            0
        };
        fields.push(ErrorField {
            declaration: parameter,
            name: name.text().to_owned(),
            kind,
            slot,
            initial: None,
        });
    }
    Some(fields)
}

/// The properties the cell can hold. Constructor flow checks reads of the slots
/// that have no initializer once the checked writes and receiver have been lowered.
fn declared_fields(
    checker: &mut Checker,
    error: &Class,
    constants: Vec<ErrorField>,
    constructor: Option<P<Node>>,
    parent: Option<&Subclass>,
    found: &[Subclass],
) -> Option<Vec<ErrorField>> {
    if constructor.is_none() && constants.iter().any(|field| field.initial.is_none()) {
        return None;
    }
    let mut fields = match constructor {
        Some(constructor) => parameter_properties(checker, error, constructor)?,
        None => Vec::new(),
    };
    if !fields.is_empty() && !constructor.is_some_and(error_constructors::calls_super_in_its_body) {
        return None;
    }
    fields.extend(constants);
    // The cell holds these from the allocation, while ECMAScript defines them after the
    // constructors above have run, so those must not hand the object to other code.
    if !fields.is_empty() {
        let mut above = parent;
        while let Some(class) = above {
            if let Some(constructor) = class.constructor
                && !error_constructors::keeps_this(checker, constructor)
            {
                return None;
            }
            above = class
                .parent
                .and_then(|tag| found.iter().find(|class| class.tag == tag));
        }
    }
    Some(fields)
}

impl Subclass {
    /// The tags of the class and of every class that extends it, which `instanceof` accepts.
    fn family(&self, all: &[Subclass]) -> Vec<i32> {
        let mut tags = vec![self.tag];
        let mut index = 0;
        while let Some(&tag) = tags.get(index) {
            tags.extend(all.iter().filter(|c| c.parent == Some(tag)).map(|c| c.tag));
            index += 1;
        }
        tags
    }
}

/// The classes that extend `Error`, `RangeError`, `TypeError` or one another and can be Error
/// cells, and record them in `checked` as erased: any other class is left for the ordinary class
/// rules, which reject it.
fn find_subclasses(
    checker: &mut Checker,
    source_nodes: &[P<Node>],
    source: &str,
    classes: &[(&Class, ErrorName)],
    accepted: &mut HashSet<SourceOffset>,
    candidates: &HashSet<P<Node>>,
) -> Vec<Subclass> {
    let mut found: Vec<Subclass> = Vec::new();
    // The property names and kinds of all subclasses; the position is the cell.
    let mut slots: Vec<(String, ScalarKind)> = Vec::new();
    loop {
        let before = found.len();
        for node in source_nodes {
            if node.kind() != Kind::ClassDeclaration
                || !node.type_parameters().is_empty()
                || !(node.modifier_flags() & !(ModifierFlags::Export | ModifierFlags::Decorator))
                    .is_empty()
                || (!node.decorators().is_empty() && !candidates.contains(node))
            {
                continue;
            }
            let class = node.as_class_declaration();
            let Some(name) = node.name() else {
                continue;
            };
            let Some(symbol) = checker.get_symbol_at_location_exported(name) else {
                continue;
            };
            if found.iter().any(|known| known.symbol == symbol) {
                continue;
            }
            // An `implements` clause would leave the subclass with more than one.
            if super::inheritance::clause_entries(*node)
                .iter()
                .any(|(token, _)| *token == Kind::ImplementsKeyword)
                || super::inheritance::extends_clause(*node)
                    .is_none_or(|entry| !entry.type_arguments().is_empty())
            {
                continue;
            }
            let base = match super::inheritance::extends(checker, *node) {
                Extends::Class(base) => base
                    .name()
                    .and_then(|name| checker.get_symbol_at_location_exported(name)),
                Extends::Other(symbol) => symbol,
                Extends::Nothing => None,
            };
            let Some(base) = base else {
                continue;
            };
            let parent = found.iter().find(|known| known.symbol == base);
            let (parent_tag, name_of_base) =
                if let Some((_, name)) = classes.iter().find(|(class, _)| class.symbol == base) {
                    (None, *name)
                } else if let Some(parent) = parent {
                    (Some(parent.tag), parent.base)
                } else {
                    continue;
                };
            // The members of `Error` serve every Error class.
            let Some(Members {
                fields: constants,
                constructor,
                methods,
            }) = own_members(checker, classes[0].0.instance, class.members().nodes())
            else {
                continue;
            };
            let inherited = parent.map_or_else(Vec::new, |parent| {
                parent
                    .fields
                    .iter()
                    .map(|field| ErrorField {
                        declaration: field.declaration,
                        name: field.name.clone(),
                        kind: field.kind,
                        slot: field.slot,
                        initial: field.initial.clone(),
                    })
                    .collect()
            });
            let Some(mut declared) = declared_fields(
                checker,
                classes[0].0,
                constants,
                constructor,
                parent,
                &found,
            ) else {
                continue;
            };
            // A property that shares its name with an inherited one would have to replace its
            // cell, which the construction does not do.
            if declared.iter().enumerate().any(|(index, field)| {
                inherited
                    .iter()
                    .chain(&declared[..index])
                    .any(|other| other.name == field.name)
            }) {
                continue;
            }
            let slots_before = slots.len();
            for field in declared
                .iter_mut()
                .filter(|field| field.slot != crate::hir::ERROR_NAME_FIELD)
            {
                let key = (field.name.clone(), field.kind);
                field.slot = match slots.iter().position(|known| *known == key) {
                    Some(slot) => slot,
                    None => {
                        slots.push(key);
                        slots.len() - 1
                    }
                }
                .try_into()
                .unwrap_or(u8::MAX);
            }
            if slots.len() > MAX_FIELDS || inherited.len() + declared.len() > MAX_FIELDS {
                // The keys of a rejected class must not take cells away from the classes after it.
                slots.truncate(slots_before);
                continue;
            }
            declared.splice(0..0, inherited);
            let Some(start) = name.global_pos() else {
                continue;
            };
            accepted.insert(SourceOffset(tsrs_scanner::skip_trivia(source, start)));
            found.push(Subclass {
                symbol,
                instance: checker.get_declared_type_of_symbol_exported(symbol),
                tag: i32::try_from(found.len() + 1).expect("class count fits"),
                parent: parent_tag,
                base: name_of_base,
                constructor,
                fields: declared,
                methods,
            });
        }
        if found.len() == before {
            return found;
        }
    }
}

/// Whether the identifier names the variable of a `catch` clause.
fn is_catch_binding(checker: &mut Checker, identifier: &P<Node>) -> bool {
    checker
        .get_symbol_at_location_exported(*identifier)
        .is_some_and(|symbol| {
            matches!(symbol.declarations(), [declaration]
                if declaration.kind() == Kind::VariableDeclaration
                    && declaration.parent().is_some_and(|parent| parent.kind() == Kind::CatchClause))
        })
}
