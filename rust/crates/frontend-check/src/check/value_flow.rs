//! The one list of the ways a value goes from one place to another: where the value of an
//! expression comes from ([`origin`]) and what the node around it does with it ([`sink`]).
//!
//! Why one list: a check that lists these itself misses the form it forgot, and takes that for
//! "the value goes nowhere". Here a form no arm names is a value something else holds, and a
//! place that does with a value what no [`Sink`] says. A consumer matches [`Origin`] and [`Sink`]
//! without a catch-all, so that it says what it does with every one of them.

use super::shared_writes::flow::Step;
use super::variants::TagLiteral;
use super::{Checker, Kind, Node, P, TypeFlags};
use crate::wrappers::{self, is_outer_expression};

pub mod held;
pub mod order;
pub mod sources;
pub mod unshared;
pub use held::ArrayComponent;
pub use held::ArrayLayoutDomain;
pub use held::DirectTuple;
pub use held::HeldObjects;
pub use held::Object;
pub use held::RecordComponent;
pub use held::RecordRoot;
pub use held::ReturnInventory;
pub use held::SelectedRecordMember;
pub use held::TupleDemand;
pub(super) use held::bound_part;
pub use held::named;
pub use held::once_per_origin;
pub(super) use held::returned_expression;
pub use sources::ElementReads;
pub use sources::Source;
pub use sources::Sources;
pub use sources::Within;
pub use unshared::Facts;
pub(super) use unshared::Unshared;
/// An explicitly erased binding has no type demand on its initializer.
pub fn opaque_const(checker: &mut Checker, binding: P<Node>) -> bool {
    binding.kind() == Kind::VariableDeclaration
        && tsrs_ast::is_var_const(binding)
        && binding
            .name()
            .is_some_and(|name| name.kind() == Kind::Identifier)
        && binding.type_node().is_some_and(|annotation| {
            checker.get_type_from_type_node_exported(annotation).flags() == TypeFlags::Unknown
        })
}

/// The part of an object that a member or element access reads or writes.
pub enum Accessed {
    /// An element: the key is a number. The property names are those every value of the key is
    /// known to spell, where its value is known.
    Element(Option<Vec<String>>),
    /// One of these members: the source spells the name, or the key holds one of these strings.
    Members(Vec<String>),
    /// Any member or element.
    Any,
}

/// Whether `property` of an object literal can be one of the members `names`, or any for `None`. A
/// computed name can be each of them.
pub(super) fn property_named(property: P<Node>, names: Option<&[String]>) -> bool {
    names.is_none_or(|names| {
        property.name().is_none_or(|name| {
            tsrs_ast::is_computed_property_name(name)
                || names.iter().any(|known| known == name.text())
        })
    })
}

impl Accessed {
    /// The property names every value of the key spells, where they are known.
    pub(super) fn known_names(&self) -> Option<&[String]> {
        match self {
            Self::Element(Some(names)) | Self::Members(names) => Some(names),
            Self::Element(None) | Self::Any => None,
        }
    }
}

/// What `access` may name. Why one answer: readers of a key that each look at it their own way
/// take one spelling of a name for another member. Why held values first, then a finite declared
/// domain: the currently narrowed type can be out of date after a call assigns the key.
pub fn accessed_names(checker: &mut Checker, access: P<Node>) -> Accessed {
    if access.kind() == Kind::PropertyAccessExpression {
        let name = access.as_property_access_expression().name();
        return Accessed::Members(vec![name.text().to_string()]);
    }
    if access.kind() != Kind::ElementAccessExpression {
        return Accessed::Any;
    }
    let key = access.as_element_access_expression().argument_expression();
    if numeric_role(checker, key) {
        let names = super::held_literal::held_choices(checker, key)
            .and_then(numeric_properties)
            .or_else(|| super::held_literal::numeric_declared_domain(checker, key))
            // An open declared type can still have a bound at this exact read.
            .or_else(|| super::literal_keys::evaluated_numeric_keys(checker, key))
            .map(|keys| keys.into_iter().map(|(name, _)| name).collect());
        return Accessed::Element(names);
    }
    if let Some(names) = held_names(checker, key) {
        return Accessed::Members(names);
    }
    // A finite declared key type over-approximates the key's possible values after a write.
    // An open index signature can still name an inherited member, so its exact key names are
    // not a member inventory; only a closed receiver type supplies the named members.
    let closed_receiver = access
        .expression()
        .and_then(|receiver| super::declared_types::declared_value(checker, receiver))
        .is_some_and(|ty| {
            let ty = checker.get_non_nullable_type(ty);
            if ty.flags().intersects(
                TypeFlags::AnyOrUnknown
                    | TypeFlags::TypeParameter
                    | TypeFlags::IndexedAccess
                    | TypeFlags::NonPrimitive,
            ) {
                return false;
            }
            let members = super::declared_types::members(&ty);
            !members.is_empty()
                && members.iter().all(|&member| {
                    member.flags().intersects(TypeFlags::Object)
                        && checker.get_index_infos_of_type_exported(member).is_empty()
                })
        });
    if closed_receiver {
        super::declared_types::declared_value(checker, key)
            .and_then(super::literal_keys::finite_string_keys)
            .map(|names| names.into_iter().map(str::to_owned).collect())
            .map_or(Accessed::Any, Accessed::Members)
    } else {
        Accessed::Any
    }
}

pub fn numeric_role(checker: &mut Checker, key: P<Node>) -> bool {
    let ty = super::element_types::type_at(checker, key);
    // Why each member: a union of numbers, as a numeric enum is, is not flagged as a number.
    // A parameter of a generic body is bounded by its constraint, not by its TypeParameter flag.
    // A numeric upper bound says it can only name an element, not which literal it holds.
    super::declared_types::members(&ty).iter().all(|&member| {
        let bound = if member
            .flags()
            .intersects(TypeFlags::TypeParameter | TypeFlags::IndexedAccess)
        {
            checker
                .get_base_constraint_of_type_exported(member)
                .unwrap_or(member)
        } else {
            member
        };
        super::declared_types::members(&bound)
            .iter()
            .all(|part| part.flags().intersects(TypeFlags::NumberLike))
    })
}

pub fn numeric_properties(values: Vec<TagLiteral>) -> Option<Vec<(String, f64)>> {
    let mut keys = Vec::new();
    for value in values {
        let (name, number) = super::literal_keys::numeric_property(value)?;
        if !keys.iter().any(|(key, _)| *key == name) {
            keys.push((name, number));
        }
    }
    (!keys.is_empty()).then_some(keys)
}

/// The distinct names held by the value, including every arm of a choice.
/// A narrow declared type alone cannot exclude a write through another alias.
pub fn held_names(checker: &mut Checker, key: P<Node>) -> Option<Vec<String>> {
    let literals = super::held_literal::held_choices(checker, key)?;
    let mut names = Vec::new();
    for literal in literals {
        let TagLiteral::String(units) = literal else {
            return None;
        };
        let name = String::from_utf16(&units).ok()?;
        if !names.contains(&name) {
            names.push(name);
        }
    }
    Some(names)
}

/// The one part that `access` reads or writes ([`accessed_names`]), if it is one.
pub fn accessed_part(checker: &mut Checker, access: P<Node>) -> Option<Step> {
    match accessed_names(checker, access) {
        Accessed::Element(_) => Some(Step::Element),
        Accessed::Members(names) => <[String; 1]>::try_from(names)
            .ok()
            .map(|[name]| Step::Member(name)),
        Accessed::Any => None,
    }
}

/// Where the value of an expression comes from.
pub enum Origin {
    /// The value of the one operand, which is all the expression adds to it.
    Wraps(P<Node>),
    /// The value of the right side of an assignment, which its target then holds too.
    Stored,
    /// The value of one of the operands.
    Either(P<Node>, P<Node>),
    /// `...operand` among arguments or array elements: each value that the operand holds or
    /// iterates, which something else can hold even where the operand itself is new.
    Each,
    /// A new object or array that nothing else holds.
    Literal,
    Primitive,
    /// A value that something else can hold already.
    Held,
}

/// The branches a conditional copy can evaluate separately, without first materializing
/// the chosen value in one runtime layout.
pub(super) fn conditional_arms(node: P<Node>) -> Option<(P<Node>, P<Node>)> {
    if node.kind() != Kind::ConditionalExpression {
        return None;
    }
    let choice = node.as_conditional_expression();
    Some((choice.when_true(), choice.when_false()))
}

/// Why `Held` for what is not listed: the callers then look for its other holders.
pub fn origin(node: P<Node>) -> Origin {
    if is_outer_expression(node, wrappers::ANY) {
        return node.expression().map_or(Origin::Held, Origin::Wraps);
    }
    if let Some((left, right)) = conditional_arms(node) {
        return Origin::Either(left, right);
    }
    match node.kind() {
        Kind::BinaryExpression => {
            let binary = node.as_binary_expression();
            match binary.operator_token().kind() {
                Kind::BarBarToken
                | Kind::QuestionQuestionToken
                | Kind::BarBarEqualsToken
                | Kind::QuestionQuestionEqualsToken => {
                    Origin::Either(binary.left(), binary.right())
                }
                // A left operand that is the result is falsy, and no object is.
                Kind::AmpersandAmpersandToken | Kind::CommaToken => Origin::Wraps(binary.right()),
                Kind::AmpersandAmpersandEqualsToken | Kind::EqualsToken => Origin::Stored,
                _ => Origin::Primitive,
            }
        }
        Kind::SpreadElement => Origin::Each,
        Kind::ObjectLiteralExpression | Kind::ArrayLiteralExpression => Origin::Literal,
        Kind::StringLiteral
        | Kind::NumericLiteral
        | Kind::BigIntLiteral
        | Kind::NoSubstitutionTemplateLiteral
        | Kind::TemplateExpression
        | Kind::TrueKeyword
        | Kind::FalseKeyword
        | Kind::NullKeyword
        | Kind::PrefixUnaryExpression
        | Kind::PostfixUnaryExpression
        | Kind::TypeOfExpression
        | Kind::VoidExpression
        | Kind::DeleteExpression => Origin::Primitive,
        _ => Origin::Held,
    }
}

/// The operands whose values, primitives included, are all that `node` can be, and whether each
/// is one only where it is neither `null` nor `undefined`. `None` where they are not all of them:
/// `node` makes a value itself, or is `a && b`, which answers a falsy `a` too.
///
/// Why apart from [`origin`]: that one asks which object the value can be, which a falsy left
/// operand never is.
pub(super) fn answered_operands(node: P<Node>) -> Option<Vec<(P<Node>, bool)>> {
    let operator = (node.kind() == Kind::BinaryExpression)
        .then(|| node.as_binary_expression().operator_token().kind());
    match origin(node) {
        Origin::Wraps(inner) => {
            (!matches!(operator, Some(Kind::AmpersandAmpersandToken))).then(|| vec![(inner, false)])
        }
        // Why: `??` and `||` answer their left operand only where it is a value.
        Origin::Either(left, right) => Some(vec![(left, operator.is_some()), (right, false)]),
        Origin::Stored | Origin::Each | Origin::Literal | Origin::Primitive | Origin::Held => None,
    }
}

/// The outermost node whose value is that of `node` and no other: past parentheses, `satisfies`
/// and what else only hands it on. Why: a branch or an element is typed as what these hand on.
pub fn unwrapped(mut node: P<Node>) -> P<Node> {
    while let Sink::Through(parent) = sink(node)
        && !matches!(origin(parent), Origin::Either(..))
    {
        node = parent;
    }
    node
}

/// Whether the value of `node` can have another holder.
pub(super) fn holds_existing(node: P<Node>) -> bool {
    match origin(node) {
        Origin::Wraps(inner) => holds_existing(inner),
        Origin::Either(left, right) => holds_existing(left) || holds_existing(right),
        Origin::Literal | Origin::Primitive => false,
        Origin::Stored | Origin::Each | Origin::Held => true,
    }
}

/// The call whose callee `node` is as written. Why not through parentheses or `satisfies`: the
/// lowering does not call a declaration or a method through them.
pub fn called_by(node: P<Node>) -> Option<P<Node>> {
    match sink(node) {
        Sink::Callee(call) if call.kind() == Kind::CallExpression => Some(call),
        _ => None,
    }
}

/// Whether the value of `node` is kept or compared, so that it has to exist as a value: a call,
/// a member read, a test and a dropped value need none.
pub(super) fn is_held(node: P<Node>) -> bool {
    match sink(node) {
        Sink::Unused
        | Sink::Callee(_)
        | Sink::Tag(_)
        | Sink::Member(_)
        | Sink::Element(_)
        | Sink::Declares(_) => false,
        Sink::Through(parent) => is_held(parent),
        Sink::Compared
        | Sink::Thrown
        | Sink::Assigned { .. }
        | Sink::Initializes(_)
        | Sink::Default(_)
        | Sink::Argument(_)
        | Sink::Returned(_)
        | Sink::ArrayElement(_)
        | Sink::Property { .. }
        | Sink::Spread(_)
        | Sink::ObjectSpread(_)
        | Sink::Iterated(_)
        | Sink::Awaited(_)
        | Sink::Yielded { .. }
        | Sink::Unknown(_) => true,
    }
}

/// What the node around an expression does with the expression's value.
pub enum Sink {
    /// Nothing keeps the value or can write it: it is dropped, tested or read as a primitive, or
    /// the place is no use of a value.
    Unused,
    /// An operand of `===`, `!==`, `==` or `!=`, which tells its identity apart.
    Compared,
    /// The value of the parent can be it.
    Through(P<Node>),
    /// The right side of an assignment, whose value the assignment also has.
    Assigned { binary: P<Node>, target: P<Node> },
    /// The initial value of the variable, parameter or class field.
    Initializes(P<Node>),
    /// The default of a binding element, which the element's name binds where the part it takes
    /// is absent. Why apart from [`Sink::Initializes`]: the element declares no type and the
    /// value may also come from what the pattern takes apart.
    Default(P<Node>),
    /// The object of a property access.
    Member(P<Node>),
    /// The object of an element access.
    Element(P<Node>),
    /// What a call or `new` calls.
    Callee(P<Node>),
    /// What `throw` throws. A `catch` binds it as `unknown`, which writes nothing until a test
    /// there gives it a type.
    Thrown,
    /// What a tagged template calls.
    Tag(P<Node>),
    /// An argument of a call or `new`.
    Argument(P<Node>),
    /// The result of a function; `None` for a `return` outside one.
    Returned(Option<P<Node>>),
    /// An element of an array literal.
    ArrayElement(P<Node>),
    /// A member of the object literal, under this name.
    Property { literal: P<Node>, name: P<Node> },
    /// `...value` among arguments or array elements.
    Spread(P<Node>),
    /// `...value` in an object literal.
    ObjectSpread(P<Node>),
    /// What a `for`-`of` iterates.
    Iterated(P<Node>),
    /// The operand of `await`.
    Awaited(P<Node>),
    /// What `yield` or `yield*` hands out.
    Yielded {
        expression: P<Node>,
        delegated: bool,
    },
    /// A part of a declaration, what a class `extends` or what decorates it: handed to no one.
    Declares(P<Node>),
    /// Anything else, which can keep the value.
    Unknown(P<Node>),
}

/// What a use does with the object it is given.
pub enum ObjectUse {
    /// Nothing keeps it: it is dropped, tested or read as a primitive.
    Dropped,
    /// This member or element of it is read, neither written nor called.
    Reads(P<Node>),
    /// A member or element of it is written or deleted.
    Writes,
    /// A member or element of it is called, with the object as its receiver.
    Invokes,
    /// The object itself goes on, so that something else can hold it.
    Kept(Sink),
}

/// What the program does with the object that is the value of `node`, past what only hands the
/// value on. Why one answer: a check that lists the harmless uses itself differs from the next
/// about the same use. A use that [`sink`] does not follow keeps the object.
pub fn object_use(mut node: P<Node>) -> ObjectUse {
    // A target is replaced or filled, which its other holders see: not a use that leaves it alone.
    if write_of(node).is_some() {
        return ObjectUse::Writes;
    }
    loop {
        match sink(node) {
            Sink::Through(parent) => node = parent,
            Sink::Member(access) | Sink::Element(access) => {
                if write_of(access).is_some() {
                    return ObjectUse::Writes;
                }
                let member = unwrapped(access);
                return match sink(member) {
                    Sink::Callee(_) => ObjectUse::Invokes,
                    Sink::Tag(_) => ObjectUse::Invokes,
                    _ => ObjectUse::Reads(access),
                };
            }
            // Why another module keeps it, though [`sink`] calls the export unused: it holds the
            // object itself.
            Sink::Unused => {
                return match node.parent() {
                    Some(parent)
                        if parent.kind() == Kind::ExportSpecifier
                            && !tsrs_ast::is_type_only_import_or_export_declaration(parent) =>
                    {
                        ObjectUse::Kept(Sink::Unknown(parent))
                    }
                    _ => ObjectUse::Dropped,
                };
            }
            Sink::Compared => return ObjectUse::Dropped,
            kept => return ObjectUse::Kept(kept),
        }
    }
}

pub fn sink(node: P<Node>) -> Sink {
    classify_sink(node, &mut false)
}

/// The same sink classification can also distinguish representation-free drops
/// and tests from primitive coercions. An opaque reference consumer needs that
/// distinction, whereas ordinary holder flow does not.
pub(super) fn unused_preserves_opaque_reference(node: P<Node>) -> bool {
    let mut preserves = false;
    let result = classify_sink(node, &mut preserves);
    matches!(result, Sink::Unused) && preserves
}

fn classify_sink(node: P<Node>, preserves: &mut bool) -> Sink {
    let Some(parent) = node.parent() else {
        *preserves = true;
        return Sink::Unused;
    };
    if is_outer_expression(parent, wrappers::ANY) {
        return Sink::Through(parent);
    }
    match parent.kind() {
        Kind::ConditionalExpression => {
            if parent.as_conditional_expression().condition() == node {
                *preserves = true;
                Sink::Unused
            } else {
                Sink::Through(parent)
            }
        }
        Kind::BinaryExpression => operand(parent, node, preserves),
        Kind::VariableDeclaration | Kind::Parameter | Kind::PropertyDeclaration => {
            if parent.initializer() == Some(node) {
                Sink::Initializes(parent)
            } else {
                Sink::Unused
            }
        }
        Kind::BindingElement => {
            if parent.initializer() == Some(node) {
                Sink::Default(parent)
            } else {
                Sink::Unknown(parent)
            }
        }
        Kind::PropertyAccessExpression => {
            if parent.expression() == Some(node) {
                Sink::Member(parent)
            } else {
                Sink::Unused
            }
        }
        Kind::ElementAccessExpression => {
            if parent.expression() == Some(node) {
                Sink::Element(parent)
            } else {
                // A key is read as a primitive.
                Sink::Unused
            }
        }
        Kind::CallExpression | Kind::NewExpression => {
            if parent.expression() == Some(node) {
                Sink::Callee(parent)
            } else {
                Sink::Argument(parent)
            }
        }
        Kind::TaggedTemplateExpression => {
            if parent.as_tagged_template_expression().tag() == node {
                Sink::Tag(parent)
            } else {
                Sink::Unknown(parent)
            }
        }
        Kind::ReturnStatement => Sink::Returned(enclosing_function(parent)),
        Kind::ArrowFunction => {
            if parent.body() == Some(node) {
                Sink::Returned(Some(parent))
            } else {
                Sink::Unused
            }
        }
        Kind::ArrayLiteralExpression => Sink::ArrayElement(parent),
        Kind::PropertyAssignment | Kind::ShorthandPropertyAssignment => {
            match parent.parent().zip(parent.name()) {
                Some((literal, name))
                    if name == node
                        || parent.kind() == Kind::PropertyAssignment
                            && parent.initializer() == Some(node) =>
                {
                    Sink::Property { literal, name }
                }
                // In `({ x = node } = source)`, what `x` is bound to where the part is absent.
                _ if parent.kind() == Kind::ShorthandPropertyAssignment
                    && parent
                        .as_shorthand_property_assignment()
                        .object_assignment_initializer()
                        == Some(node) =>
                {
                    Sink::Default(parent)
                }
                _ => Sink::Unused,
            }
        }
        Kind::SpreadElement => Sink::Spread(parent),
        Kind::SpreadAssignment => Sink::ObjectSpread(parent),
        Kind::ForOfStatement => {
            if parent.as_for_in_or_of_statement().expression() == node {
                Sink::Iterated(parent)
            } else {
                Sink::Unused
            }
        }
        Kind::AwaitExpression => Sink::Awaited(parent),
        Kind::YieldExpression => Sink::Yielded {
            expression: parent,
            delegated: parent.as_yield_expression().asterisk_token().is_some(),
        },
        Kind::ExpressionWithTypeArguments | Kind::Decorator => Sink::Declares(parent),
        // The tag function is handed the substitutions, and can keep them.
        Kind::TemplateSpan
            if parent
                .parent()
                .and_then(|template| template.parent())
                .is_some_and(|tagged| tagged.kind() == Kind::TaggedTemplateExpression) =>
        {
            Sink::Unknown(parent)
        }
        Kind::ThrowStatement => Sink::Thrown,
        Kind::ExpressionStatement
        | Kind::TypeOfExpression
        | Kind::VoidExpression
        | Kind::IfStatement
        | Kind::WhileStatement
        | Kind::DoStatement => {
            *preserves = true;
            Sink::Unused
        }
        Kind::PrefixUnaryExpression => {
            *preserves = parent.as_prefix_unary_expression().operator() == Kind::ExclamationToken;
            Sink::Unused
        }
        Kind::PostfixUnaryExpression
        | Kind::TemplateSpan
        | Kind::ForStatement
        | Kind::ForInStatement
        | Kind::SwitchStatement
        | Kind::CaseClause
        | Kind::TypeQuery
        | Kind::ExportSpecifier => Sink::Unused,
        _ => Sink::Unknown(parent),
    }
}

fn operand(binary: P<Node>, node: P<Node>, preserves: &mut bool) -> Sink {
    let parts = binary.as_binary_expression();
    let right = parts.right() == node;
    let target = parts.left();
    match parts.operator_token().kind() {
        Kind::EqualsToken if right => Sink::Assigned { binary, target },
        Kind::BarBarEqualsToken
        | Kind::AmpersandAmpersandEqualsToken
        | Kind::QuestionQuestionEqualsToken
            if right =>
        {
            Sink::Assigned { binary, target }
        }
        // The value of `a ||= b` or `a ??= b` can be what `a` holds.
        Kind::BarBarEqualsToken
        | Kind::QuestionQuestionEqualsToken
        | Kind::BarBarToken
        | Kind::QuestionQuestionToken => Sink::Through(binary),
        Kind::AmpersandAmpersandToken | Kind::CommaToken => {
            if right {
                Sink::Through(binary)
            } else {
                *preserves = true;
                Sink::Unused
            }
        }
        Kind::EqualsEqualsToken
        | Kind::ExclamationEqualsToken
        | Kind::EqualsEqualsEqualsToken
        | Kind::ExclamationEqualsEqualsToken => Sink::Compared,
        // A target is replaced, a falsy left operand is no object, and every other operator
        // answers a primitive of its own.
        _ => Sink::Unused,
    }
}

/// The other written operand of an equality comparison with this value.
pub fn compared_with(node: P<Node>) -> Option<P<Node>> {
    let node = wrappers::outer(node, wrappers::PARENTHESES);
    if !matches!(sink(node), Sink::Compared) {
        return None;
    }
    let comparison = node.parent()?.as_binary_expression();
    if comparison.left() == node {
        Some(comparison.right())
    } else if comparison.right() == node {
        Some(comparison.left())
    } else {
        None
    }
}

/// The nearest function with a body around `node`, which is the one a `return` or an `await`
/// there leaves. A signature or a function type is none.
pub fn enclosing_function(node: P<Node>) -> Option<P<Node>> {
    std::iter::successors(node.parent(), |node| node.parent())
        .find(|node| tsrs_ast::is_function_like_declaration(*node))
}

/// The code that runs `node`: a function, a field initializer, a static block or the module. Why
/// apart from [`enclosing_function`]: the middle two run when the class or an instance is made,
/// which the function around the class need not be doing.
pub fn running_code(node: P<Node>) -> Option<P<Node>> {
    std::iter::successors(node.parent(), |node| node.parent()).find(|node| {
        tsrs_ast::is_function_like_declaration(*node)
            || matches!(
                node.kind(),
                Kind::PropertyDeclaration | Kind::ClassStaticBlockDeclaration | Kind::SourceFile
            )
    })
}

pub fn is_generator(function: P<Node>) -> bool {
    match function.kind() {
        Kind::FunctionDeclaration => function
            .as_function_declaration()
            .asterisk_token()
            .is_some(),
        Kind::FunctionExpression => function.as_function_expression().asterisk_token().is_some(),
        Kind::MethodDeclaration => function.as_method_declaration().asterisk_token().is_some(),
        _ => false,
    }
}

/// What a write stores.
#[derive(Clone, Copy)]
pub enum Written {
    /// The value of this expression, or of the pattern this expression is destructured by.
    Value(P<Node>),
    /// A value that no expression spells, stored by this node: an element or key of a `for`
    /// loop, or a part of a pattern that has a default.
    Unspelled(P<Node>),
}

/// A write of an access or a name.
pub struct Write {
    /// The assignment, `++`, `--`, `delete` or `for` loop that writes; for a place in a pattern,
    /// the one that destructures.
    pub node: P<Node>,
    pub stored: Written,
    /// The expression whose value the write puts in the target, where it puts one as it is.
    pub value: Option<P<Node>>,
    /// Whether the write reads the target too: a compound or logical assignment, `++` or `--`.
    pub reads: bool,
    pub deletes: bool,
    pub in_pattern: bool,
}

impl Write {
    /// Whether `node` is the whole target of an assignment or an update, or the operand of
    /// `delete`, and no `for` loop or pattern stores into it.
    pub fn is_direct(&self) -> bool {
        !self.in_pattern
            && !matches!(
                self.node.kind(),
                Kind::ForInStatement | Kind::ForOfStatement
            )
    }
}

/// Every expression that reads the value the constant `declaration` holds, a variable or a class
/// member; None where something can read it that no name spells: an export, a binding pattern, a
/// shorthand or property of its name, or a key.
pub(super) fn constant_reads(
    checker: &mut Checker,
    program: &[P<Node>],
    declaration: P<Node>,
) -> Option<Vec<P<Node>>> {
    let exported = declaration.kind() == Kind::VariableDeclaration
        && declaration
            .parent()
            .and_then(|list| list.parent())
            .is_some_and(|statement| {
                statement
                    .modifier_flags()
                    .contains(tsrs_ast::ModifierFlags::Export)
            });
    let member = tsrs_ast::is_class_element(declaration);
    let text = declaration.name()?.text();
    if exported || (member && reached_by_key(checker, program, declaration)) {
        return None;
    }
    let mut reads = Vec::new();
    for &node in program {
        // A pattern reads members without an access, and one with a computed key any member.
        if member
            && node.kind() == Kind::BindingElement
            && node
                .property_name()
                .is_some_and(|key| key.kind() == Kind::ComputedPropertyName)
        {
            return None;
        }
        if !matches!(
            node.kind(),
            Kind::Identifier | Kind::PrivateIdentifier | Kind::StringLiteral
        ) || node.text() != text
        {
            continue;
        }
        let Some(parent) = node.parent() else {
            continue;
        };
        if parent == declaration {
            continue;
        }
        // These read the value under a symbol that is not the constant's.
        if matches!(
            parent.kind(),
            Kind::BindingElement
                | Kind::ShorthandPropertyAssignment
                | Kind::PropertyAssignment
                | Kind::ExportSpecifier
        ) {
            return None;
        }
        // A string elsewhere names no binding; as a key it was asked above.
        if node.kind() == Kind::StringLiteral {
            continue;
        }
        let symbol = if node.kind() == Kind::Identifier
            && let Some(parent) = node.parent()
            && parent.kind() == Kind::PropertyAccessExpression
            && parent.as_property_access_expression().name() == node
            && let Some(receiver) = parent.expression()
            && let Some(ty) = super::element_types::proof_receiver_type(checker, receiver)
        {
            let receiver = checker.get_non_nullable_type(ty);
            checker.get_property_of_type_exported(receiver, node.text())?
        } else {
            checker.get_symbol_at_location_exported(node)?
        };
        if !checker
            .skip_alias(symbol)
            .declarations()
            .contains(&declaration)
        {
            continue;
        }
        let access = if parent.kind() == Kind::PropertyAccessExpression
            && parent.as_property_access_expression().name() == node
        {
            parent
        } else {
            node
        };
        reads.push(access);
    }
    Some(reads)
}

/// Whether `node` holds a write that may reach the field `declaration` named `name`. A write
/// to the property name is taken to be one, of whatever object, since only the class reaches a
/// private field. A write by key is one when the key is not a literal of another name and the
/// object is one whose property of that name is this field.
fn reached_by_key(checker: &mut Checker, program: &[P<Node>], declaration: P<Node>) -> bool {
    let Some(name) = declaration.name() else {
        return true;
    };
    program.iter().any(|&node| {
        node.kind() == Kind::ElementAccessExpression
            && key_may_reach(checker, node, name.text(), declaration)
    })
}

/// Whether the element access `node` may read or write the member `declaration` declares.
pub(super) fn key_may_reach(
    checker: &mut Checker,
    node: P<Node>,
    name: &str,
    declaration: P<Node>,
) -> bool {
    let access = node.as_element_access_expression();
    let other = match accessed_names(checker, node) {
        Accessed::Members(names) => !names.iter().any(|named| named == name),
        Accessed::Element(_) | Accessed::Any => false,
    };
    !other && {
        let ty = super::element_types::type_at(checker, access.expression());
        checker
            .get_property_of_type_exported(ty, name)
            .is_some_and(|property| property.declarations().contains(&declaration))
    }
}

/// What a write stores, if anything writes `target`, an access or a name.
pub(super) fn written_by(target: P<Node>) -> Option<Written> {
    write_of(target).map(|write| write.stored)
}

/// The write of `target`, an access or a name, if anything writes it: an assignment of any
/// operator, `++`, `--`, `delete`, a destructuring pattern or the target of a `for` loop.
///
/// Why one list: a check that lists these itself misses the form it forgot, and takes the value
/// for unchanged.
pub fn write_of(target: P<Node>) -> Option<Write> {
    let mut inner = target;
    let mut in_pattern = false;
    loop {
        let parent = inner.parent()?;
        if is_outer_expression(parent, wrappers::ANY) {
            inner = parent;
            continue;
        }
        match parent.kind() {
            Kind::ArrayLiteralExpression
            | Kind::ObjectLiteralExpression
            | Kind::SpreadElement
            | Kind::SpreadAssignment => in_pattern = true,
            Kind::PropertyAssignment if parent.initializer() == Some(inner) => in_pattern = true,
            Kind::ShorthandPropertyAssignment if parent.name() == Some(inner) => in_pattern = true,
            _ => break,
        }
        inner = parent;
    }
    let parent = inner.parent()?;
    if target_of(parent) != Some(inner) {
        return None;
    }
    let mut write = Write {
        node: parent,
        stored: Written::Value(parent),
        value: None,
        reads: false,
        deletes: false,
        in_pattern,
    };
    match parent.kind() {
        Kind::ForInStatement | Kind::ForOfStatement => write.stored = Written::Unspelled(parent),
        Kind::BinaryExpression => {
            let binary = parent.as_binary_expression();
            match binary.operator_token().kind() {
                Kind::EqualsToken => match write_of(parent) {
                    // A default in a pattern: what the pattern takes apart is stored too.
                    Some(outer) => {
                        write.node = outer.node;
                        write.in_pattern = true;
                        write.stored = Written::Unspelled(parent);
                    }
                    None => {
                        write.value = part_of(inner, target, binary.right());
                        write.stored = write
                            .value
                            .map_or(Written::Unspelled(parent), Written::Value);
                    }
                },
                Kind::BarBarEqualsToken
                | Kind::AmpersandAmpersandEqualsToken
                | Kind::QuestionQuestionEqualsToken => {
                    write.reads = true;
                    write.value = Some(binary.right());
                }
                _ => write.reads = true,
            }
        }
        // Why not inside a pattern: these write their operand alone.
        _ => {
            if in_pattern {
                return None;
            }
            write.deletes = parent.kind() == Kind::DeleteExpression;
            write.reads = !write.deletes;
        }
    }
    Some(write)
}

/// Whether the access `node` runs its getter and whether it runs its setter.
pub fn accessed(node: P<Node>) -> (bool, bool) {
    match write_of(node) {
        None => (true, false),
        Some(write) if write.deletes => (false, false),
        Some(write) => (write.reads, true),
    }
}

/// The expression whose value `pattern` puts in `target`: `source` itself where the pattern is
/// the target, else the element at the target's place where `source` is an array written out.
fn part_of(pattern: P<Node>, target: P<Node>, source: P<Node>) -> Option<P<Node>> {
    let pattern = tsrs_ast::skip_parentheses(pattern);
    if pattern == tsrs_ast::skip_parentheses(target) {
        return Some(source);
    }
    let source = tsrs_ast::skip_parentheses(source);
    if pattern.kind() != Kind::ArrayLiteralExpression
        || source.kind() != Kind::ArrayLiteralExpression
    {
        return None;
    }
    let mut values = source.elements().iter();
    for element in pattern.elements().iter() {
        // A spread puts an unknown number of values before the ones that follow it.
        let value = values
            .next()
            .filter(|value| value.kind() != Kind::SpreadElement)?;
        if std::iter::successors(Some(target), |node| node.parent()).any(|node| node == *element) {
            return part_of(*element, target, *value);
        }
    }
    None
}

/// The canonical write target, and whether this operation is an assignment
/// or update whose value can be consumed. Delete and loop targets retain the
/// same write identity but are not assignment/update value producers.
struct WriteTarget {
    target: P<Node>,
    assignment_or_update: bool,
}

fn write_target(node: P<Node>) -> Option<WriteTarget> {
    let (target, assignment_or_update) = match node.kind() {
        Kind::BinaryExpression => {
            let binary = node.as_binary_expression();
            (
                tsrs_ast::is_assignment_operator(binary.operator_token().kind())
                    .then(|| binary.left()),
                true,
            )
        }
        Kind::PrefixUnaryExpression => {
            let unary = node.as_prefix_unary_expression();
            (
                matches!(
                    unary.operator(),
                    Kind::PlusPlusToken | Kind::MinusMinusToken
                )
                .then(|| unary.operand()),
                true,
            )
        }
        Kind::PostfixUnaryExpression => (Some(node.as_postfix_unary_expression().operand()), true),
        Kind::DeleteExpression => (node.expression(), false),
        Kind::ForInStatement | Kind::ForOfStatement => (
            node.initializer()
                .filter(|target| target.kind() != Kind::VariableDeclarationList),
            false,
        ),
        _ => return None,
    };
    Some(WriteTarget {
        target: target?,
        assignment_or_update,
    })
}

/// What `node` writes, which for an assignment or a `for` loop can be a pattern.
pub(super) fn target_of(node: P<Node>) -> Option<P<Node>> {
    write_target(node).map(|write| write.target)
}

/// What an assignment or update writes, from the same target authority.
pub fn assignment_or_update_target(node: P<Node>) -> Option<P<Node>> {
    write_target(node).and_then(|write| write.assignment_or_update.then_some(write.target))
}
