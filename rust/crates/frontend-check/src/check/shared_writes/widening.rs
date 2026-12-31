//! Whether one type takes, somewhere inside it, a value that another excludes.

use super::*;
use crate::check::held_as::{inferred_result, written_yield};
use crate::check::held_generators::handed_out;
use crate::check::registration::SymbolAt as _;
use crate::check::value_flow::{Facts, Unshared};
use crate::check::value_flow::{
    Origin, Sink, enclosing_function, holds_existing, origin, sink, unwrapped,
};
use crate::wrappers;
use std::ops::RangeInclusive;

/// Why a limit: `interface L<T> { next?: L<T[]> }` names a new type at every step. Nothing that
/// compiles is nested this far.
const SHARED_DEPTH: u32 = 32;
/// Why a limit: as for [`SHARED_DEPTH`], [`Walk::replaces`] would meet a new pair at every step.
const HIDDEN_PAIRS: usize = 1000;

/// Why a refusal at once: the flow looks for writes that break the narrower type, and a write
/// through a shape [`Walk`] does not follow can break a type that no expression here names.
pub(super) const UNFOLLOWED: &str = "the two types share it in a way the check does not follow";

/// Where to ask what the holders of a value handed on can do with it.
pub(super) struct Known<'a> {
    pub(super) nodes: &'a [P<Node>],
    pub(super) unshared: &'a mut Unshared,
}

/// The expression handed on, asked about only where the walk would refuse it.
struct Handed<'a> {
    node: P<Node>,
    nodes: &'a [P<Node>],
    unshared: &'a mut Unshared,
    facts: Option<Option<Facts>>,
}

/// [`Walk::widens`] for a value `node` hands from `from` to `to`.
fn hands_wider(
    checker: &mut Checker,
    declared: &Declared,
    node: P<Node>,
    (from, to): (P<Type>, P<Type>),
    results: bool,
    known: &mut Known<'_>,
) -> Result<bool> {
    let own = from == element_types::type_at(checker, node);
    let mut walk = Walk::new(checker, declared);
    if own {
        walk.held = Some(from);
        walk.handed = Some(Handed {
            node,
            nodes: known.nodes,
            unshared: &mut *known.unshared,
            facts: None,
        });
    }
    // Why a spread operand alone may be a `const`: the copy shares no identity with it, and any
    // other view of its object would add the member to the holder the `const` still is.
    let mut at = node;
    while let Some(parent) = at.parent()
        && matches!(
            parent.kind(),
            Kind::ParenthesizedExpression | Kind::ConditionalExpression
        )
    {
        at = parent;
    }
    let copied = at
        .parent()
        .is_some_and(|parent| parent.kind() == Kind::SpreadAssignment);
    let made = is_made(node) || copied && is_known(walk.checker, node);
    if made && from == element_types::type_at(walk.checker, node) {
        walk.made = Some(from);
    }
    let widens = walk.widens(from, to, results);
    if walk.unfollowed {
        return Err(flow::refusal(node, UNFOLLOWED));
    }
    Ok(widens)
}

/// The type of the value `node` where it is handed to a type that a write could break it through.
/// Why not every literal: it has no other holder, and its parts are handed on by themselves.
pub(super) fn upcast(
    checker: &mut Checker,
    node: P<Node>,
    declared: &Declared,
    known: &mut Known<'_>,
) -> Result<Option<P<Type>>> {
    // Why an identifier that is no expression: the name of a shorthand property is one.
    if node.kind() != Kind::Identifier && !tsrs_ast::is_expression_node(node) {
        return Ok(None);
    }
    match origin(node) {
        // Judged at the operand, from which the climb below reaches the holder.
        Origin::Wraps(_)
            if matches!(
                node.kind(),
                Kind::ParenthesizedExpression | Kind::SatisfiesExpression | Kind::NonNullExpression
            ) =>
        {
            return Ok(None);
        }
        // What a new literal is made of can be held already.
        Origin::Literal if !holds_untyped(checker, node, declared) => {
            return Ok(thrown(checker, node, declared));
        }
        Origin::Primitive => return Ok(None),
        Origin::Literal
        | Origin::Wraps(_)
        | Origin::Stored
        | Origin::Either(..)
        | Origin::Each
        | Origin::Held => {}
    }
    if let Some(held) = thrown(checker, node, declared) {
        return Ok(Some(held));
    }
    if !matches!(origin(node), Origin::Literal) && !holds_existing(node) {
        return Ok(None);
    }
    let Some(parent) = node.parent() else {
        return Ok(None);
    };
    // The name of a property is no value, though it has the contextual type of one.
    if parent.kind() == Kind::PropertyAssignment && parent.name() == Some(node) {
        return Ok(None);
    }
    let mut value = node;
    value = wrappers::outer(value, wrappers::PARENTHESES);
    // Why here: a primitive is copied, so no write reaches its holder. A chain of conditionals
    // over literals would otherwise walk each branch's union, quadratically.
    // Why the constraint: `S extends T` over a primitive `T` is copied too.
    let own = element_types::type_at(checker, node);
    let constraint = own
        .flags()
        .intersects(TypeFlags::Instantiable)
        .then(|| checker.get_base_constraint_of_type_exported(own))
        .flatten();
    if is_primitive(constraint.unwrap_or(own)) {
        return Ok(None);
    }
    let held = typed_by_holder(checker, node, own, declared).unwrap_or(own);
    if let Some(held) = joined(checker, node, held, unwrapped(value), declared, known)? {
        return Ok(Some(held));
    }
    let mut satisfied = false;
    // Why the outermost of `a || b` and `a ?? b`: TypeScript types the right operand by the left
    // one, which widens nothing where the result is only tested or read.
    while let Some(parent) = value.parent()
        && (parent.kind() == Kind::ParenthesizedExpression
            || parent.kind() == Kind::SatisfiesExpression
            || parent.kind() == Kind::BinaryExpression
                && matches!(
                    parent.as_binary_expression().operator_token().kind(),
                    Kind::BarBarToken | Kind::QuestionQuestionToken
                ))
    {
        satisfied |= parent.kind() == Kind::SatisfiesExpression;
        value = parent;
    }
    // What a destructuring takes apart, or an `await` waits for, has a contextual type made by
    // it, and is held by nothing new. What the `await` answers is judged in its own place.
    // A decorator is called by the compiler with what it declares, and is held by no one.
    if value.parent().is_some_and(destructures)
        || matches!(sink(value), Sink::Awaited(_) | Sink::Declares(_))
    {
        return Ok(None);
    }
    if let Some(parent) = value.parent()
        && parent.kind() == Kind::SpreadElement
    {
        return spread_upcast(checker, node, parent, declared, known);
    }
    // Why no follow: nothing looks for what a body does with its `this` parameter.
    if let Some((call, taken)) = called_on(checker, value)
        && hands_wider(checker, declared, node, (held, taken), true, known)?
    {
        return Err(super::flow::refusal(node, &super::flow::unfollowed(call)));
    }
    let contexts = handed_to(checker, value);
    if contexts.is_empty() {
        return Ok(None);
    }
    // What a function literal of no written result returns is checked where it is returned,
    // against the same contextual type; `satisfies` gives it another one.
    let results = satisfied
        || !matches!(node.kind(), Kind::ArrowFunction | Kind::FunctionExpression)
        || node.type_node().is_some();
    for context in contexts {
        if hands_wider(checker, declared, node, (held, context), results, known)? {
            return Ok(Some(held));
        }
    }
    Ok(None)
}

/// Whether an assignment that stores `value`, on its own or inside literals, hands it to a second
/// holder: `a = b = value`.
fn is_passed_on(value: P<Node>) -> bool {
    let mut at = value;
    loop {
        at = match sink(at) {
            Sink::Through(parent) | Sink::ArrayElement(parent) => parent,
            Sink::Property { literal, .. } => literal,
            Sink::Spread(spread) | Sink::ObjectSpread(spread) => match spread.parent() {
                Some(literal) => literal,
                None => return true,
            },
            Sink::Assigned { binary, .. } => return !matches!(sink(binary), Sink::Unused),
            Sink::Unused
            | Sink::Compared
            | Sink::Initializes(_)
            | Sink::Argument(_)
            | Sink::Returned(_)
            | Sink::Default(_) => return false,
            Sink::Thrown
            | Sink::Member(_)
            | Sink::Element(_)
            | Sink::Callee(_)
            | Sink::Tag(_)
            | Sink::Iterated(_)
            | Sink::Awaited(_)
            | Sink::Yielded { .. }
            | Sink::Declares(_)
            | Sink::Unknown(_) => return true,
        };
    }
}

/// The type that every holder gives the new collection `node`, where its own names `any` alone:
/// `new Map()` answers the library's `Map<any, any>` whatever holds it. Why only a new one that is
/// held at once: a `Map<any, any>` that has a name can be held as two types that exclude each other.
/// Why only one made of primitives: what else it is given has a holder already, whose type the
/// collection's `any` leaves unsaid.
fn typed_by_holder(
    checker: &mut Checker,
    node: P<Node>,
    held: P<Type>,
    declared: &Declared,
) -> Option<P<Type>> {
    if node.kind() != Kind::NewExpression
        || !is_reference(held)
        || !is_library_type(declared, held)
        || !crate::type_arguments(checker, held)
            .iter()
            .all(|argument| argument.flags().intersects(TypeFlags::Any))
        || is_passed_on(node)
    {
        return None;
    }
    let given = node.arguments().to_vec();
    if !given.into_iter().all(|argument| {
        argument.kind() != Kind::SpreadElement
            && is_primitive(element_types::type_at(checker, argument))
    }) {
        return None;
    }
    let mut holders = handed_to(checker, node)
        .into_iter()
        .map(|holder| checker.get_non_nullable_type(holder))
        .collect::<Vec<_>>()
        .into_iter();
    let holder = holders.next()?;
    (holders.all(|other| other == holder)
        && is_reference(holder)
        && holder.symbol() == held.symbol())
    .then_some(holder)
}

/// The call that is made on `value`, and the type of the `this` parameter that then holds it.
fn called_on(checker: &mut Checker, value: P<Node>) -> Option<(P<Node>, P<Type>)> {
    let (Sink::Member(access) | Sink::Element(access)) = sink(value) else {
        return None;
    };
    let Sink::Callee(call) = sink(unwrapped(access)) else {
        return None;
    };
    let taken = checker
        .get_resolved_signature_exported(call)
        .this_parameter()?;
    Some((call, element_types::symbol_type(checker, taken)))
}

/// Whether the literal `node` is handed to a type that says nothing of a part of it, as an
/// interface of the project that names `forEach` alone. The part is then handed to no type of its
/// own, and the holder reaches it through the literal.
fn holds_untyped(checker: &mut Checker, node: P<Node>, declared: &Declared) -> bool {
    let contexts = handed_to(checker, node);
    if contexts.is_empty() {
        return false;
    }
    if node.kind() == Kind::ArrayLiteralExpression {
        return node.elements().to_vec().into_iter().any(|element| {
            !is_copied(element_types::type_at(checker, element))
                && checker
                    .get_contextual_type_exported(element, ContextFlags::None)
                    .is_none()
        });
    }
    let own = element_types::type_at(checker, node);
    let members = checker.get_properties_of_type_exported(own).to_vec();
    members.into_iter().any(|member| {
        let held = element_types::symbol_type(checker, member);
        // Why nothing that the library alone types: a spread of a list copies no method, though its
        // type names them, and what else is typed so holds nothing of the program.
        let own = member.flags().intersects(tsrs_ast::SymbolFlags::Method)
            || is_library_type(declared, held) && !is_reference(held);
        !(own && is_library_symbol(declared, member))
            && !is_copied(held)
            && contexts.iter().any(|&context| {
                checker
                    .get_type_of_property_of_contextual_type_exported(context, member.name())
                    .is_none()
            })
    })
}

/// The type of `node` where it is thrown and a write can break it. A `catch` holds it as `unknown`,
/// and a test there gives it any type. Why a new object too: a `catch` can test it for a base that
/// is wider, write it, and test it for its own class.
fn thrown(checker: &mut Checker, node: P<Node>, declared: &Declared) -> Option<P<Type>> {
    // Why past `satisfies` too: the climb of [`upcast`] judges it at the operand.
    let value = wrappers::outer(node, wrappers::TYPED);
    if !matches!(sink(value), Sink::Thrown) {
        return None;
    }
    let held = element_types::type_at(checker, node);
    let anything = checker.get_unknown_type();
    let mut walk = Walk::new(checker, declared);
    // Why the bases too: `instanceof` in the `catch` gives the value one, and what it names wider.
    let widens = walk.narrows_back(held) | walk.widens(held, anything, true);
    (widens || walk.unfollowed).then_some(held)
}

/// Whether the object `node` answers is new, and has no member that its type does not name: a
/// `new` or literal object, but for a literal that copies, by a spread, what may have more.
fn is_made(node: P<Node>) -> bool {
    match node.kind() {
        Kind::NewExpression => true,
        Kind::ObjectLiteralExpression => node
            .properties()
            .iter()
            .filter(|property| property.kind() == Kind::SpreadAssignment)
            .all(|spread| spread.expression().is_some_and(is_made)),
        Kind::ParenthesizedExpression => node.expression().is_some_and(is_made),
        Kind::ConditionalExpression => {
            let choice = node.as_conditional_expression();
            is_made(choice.when_true()) && is_made(choice.when_false())
        }
        _ => false,
    }
}

/// Whether `node` answers an object that has no member that its type does not name: one made in
/// place, or a `const` of such a one that no type is written for. Why the `const` too: its object
/// gains no member through another view, which [`Walk::adds_member`] refuses.
pub(super) fn is_known(checker: &mut Checker, node: P<Node>) -> bool {
    // `undefined`, `null` and `false` copy no member.
    let ty = element_types::type_at(checker, node);
    let ty = checker.get_non_nullable_type(ty);
    if ty.flags().intersects(TypeFlags::Never) || is_primitive(ty) {
        return true;
    }
    match node.kind() {
        Kind::Identifier => {}
        Kind::ParenthesizedExpression => {
            return node
                .expression()
                .is_some_and(|inner| is_known(checker, inner));
        }
        Kind::ConditionalExpression => {
            let choice = node.as_conditional_expression();
            return is_known(checker, choice.when_true()) && is_known(checker, choice.when_false());
        }
        _ => return is_made(node),
    }
    checker
        .symbol_at(node)
        .and_then(|symbol| symbol.value_declaration())
        .filter(|declaration| {
            declaration.kind() == Kind::VariableDeclaration
                && declaration.type_node().is_none()
                && declaration
                    .parent()
                    .is_some_and(|list| list.flags().intersects(tsrs_ast::NodeFlags::Const))
        })
        .and_then(|declaration| declaration.initializer())
        .is_some_and(|initializer| initializer.kind() != Kind::Identifier && is_made(initializer))
}

/// The spread of the object literal `literal` that can copy, over a member written or spread
/// before it, a hidden member whose value may violate the result type.
pub(super) fn spread_over_hidden(
    checker: &mut Checker,
    literal: P<Node>,
    known: &mut Known<'_>,
) -> Option<P<Node>> {
    if literal.kind() != Kind::ObjectLiteralExpression || crate::check::is_written(literal) {
        return None;
    }
    let mut given: Vec<String> = Vec::new();
    for &property in literal.properties() {
        if property.kind() != Kind::SpreadAssignment {
            // Why any name stands for one that is computed: it may be the hidden one.
            given.push(property.name().map_or_else(String::new, |name| {
                flow::member_name(name).map_or_else(String::new, |name| name.to_string())
            }));
            continue;
        }
        let Some(operand) = property.expression() else {
            continue;
        };
        let ty = element_types::type_at(checker, operand);
        let ty = checker.get_non_nullable_type(ty);
        let members = if ty.flags().intersects(TypeFlags::Union) {
            ty.types().to_vec()
        } else {
            vec![ty]
        };
        let mut copied = Vec::new();
        for member in members {
            if is_primitive(member) {
                continue;
            }
            // Why the members listed and not a lookup by name: a lookup also finds what every
            // object has from `Object`, as `valueOf`, which a hidden member can replace.
            let named = checker.get_properties_of_type_exported(member).to_vec();
            let unnamed: Vec<&String> = given
                .iter()
                .filter(|name| {
                    !named
                        .iter()
                        .any(|property| property.name() == name.as_str())
                })
                .collect();
            if !unnamed.is_empty() && !is_known(checker, operand) {
                let facts = known.unshared.of(checker, known.nodes, operand);
                // Why not an empty name: it stands for a computed one, which may be any.
                let carried = facts.is_none_or(|facts| {
                    let result = element_types::type_at(checker, literal);
                    unnamed.iter().any(|name| {
                        let slot = checker
                            .get_property_of_type_exported(result, name)
                            .map(|property| element_types::symbol_type(checker, property));
                        name.is_empty() || !facts.member_fits(checker, name, slot)
                    })
                });
                if carried {
                    return Some(operand);
                }
            }
            copied.extend(named.iter().map(|property| property.name().to_string()));
        }
        // Why every arm of a union: a later spread can replace what only one of them copied.
        given.append(&mut copied);
    }
    None
}

pub(super) enum CallFailure {
    Setter,
    Unfollowed,
}

/// [`calls_wider`] for the value `node` where it is handed on.
pub(super) fn takes_wider(
    checker: &mut Checker,
    node: P<Node>,
    declared: &Declared,
) -> Result<Vec<P<Type>>, CallFailure> {
    if node.kind() != Kind::Identifier && !tsrs_ast::is_expression_node(node)
        || matches!(origin(node), Origin::Primitive)
    {
        return Ok(Vec::new());
    }
    let mut passed = Vec::new();
    for context in handed_to(checker, node) {
        let held = element_types::type_at(checker, node);
        passed.extend(calls_wider(checker, held, context, declared)?);
    }
    Ok(passed)
}

/// What calls of a value of `held` through `seen` can pass to a parameter of the function it holds
/// that could write it what the caller's type excludes. An error where no follow of a parameter
/// answers: a setter can, or the two types share what the walk does not follow.
pub(super) fn calls_wider(
    checker: &mut Checker,
    held: P<Type>,
    seen: P<Type>,
    declared: &Declared,
) -> Result<Vec<P<Type>>, CallFailure> {
    let mut walk = Walk::new(checker, declared);
    walk.calls_only = true;
    if walk.widens(held, seen, true) {
        return Err(CallFailure::Setter);
    }
    // Why not followed past a shape the walk does not follow: see [`UNFOLLOWED`].
    if walk.unfollowed && !walk.passed.is_empty() {
        return Err(CallFailure::Unfollowed);
    }
    Ok(walk.passed)
}

pub(super) fn is_mapped(ty: P<Type>) -> bool {
    ty.flags().intersects(TypeFlags::Object) && ty.object_flags().intersects(ObjectFlags::Mapped)
}

/// The type parameters that `ty` is made of: those of a union or an intersection, and of the
/// arguments of an alias, as `Required<S>`. `None` for a mapped, conditional or indexed type that
/// no alias names, which says nothing of what it is made of. Why not a mapped type that the library
/// spells over keys of its own, as `Symbol.unscopables` of an array: its members say it.
fn parameters_of(checker: &mut Checker, declared: &Declared, ty: P<Type>) -> Option<Vec<P<Type>>> {
    if ty.flags().intersects(TypeFlags::TypeParameter) {
        return Some(vec![ty]);
    }
    let made_of = if ty
        .flags()
        .intersects(TypeFlags::Union | TypeFlags::Intersection)
    {
        ty.types().to_vec()
    } else if let Some(alias) = ty
        .alias()
        .filter(|alias| !alias.type_arguments().is_empty())
    {
        alias.type_arguments().to_vec()
    } else if ty.flags().intersects(TypeFlags::Instantiable)
        || is_mapped(ty) && (checker.is_generic_mapped_type(ty) || !is_library_type(declared, ty))
    {
        return None;
    } else {
        Vec::new()
    };
    let mut parameters = Vec::new();
    for part in made_of {
        parameters.extend(parameters_of(checker, declared, part)?);
    }
    Some(parameters)
}

/// Whether the default library declares `ty`.
pub(super) fn is_library_type(declared: &Declared, ty: P<Type>) -> bool {
    ty.symbol()
        .is_some_and(|symbol| is_library_symbol(declared, symbol))
}

fn is_library_symbol(declared: &Declared, symbol: P<tsrs_ast::Symbol>) -> bool {
    !symbol.declarations().is_empty()
        && symbol.declarations().iter().all(|&declaration| {
            tsrs_ast::get_source_file_of_node(declaration)
                .is_some_and(|file| declared.libraries.contains(&file.as_node()))
        })
}

/// Whether the library or the host writes `ty` in place for a parameter, as `Object.values` does:
/// only its functions hold a value as that.
fn is_library_argument(declared: &Declared, ty: P<Type>) -> bool {
    ty.symbol().is_some_and(|symbol| {
        !symbol.declarations().is_empty()
            && symbol.declarations().iter().all(|&declaration| {
                !declared.contains(&declaration)
                    && std::iter::successors(declaration.parent(), |node| node.parent())
                        .take_while(|node| !tsrs_ast::is_statement(*node))
                        .any(|node| node.kind() == Kind::Parameter)
            })
    })
}

/// Whether what `ty` is differs from one instantiation to the next: `T`, `keyof T`, `T & {}`.
/// Every mapped type counts, though one of no parameter has its members.
pub(super) fn is_generic(ty: P<Type>) -> bool {
    ty.flags().intersects(TypeFlags::Instantiable)
        || is_mapped(ty)
        || ty.flags().intersects(TypeFlags::Intersection)
            && ty.types().iter().any(|&part| is_generic(part))
}

/// Whether `ty` is a type parameter or made of one at the top, so that its constraint says what
/// it has: `T`, `T[K]`, `T & { e: number }`.
pub(super) fn is_unresolved(ty: P<Type>) -> bool {
    ty.flags().intersects(TypeFlags::Instantiable)
        || ty.flags().intersects(TypeFlags::Intersection)
            && ty.types().iter().any(|&part| is_unresolved(part))
}

/// Whether a value of `ty` is a primitive, which no holder can write, branded ones included.
pub(super) fn is_copied(ty: P<Type>) -> bool {
    if ty.flags().intersects(TypeFlags::Union) {
        return ty.types().iter().all(|&member| is_copied(member));
    }
    is_primitive(ty)
        || ty.flags().intersects(TypeFlags::Intersection)
            && ty.types().iter().any(|&part| is_primitive(part))
}

pub(super) fn is_primitive(ty: P<Type>) -> bool {
    if ty.flags().intersects(TypeFlags::Union) {
        return ty.types().iter().all(|member| is_primitive(*member));
    }
    ty.flags().intersects(TypeFlags::Primitive)
}

/// The type arguments of `ty`, or of each member of a union, as `T` of an array or a generator of
/// `T`. None for a type that has none to read.
fn type_arguments(checker: &mut Checker, ty: P<Type>) -> Option<Vec<P<Type>>> {
    let ty = checker.get_non_nullable_type(ty);
    let parts = if ty.flags().intersects(TypeFlags::Union) {
        ty.types().to_vec()
    } else {
        vec![ty]
    };
    let mut arguments = Vec::new();
    for part in parts {
        if part.flags().intersects(TypeFlags::StringLike) {
            continue;
        }
        if !is_reference(part) {
            return None;
        }
        arguments.extend(crate::type_arguments(checker, part).to_vec());
    }
    Some(arguments)
}

pub(super) fn is_reference(ty: P<Type>) -> bool {
    ty.flags().intersects(TypeFlags::Object) && ty.object_flags().intersects(ObjectFlags::Reference)
}

/// Whether `value`, typed `held`, is a promise that an async function returns.
fn returns_promise(checker: &mut Checker, value: P<Node>, held: P<Type>) -> bool {
    let promise = checker.get_global_symbol_exported("Promise", tsrs_ast::SymbolFlags::Type, None);
    let parts = if held.flags().intersects(TypeFlags::Union) {
        held.types().to_vec()
    } else {
        vec![held]
    };
    enclosing_function(value).is_some_and(|function| {
        tsrs_ast::has_syntactic_modifier(function, tsrs_ast::ModifierFlags::Async)
    }) && parts
        .into_iter()
        .any(|part| promise.is_some() && part.symbol() == promise)
}

/// The type the value has where an inferred type holds it, or a new literal it is part of, beside
/// another: a branch, an operand, an element of an array literal or a result of a function with
/// no written result type. No contextual type names the wider one there. Why every member of a
/// union: a write through it is accepted for any.
fn joined(
    checker: &mut Checker,
    node: P<Node>,
    held: P<Type>,
    value: P<Node>,
    declared: &Declared,
    known: &mut Known<'_>,
) -> Result<Option<P<Type>>> {
    // What returns or is stored is the whole of the literals around it, climbed so far.
    let mut at = value;
    // Where the value is in `at`, innermost first.
    let mut path = Vec::new();
    loop {
        let mut delegated = false;
        let (joint, next) = match sink(at) {
            Sink::Through(parent) => {
                let joint = matches!(origin(parent), Origin::Either(..))
                    .then(|| checker.get_type_at_location(parent));
                (joint, Some((parent, None)))
            }
            Sink::ArrayElement(parent) => {
                let literal = checker.get_type_at_location(parent);
                let joint = if checker.is_array_type(literal) {
                    crate::type_arguments(checker, literal).first().copied()
                } else {
                    None
                };
                (joint, Some((parent, Some(Part::Element))))
            }
            Sink::Property { literal, name } => (None, Some((literal, Some(Part::Property(name))))),
            // A spread gives the parts to the literal around it, of a new value or of a held one.
            Sink::Spread(spread) | Sink::ObjectSpread(spread) => (
                None,
                spread
                    .parent()
                    .filter(|literal| {
                        matches!(
                            literal.kind(),
                            Kind::ArrayLiteralExpression | Kind::ObjectLiteralExpression
                        )
                    })
                    .map(|literal| (literal, None)),
            ),
            Sink::Returned(Some(function)) if function.body() != Some(at) => {
                (inferred_result(checker, function, false), None)
            }
            Sink::Yielded {
                expression,
                delegated: each,
            } => {
                delegated = each;
                let Some(function) = enclosing_function(expression) else {
                    return Ok(None);
                };
                let mut yields = inferred_result(checker, function, true);
                // Why the written type too where delegated: TypeScript types the operand of
                // `yield*` by the whole generator, which says nothing of its elements. A type
                // that does not name them can hold them as any.
                if delegated && function.type_node().is_some() {
                    yields = written_yield(checker, function, &declared.nodes);
                    if yields.is_none() {
                        return Ok(Some(held));
                    }
                }
                (yields, None)
            }
            Sink::Unused
            | Sink::Compared
            | Sink::Thrown
            | Sink::Assigned { .. }
            | Sink::Initializes(_)
            | Sink::Member(_)
            | Sink::Element(_)
            | Sink::Callee(_)
            | Sink::Tag(_)
            | Sink::Argument(_)
            | Sink::Returned(_)
            | Sink::Iterated(_)
            | Sink::Awaited(_)
            | Sink::Declares(_)
            | Sink::Default(_)
            | Sink::Unknown(_) => return Ok(None),
        };
        if let Some(joint) = joint {
            // `yield*` hands out what its operand holds, and an async function what a promise it
            // returns holds: each is what the type is made of.
            let mut inside = path.as_slice();
            let given = if delegated && !path.is_empty() {
                inside = &path[..path.len() - 1];
                vec![held]
            } else if delegated {
                match type_arguments(checker, held) {
                    Some(arguments) => arguments,
                    None => return Ok(Some(held)),
                }
            } else if path.is_empty() && returns_promise(checker, at, held) {
                let mut given = type_arguments(checker, held).unwrap_or_default();
                given.push(held);
                given
            } else {
                vec![held]
            };
            for place in parts_of(checker, joint, inside) {
                for &given in &given {
                    // Why before the arms: a union held as itself is held as nothing wider, while
                    // each of its arms is as another.
                    if checker.get_non_nullable_type(given) == place {
                        continue;
                    }
                    for member in arms_of(place) {
                        if hands_wider(checker, declared, node, (given, member), true, known)? {
                            return Ok(Some(held));
                        }
                    }
                }
            }
        }
        let Some((parent, part)) = next else {
            return Ok(None);
        };
        path.extend(part);
        at = parent;
    }
}

/// A step into a literal.
#[derive(Clone, Copy)]
enum Part {
    Element,
    Property(P<Node>),
}

/// The members of the union `ty`, or `ty` itself.
fn arms_of(ty: P<Type>) -> Vec<P<Type>> {
    if ty.flags().intersects(TypeFlags::Union) {
        ty.types().to_vec()
    } else {
        vec![ty]
    }
}

/// The types that a value of `ty` holds at `path`, without `null` and `undefined`: one for each
/// member of a union on the way there.
fn parts_of(checker: &mut Checker, ty: P<Type>, path: &[Part]) -> Vec<P<Type>> {
    let ty = checker.get_non_nullable_type(ty);
    let Some((&part, inside)) = path.split_last() else {
        return vec![ty];
    };
    let mut held = Vec::new();
    for member in arms_of(ty) {
        match part {
            Part::Element => {
                if is_listed(checker, member) {
                    held.extend(crate::type_arguments(checker, member).to_vec());
                }
            }
            Part::Property(name) => {
                let property = (name.kind() != Kind::ComputedPropertyName)
                    .then(|| checker.get_property_of_type_exported(member, name.text()))
                    .flatten();
                match property {
                    Some(property) => held.push(element_types::symbol_type(checker, property)),
                    None => held.extend(
                        checker
                            .get_index_infos_of_type_exported(member)
                            .first()
                            .map(|info| info.value_type()),
                    ),
                }
            }
        }
    }
    held.into_iter()
        .flat_map(|ty| parts_of(checker, ty, inside))
        .collect()
}

/// `[...values]` and `f(...values)` hand what `values` holds to the element or parameter types.
fn spread_upcast(
    checker: &mut Checker,
    node: P<Node>,
    spread: P<Node>,
    declared: &Declared,
    known: &mut Known<'_>,
) -> Result<Option<P<Type>>> {
    let Some(holder) = spread.parent() else {
        return Ok(None);
    };
    let held = element_types::type_at(checker, node);
    let spread_type = checker.get_non_nullable_type(held);
    if !is_listed(checker, spread_type) {
        return Ok(None);
    }
    // Each element of a tuple fills its own position; an array fills one with any of its own.
    let elements = crate::type_arguments(checker, spread_type).to_vec();
    let list = if holder.kind() == Kind::ArrayLiteralExpression {
        holder.elements().to_vec()
    } else {
        holder.arguments().to_vec()
    };
    let Some(index) = list.iter().position(|a| *a == spread) else {
        return Ok(None);
    };
    let start = places_before(checker, &list, index);
    let (contexts, call) = if holder.kind() == Kind::ArrayLiteralExpression {
        let mut handed = handed_to(checker, holder);
        if handed.is_empty() {
            handed.push(checker.get_type_at_location(holder));
        }
        let mut contexts = Vec::new();
        for context in handed {
            let context = checker.get_non_nullable_type(context);
            if is_listed(checker, context) {
                contexts.push(crate::type_arguments(checker, context).to_vec());
            }
        }
        if contexts.is_empty() {
            return Ok(None);
        }
        (contexts, None)
    } else {
        (Vec::new(), Some(holder))
    };
    for (offset, element) in elements.into_iter().enumerate() {
        let (low, high) = element_places(spread_type, offset);
        let places = (start.0 + low, start.1.zip(high).map(|(a, b)| a + b));
        let taken: Vec<P<Type>> = match call {
            Some(call) => {
                let parameters = parameters_at(checker, call, places);
                let signature = checker.get_resolved_signature_exported(call);
                parameters
                    .map(|at| checker.get_type_at_position_exported(signature, at))
                    .collect()
            }
            // Why all of them where the place is unknown: it can be any.
            None => contexts
                .iter()
                .flat_map(|context| match context.get(places.0) {
                    Some(&taken) if places.1 == Some(places.0) => vec![taken],
                    _ => context.clone(),
                })
                .collect(),
        };
        for taken in taken {
            if hands_wider(checker, declared, node, (element, taken), true, known)? {
                return Ok(Some(held));
            }
        }
    }
    Ok(None)
}

/// How many elements a spread of `ty` gives: at least the first, at most the second, or no bound.
pub(in crate::check) fn spread_length(ty: P<Type>) -> (usize, Option<usize>) {
    if ty.flags().intersects(TypeFlags::Union) {
        return ty
            .types()
            .iter()
            .map(|&member| spread_length(member))
            .reduce(|(least, most), (low, high)| {
                (least.min(low), most.zip(high).map(|(a, b)| a.max(b)))
            })
            .unwrap_or((0, None));
    }
    let tuple = tsrs_checker::is_tuple_type_exported(ty)
        .then(|| ty.target())
        .flatten();
    let Some(tuple) = tuple else {
        return (0, None);
    };
    let tuple = tuple.as_tuple_type();
    let flags = tuple.element_flags();
    let most = first_unplaced(ty).is_none().then_some(flags.len());
    (tuple.min_length(), most)
}

/// The first element of the tuple `ty` that can be at any number of places: a rest or variadic one.
fn first_unplaced(ty: P<Type>) -> Option<usize> {
    let tuple = tsrs_checker::is_tuple_type_exported(ty)
        .then(|| ty.target())
        .flatten()?;
    tuple
        .as_tuple_type()
        .element_flags()
        .iter()
        .position(|flag| {
            flag.intersects(tsrs_checker::ElementFlags::Rest | tsrs_checker::ElementFlags::Variadic)
        })
}

/// The places, counted from where the spread of `ty` begins, that its element type at `element`
/// can fill. Why all from the first rest one: how many it gives moves every element after it.
fn element_places(ty: P<Type>, element: usize) -> (usize, Option<usize>) {
    match first_unplaced(ty) {
        Some(first) if element >= first => (first, None),
        _ if tsrs_checker::is_tuple_type_exported(ty) => (element, Some(element)),
        _ => (0, None),
    }
}

/// The places in `list` that what stands at `index` can begin at, as each spread before it gives
/// its length.
fn places_before(checker: &mut Checker, list: &[P<Node>], index: usize) -> (usize, Option<usize>) {
    let (mut least, mut most) = (0, Some(0));
    for &before in &list[..index] {
        let operand = (before.kind() == Kind::SpreadElement)
            .then(|| before.expression())
            .flatten();
        let (low, high) = match operand {
            Some(operand) => {
                let ty = checker.get_type_at_location(operand);
                spread_length(checker.get_non_nullable_type(ty))
            }
            None => (1, Some(1)),
        };
        least += low;
        most = most.zip(high).map(|(a, b)| a + b);
    }
    (least, most)
}

/// The positions of the parameters of the function that `call` calls that `places` of its argument
/// list fill. Why a place that is known is its own position: the checker answers the type at any
/// position of a rest parameter, a tuple one included.
pub(super) fn parameters_at(
    checker: &mut Checker,
    call: P<Node>,
    places: (usize, Option<usize>),
) -> RangeInclusive<usize> {
    if places.1 == Some(places.0) {
        return places.0..=places.0;
    }
    let signature = checker.get_resolved_signature_exported(call);
    let last = crate::check::signature_positions::count(checker, signature).saturating_sub(1);
    let first = places.0.min(last);
    first..=places.1.map_or(last, |most| most.min(last)).max(first)
}

/// The parameters that the argument at `index` of the call `call` fills; for a spread, the ones
/// it begins at.
pub(super) fn argument_parameters(
    checker: &mut Checker,
    call: P<Node>,
    index: usize,
) -> RangeInclusive<usize> {
    let arguments = call.arguments().to_vec();
    let places = places_before(checker, &arguments, index);
    parameters_at(checker, call, places)
}

/// The parameters that the elements of the spread at `index` of the call `call` can fill, from the
/// one it begins at. `None` where spreads before it leave more than one place to begin at, or where
/// it gives no element.
pub fn spread_parameters(
    checker: &mut Checker,
    call: P<Node>,
    index: usize,
) -> Option<RangeInclusive<usize>> {
    let arguments = call.arguments().to_vec();
    let operand = arguments[index].expression()?;
    let (least, most) = places_before(checker, &arguments, index);
    let start = most.filter(|&most| most == least)?;
    let ty = checker.get_type_at_location(operand);
    let last = match spread_length(checker.get_non_nullable_type(ty)).1 {
        Some(length) => Some(start + length.checked_sub(1)?),
        None => None,
    };
    Some(parameters_at(checker, call, (start, last)))
}

/// The types the holders that `value` is handed to give it. Why the resolved signature for an
/// argument: the contextual type of a generic call's argument can name `unknown` for the type
/// parameter the call infers. Why more than one: after a spread of no one length an argument can
/// fill any of several parameters.
pub(super) fn handed_to(checker: &mut Checker, value: P<Node>) -> Vec<P<Type>> {
    if let Some(call) = value.parent()
        && matches!(call.kind(), Kind::CallExpression | Kind::NewExpression)
        && let Some(index) = call.arguments().iter().position(|a| *a == value)
    {
        let places = argument_parameters(checker, call, index);
        let signature = checker.get_resolved_signature_exported(call);
        return places
            .map(|at| checker.get_type_at_position_exported(signature, at))
            .collect();
    }
    let mut types: Vec<P<Type>> = checker
        .get_contextual_type_exported(value, ContextFlags::None)
        .into_iter()
        .collect();
    for stored in assigned_to(checker, value) {
        if !types.contains(&stored) {
            types.push(stored);
        }
    }
    types
}

/// The types of the place that an assignment stores `value` in, on its own or inside literals.
/// Why beside the contextual type: TypeScript offers none where it would be circular, as for
/// `this.w = value` with `w` declared without a type, and the store is the same.
fn assigned_to(checker: &mut Checker, value: P<Node>) -> Vec<P<Type>> {
    let mut at = value;
    // Where the value is in `at`, innermost first.
    let mut path = Vec::new();
    loop {
        at = match sink(at) {
            Sink::Through(parent) => parent,
            Sink::ArrayElement(parent) => {
                path.push(Part::Element);
                parent
            }
            Sink::Property { literal, name } => {
                path.push(Part::Property(name));
                literal
            }
            Sink::Spread(spread) | Sink::ObjectSpread(spread) => match spread.parent() {
                Some(literal) => literal,
                None => return Vec::new(),
            },
            Sink::Assigned { target, .. } => {
                // Why inside the parentheses: TypeScript types `(a) = x` by what `a` holds before it.
                let target = tsrs_ast::skip_parentheses(target);
                let stored = element_types::type_at(checker, target);
                // `any` has no part to read and takes every value at any depth.
                return if path.is_empty() || stored.flags().intersects(TypeFlags::Any) {
                    vec![stored]
                } else {
                    parts_of(checker, stored, &path)
                        .into_iter()
                        .flat_map(arms_of)
                        .collect()
                };
            }
            Sink::Unused
            | Sink::Compared
            | Sink::Thrown
            | Sink::Initializes(_)
            | Sink::Default(_)
            | Sink::Member(_)
            | Sink::Element(_)
            | Sink::Callee(_)
            | Sink::Tag(_)
            | Sink::Argument(_)
            | Sink::Returned(_)
            | Sink::Iterated(_)
            | Sink::Awaited(_)
            | Sink::Yielded { .. }
            | Sink::Declares(_)
            | Sink::Unknown(_) => return Vec::new(),
        };
    }
}

/// Whether `parent` declares a pattern with no annotation, which takes `value` apart into names of
/// its own types. Why not an assignment to a pattern: its targets have types declared elsewhere.
fn destructures(parent: P<Node>) -> bool {
    parent.kind() == Kind::VariableDeclaration
        && parent.type_node().is_none()
        && parent.name().is_some_and(|name| {
            matches!(
                name.kind(),
                Kind::ArrayBindingPattern | Kind::ObjectBindingPattern
            )
        })
}

/// Whether a member of the generic type `symbol` can take a value of its type parameter at `at`:
/// `readonly length: N` of a native array cannot, so a wider `N` writes nothing. With `exact`, also
/// whether one gives such a value out, as `then` of a `Promise` does.
fn written_at(symbol: P<tsrs_ast::Symbol>, at: usize, exact: bool) -> bool {
    symbol.declarations().iter().any(|&declaration| {
        // A library merges `declare var Map` with the generic interface.
        if !matches!(
            declaration.kind(),
            Kind::ClassDeclaration | Kind::InterfaceDeclaration
        ) {
            return false;
        }
        let Some(parameter) = declaration.type_parameters().get(at).copied() else {
            return false;
        };
        let Some(parameter) = parameter.name() else {
            return true;
        };
        // Why the spelling: a method's own parameter of the same name only answers more `true`.
        let parameter = parameter.text();
        // Each node with whether a value there comes in from a holder, and whether it does so
        // wherever it is named, as in a property that is not `readonly`, which takes what it holds.
        let mut pending = Vec::new();
        declaration.for_each_child(&mut |child| {
            pending.push((child, false, !gives_result(child)));
            false
        });
        while let Some((node, taken, held)) = pending.pop() {
            let member = node.parent() == Some(declaration);
            let modified = |flag| tsrs_ast::has_syntactic_modifier(node, flag);
            // A static member cannot name the class's type parameter.
            if node.kind() == Kind::TypeParameter
                || member && modified(tsrs_ast::ModifierFlags::Static)
                || member
                    && matches!(
                        node.kind(),
                        Kind::PropertyDeclaration | Kind::PropertySignature
                    )
                    && modified(tsrs_ast::ModifierFlags::Readonly)
            {
                continue;
            }
            if (exact || taken || held)
                && node.kind() == Kind::Identifier
                && node.text() == parameter
            {
                return true;
            }
            // What a callback takes is given out to the holder that passes the callback.
            let taken = taken != (node.kind() == Kind::Parameter);
            node.for_each_child(&mut |child| {
                pending.push((child, taken, held));
                false
            });
        }
        false
    })
}

/// Whether the member `node` gives out what its result names and takes what its parameters name.
/// Why not an index signature: its result is stored through it too.
fn gives_result(node: P<Node>) -> bool {
    tsrs_ast::is_function_like(Some(node)) && node.kind() != Kind::IndexSignature
}

/// Whether `wide` has `undefined` or `null` where `narrow` excludes it.
///
/// Why apart from [`Walk::replaces`]: what stores one is judged by callers of their own.
pub(super) fn adds_absent(checker: &mut Checker, narrow: P<Type>, wide: P<Type>) -> bool {
    // `unknown` excludes nothing, and an empty array's `never` holds nothing to read.
    let free = TypeFlags::AnyOrUnknown | TypeFlags::Void | TypeFlags::Never;
    if narrow.flags().intersects(free) {
        return false;
    }
    let members = |ty: P<Type>| {
        if ty.flags().intersects(TypeFlags::Union) {
            ty.types().to_vec()
        } else {
            vec![ty]
        }
    };
    let held = members(narrow);
    members(wide).into_iter().any(|member| {
        let absent = TypeFlags::Undefined | TypeFlags::Null;
        // An `unknown` slot can be left holding either. Why not `any`: the written one is refused
        // elsewhere, and the checker's own, as of an evolving array, says nothing is stored.
        if member.flags().intersects(TypeFlags::Unknown) {
            return !may_hold(narrow, TypeFlags::Undefined) || !may_hold(narrow, TypeFlags::Null);
        }
        if member.flags().intersects(absent) {
            return !may_hold(narrow, member.flags() & absent);
        }
        if member.flags().intersects(TypeFlags::Void) {
            return !may_hold(narrow, TypeFlags::Undefined);
        }
        if !member.flags().intersects(TypeFlags::Instantiable) || held.contains(&member) {
            return false;
        }
        // A generic type can be given what its constraint admits, and anything where that says
        // nothing.
        match checker.get_base_constraint_of_type_exported(member) {
            Some(constraint)
                if constraint != member
                    && !constraint.flags().intersects(TypeFlags::AnyOrUnknown) =>
            {
                adds_absent(checker, narrow, constraint)
            }
            _ => !may_hold(narrow, TypeFlags::Undefined),
        }
    })
}

/// Whether `ty` is a tuple that excludes some length, or a union with one. The compiler relies on
/// every value of a tuple having a length that the type lists, and its present cells. Why one with
/// optional elements too: a spread passes as many positions as the type has. Why one with a rest
/// element: its leading elements are read as present.
pub(super) fn limits_length(ty: P<Type>) -> bool {
    excludes_shorter(ty) || excludes_longer(ty)
}

/// Whether a tuple of `ty` can have too few elements.
pub(super) fn excludes_shorter(ty: P<Type>) -> bool {
    lengths(ty).iter().any(|&(least, _)| least > 0)
}

/// Whether a tuple of `ty` can have too many elements.
pub(super) fn excludes_longer(ty: P<Type>) -> bool {
    lengths(ty).iter().any(|&(_, most)| most.is_some())
}

/// Whether an element of the tuple `ty` can have, in another position, a value that the position
/// excludes: the positions differ in type, or only some can be absent. Why not by which excludes
/// which: a write through one position would then reach the object by the type of the other.
pub(super) fn positions_differ(checker: &mut Checker, ty: P<Type>) -> bool {
    if ty
        .flags()
        .intersects(TypeFlags::Union | TypeFlags::Intersection)
    {
        return ty
            .types()
            .to_vec()
            .into_iter()
            .any(|member| positions_differ(checker, member));
    }
    let tuple = tsrs_checker::is_tuple_type_exported(ty)
        .then(|| ty.target())
        .flatten();
    let Some(tuple) = tuple else {
        return false;
    };
    let flags = tuple.as_tuple_type().element_flags().to_vec();
    let has = |flag| flags.iter().any(|found| found.intersects(flag));
    let optional = tsrs_checker::ElementFlags::Optional;
    if has(tsrs_checker::ElementFlags::Variadic)
        || has(optional) && !flags.iter().all(|found| found.intersects(optional))
    {
        return true;
    }
    let types = crate::type_arguments(checker, ty).to_vec();
    types
        .windows(2)
        .any(|pair| !checker.is_type_identical_to(pair[0], pair[1]))
}

/// Whether every length that `to` can have is one that the tuple `from` can have.
fn keeps_length(from: P<Type>, to: P<Type>) -> bool {
    let (from, to) = (lengths(from), lengths(to));
    // One past every bound stands for each longer length.
    let past = from
        .iter()
        .chain(&to)
        .map(|&(least, most)| most.unwrap_or(least) + 1)
        .max()
        .unwrap_or(0);
    let has = |of: &[(usize, Option<usize>)], length| {
        of.iter()
            .any(|&(least, most)| least <= length && most.is_none_or(|most| length <= most))
    };
    (0..=past).all(|length| !has(&to, length) || has(&from, length))
}

/// The lengths that each arm of `ty` can have, as [`spread_length`] gives them. A tuple in an
/// intersection says all of what the whole has.
fn lengths(ty: P<Type>) -> Vec<(usize, Option<usize>)> {
    if ty.flags().intersects(TypeFlags::Intersection) {
        let tuple = |part: &P<Type>| tsrs_checker::is_tuple_type_exported(*part);
        vec![spread_length(
            ty.types().iter().copied().find(tuple).unwrap_or(ty),
        )]
    } else if ty.flags().intersects(TypeFlags::Union) {
        ty.types()
            .iter()
            .map(|&member| spread_length(member))
            .collect()
    } else {
        vec![spread_length(ty)]
    }
}

/// Whether a `delete` can leave a place of type `ty`, which `undefined` then fills.
pub(super) fn takes_removal(ty: P<Type>) -> bool {
    may_hold(ty, TypeFlags::Undefined)
}

fn may_hold(ty: P<Type>, kind: TypeFlags) -> bool {
    ty.flags().intersects(kind)
        || ty.flags().intersects(TypeFlags::Union)
            && ty
                .types()
                .iter()
                .any(|member| member.flags().intersects(kind))
}

/// Whether some values of `ty` are spelled by the type, as in `"a" | number`. `boolean` alone
/// spells none.
fn has_literal(ty: P<Type>) -> bool {
    let spelled = TypeFlags::StringLiteral | TypeFlags::NumberLiteral | TypeFlags::BigIntLiteral;
    if ty.flags().intersects(TypeFlags::Union) {
        let booleans = ty
            .types()
            .iter()
            .filter(|member| member.flags().intersects(TypeFlags::BooleanLiteral))
            .count();
        booleans == 1
            || ty
                .types()
                .iter()
                .any(|member| member.flags().intersects(spelled))
    } else {
        ty.flags().intersects(spelled | TypeFlags::BooleanLiteral)
    }
}

/// The two types of a pair the walk has met, and what it knew: `reading`, `calls_only`, whether
/// the object handed over was still the one compared, and `handed_out`.
type Pair = (P<Type>, P<Type>, bool, bool, bool, bool);

/// The reason a strict write failed, before the diagnostic is rendered. An omission
/// describes only this value and cannot authorize a store.
#[derive(Debug, PartialEq, Eq)]
pub(super) enum Exclusion {
    /// Only the ordered holder proof can discharge this omission at the store.
    RestoredMissingRequired(Vec<String>),
    MissingRequired(Vec<String>),
    Other,
}

/// Only a matched arm participates in the choice of a union constituent.
enum LiteralMatch {
    Compared(bool),
    MissingRequired(Vec<String>),
}

/// The walk over what two types of one value share.
pub(super) struct Walk<'a> {
    checker: &'a mut Checker,
    declared: &'a Declared,
    seen: HashSet<Pair>,
    depth: u32,
    /// Whether a type parameter with no constraint may stand for a type the other side excludes.
    /// The search for upcasts takes it for none; a followed value takes it for any, because an
    /// instantiation gave the holder the wider type.
    strict: bool,
    /// Whether the narrow side reads what the wide one holds, so that a wider element counts where
    /// nothing can write it either.
    reading: bool,
    /// Whether what is compared is only given out by its holder, so that nothing stores it there.
    handed_out: bool,
    /// Whether the walk met a shape that it does not follow.
    unfollowed: bool,
    /// The type of an object no other holder has: a new one, or a spread's copy. A member it
    /// does not name is in no other holder's type.
    made: Option<P<Type>>,
    /// Whether only what a call passes to a parameter counts. No followed value reaches the
    /// argument of such a call, so this is asked apart from what a follow can clear.
    calls_only: bool,
    /// What a call can pass to a parameter that could write it what its type excludes. The
    /// caller follows the parameters that can receive it to see whether one does.
    passed: Vec<P<Type>>,
    /// The type of the new object that is being written into a place.
    new_value: Option<P<Type>>,
    /// The type of the handed object, while it is that object the walk compares.
    held: Option<P<Type>>,
    handed: Option<Handed<'a>>,
}

impl<'a> Walk<'a> {
    pub(super) fn new(checker: &'a mut Checker, declared: &'a Declared) -> Self {
        Self {
            checker,
            declared,
            seen: HashSet::default(),
            depth: 0,
            strict: false,
            reading: false,
            handed_out: false,
            unfollowed: false,
            made: None,
            calls_only: false,
            passed: Vec::new(),
            new_value: None,
            held: None,
            handed: None,
        }
    }

    /// A walk for a value already known to be held under a wider type somewhere.
    pub(super) fn strict(checker: &'a mut Checker, declared: &'a Declared) -> Self {
        let mut walk = Self::new(checker, declared);
        walk.strict = true;
        walk
    }

    /// Whether an element or member of `narrow` can be stored as `undefined` or `null` through
    /// `wide`.
    fn stores_absent(&mut self, narrow: P<Type>, wide: P<Type>) -> bool {
        // Why not for a parameter left behind: see `excludes`.
        !self.calls_only
            && !self.leaves_a_parameter(narrow, wide)
            && adds_absent(self.checker, narrow, wide)
    }

    /// Whether a value of `wide`, put where `narrow` is relied on, can be none of `narrow`.
    pub(super) fn excludes(&mut self, narrow: P<Type>, wide: P<Type>) -> bool {
        if self.calls_only {
            return false;
        }
        // Assignability says nothing about a slot exposed as `any`. Why not one that is always
        // absent: an iterator that returns nothing is typed so, and its results are held as `any`.
        if wide.flags().intersects(TypeFlags::Any)
            && !narrow.flags().intersects(TypeFlags::AnyOrUnknown)
            && !crate::check::nullability::is_absent(narrow)
            && (self.strict || self.is_written_wider(None, narrow))
            || self.writes_past_a_parameter(narrow, wide)
        {
            return true;
        }
        // A type parameter says nothing about what the other side excludes.
        if !self.strict && wide.flags().intersects(TypeFlags::TypeParameter) {
            return false;
        }
        // Why not for a parameter left behind: a follow has no type to judge its writes by, so
        // [`Self::widens`], asked next, has to be the one that answers, and it refuses.
        narrow != wide
            && !self.leaves_a_parameter(narrow, wide)
            && (self.relies_on_values(narrow) && adds_absent(self.checker, narrow, wide)
                || self.replaces(narrow, wide, &mut HashSet::default()))
    }

    /// Whether the compiler relies on the values that `ty` spells: finite keys, number ranges and
    /// the length and cells of a tuple, whose writes nothing follows.
    fn relies_on_values(&mut self, ty: P<Type>) -> bool {
        let present = self.checker.get_non_nullable_type(ty);
        let present = self.constrained(present);
        limits_length(present) || has_literal(present)
    }

    /// Whether `ty` spells values, or names an object that the library does not declare: what the
    /// program reads of it depends on its own type.
    fn names_own_values(&mut self, ty: P<Type>) -> bool {
        self.relies_on_values(ty)
            || self
                .present_arms(ty, TypeFlags::Undefined | TypeFlags::Null)
                .into_iter()
                .any(|(_, arm)| {
                    arm.flags().intersects(TypeFlags::Object)
                        && !is_library_type(self.declared, arm)
                })
    }

    /// Whether a place typed by a type parameter is held as one that takes more than the parameter.
    /// Why not by its constraint, which is what a value of it is judged as: an instantiation gives
    /// the parameter less, a literal or an object of more members, and the place then holds that.
    fn writes_past_a_parameter(&mut self, narrow: P<Type>, wide: P<Type>) -> bool {
        let narrow = self.checker.get_non_nullable_type(narrow);
        let wide = self.checker.get_non_nullable_type(wide);
        narrow != wide && self.holds_less(narrow)
    }

    /// Whether `ty` is made of a parameter that is given less than it admits. A type that says
    /// nothing of what it is made of, as `A[number]` or `Readonly<S>`, may be of any of them.
    fn holds_less(&mut self, ty: P<Type>) -> bool {
        if ty
            .flags()
            .intersects(TypeFlags::Union | TypeFlags::Intersection)
        {
            return ty
                .types()
                .to_vec()
                .into_iter()
                .any(|ty| self.holds_less(ty));
        }
        let narrowed = self.declared.record.as_ref().map(|record| &record.narrowed);
        if ty.flags().intersects(TypeFlags::TypeParameter) {
            narrowed.is_none_or(|narrowed| narrowed.contains(&ty))
        } else {
            is_generic(ty) && narrowed.is_none_or(|narrowed| !narrowed.is_empty())
        }
    }

    /// Whether a value typed `wide`, put where `narrow` is relied on, is none that `narrow` takes,
    /// or can bring anything under a member that `narrow` names and `wide` leaves out: TypeScript
    /// lets `{a: 1, k: "z"}` be a `{a: number}`. `undefined` and `null` are [`adds_absent`]'s.
    ///
    /// Why each arm of `wide` as a whole: a replacement brings the whole value, so the member that
    /// makes an arm none of `narrow` does not matter, a tag that no other arm has included.
    fn replaces(
        &mut self,
        narrow: P<Type>,
        wide: P<Type>,
        seen: &mut HashSet<(P<Type>, P<Type>)>,
    ) -> bool {
        // Why `any` too: the project's is refused, and the library's says nothing of its value.
        // Why `void`: what a `() => void` returned, which may be any value, never gets here. It is
        // held as no function that returns a union (`function_tags::wider_result`), and its call
        // and its `Promise<void>` are refused as values.
        let absent = TypeFlags::Undefined
            | TypeFlags::Null
            | TypeFlags::Void
            | TypeFlags::Never
            | TypeFlags::Any;
        // An empty array's `never` holds nothing to read, and a slot typed `void` is not read.
        let free = TypeFlags::Never | TypeFlags::Any | TypeFlags::Void;
        if narrow == wide || narrow.flags().intersects(free) || !seen.insert((narrow, wide)) {
            return false;
        }
        if seen.len() > HIDDEN_PAIRS {
            return self.unfollowed();
        }
        // A value of a type parameter is one of its constraint; each instantiation is judged where
        // it is made (`generics`).
        let arms = self.present_arms(narrow, absent);
        // Why not a template literal type or `Uppercase<string>`: each spells its values.
        let spelled = TypeFlags::TemplateLiteral | TypeFlags::StringMapping;
        let unconstrained = |arm: &P<Type>| {
            arm.flags().intersects(TypeFlags::Instantiable) && !arm.flags().intersects(spelled)
        };
        // Why every arm: a parameter beside others is what those exclude only where it is given
        // that, and a narrower one is given to it elsewhere.
        let open = !arms.is_empty() && arms.iter().all(|(_, arm)| unconstrained(arm));
        let exact = self.relies_on_values(narrow);
        for (spelled_part, part) in self.present_arms(wide, absent) {
            let mut taking: Vec<_> = arms
                .iter()
                .copied()
                .filter(|&(arm, _)| {
                    self.checker
                        .is_type_assignable_to_exported(spelled_part, arm)
                })
                .collect();
            // Why lists apart: a `readonly` one is handed on as it is, and what they hold is
            // compared below. Why not where it can be stored: the list may be one of a narrower
            // element, which the place that is not `readonly` writes.
            if taking.is_empty() && is_listed(self.checker, part) {
                taking = arms
                    .iter()
                    .copied()
                    .filter(|&(_, arm)| {
                        is_listed(self.checker, arm)
                            && (self.handed_out || self.is_readonly(arm) || !self.is_readonly(part))
                            && (!limits_length(arm) || keeps_length(arm, part))
                    })
                    .collect();
            }
            // Why the whole union too: it takes an arm that no one of its own does.
            if taking.is_empty()
                && !open
                // Why not a parameter of the library's own: the program names none, and one call
                // gives every copy of it the same type. What is exact is still judged.
                && (exact || !self.is_library_parameter(part))
                && !self.checker.is_type_assignable_to_exported(spelled_part, narrow)
            {
                return true;
            }
            let arms = if taking.is_empty() {
                arms.clone()
            } else {
                taking
            };
            for (_, arm) in arms {
                if arm == part || unconstrained(&arm) || is_primitive(arm) {
                    continue;
                }
                // What a container of the library holds, no member of it says.
                if let Some(pairs) = self.contained(arm, part) {
                    for (held, given) in pairs {
                        if self.replaces(held, given, seen) {
                            return true;
                        }
                    }
                    continue;
                }
                for member in self.checker.get_properties_of_type_exported(arm).to_vec() {
                    let declarations = member.declarations();
                    // What a host or library type names, the project's values do not rely on.
                    if !declarations.is_empty()
                        && declarations
                            .iter()
                            .all(|declaration| !self.declared.contains(declaration))
                    {
                        continue;
                    }
                    let held = element_types::symbol_type(self.checker, member);
                    if held.flags().intersects(TypeFlags::Unknown) {
                        continue;
                    }
                    match self
                        .checker
                        .get_property_of_type_exported(part, member.name())
                    {
                        Some(given) => {
                            let given = element_types::symbol_type(self.checker, given);
                            if self.replaces(held, given, seen) {
                                return true;
                            }
                        }
                        // A new object has no member that its type does not name.
                        None if !self.is_new(part) => return true,
                        None => {}
                    }
                }
            }
        }
        false
    }

    /// The arms of `ty` that are none of `absent`, each as it is spelled and as what constrains it.
    /// A type parameter on its own is one of its constraint in both.
    fn present_arms(&mut self, ty: P<Type>, absent: TypeFlags) -> Vec<(P<Type>, P<Type>)> {
        let ty = self.constrained(ty);
        let arms = if ty.flags().intersects(TypeFlags::Union) {
            ty.types().to_vec()
        } else {
            vec![ty]
        };
        let mut present = Vec::new();
        for arm in arms {
            let bound = self.constrained(arm);
            if !bound.flags().intersects(absent) {
                present.push((arm, bound));
            }
        }
        present
    }

    /// The type arguments to compare where `held` and `given` are arrays, tuples or other
    /// containers of the library.
    fn contained(&mut self, held: P<Type>, given: P<Type>) -> Option<Vec<(P<Type>, P<Type>)>> {
        let listed = is_listed(self.checker, held);
        let library = |ty: P<Type>| {
            is_reference(ty)
                && ty.symbol().is_some_and(|symbol| {
                    symbol
                        .declarations()
                        .iter()
                        .all(|declaration| !self.declared.contains(declaration))
                })
        };
        if !(listed && is_listed(self.checker, given) || library(held) && library(given)) {
            return listed.then(Vec::new);
        }
        let held = crate::type_arguments(self.checker, held).to_vec();
        let given = crate::type_arguments(self.checker, given).to_vec();
        // An array's one element stands for every cell of a tuple.
        Some(if listed && (held.len() == 1 || given.len() == 1) {
            held.iter()
                .flat_map(|&held| given.iter().map(move |&given| (held, given)))
                .collect()
        } else {
            held.into_iter().zip(given).collect()
        })
    }

    /// Whether the list `ty` is a `readonly` one.
    fn is_readonly(&mut self, ty: P<Type>) -> bool {
        self.checker
            .get_property_of_type_exported(ty, "push")
            .is_none()
    }

    fn is_new(&mut self, ty: P<Type>) -> bool {
        self.new_value.is_some_and(|new| {
            let new = self.checker.get_non_nullable_type(new);
            new == ty || new.flags().intersects(TypeFlags::Union) && new.types().contains(&ty)
        })
    }

    /// Whether a write or a call through `to` can give what `from` types a value that `from`
    /// excludes, where one value is held as both. The walk follows what the two share: elements,
    /// the properties the project declares, the values of an index signature, the arguments of one
    /// generic type, and the parameters and result of a function (parameters the other way round).
    /// `results` says that a function's result is not checked elsewhere.
    ///
    /// Why `readonly` does not end the walk at a property: the holder can be given to a type that
    /// writes it.
    pub(super) fn widens(&mut self, from: P<Type>, to: P<Type>, results: bool) -> bool {
        // TypeScript hands `unknown` to no holder that writes, and `any` is refused elsewhere.
        // Why before the null removal: it turns `unknown` into `{}`, which TypeScript does hand on.
        if from.flags().intersects(TypeFlags::AnyOrUnknown) {
            return false;
        }
        let from = self.checker.get_non_nullable_type(from);
        let to = self.checker.get_non_nullable_type(to);
        // Why `held` in the key: what is known of the object handed over is not known of one
        // that a member of it holds, though the two types are the same pair.
        let key = (
            from,
            to,
            self.reading,
            self.calls_only,
            self.held.is_some(),
            self.handed_out,
        );
        if from == to || !self.seen.insert(key) {
            return false;
        }
        if self.depth == SHARED_DEPTH {
            return self.unfollowed();
        }
        self.depth += 1;
        let widens = self.step(from, to, results);
        self.depth -= 1;
        widens
    }

    /// Whether a parameter of type `taken` can receive, from a value typed `given`, one that a
    /// literal type in it excludes, at any depth.
    ///
    /// Why assignability first: a union of arms takes a value that no one arm does.
    pub(super) fn receives(&mut self, taken: P<Type>, given: P<Type>) -> bool {
        if self.excludes(taken, given) {
            return true;
        }
        if self.checker.is_type_assignable_to_exported(given, taken) {
            return false;
        }
        let reading = std::mem::replace(&mut self.reading, true);
        let widens = self.widens(taken, given, true);
        self.reading = reading;
        widens
    }

    /// [`Self::receives`], and for a walk of stores whether the place `taken` can write what the
    /// type `given` of the stored value excludes. Why asked here: the value is stored through a wider
    /// view of the place, and the view can be `readonly` where the place is not, which is then no
    /// wider type for the search of upcasts. A `new` value has no other name to be read by.
    pub(super) fn receives_stored(&mut self, taken: P<Type>, given: P<Type>, new: bool) -> bool {
        self.receives(taken, given) || self.strict && !new && self.widens(given, taken, true)
    }

    /// `receives` for the argument `node`. Why by expression for a new object or array: the wider
    /// parameter it is written for widens the literals in its type, and nothing else holds it.
    pub(super) fn receives_argument(&mut self, taken: P<Type>, node: P<Node>) -> bool {
        self.argument_exclusion(taken, node).is_some()
    }

    pub(super) fn argument_exclusion(
        &mut self,
        taken: P<Type>,
        node: P<Node>,
    ) -> Option<Exclusion> {
        match node.kind() {
            Kind::ParenthesizedExpression | Kind::SatisfiesExpression => {
                if let Some(inner) = node.expression() {
                    return self.argument_exclusion(taken, inner);
                }
            }
            Kind::ConditionalExpression => {
                let choice = node.as_conditional_expression();
                return (self.receives_argument(taken, choice.when_true())
                    || self.receives_argument(taken, choice.when_false()))
                .then_some(Exclusion::Other);
            }
            Kind::BinaryExpression
                if matches!(
                    node.as_binary_expression().operator_token().kind(),
                    Kind::BarBarToken | Kind::QuestionQuestionToken
                ) =>
            {
                // The left value is taken only where it is one.
                let either = node.as_binary_expression();
                return (self.receives_value(taken, either.left(), true)
                    || self.receives_argument(taken, either.right()))
                .then_some(Exclusion::Other);
            }
            Kind::ObjectLiteralExpression | Kind::ArrayLiteralExpression => {
                let present = self.checker.get_non_nullable_type(taken);
                if present.flags().intersects(TypeFlags::Union) {
                    let mut exceeds = None;
                    for arm in present.types().to_vec() {
                        if let Some(LiteralMatch::Compared(result)) =
                            self.literal_exceeds(arm, node)
                        {
                            exceeds = Some(exceeds.unwrap_or(true) && result);
                        }
                    }
                    if let Some(result) = exceeds {
                        return result.then_some(Exclusion::Other);
                    }
                } else if let Some(answer) = self.literal_exceeds(present, node) {
                    return match answer {
                        LiteralMatch::Compared(exceeds) => exceeds.then_some(Exclusion::Other),
                        // A literal missing a required field used to have no matching arm.
                        // The whole-value fallback still decides whether the store fails.
                        LiteralMatch::MissingRequired(names) => {
                            self.receives_value(taken, node, false).then_some({
                                if self.unfollowed {
                                    Exclusion::Other
                                } else {
                                    Exclusion::MissingRequired(names)
                                }
                            })
                        }
                    };
                }
            }
            _ => {}
        }
        self.receives_value(taken, node, false)
            .then_some(Exclusion::Other)
    }

    /// [`Self::receives_argument`] for the value that the type of `node` says, `present` where
    /// `node` gives it only if it is one.
    fn receives_value(&mut self, taken: P<Type>, node: P<Node>, present: bool) -> bool {
        if present
            && matches!(
                node.kind(),
                Kind::ParenthesizedExpression
                    | Kind::ConditionalExpression
                    | Kind::BinaryExpression
                    | Kind::ObjectLiteralExpression
                    | Kind::ArrayLiteralExpression
            )
        {
            return self.receives_argument(taken, node);
        }
        // The name of a shorthand is the property's, whose type forgets the variable's.
        let mut given = match node.name() {
            Some(name) if node.kind() == Kind::ShorthandPropertyAssignment => {
                element_types::shorthand_value_type(self.checker, name)
            }
            _ => self.checker.get_type_at_location(node),
        };
        if present {
            given = self.checker.get_non_nullable_type(given);
        }
        // A value typed by a type parameter is what its instantiation gives.
        if given.flags().intersects(TypeFlags::TypeParameter) && !self.strict {
            return false;
        }
        let new = is_known(self.checker, node).then_some(given);
        let outer = std::mem::replace(&mut self.new_value, new);
        // Why also what is not assignable where the value is stored: it is no value of the place,
        // whether or not a literal type tells them apart, as a function of another result is not.
        let receives = self.receives_stored(taken, given, new.is_some())
            || self.strict
                && (adds_absent(self.checker, taken, given)
                    || !self.checker.is_type_assignable_to_exported(given, taken));
        self.new_value = outer;
        receives
    }

    /// Whether the literal `node` holds a value that `arm` excludes; `None` where its parts cannot
    /// be matched with those of `arm`.
    fn literal_exceeds(&mut self, arm: P<Type>, node: P<Node>) -> Option<LiteralMatch> {
        if node.kind() == Kind::ArrayLiteralExpression {
            if !is_listed(self.checker, arm) {
                return None;
            }
            let wide = crate::type_arguments(self.checker, arm).to_vec();
            // A tuple of another length says nothing about the elements the literal lacks.
            if tsrs_checker::is_tuple_type_exported(arm)
                && !self.has_length(arm, node.elements().len())
            {
                return None;
            }
            let mut exceeds = false;
            for (at, element) in node.elements().iter().enumerate() {
                if element.kind() == Kind::SpreadElement {
                    return None;
                }
                let taken = match wide[..] {
                    [taken] => taken,
                    _ => *wide.get(at)?,
                };
                exceeds |= self.receives_argument(taken, *element);
            }
            return Some(LiteralMatch::Compared(exceeds));
        }
        if !arm.flags().intersects(TypeFlags::Object) || is_listed(self.checker, arm) {
            return None;
        }
        self.object_exceeds(arm, node)
    }

    fn has_length(&mut self, tuple: P<Type>, length: usize) -> bool {
        self.checker
            .get_property_of_type_exported(tuple, "length")
            .map(|property| element_types::symbol_type(self.checker, property))
            .is_some_and(|held| {
                held.flags() == TypeFlags::NumberLiteral
                    && matches!(
                        held.as_literal_type().value(),
                        Some(tsrs_checker::LiteralValue::Number(value))
                            if value.0 == length as f64
                    )
            })
    }

    /// [`Self::literal_exceeds`] for an object literal, a spread one by what the type of its
    /// operand names, unless a later property replaces it.
    fn object_exceeds(&mut self, arm: P<Type>, node: P<Node>) -> Option<LiteralMatch> {
        let mut named: HashSet<String> = HashSet::default();
        let mut spread_hides = false;
        let mut exceeds = false;
        for &property in node.properties().iter().rev() {
            if property.kind() == Kind::SpreadAssignment {
                let operand = property.expression()?;
                spread_hides |= !is_known(self.checker, operand);
                let from = self.checker.get_type_at_location(operand);
                let from = self.checker.get_non_nullable_type(from);
                // Why each member of a union: it has no property that one of them lacks.
                let parts = if from.flags().intersects(TypeFlags::Union) {
                    from.types().to_vec()
                } else {
                    vec![from]
                };
                // What a spread may not copy replaces nothing.
                let mut copied: HashMap<String, usize> = HashMap::default();
                let count = parts.len();
                for part in parts {
                    for held in self.checker.get_properties_of_type_exported(part).to_vec() {
                        if named.contains(held.name()) {
                            continue;
                        }
                        let taken = self.member_taken(arm, held.name())?;
                        let given = element_types::symbol_type(self.checker, held);
                        exceeds |= self.receives_stored(taken, given, self.new_value.is_some())
                            || self.strict
                                && !self.checker.is_type_assignable_to_exported(given, taken);
                        if !held.flags().intersects(tsrs_ast::SymbolFlags::Optional) {
                            *copied.entry(held.name().to_owned()).or_default() += 1;
                        }
                    }
                }
                named.extend(
                    copied
                        .into_iter()
                        .filter(|&(_, parts)| parts == count)
                        .map(|(name, _)| name),
                );
                continue;
            }
            let value = match property.kind() {
                Kind::PropertyAssignment => property.as_property_assignment().initializer(),
                // Why a method too: nothing types an `Object.assign` source against the target.
                Kind::ShorthandPropertyAssignment | Kind::MethodDeclaration => property,
                _ => return None,
            };
            let name = property.name()?;
            if name.kind() == Kind::ComputedPropertyName {
                return None;
            }
            // What a later property replaces is never stored.
            if !named.insert(name.text().to_owned()) {
                continue;
            }
            let taken = self.member_taken(arm, name.text())?;
            exceeds |= self.receives_argument(taken, value);
        }
        let mut missing = Vec::new();
        let members = self.checker.get_properties_of_type_exported(arm).to_vec();
        for &member in &members {
            if named.contains(member.name()) {
                continue;
            }
            // An arm that requires more than the literal has is not the one it is taken as.
            if !member.flags().intersects(tsrs_ast::SymbolFlags::Optional) {
                if !self.strict || exceeds {
                    return None;
                }
                missing.push(member.name().to_owned());
            }
            // A spread can copy it from an object that its operand's type says less about.
            exceeds |= spread_hides;
        }
        if missing.is_empty() {
            return Some(LiteralMatch::Compared(exceeds));
        }
        // A spread can carry hidden properties. A narrowed read can be stale. Neither
        // gives evidence that omission alone explains the whole-value refusal.
        if exceeds
            || self.unfollowed
            || !self.only_properties(arm)
            || !members.iter().all(|member| {
                !member.declarations().is_empty()
                    && member
                        .declarations()
                        .iter()
                        .copied()
                        .all(tsrs_ast::is_property_signature_declaration)
            })
            || !crate::check::member_writes::plain_properties(node)?
                .iter()
                .all(|&(_, value)| {
                    crate::check::held_literal::written_literal(self.checker, value).is_some()
                })
        {
            return None;
        }
        Some(LiteralMatch::MissingRequired(missing))
    }

    /// The type that `arm` has for the member `name`.
    fn member_taken(&mut self, arm: P<Type>, name: &str) -> Option<P<Type>> {
        match self.checker.get_property_of_type_exported(arm, name) {
            Some(member) => Some(element_types::symbol_type(self.checker, member)),
            None => Some(
                self.checker
                    .get_index_infos_of_type_exported(arm)
                    .first()?
                    .value_type(),
            ),
        }
    }

    /// Whether a write of a value of `wide` breaks `narrow`, or what the two share does.
    pub(super) fn held_as(&mut self, narrow: P<Type>, wide: P<Type>) -> bool {
        // Why both: the walk notes what it does not follow, which refuses whatever else widens.
        self.excludes(narrow, wide) | self.widens(narrow, wide, true)
    }

    fn is_made(&mut self, from: P<Type>) -> bool {
        self.made.is_some_and(|made| {
            let made = self.checker.get_non_nullable_type(made);
            made == from
                || made.flags().intersects(TypeFlags::Union) && made.types().contains(&from)
        })
    }

    /// The answer for a shape the walk does not follow: the two may share what a write breaks.
    ///
    /// Why not where only calls count: the walk of the same site that counts everything refuses it.
    fn unfollowed(&mut self) -> bool {
        self.unfollowed = true;
        !self.calls_only
    }

    /// Whether a value typed by type parameters is held as a type whose own instantiation is not
    /// compared with theirs: `generics` compares what a parameter is given with its constraint, so
    /// nothing compares what `S extends T` is given with what `T` is given at the same call, nor
    /// what a `Required<S>` or an `S & T` is with what `T` is.
    fn leaves_a_parameter(&mut self, from: P<Type>, to: P<Type>) -> bool {
        // Why not a mapped type: over a parameter it names no member yet.
        if is_primitive(from) || !is_mapped(to) && self.writes_nothing(to) {
            return false;
        }
        if from.flags().intersects(TypeFlags::Union) {
            return from
                .types()
                .to_vec()
                .into_iter()
                .any(|from| from != to && self.leaves_a_parameter(from, to));
        }
        if self.is_of_library_parameters(from) {
            return false;
        }
        let parts = if from.flags().intersects(TypeFlags::Intersection) {
            from.types().to_vec()
        } else {
            vec![from]
        };
        if parts.iter().any(|&part| self.extends_another(part)) {
            return true;
        }
        if !is_generic(to)
            || self.checker.get_non_nullable_type(from) == self.checker.get_non_nullable_type(to)
        {
            return false;
        }
        // Why `{}` apart: `T & {}` is a `T` that is not absent.
        let written: Vec<P<Type>> = parts
            .into_iter()
            // Why not a mapped type: over a parameter it names no member yet.
            .filter(|&part| is_mapped(part) || !self.writes_nothing(part))
            .collect();
        match written[..] {
            // Why a parameter on its own passes: one that extends no other reaches another only
            // as an arm of a union, where `T | U` takes a `T`.
            [part] if part.flags().intersects(TypeFlags::TypeParameter) => false,
            // `Required<S>` is what `S` is given, `Awaited<T>` what `T` is.
            [part] => parameters_of(self.checker, self.declared, part).is_none_or(|parameters| {
                parameters.len() > 1
                    || parameters
                        .into_iter()
                        .any(|parameter| self.extends_another(parameter))
            }),
            _ => written.into_iter().any(|part| {
                parameters_of(self.checker, self.declared, part)
                    .is_none_or(|parameters| !parameters.is_empty())
            }),
        }
    }

    /// Whether `ty` is made of the library's own parameters alone. The program can name none, so no
    /// value of it has one for its type. They meet where two copies of a library signature are
    /// compared, as of `filter` on two arrays, and one call gives both copies the same type.
    fn is_of_library_parameters(&mut self, ty: P<Type>) -> bool {
        parameters_of(self.checker, self.declared, ty).is_some_and(|parameters| {
            !parameters.is_empty()
                && parameters
                    .into_iter()
                    .all(|parameter| self.is_library_parameter(parameter))
        })
    }

    /// Whether `ty` is a type parameter that the library declares.
    fn is_library_parameter(&self, ty: P<Type>) -> bool {
        ty.flags().intersects(TypeFlags::TypeParameter) && is_library_type(self.declared, ty)
    }

    /// Whether the constraint written for the type parameter `ty` names another one. Why the
    /// written one: the checker answers the base constraint, which has lost the name.
    fn extends_another(&mut self, ty: P<Type>) -> bool {
        if !ty.flags().intersects(TypeFlags::TypeParameter) {
            return false;
        }
        let Some(own) = ty.symbol() else {
            return false;
        };
        let mut nodes = Vec::new();
        for &declaration in own.declarations() {
            // The `this` type has the class for its symbol, and no constraint that is written.
            if declaration.kind() == Kind::TypeParameter
                && let Some(constraint) = declaration.as_type_parameter_declaration().constraint()
            {
                crate::check::collect_nodes(constraint, &mut nodes);
            }
        }
        nodes.into_iter().any(|node| {
            node.kind() == Kind::Identifier
                && self.checker.symbol_at(node).is_some_and(|symbol| {
                    symbol != own
                        && symbol
                            .flags()
                            .intersects(tsrs_ast::SymbolFlags::TypeParameter)
                })
        })
    }

    /// Why a shape is refused unless it is named here as followed or as sharing nothing: one that
    /// falls through unnoticed admits a wrong result.
    fn step(&mut self, from: P<Type>, to: P<Type>, results: bool) -> bool {
        // Why before the next: a mapped type over a parameter names no member yet.
        if self.leaves_a_parameter(from, to) {
            return self.unfollowed();
        }
        // A primitive is copied.
        if from.flags().intersects(TypeFlags::Never) || is_primitive(from) {
            return false;
        }
        // No object is one: the flow finds what holds the value by name, which can be another's.
        // Why not `void`: a function that answers an object is one that answers it.
        if is_primitive(to) && !may_hold(to, TypeFlags::Void) {
            return false;
        }
        let mistaken = self.is_mistaken(from);
        mistaken | self.shares(from, to, results)
    }

    /// Whether a test in the program can take an object of type `from` for one of a type that can
    /// write what `from` excludes. Why asked wherever an object is handed on: the holder tested can
    /// be any that it reaches from here.
    fn is_mistaken(&mut self, from: P<Type>) -> bool {
        // Why not where a parameter reads what it is given: that asks what is there, not what
        // could be written.
        if self.reading
            || !from
                .flags()
                .intersects(TypeFlags::Object | TypeFlags::Intersection)
        {
            return false;
        }
        let taken = mistaken::mistaken_for(self.checker, &self.declared.tests, from);
        taken
            .into_iter()
            .fold(false, |widens, arm| widens | self.widens(from, arm, true))
    }

    /// [`Self::step`] for what the two types themselves share.
    fn shares(&mut self, from: P<Type>, to: P<Type>, results: bool) -> bool {
        // A holder that names no member writes none, until a test gives it a type that does.
        if self.writes_nothing(to) {
            // A guard can expose a shared array at any depth through a library `any[]`.
            let any = to.flags().intersects(TypeFlags::Any)
                && !(self.strict && is_listed(self.checker, from));
            // Why the bases alone where calls count: no follow of a value reaches the argument
            // of a call, and `instanceof` alone gives a member it can call with its own types.
            return if self.calls_only {
                !any && self.narrows_back(from)
            } else {
                // Why fewer for `any`: only the library names it, mostly for what it only reads.
                self.holds_breakable(from, !any)
            };
        }
        if from.flags().intersects(TypeFlags::Union) {
            return from
                .types()
                .to_vec()
                .into_iter()
                // Why all of them, here and below: see [`Self::held_as`].
                .fold(false, |widens, from| {
                    widens | self.widens(from, to, results)
                });
        }
        // A value of a type parameter, or of a type made of one, is one of its constraint.
        if from.flags().intersects(TypeFlags::Instantiable) {
            return match self.checker.get_base_constraint_of_type_exported(from) {
                Some(constraint) if constraint != from => self.widens(constraint, to, results),
                _ => self.unfollowed(),
            };
        }
        // Each instantiation is judged where it is made (`generics`).
        if to.flags().intersects(TypeFlags::TypeParameter) {
            return match self.checker.get_base_constraint_of_type_exported(to) {
                Some(to) => self.widens(from, to, results),
                None => self.strict && self.excludes(from, to),
            };
        }
        // Why its parts too: without `null`, a `V[Q]` is `V[Q] & {}`, which names no member either.
        let of_parameters = |ty: P<Type>| {
            ty.flags().intersects(TypeFlags::Instantiable)
                && !ty.flags().intersects(TypeFlags::TypeParameter)
        };
        if of_parameters(to)
            || to.flags().intersects(TypeFlags::Intersection)
                && to.types().iter().any(|&part| of_parameters(part))
                && !self.is_of_library_parameters(to)
        {
            return self.unfollowed();
        }
        if to.flags().intersects(TypeFlags::Union) {
            let members = to.types().to_vec();
            let fits = match union_arms(self.checker, from, to, &members) {
                UnionArms::Alone(fits) => fits,
                // What is read can come from any arm, also where the narrow type fits none.
                UnionArms::Whole | UnionArms::Nowhere if self.reading => members,
                // `from` is then the wider holder: what it may still write, no one arm admits.
                UnionArms::Whole if self.nothing_writes(from, &members) => return false,
                UnionArms::Whole => return self.unfollowed(),
                UnionArms::Nowhere => return false,
            };
            // Why every arm: `'a'[] | string[]` fits both ways, and the holder writes as the wider one.
            return fits
                .into_iter()
                .fold(false, |widens, to| widens | self.widens(from, to, results));
        }
        // From here what is compared is what `from` holds or answers, which are other objects.
        let object = self.held.take();
        if is_listed(self.checker, to) {
            let widens = self.widens_elements(from, to);
            self.held = object;
            return widens;
        }
        let mut widens = self.iterates_wider(from, to);
        let handed = self.hands_out(from, to);
        let handed = std::mem::replace(&mut self.handed_out, handed);
        for kind in [SignatureKind::Call, SignatureKind::Construct] {
            let targets = self
                .checker
                .get_signatures_of_type_exported(to, kind)
                .to_vec();
            let Some(&first) = targets.first() else {
                continue;
            };
            let sources = self.checker.get_signatures_of_type_exported(from, kind);
            // TypeScript hands no value without a signature to a holder that calls it.
            let Some(&source) = sources.first() else {
                continue;
            };
            let targets = if self.calls_only {
                targets
            } else {
                vec![first]
            };
            for target in targets {
                widens |= self.widens_signature(source, target, results);
            }
        }
        let made = self.made.take();
        widens |= self.widens_arguments(from, to) | self.widens_indexed(from, to);
        self.made = made;
        self.held = object;
        widens |= self.widens_properties(from, to);
        self.handed_out = handed;
        widens
    }

    /// Whether what the library's `to` names of the library's `from` is only what iterating it
    /// gives out: each result of `next` is a new object. Why the library's `from` alone: an
    /// iterator of the project can answer one result twice, and is judged where it is first given to
    /// a library type.
    fn hands_out(&mut self, from: P<Type>, to: P<Type>) -> bool {
        self.is_of_library(from)
            && self.is_of_library(to)
            && (self.handed_out || handed_out(self.checker, to).is_some())
    }

    fn is_of_library(&self, ty: P<Type>) -> bool {
        ty.symbol().is_some_and(|symbol| {
            symbol
                .declarations()
                .iter()
                .all(|declaration| !self.declared.contains(declaration))
        })
    }

    /// What is known of the handed object, where `from` is its type and it is unshared.
    fn facts(&mut self, from: P<Type>) -> Option<&Facts> {
        let held = self.checker.get_non_nullable_type(self.held?);
        // The walk of a generic copy compares the constraint in place of its type parameter.
        let own = self.checker.get_base_constraint_of_type_exported(held);
        let own = own.unwrap_or(held);
        if ![held, own].contains(&from)
            && !(own.flags().intersects(TypeFlags::Union) && own.types().contains(&from))
        {
            return None;
        }
        let handed = self.handed.as_mut()?;
        let checker = &mut *self.checker;
        handed
            .facts
            .get_or_insert_with(|| handed.unshared.of(checker, handed.nodes, handed.node))
            .as_ref()
    }

    /// Whether the handed object, typed `from`, stays what it is under the union of `members`: no
    /// holder writes it, and an arm names no member of it that its own type does not.
    fn nothing_writes(&mut self, from: P<Type>, members: &[P<Type>]) -> bool {
        if !self.facts(from).is_some_and(Facts::never_written) {
            return false;
        }
        members.iter().all(|&arm| {
            let properties = self.checker.get_properties_of_type_exported(arm).to_vec();
            properties.into_iter().all(|property| {
                self.checker
                    .get_property_of_type_exported(from, property.name())
                    .is_some()
                    || self.never_has(from, property.name())
            })
        })
    }

    /// Whether the handed object, typed `from`, never has a member `name`, through any holder.
    fn never_has(&mut self, from: P<Type>, name: &str) -> bool {
        if self.facts(from).is_none() {
            return false;
        }
        let facts = self
            .handed
            .as_ref()
            .and_then(|handed| handed.facts.as_ref());
        facts
            .and_then(Option::as_ref)
            .is_some_and(|facts| facts.never_has(self.checker, name))
    }

    /// The actual optional primitive member is initially absent and every
    /// store into it fits each holder that names it. This is the same complete
    /// allocation receipt as the absent-member question above.
    fn accepts_new_member(&mut self, from: P<Type>, name: &str, given: P<Type>) -> bool {
        let Some(literal) = self
            .facts(from)
            .and_then(Facts::single_stores)
            .map(|(literal, _)| literal)
        else {
            return false;
        };
        let Some(handed) = self.handed.as_mut() else {
            return false;
        };
        handed
            .unshared
            .accepts_new_member(self.checker, handed.nodes, literal, name, given)
    }

    /// Whether `from` breaks as a class or interface it stands on. Why asked of every holder: a
    /// type that does not name a member says nothing about it, and `instanceof` gives the holder
    /// back a base of `from` that names it.
    fn narrows_back(&mut self, from: P<Type>) -> bool {
        let from = self.constrained(from);
        let arms = if from.flags().intersects(TypeFlags::Union) {
            from.types().to_vec()
        } else {
            vec![from]
        };
        arms.into_iter()
            .fold(false, |wider, arm| wider | self.a_base_is_wider(arm))
    }

    /// Whether `from` holds, under a member that `constraint` does not name, what a write after a
    /// test can break: `in` names any member of a `S extends J`.
    pub(super) fn omits_breakable(&mut self, from: P<Type>, constraint: P<Type>) -> bool {
        let from = self.constrained(from);
        let arms = if from.flags().intersects(TypeFlags::Union) {
            from.types().to_vec()
        } else {
            vec![from]
        };
        arms.into_iter().any(|arm| {
            let arm = self.constrained(arm);
            if is_primitive(arm) {
                return false;
            }
            if is_listed(self.checker, arm) {
                return !is_listed(self.checker, constraint) && self.breakable(arm);
            }
            self.checker
                .get_properties_of_type_exported(arm)
                .to_vec()
                .into_iter()
                .any(|property| self.omitted_breakable_member(property, constraint))
        })
    }

    fn omitted_breakable_member(&mut self, property: P<tsrs_ast::Symbol>, view: P<Type>) -> bool {
        if self.is_host_member(property)
            || self
                .checker
                .get_property_of_type_exported(view, property.name())
                .is_some()
        {
            return false;
        }
        let held = element_types::symbol_type(self.checker, property);
        has_literal(held)
            || self.is_written_wider(Some(property.name()), held)
            || self.breakable(held)
    }

    /// Whether the program writes a member of this name, or an element for `None`, through a type
    /// that takes what `held` excludes, as a test makes one.
    fn is_written_wider(&mut self, name: Option<&str>, held: P<Type>) -> bool {
        let Some(written) = self.declared.written.as_ref() else {
            return true;
        };
        let Some(name) = name else {
            // Why only a type that takes all of `held`: a write through an array of another type
            // reaches this one only where a test mistakes the object, which `is_mistaken` answers.
            return written.elements().any(|place| {
                self.takes_more(place, held)
                    && self.checker.is_type_assignable_to_exported(held, place)
            });
        };
        // Why any other type here: `in` narrows a union to the arm that names the member, which
        // need not be the one the value has.
        written
            .places(name)
            .is_none_or(|mut places| places.any(|place| self.takes_more(place, held)))
    }

    /// Whether `place` takes a value that `held` excludes. `any` is assignable to every type, and
    /// takes everything.
    fn takes_more(&mut self, place: P<Type>, held: P<Type>) -> bool {
        place.flags().intersects(TypeFlags::Any)
            || !self.checker.is_type_assignable_to_exported(place, held)
    }

    fn a_base_is_wider(&mut self, arm: P<Type>) -> bool {
        let arm = self.constrained(arm);
        // Why not a class's static side: the bases it lists are those of its instances.
        // Why members alone: the walk of a base would nest one level for each base again.
        !arm.object_flags().intersects(ObjectFlags::Anonymous)
            && inheritance::with_bases(self.checker, arm)
                .into_iter()
                .fold(false, |wider, base| {
                    wider | (base != arm && self.names_wider(arm, base))
                })
    }

    /// The constraint of a type parameter or of `this`, and `ty` where it has none.
    fn constrained(&mut self, ty: P<Type>) -> P<Type> {
        if ty.flags().intersects(TypeFlags::Instantiable) {
            self.checker
                .get_base_constraint_of_type_exported(ty)
                .unwrap_or(ty)
        } else {
            ty
        }
    }

    /// Whether the host's library alone declares `property`, whose types say what a member takes
    /// for the host's own sake.
    fn is_host_member(&self, property: P<tsrs_ast::Symbol>) -> bool {
        let declarations = property.declarations();
        !declarations.is_empty()
            && declarations
                .iter()
                .all(|declaration| !self.declared.contains(declaration))
    }

    /// Whether `property` is one that the host's library alone declares, `readonly`.
    fn is_fixed_by_host(&self, property: P<tsrs_ast::Symbol>) -> bool {
        self.is_host_member(property)
            && property.declarations().iter().all(|&declaration| {
                tsrs_ast::has_syntactic_modifier(declaration, tsrs_ast::ModifierFlags::Readonly)
            })
    }

    fn parameters_of_calls(&mut self, ty: P<Type>) -> Vec<P<Type>> {
        let signatures = self
            .checker
            .get_signatures_of_type_exported(ty, SignatureKind::Call)
            .to_vec();
        let mut taken = Vec::new();
        for signature in signatures {
            for at in 0..crate::check::signature_positions::count(self.checker, signature) {
                taken.push(self.checker.get_type_at_position_exported(signature, at));
            }
        }
        taken
    }

    /// Whether `ty` holds, at any depth, what a write through a wider type can break: a literal type,
    /// a tuple's length, or a place that the program writes as a wider one. A literal that is the value
    /// itself is copied.
    pub(super) fn breakable(&mut self, ty: P<Type>) -> bool {
        self.holds_breakable(ty, true)
    }

    /// [`Self::breakable`]; without `literals`, a literal type counts only where the program writes
    /// its place as a wider one.
    fn holds_breakable(&mut self, ty: P<Type>, literals: bool) -> bool {
        // Each type with whether another value holds it.
        let mut pending = vec![(ty, false)];
        let mut met = HashSet::default();
        while let Some((ty, held)) = pending.pop() {
            let ty = self.checker.get_non_nullable_type(ty);
            let ty = self.constrained(ty);
            if literals && held && has_literal(ty) || limits_length(ty) {
                return true;
            }
            if !met.insert((ty, held)) || is_copied(ty) {
                continue;
            }
            if met.len() > HIDDEN_PAIRS {
                return true;
            }
            if ty
                .flags()
                .intersects(TypeFlags::Union | TypeFlags::Intersection)
            {
                pending.extend(ty.types().iter().map(|&part| (part, held)));
                continue;
            }
            if is_reference(ty) {
                let arguments = crate::type_arguments(self.checker, ty).to_vec();
                if arguments
                    .iter()
                    .any(|&held| self.is_written_wider(None, held))
                {
                    return true;
                }
                pending.extend(arguments.into_iter().map(|held| (held, true)));
            }
            if is_listed(self.checker, ty) {
                continue;
            }
            let indexed: Vec<_> = self
                .checker
                .get_index_infos_of_type_exported(ty)
                .iter()
                .map(|info| info.value_type())
                .collect();
            if indexed
                .iter()
                .any(|&held| self.is_written_wider(None, held))
            {
                return true;
            }
            pending.extend(indexed.into_iter().map(|held| (held, true)));
            for property in self.checker.get_properties_of_type_exported(ty).to_vec() {
                if self.is_host_member(property) {
                    continue;
                }
                let held = element_types::symbol_type(self.checker, property);
                if self.is_written_wider(Some(property.name()), held) {
                    return true;
                }
                pending.push((held, true));
            }
            let taken = self.parameters_of_calls(ty);
            pending.extend(taken.into_iter().map(|taken| (taken, true)));
            let calls = self
                .checker
                .get_signatures_of_type_exported(ty, SignatureKind::Call)
                .to_vec();
            for signature in calls {
                let answered = self
                    .checker
                    .get_return_type_of_signature_exported(signature);
                pending.push((answered, true));
            }
        }
        false
    }

    /// Whether a holder of type `to` can reach no member to write or call: a primitive,
    /// `unknown`, `object` or `{}`.
    pub(super) fn writes_nothing(&mut self, to: P<Type>) -> bool {
        if is_primitive(to) || to.flags().intersects(TypeFlags::AnyOrUnknown) {
            return true;
        }
        if to.flags().intersects(TypeFlags::NonPrimitive) {
            return true;
        }
        to.flags().intersects(TypeFlags::Object)
            && !is_listed(self.checker, to)
            && self.checker.get_properties_of_type_exported(to).is_empty()
            && self.only_properties(to)
    }

    fn only_properties(&mut self, to: P<Type>) -> bool {
        self.checker.get_index_infos_of_type_exported(to).is_empty()
            && [SignatureKind::Call, SignatureKind::Construct]
                .into_iter()
                .all(|kind| {
                    self.checker
                        .get_signatures_of_type_exported(to, kind)
                        .is_empty()
                })
    }

    /// Whether `to` is the library's `Iterable` and iterating `from` can answer what breaks as its
    /// element. Why apart: its members only read, and what takes it keeps the elements it reads,
    /// as `new Set(list)` does. Why `widens` alone: a primitive is copied.
    fn iterates_wider(&mut self, from: P<Type>, to: P<Type>) -> bool {
        let iterable =
            self.checker
                .get_global_symbol_exported("Iterable", tsrs_ast::SymbolFlags::Type, None);
        if iterable.is_none() || to.symbol() != iterable || !is_reference(to) || !is_reference(from)
        {
            return false;
        }
        let narrow = crate::type_arguments(self.checker, from).to_vec();
        let Some(&wide) = crate::type_arguments(self.checker, to).first() else {
            return false;
        };
        // A `Map` or `ReadonlyMap` answers pairs of its key and its value.
        if maps::is_map(self.checker, from) && tsrs_checker::is_tuple_type_exported(wide) {
            let pair = crate::type_arguments(self.checker, wide).to_vec();
            return narrow
                .into_iter()
                .zip(pair)
                .fold(false, |widens, (narrow, wide)| {
                    widens | self.widens(narrow, wide, true)
                });
        }
        narrow
            .first()
            .is_some_and(|&narrow| self.widens(narrow, wide, true))
    }

    fn widens_elements(&mut self, from: P<Type>, to: P<Type>) -> bool {
        // Why the number index otherwise: `interface L extends Array<'a'>` holds elements as an
        // array does, and a type with no number index is no array.
        let narrow = if is_listed(self.checker, from) {
            crate::type_arguments(self.checker, from).to_vec()
        } else {
            self.checker
                .get_index_infos_of_type_exported(from)
                .iter()
                .filter(|info| info.key_type().flags().intersects(TypeFlags::Number))
                .map(|info| info.value_type())
                .collect()
        };
        let wide = crate::type_arguments(self.checker, to).to_vec();
        let mutable = self.reading || !self.is_readonly(to);
        let pairs: Vec<_> = match wide[..] {
            [wide] => narrow.into_iter().map(|narrow| (narrow, wide)).collect(),
            _ => narrow.into_iter().zip(wide).collect(),
        };
        // A tuple held as what can be shortened, or can take an absent cell, loses what its type
        // says without any literal type in it.
        let breaks = mutable
            && !self.calls_only
            && limits_length(from)
            && (!keeps_length(from, to)
                || pairs
                    .iter()
                    .any(|&(narrow, wide)| adds_absent(self.checker, narrow, wide)));
        pairs.into_iter().fold(breaks, |widens, (narrow, wide)| {
            widens
                | (mutable && (self.excludes(narrow, wide) || self.stores_absent(narrow, wide)))
                | self.widens(narrow, wide, true)
        })
    }

    fn widens_signature(
        &mut self,
        source: P<tsrs_checker::Signature>,
        target: P<tsrs_checker::Signature>,
        results: bool,
    ) -> bool {
        // Why not a library signature: it has no body that writes an argument, and what one of its
        // containers is handed is followed as a write of the container.
        if self.calls_only
            && source
                .declaration()
                .is_some_and(|declaration| !self.declared.contains(&declaration))
        {
            return false;
        }
        let mut widens = !self.calls_only && self.drops_parameter(source, target);
        let generic = !source.type_parameters().is_empty();
        // Why canonical: a method of an instantiated generic has type parameters of its own, so
        // `then<R>` answers a Promise of new types at every step and the walk never ends.
        let source = self.checker.get_canonical_signature(source);
        let target = self.checker.get_canonical_signature(target);
        let handed = std::mem::replace(&mut self.handed_out, false);
        for at in 0..crate::check::signature_positions::filled(self.checker, source, target) {
            let given = self.checker.get_type_at_position_exported(target, at);
            let taken = self.checker.get_type_at_position_exported(source, at);
            if self.calls_only {
                if self.writes_argument(given, taken) {
                    self.passed.push(given);
                }
                continue;
            }
            // Why the call too: a library method's parameters are compared both ways round.
            // Why an absent argument only where a value is followed: see [`adds_absent`].
            widens |= (!generic
                && (self.receives(taken, given)
                    || self.strict && self.stores_absent(taken, given)))
                | self.widens(given, taken, true);
        }
        self.handed_out = handed;
        // Why no follow: nothing looks for what a body does with its `this` parameter.
        if !self.calls_only
            && let Some(taken) = source.this_parameter()
        {
            let taken = element_types::symbol_type(self.checker, taken);
            let wider = match target.this_parameter() {
                Some(given) => {
                    let given = element_types::symbol_type(self.checker, given);
                    self.receives(taken, given) | self.widens(given, taken, true)
                }
                // A caller that sees no such parameter calls it on any object.
                None => !is_primitive(taken) && !self.writes_nothing(taken),
            };
            if wider {
                return self.unfollowed();
            }
        }
        if !results {
            return widens;
        }
        let answered = self.checker.get_return_type_of_signature_exported(source);
        let expected = self.checker.get_return_type_of_signature_exported(target);
        widens | self.widens(answered, expected, true)
    }

    /// Whether an assignment through a member typed `wide` calls a setter of `from` whose parameter
    /// can write it what that type excludes.
    fn setter_wider(&mut self, from: P<Type>, name: &str, wide: P<Type>) -> bool {
        let Some(member) = self.checker.get_property_of_type_exported(from, name) else {
            return false;
        };
        let mut wider = false;
        for &declaration in member.declarations().iter() {
            if declaration.kind() != Kind::SetAccessor || !self.declared.contains(&declaration) {
                continue;
            }
            let Some(&parameter) = declaration.parameters().first() else {
                continue;
            };
            let taken = self.checker.get_type_at_location(parameter);
            wider |= self.writes_argument(wide, taken);
        }
        wider
    }

    /// Whether a parameter typed `taken` can write an argument what its type `given` excludes.
    fn writes_argument(&mut self, given: P<Type>, taken: P<Type>) -> bool {
        let calls_only = std::mem::replace(&mut self.calls_only, false);
        // Why a memo of its own: a pair met again answers `false`, and an argument that writes
        // through a pair that an earlier one wrote through must be passed on too.
        let seen = std::mem::take(&mut self.seen);
        let writes = self.widens(given, taken, true);
        self.seen = seen;
        self.calls_only = calls_only;
        writes || self.widens(given, taken, true)
    }

    /// Whether the overload signature `seen`, which is all that a caller sees, types an argument
    /// or the result so that `body` can break it, or be given what its own types exclude. Why no
    /// follow: a caller's argument is not one the body's writes are followed back to.
    pub(super) fn overload_breaks(
        &mut self,
        body: P<tsrs_checker::Signature>,
        seen: P<tsrs_checker::Signature>,
    ) -> bool {
        for at in 0..crate::check::signature_positions::shared(self.checker, body, seen) {
            let given = self.checker.get_type_at_position_exported(seen, at);
            let taken = self.checker.get_type_at_position_exported(body, at);
            if (body.type_parameters().is_empty() && self.receives(taken, given))
                || self.widens(given, taken, true)
            {
                return true;
            }
        }
        let answered = self.checker.get_return_type_of_signature_exported(body);
        let expected = self.checker.get_return_type_of_signature_exported(seen);
        let generic = !body.type_parameters().is_empty();
        // Why the arguments of a result that is pulled from, not its members: what it yields and
        // returns goes to the caller, and only what `next` is given comes back.
        if let (Some(held), Some(told)) = (
            handed_out(self.checker, answered),
            handed_out(self.checker, expected),
        ) {
            return held
                .into_iter()
                .zip(told)
                .enumerate()
                .any(|(at, (held, told))| {
                    let (from, to) = if at == 2 { (told, held) } else { (held, told) };
                    // Why the returned one both ways: `return(value)` gives it back too.
                    (!generic && self.receives(to, from))
                        || self.widens(from, to, true)
                        || at == 1 && (self.receives(from, to) || self.widens(to, from, true))
                });
        }
        (!generic && self.receives(expected, answered)) || self.widens(answered, expected, true)
    }

    /// Whether `target` leaves out a parameter of `source` whose type takes less than the
    /// primitive it is stored as. A function type with more parameters can take `target`'s place
    /// later, and passes that parameter whatever it likes.
    fn drops_parameter(
        &mut self,
        source: P<tsrs_checker::Signature>,
        target: P<tsrs_checker::Signature>,
    ) -> bool {
        if !source.type_parameters().is_empty()
            || self.checker.has_effective_rest_parameter_exported(target)
        {
            return false;
        }
        let kept = crate::check::signature_positions::count(self.checker, target);
        (kept..crate::check::signature_positions::count(self.checker, source)).any(|at| {
            let taken = self.checker.get_type_at_position_exported(source, at);
            !takes_all_it_stores(self.checker.get_non_nullable_type(taken))
        })
    }

    /// The arguments of one generic type. Why only references: an instance of a generic alias or a
    /// mapped type has no type arguments to read, and its properties say what it holds.
    fn widens_arguments(&mut self, from: P<Type>, to: P<Type>) -> bool {
        let referenced = |ty: P<Type>| {
            ty.flags().intersects(TypeFlags::Object)
                && ty.object_flags().intersects(ObjectFlags::Reference)
        };
        if !referenced(from) || !referenced(to) || from.symbol() != to.symbol() {
            return false;
        }
        let narrow = crate::type_arguments(self.checker, from).to_vec();
        let wide = crate::type_arguments(self.checker, to).to_vec();
        // Why the library's alone: what a project's class holds, its properties say.
        let library = self.is_of_library(from);
        let symbol = from.symbol();
        narrow
            .into_iter()
            .zip(wide)
            .enumerate()
            .fold(false, |widens, (at, (narrow, wide))| {
                let excludes = library && self.argument_excludes(symbol, at, narrow, wide);
                // What is given out can itself be written.
                let handed = std::mem::replace(&mut self.handed_out, false);
                let within = self.widens(narrow, wide, true);
                self.handed_out = handed;
                widens | excludes | within
            })
    }

    /// Whether a holder of the library type `symbol` can take, or for a value of the program give
    /// out, at its type parameter `at` a `wide` that `narrow` excludes.
    fn argument_excludes(
        &mut self,
        symbol: Option<P<tsrs_ast::Symbol>>,
        at: usize,
        narrow: P<Type>,
        wide: P<Type>,
    ) -> bool {
        let stored = symbol.is_some_and(|symbol| written_at(symbol, at, false));
        if !stored && !self.reading {
            let exact = self.names_own_values(narrow);
            if !symbol.is_some_and(|symbol| written_at(symbol, at, exact)) {
                return false;
            }
        }
        let outer = self.handed_out;
        self.handed_out |= !stored;
        let excludes = self.excludes(narrow, wide);
        self.handed_out = outer;
        excludes
    }

    /// Why a key `from` does not name is no write here: an object with a string index has no
    /// representation, so only the library's readers take a record as one.
    fn widens_indexed(&mut self, from: P<Type>, to: P<Type>) -> bool {
        let targets = self.checker.get_index_infos_of_type_exported(to);
        if targets.is_empty() {
            return false;
        }
        let sources = self.checker.get_index_infos_of_type_exported(from);
        let named: Vec<_> = self
            .checker
            .get_properties_of_type_exported(from)
            .to_vec()
            .into_iter()
            .map(|property| (property, element_types::symbol_type(self.checker, property)))
            .collect();
        // A `delete` by a key removes a member that `from` requires. Why through a `readonly` index
        // too: a holder can be given it as one that is not. Why not the library's own members,
        // `readonly` views and arguments: an array has the first from its prototype, hands the
        // second out to methods that only read, and no library function deletes from the third.
        let deletes = !self.calls_only
            && !is_library_argument(self.declared, to)
            && !(is_reference(to)
                && is_library_type(self.declared, to)
                && targets.iter().all(|to| to.is_readonly()))
            && named
                .iter()
                .any(|&(property, held)| !self.is_host_member(property) && !takes_removal(held));
        let held: Vec<_> = if sources.is_empty() {
            named.into_iter().map(|(_, held)| held).collect()
        } else {
            sources.iter().map(|source| source.value_type()).collect()
        };
        targets.iter().fold(deletes, |found, target| {
            let wide = target.value_type();
            held.iter().fold(found, |found, &held| {
                found | self.stores_absent(held, wide) | self.held_as(held, wide)
            })
        })
    }

    /// Whether a view that names `property` can give it to a value typed `from`, which does not:
    /// the object may come from a type that holds the member as something narrower.
    fn adds_member(&mut self, from: P<Type>, property: P<tsrs_ast::Symbol>) -> bool {
        // A required member is one `from` has, if only as every object or function does.
        if !property.flags().intersects(tsrs_ast::SymbolFlags::Optional)
            || self.is_of_library_parameters(from)
        {
            return false;
        }
        let wide = element_types::symbol_type(self.checker, property);
        // Why `reading`: what a parameter is given may name more than the parameter reads.
        if self.reading
            || self
                .checker
                .get_non_nullable_type(wide)
                .flags()
                .intersects(TypeFlags::Never)
        {
            return false;
        }
        let indexed: Vec<_> = self
            .checker
            .get_index_infos_of_type_exported(from)
            .iter()
            .map(|info| info.value_type())
            .collect();
        if indexed.is_empty() {
            return !self.is_made(from)
                && !self.never_has(from, property.name())
                && !self.accepts_new_member(from, property.name(), wide)
                && self.unfollowed();
        }
        indexed.into_iter().fold(false, |found, held| {
            found | self.stores_absent(held, wide) | self.held_as(held, wide)
        })
    }

    /// Why what `to` leaves out too: a test, as `in` or `Array.isArray`, gives the holder back a
    /// member that `to` does not name. The follow then finds whether one writes it.
    pub(super) fn widens_properties(&mut self, from: P<Type>, to: P<Type>) -> bool {
        self.names_wider(from, to)
            | self.narrows_back(from)
            | (!self.calls_only && self.omits_breakable(from, to))
    }

    /// Whether another program that is handed a reference to the value typed `from` as `to` can break
    /// it, or that is not known. A reference crosses by a type that names a method, or by a
    /// behaviour's own, and what the other program can do with it is call the methods named there.
    ///
    /// Why not what `to` leaves out, as [`Self::widens_properties`] asks: a test there can type the
    /// reference as one that names more, but no other program stores in a member of the object.
    pub(super) fn reference_breaks(&mut self, from: P<Type>, to: P<Type>) -> bool {
        let from = self.checker.get_non_nullable_type(from);
        let from = self.constrained(from);
        let to = self.checker.get_non_nullable_type(to);
        let single = |ty: P<Type>| {
            ty.flags().intersects(TypeFlags::Object)
                && !ty
                    .flags()
                    .intersects(TypeFlags::Union | TypeFlags::Instantiable)
        };
        if !single(from) || !single(to) || !self.crosses_as_reference(to) {
            return true;
        }
        from != to && self.names_wider(from, to) | self.narrows_back(from) | self.unfollowed
    }

    /// Whether an object given to another program as `ty` is one that both then hold, not a copy.
    fn crosses_as_reference(&mut self, ty: P<Type>) -> bool {
        if crate::check::called_body::is_handle_type(self.checker, ty) {
            return true;
        }
        self.checker
            .get_properties_of_type_exported(ty)
            .iter()
            .any(|property| {
                let declarations = property.declarations();
                !declarations.is_empty()
                    && declarations.iter().all(|&declaration| {
                        self.declared.contains(&declaration)
                            && crate::check::owner_references::public_method(declaration)
                    })
            })
    }

    /// Whether a member that `to` names breaks what `from` types it. It says nothing of the rest.
    fn names_wider(&mut self, from: P<Type>, to: P<Type>) -> bool {
        self.checker
            .get_properties_of_type_exported(to)
            .iter()
            .fold(false, |found, property| {
                let declarations = property.declarations();
                // Why not a host class: its stubs say what a member takes for the host's own
                // sake, and a native array is passed to them as an array of anything. A view
                // of the default library is an interface.
                if !declarations.is_empty()
                    && declarations.iter().all(|declaration| {
                        !self.declared.contains(declaration)
                            && declaration
                                .parent()
                                .is_some_and(|owner| owner.kind() == Kind::ClassDeclaration)
                    })
                {
                    return found;
                }
                let Some(held) = self
                    .checker
                    .get_property_of_type_exported(from, property.name())
                else {
                    return found | self.adds_member(from, *property);
                };
                let held = element_types::symbol_type(self.checker, held);
                let wide = element_types::symbol_type(self.checker, *property);
                // What a new object holds is not new, though it can have the object's type.
                let made = self.made.take();
                let object = self.held.take();
                // A method, or what the library alone declares `readonly`, is replaced by no
                // write; what widens is what it takes or holds.
                let kept = is_method(*property) || self.is_fixed_by_host(*property);
                let set = self.calls_only && self.setter_wider(from, property.name(), wide);
                let widens = if kept {
                    self.widens(held, wide, true)
                } else {
                    self.stores_absent(held, wide) | self.held_as(held, wide)
                };
                self.made = made;
                self.held = object;
                found | set | widens
            })
    }
}

fn is_method(property: P<tsrs_ast::Symbol>) -> bool {
    property.declarations().iter().any(|declaration| {
        matches!(
            declaration.kind(),
            Kind::MethodDeclaration | Kind::MethodSignature
        )
    })
}

pub(super) fn is_listed(checker: &mut Checker, ty: P<Type>) -> bool {
    checker.is_array_type(ty) || tsrs_checker::is_tuple_type_exported(ty)
}

/// Whether `ty` excludes no value that shares its storage: a whole primitive type, or a union of
/// them.
pub(super) fn takes_all_it_stores(ty: P<Type>) -> bool {
    let whole = TypeFlags::String
        | TypeFlags::Number
        | TypeFlags::Boolean
        | TypeFlags::BigInt
        | TypeFlags::Unknown;
    ty.flags().intersects(whole)
        || ty.flags().intersects(TypeFlags::Union)
            && ty.types().iter().all(|member| takes_all_it_stores(*member))
}
