//! A value of one signature stored or passed as another: the dispatch of the second does not know
//! the first one's tags, so such a value is held as an object that answers both signatures.
use super::*;
use crate::check::ArrayCallbackMethod;
use crate::check::held_as::{
    Held, Holders, contexts, held_arguments, held_calls, held_expression, held_members, held_parts,
};
use crate::check::shared_writes::flow::library::CollectionCall;
use crate::files::GlobalPosition as _;

/// What the walk has followed, and the classes and interfaces of the project.
#[derive(Default)]
struct Seen {
    pairs: HashSet<(P<Type>, P<Type>)>,
    declared: HashSet<P<Node>>,
}
/// The pairs of signature indices, and the indices stored where no function is named.
type Flows = (Vec<(usize, usize)>, Vec<usize>);

impl Seen {}

/// The indices (in `Tags::declarations`) of the signatures each value goes from and to, and of
/// those whose values are stored or passed as a type that names no function, which `typeof` then
/// has to tell from an object at run time.
pub(super) fn flows(
    tags: &Tags,
    checker: &mut Checker,
    library: &LibraryDeclarations,
    source_nodes: &[P<Node>],
) -> Result<Flows> {
    let mut boxed = Vec::new();
    let mut seen = Seen {
        declared: source_nodes
            .iter()
            .copied()
            .filter(|node| {
                matches!(
                    node.kind(),
                    Kind::ClassDeclaration | Kind::InterfaceDeclaration
                )
            })
            .collect(),
        ..Seen::default()
    };
    let mut pairs = Vec::new();
    // A closure returned by the implementation must also answer the
    // selected call's view. Pair the two through ordinary signature flow.
    for (&body, calls) in &tags.overload_calls {
        let signature = checker.get_signature_from_declaration_exported(body);
        let held = checker.get_return_type_of_signature_exported(signature);
        let Some((from, false)) = tags.of(held) else {
            typeudon_hir::bail_unsupported!("no exact callable implementation result");
        };
        boxed.push(from);
        for &call in calls {
            let selected = checker.get_resolved_signature_exported(call);
            let expected = checker.get_return_type_of_signature_exported(selected);
            let Some((to, false)) = tags.of(expected) else {
                typeudon_hir::bail_unsupported!("no exact callable overload result");
            };
            if from != to {
                pair(checker, (held, from), (expected, to), &mut pairs)?;
            }
        }
    }
    let read = read_members(checker, source_nodes);
    let mut holders = Holders::default();
    for &node in source_nodes {
        for held in held_parts(checker, &mut holders, node) {
            stored(tags, checker, held, &mut boxed, &mut seen, &mut pairs)?;
        }
        overrides(tags, checker, node, &read, &mut seen, &mut pairs)?;
        // Why ahead of the test below: the name in `{ name }` is no expression node.
        refuses_enclosing_check(checker, node)?;
        // Why not a node outside the body of a generic instance: it is typed there with this
        // instance's type arguments, which another use of the declaration did not give it.
        if !(tsrs_ast::is_expression_node(node)
            || super::super::value_methods::is_value_method(checker, node))
            || node
                .global_pos()
                .is_some_and(|start| crate::site::outside_instance_body(start, start))
        {
            continue;
        }
        // The argument of an intrinsic such as `nameof` is syntax: nothing is stored as its
        // parameter's type.
        if crate::check::method_values::is_nameof_argument(checker, node) {
            continue;
        }
        keeps_text(tags, checker, library, &mut holders, node)?;
        for held in held_expression(checker, &mut holders, node) {
            stored(tags, checker, held, &mut boxed, &mut seen, &mut pairs)?;
        }
    }
    pairs.sort_unstable();
    pairs.dedup();
    Ok((pairs, boxed))
}

/// A value of one type is stored as a value of another.
fn stored(
    tags: &Tags,
    checker: &mut Checker,
    held: Held,
    boxed: &mut Vec<usize>,
    seen: &mut Seen,
    pairs: &mut Vec<(usize, usize)>,
) -> Result<()> {
    let Held {
        written,
        value: own,
        holder: context,
        beside,
        ..
    } = held;
    if beside {
        return Ok(());
    }
    keeps_function(tags, checker, written, (own, context), boxed)?;
    // A function written in place takes the signature it is registered under: its own where
    // that is one, else the context's.
    // What its own annotations take and return can still differ from what a call passes.
    if written && tags.of(own).is_none() {
        for expected in nullability::beside_nullish(context) {
            signatures(tags, checker, (own, expected), seen, pairs)?;
        }
        return Ok(());
    }
    flow(tags, checker, (own, context), seen, pairs)
}

/// The declarations of the members any code reads. Why not their symbols: `this.m` names a symbol
/// of `this`'s type, which is not the one the class lists for `m`. A read of a base class's member may run what a class extending it
/// declares, through `this` or through a value of that class.
fn read_members(checker: &mut Checker, source_nodes: &[P<Node>]) -> HashSet<P<Node>> {
    source_nodes
        .iter()
        .filter(|node| node.kind() == Kind::PropertyAccessExpression)
        .filter_map(|node| super::super::called_body::possible_symbol(checker, *node))
        .filter_map(|symbol| symbol.value_declaration())
        .collect()
}

/// The flow of each member of a class into the member of every class above it that code reads.
fn overrides(
    tags: &Tags,
    checker: &mut Checker,
    node: P<Node>,
    read: &HashSet<P<Node>>,
    seen: &mut Seen,
    pairs: &mut Vec<(usize, usize)>,
) -> Result<()> {
    let Some(symbol) = node.name().and_then(|name| checker.symbol_at(name)) else {
        return Ok(());
    };
    let own = checker.get_declared_type_of_symbol_exported(symbol);
    let mut above = crate::check::inheritance::with_bases(checker, own);
    above.pop();
    for base in above.into_iter().rev() {
        for property in checker.get_properties_of_type_exported(base).to_vec() {
            if !property
                .value_declaration()
                .is_some_and(|declaration| read.contains(&declaration))
            {
                continue;
            }
            let Some(source) = checker.get_property_of_type_exported(own, property.name()) else {
                continue;
            };
            if source == property {
                continue;
            }
            let item = crate::check::element_types::symbol_type(checker, source);
            let target = crate::check::element_types::symbol_type(checker, property);
            flow(tags, checker, (item, target), seen, pairs)?;
        }
    }
    Ok(())
}

/// A function value stored or passed as a type that names no function (`unknown`, `object`,
/// `{}`) is held as an object, whose kind the box records, so its signature goes to `boxed`.
/// Refuses one stored as a type that holds a number beside it, or that reads its properties: a
/// function value is held as a plain number, which `typeof` and `===` would answer for there.
fn keeps_function(
    tags: &Tags,
    checker: &mut Checker,
    written: bool,
    (from, to): (P<Type>, P<Type>),
    boxed: &mut Vec<usize>,
) -> Result<()> {
    let held = |ty: P<Type>| tags.of(ty).is_some() || tags.view_of(ty).is_some();
    let called = |checker: &mut Checker, ty: P<Type>| {
        !checker
            .get_signatures_of_type_exported(ty, SignatureKind::Call)
            .is_empty()
    };
    let carried: Vec<P<Type>> = nullability::beside_nullish(from)
        .into_iter()
        .filter(|&member| (written || held(member)) && called(checker, member))
        .collect();
    if carried.is_empty() {
        return Ok(());
    }
    let targets = nullability::beside_nullish(to);
    // A `void` result is discarded, and nothing is stored as `any`.
    if targets
        .iter()
        .any(|member| member.flags().intersects(TypeFlags::Any | TypeFlags::Void))
    {
        return Ok(());
    }
    let function = targets
        .iter()
        .any(|&member| held(member) || called(checker, member));
    let number = targets
        .iter()
        .any(|member| member.flags().intersects(TypeFlags::NumberLike));
    let primitive = targets.iter().any(|member| {
        member.flags().intersects(
            TypeFlags::NumberLike
                | TypeFlags::StringLike
                | TypeFlags::BooleanLike
                | TypeFlags::BigIntLike,
        )
    });
    if function && !primitive {
        return Ok(());
    }
    let opaque = if function {
        true
    } else {
        !number
            && targets
                .iter()
                .all(|&member| crate::check::method_values::names_no_function(checker, member))
    };
    let signatures: Option<Vec<usize>> = carried
        .into_iter()
        // A signature already held as objects has nothing left to demote.
        .filter(|&member| tags.view_of(member).is_none())
        .map(|member| tags.of(member).map(|(index, _)| index))
        .collect();
    match signatures {
        Some(signatures) if opaque => {
            boxed.extend(signatures);
            Ok(())
        }
        _ => {
            let to = checker.type_to_string_exported(to);
            typeudon_hir::bail_unsupported!(
                "a function value is used as `{to}`, which does not keep it apart from a number: a function value is held as a number, so `typeof` would answer for the number"
            );
        }
    }
}

/// Refuses a function under a `satisfies` that is expected as another signature than its own: the
/// `satisfies` type may be what expects it there, and the call would then dispatch on another
/// signature's tags.
fn refuses_enclosing_check(checker: &mut Checker, node: P<Node>) -> Result<()> {
    let function = crate::check::value_methods::is_function_expression(checker, node)
        || node.kind() == Kind::Identifier
            && crate::check::method_values::read_symbol(checker, node)
                .and_then(|symbol| symbol.value_declaration())
                .is_some_and(|declaration| {
                    declaration.kind() == Kind::FunctionDeclaration
                        && declaration.name() != Some(node)
                });
    if function && crate::check::held_as::typed_by_an_enclosing_check(checker, node) {
        typeudon_hir::bail_unsupported!(
            "a function value under `satisfies` is expected as another signature than its own, and the `satisfies` type may be what expects it, which is recorded nowhere the value goes: remove the `satisfies` and annotate the variable, parameter or property with the type instead"
        );
    }
    Ok(())
}

/// Refuses a function value turned into text, alone or as a member of an object: the text is its
/// source in Node, and `JSON.stringify` leaves it out, where the number it is held as would be
/// written. An `any` parameter of an unproved call may write text (as `String` and
/// `JSON.stringify` do); an authenticated ordinary Array element store instead preserves the
/// value. Its storage/signature flow is still checked by the ordinary held-value walk.
fn keeps_text(
    tags: &Tags,
    checker: &mut Checker,
    library: &LibraryDeclarations,
    holders: &mut Holders,
    node: P<Node>,
) -> Result<()> {
    let Some(parent) = node.parent() else {
        return Ok(());
    };
    let joined = match parent.kind() {
        Kind::TemplateSpan => true,
        Kind::BinaryExpression => matches!(
            parent.as_binary_expression().operator_token().kind(),
            Kind::PlusToken | Kind::PlusEqualsToken
        ),
        _ => false,
    };
    // A method of an array that writes its elements as text reads them off the receiver.
    let receiver = parent.kind() == Kind::PropertyAccessExpression
        && parent.expression() == Some(node)
        && writes_elements(checker, library, parent);
    let argument = matches!(parent.kind(), Kind::CallExpression)
        && parent.expression() != Some(node)
        && contexts(checker, holders, node)
            .into_iter()
            .any(|(to, _)| to.flags().intersects(TypeFlags::Any));
    if hands_elements_to_any(tags, checker, holders, node) {
        typeudon_hir::bail_unsupported!(
            "a function value cannot be turned into text: it is held as a number, which would be written in its place"
        );
    }
    if !joined && !argument && !receiver {
        return Ok(());
    }
    let own = checker.type_at(node);
    if writes_function(tags, checker, own, argument, &mut HashSet::default()) {
        // Only ask the call/storage authority at a potential refusal. The
        // ordinary argument's other holder and signature checks still run.
        if argument
            && CollectionCall::of(checker, parent)
                .is_some_and(|call| call.stores_ordinary_array_argument(checker, node))
        {
            return Ok(());
        }
        typeudon_hir::bail_unsupported!(
            "a function value cannot be turned into text: it is held as a number, which would be written in its place"
        );
    }
    Ok(())
}

/// Whether `node` is a function whose `any` parameter, which is how `String` takes what it writes,
/// is given function values by the type it is held as.
fn hands_elements_to_any(
    tags: &Tags,
    checker: &mut Checker,
    holders: &mut Holders,
    node: P<Node>,
) -> bool {
    let own = checker.type_at(node);
    let own = checker
        .get_signatures_of_type_exported(own, SignatureKind::Call)
        .to_vec();
    if own.is_empty() {
        return false;
    }
    contexts(checker, holders, node).into_iter().any(|(to, _)| {
        let to = checker.get_non_nullable_type(to);
        let given = checker
            .get_signatures_of_type_exported(to, SignatureKind::Call)
            .to_vec();
        own.iter().any(|&own| {
            given.iter().any(|&given| {
                (0..crate::check::signature_positions::shared(checker, own, given)).any(
                    |position| {
                        let taken = checker.get_type_at_position_exported(own, position);
                        let passed = checker.get_type_at_position_exported(given, position);
                        taken.flags().intersects(TypeFlags::Any)
                            && writes_function(tags, checker, passed, true, &mut HashSet::default())
                    },
                )
            })
        })
    })
}

/// Whether `access` on an array names a library method that answers or orders by the text of the
/// elements: `join`, `toString`, or a `sort` without a comparator.
fn writes_elements(checker: &mut Checker, library: &LibraryDeclarations, access: P<Node>) -> bool {
    let Some(method) = access
        .name()
        .and_then(|name| checker.get_symbol_at_location_exported(name))
    else {
        return false;
    };
    method.declarations().iter().any(|&declaration| {
        library.array_callbacks.iter().any(|&(member, method)| {
            member == declaration
                && match method {
                    ArrayCallbackMethod::Join => true,
                    ArrayCallbackMethod::Sort => access
                        .parent()
                        .is_some_and(|call| call.arguments().is_empty()),
                    _ => false,
                }
        })
    })
}

/// Whether the text of a value of `ty` shows a function value: the value itself, or with
/// `members` a property or element of it.
fn writes_function(
    tags: &Tags,
    checker: &mut Checker,
    ty: P<Type>,
    members: bool,
    seen: &mut HashSet<P<Type>>,
) -> bool {
    if !seen.insert(ty) {
        return false;
    }
    if ty
        .flags()
        .intersects(TypeFlags::Union | TypeFlags::Intersection)
    {
        return ty
            .types()
            .to_vec()
            .into_iter()
            .any(|member| writes_function(tags, checker, member, members, seen));
    }
    if (tags.of(ty).is_some() || tags.view_of(ty).is_some()) && is_function_value_type(checker, ty)
    {
        return true;
    }
    if !ty.flags().intersects(TypeFlags::Object) {
        return false;
    }
    // The text of an array is that of its elements, where another object's shows no member.
    if !members {
        return checker.is_array_like_type_exported(ty)
            && crate::type_arguments(checker, ty)
                .to_vec()
                .into_iter()
                .any(|element| writes_function(tags, checker, element, members, seen));
    }
    // `JSON.stringify` writes what a `toJSON` returns in place of the members.
    if let Some(to_json) = crate::check::called_body::to_json_of(checker, ty) {
        let held = crate::check::element_types::symbol_type(checker, to_json);
        if let [signature] = checker.get_signatures_of_type_exported(held, SignatureKind::Call) {
            let returned = checker.get_return_type_of_signature_exported(*signature);
            return writes_function(tags, checker, returned, members, seen);
        }
    }
    if ty.object_flags().intersects(ObjectFlags::Reference)
        && crate::type_arguments(checker, ty)
            .to_vec()
            .into_iter()
            .any(|argument| writes_function(tags, checker, argument, members, seen))
    {
        return true;
    }
    for property in checker.get_properties_of_type_exported(ty).to_vec() {
        // A function an object literal holds is a member like any other, also where no written
        // type names its signature.
        let written = property.declarations().iter().any(|declaration| {
            matches!(
                declaration.kind(),
                Kind::PropertyAssignment | Kind::ShorthandPropertyAssignment
            ) || declaration.kind() == Kind::MethodDeclaration
                && declaration
                    .parent()
                    .is_some_and(|parent| parent.kind() == Kind::ObjectLiteralExpression)
        });
        let property = checker.get_type_of_symbol_exported(property);
        if written && is_function_value_type(checker, property)
            || writes_function(tags, checker, property, members, seen)
        {
            return true;
        }
    }
    false
}

fn flow(
    tags: &Tags,
    checker: &mut Checker,
    (from, to): (P<Type>, P<Type>),
    seen: &mut Seen,
    pairs: &mut Vec<(usize, usize)>,
) -> Result<()> {
    // Why not an expanding type: each step into it makes another instantiation, so the walk
    // would not end.
    if from == to
        || !seen.pairs.insert((from, to))
        || crate::check::expanding_types::contains(from)
        || crate::check::expanding_types::contains(to)
    {
        return Ok(());
    }
    if let Some((wide, _)) = tags.of(to) {
        // The member of a nullable type that has the signature.
        let Some(held) = nullability::beside_nullish(to)
            .into_iter()
            .find(|member| tags.of(*member).is_some_and(|(index, _)| index == wide))
        else {
            return Ok(());
        };
        for member in nullability::beside_nullish(from) {
            // Why not every member: of `f || g`, TypeScript drops a `g` it never reaches, which
            // the type of the whole does not then hold.
            if let Some((narrow, _)) = tags.of(member)
                && narrow != wide
                && match union_arms(checker, member, to, &nullability::beside_nullish(to)) {
                    UnionArms::Alone(fits) => fits.contains(&held),
                    UnionArms::Whole => true,
                    UnionArms::Nowhere => false,
                }
            {
                pair(checker, (member, narrow), (held, wide), pairs)?;
            }
            signatures(tags, checker, (member, held), seen, pairs)?;
        }
        return Ok(());
    }
    let targets = nullability::beside_nullish(to);
    if targets.len() != 1 || nullability::beside_nullish(from).len() != 1 {
        // A member of a union keeps its own signature; any other value takes each signature of
        // the union it can be assigned to.
        for member in nullability::beside_nullish(from) {
            let Some((narrow, _)) = tags.of(member) else {
                continue;
            };
            if targets
                .iter()
                .any(|target| tags.of(*target).is_some_and(|(wide, _)| wide == narrow))
            {
                continue;
            }
            let held = match union_arms(checker, member, to, &targets) {
                UnionArms::Alone(fits) => fits,
                UnionArms::Whole => targets.clone(),
                UnionArms::Nowhere => Vec::new(),
            };
            for target in held {
                if let Some((wide, _)) = tags.of(target) {
                    pair(checker, (member, narrow), (target, wide), pairs)?;
                }
            }
        }
        return members(
            tags,
            checker,
            (nullability::beside_nullish(from), to, targets),
            seen,
            pairs,
        );
    }
    let (mut from, to) = (nullability::beside_nullish(from)[0], targets[0]);
    // `this` holds what its class holds.
    if from.flags().intersects(TypeFlags::TypeParameter)
        && from.as_type_parameter().is_this_type()
        && let Some(class) = checker.get_constraint_of_type_parameter_exported(from)
    {
        from = class;
    }
    if !from.flags().intersects(TypeFlags::Object) || !to.flags().intersects(TypeFlags::Object) {
        return Ok(());
    }
    if let Some(arguments) = held_arguments(checker, from, to, &seen.declared) {
        for part in arguments {
            flow(tags, checker, part, seen, pairs)?;
        }
        return Ok(());
    }
    // Why before the test below: the type of a method is no function value type, and a class
    // stored as an interface is called with what the interface's method takes.
    signatures(tags, checker, (from, to), seen, pairs)?;
    if is_function_value_type(checker, from) || is_function_value_type(checker, to) {
        return Ok(());
    }
    for part in held_members(checker, from, to) {
        flow(tags, checker, part, seen, pairs)?;
    }
    Ok(())
}

/// `flow` of each member of a union into the members of the other it can be stored as.
fn members(
    tags: &Tags,
    checker: &mut Checker,
    (from, union, to): (Vec<P<Type>>, P<Type>, Vec<P<Type>>),
    seen: &mut Seen,
    pairs: &mut Vec<(usize, usize)>,
) -> Result<()> {
    for member in from {
        if to.contains(&member) || !member.flags().intersects(TypeFlags::Object) {
            continue;
        }
        let held = match union_arms(checker, member, union, &to) {
            UnionArms::Alone(fits) => fits,
            UnionArms::Whole | UnionArms::Nowhere => to.clone(),
        };
        for target in held {
            // A tagged target has had its own signature paired above.
            if tags.of(target).is_some() {
                signatures(tags, checker, (member, target), seen, pairs)?;
            } else {
                flow(tags, checker, (member, target), seen, pairs)?;
            }
        }
    }
    Ok(())
}

/// `flow` of what a call of one function type passes and gets back when the value is of another.
fn signatures(
    tags: &Tags,
    checker: &mut Checker,
    (from, to): (P<Type>, P<Type>),
    seen: &mut Seen,
    pairs: &mut Vec<(usize, usize)>,
) -> Result<()> {
    let calls = held_calls(checker, from, to);
    for part in calls.passed.into_iter().chain(calls.returned) {
        flow(tags, checker, part, seen, pairs)?;
    }
    Ok(())
}

/// Records the flow, or refuses it where an object of the first signature cannot forward a call of
/// the second: it can drop arguments the value does not take, leave optional ones out, and widen
/// or discard a result.
fn pair(
    checker: &mut Checker,
    (from, narrow): (P<Type>, usize),
    (to, wide): (P<Type>, usize),
    pairs: &mut Vec<(usize, usize)>,
) -> Result<()> {
    // Why `callable_parts` and not `signature_parts`: a method read as a value has a call
    // signature too, though it is no written function type; its signature is compared here.
    let adapts = match (
        callable_parts(checker, from, 0),
        callable_parts(checker, to, 0),
    ) {
        (Some((taken, returned)), Some((passed, expected))) => {
            // TypeScript lets the value require no more than is passed, so what it takes past
            // that is optional, and the forwarding call passes `undefined`.
            passed.receiver == taken.receiver
                && passed
                    .arguments
                    .iter()
                    .zip(&taken.arguments)
                    .all(|(passed, taken)| passed == taken || wider_parameter(passed, taken))
                && (expected.flags() == TypeFlags::Void
                    || part(checker, returned, 0) == part(checker, expected, 0)
                    || wider_result(checker, returned, expected))
        }
        _ => false,
    };
    if !adapts {
        let from = checker.type_to_string_exported(from);
        let to = checker.type_to_string_exported(to);
        typeudon_hir::bail_unsupported!(
            "a function value of type `{from}` is used as `{to}`, whose calls cannot reach it: a value of another signature is supported when each parameter both have takes what the expected type passes and the result is one the expected type names, which a `void` result, being any value, never is; write a function of the expected type that calls it, such as `(x) => f(x)`, or returns nothing"
        );
    }
    pairs.push((narrow, wide));
    Ok(())
}

/// A parameter that also takes what is passed, as `x?: number` takes a `number`.
fn wider_parameter(passed: &Part, taken: &Part) -> bool {
    match (passed, taken) {
        (Part::Union(passed), Part::Union(taken)) => passed.iter().all(|item| taken.contains(item)),
        (item, Part::Union(taken)) => taken.contains(item),
        _ => false,
    }
}
