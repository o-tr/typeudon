//! The text of `JSON.stringify` of a call whose function makes the object it returns
//! (`function make(): P { return { x: 1 }; }` written as `JSON.stringify(make())`).
//!
//! What this file decides is the type: the checker resolves the call to the declaration of one
//! function or method that returns a record, and the properties of that record type say how each
//! value is written. What makes the keys of the returns the keys of the call is a fact of the
//! lowered function, which the lowering reads once every function is lowered
//! (`frontend-lower`, `json_made`): every `return` returns a record of that shape written with
//! the same properties in the same order, and the end of the body cannot be reached (a call that
//! falls off the end returns `undefined`). Each call makes its own object, and nothing but the
//! caller holds it, so it keeps those properties. Why this file does not prove
//! that the declaration the checker resolves is the function that runs: the lowering resolves
//! every call itself and refuses the call this registration names when it does not run exactly
//! that function (`JsonScope::made`, `HostCalls::json_made_calls`), so the proof is the lowering's
//! and not a second scan of the program here.

use super::*;
use crate::check::called_body::{is_to_json_name, to_json_of};
use crate::wrappers;

/// The object `call` returns, when the call is of one function that returns a record of the type
/// the call has. `slot` is the type of what holds the object. What the function returns is
/// not read here: the lowering reads the records its returns make (their keys and their order)
/// after every function is lowered, and refuses the call when they are not one record shape.
pub(super) fn maker_properties(
    checker: &mut Checker,
    records: &records::Records,
    udon_int: Option<P<Type>>,
    scope: &JsonScope<'_>,
    call: P<Node>,
    slot: P<Type>,
) -> Option<JsonMade> {
    if call.kind() != Kind::CallExpression {
        return None;
    }
    let declared = checker.type_at(call);
    // Why the slot's shape: the object is read through the layout of the type that holds it, and
    // a maker of a wider type stores more properties than that layout lists.
    let shape = records.shape(checker, declared, udon_int)?;
    if records.shape(checker, slot, udon_int) != Some(shape) {
        return None;
    }
    let declaration = checker
        .get_resolved_signature_exported(call)
        .declaration()?;
    // Why `?.` is refused: the call may return `undefined`.
    let callee = wrappers::skip_outer_expressions(call.expression()?, wrappers::TYPED);
    if call.flags().contains(tsrs_ast::NodeFlags::OptionalChain)
        || callee.flags().contains(tsrs_ast::NodeFlags::OptionalChain)
        || !matches!(
            declaration.kind(),
            Kind::FunctionDeclaration | Kind::MethodDeclaration
        )
    {
        return None;
    }
    let properties = made_properties(checker, records, udon_int, scope, declared, &mut Vec::new())?;
    // Why the order of the shape for a method of a kept hierarchy: the call runs the override of
    // the class that was built, so the returns of the method it names are not the only records the
    // object may come from.
    if declaration.kind() == Kind::MethodDeclaration
        && declaration.parent().is_some_and(|class| {
            scope
                .hierarchy
                .iter()
                .any(|(sub, base)| *sub == class || *base == class)
        })
    {
        return Some(JsonMade {
            order: JsonOrder::Shape,
            shape,
            properties,
        });
    }
    let function = declaration.name()?.global_pos()?;
    let site = crate::site::Site::of_tsrs_call(scope.source, call)?;
    scope.made.borrow_mut().push((site, function));
    Some(JsonMade {
        order: JsonOrder::Returns(crate::hir::FunctionId(function)),
        shape,
        properties,
    })
}

/// The object a name, a parameter, a field or an element of a record type holds. What this file
/// decides is the type, as for a maker's call; the keys and their order are the records the
/// program makes of that shape (`frontend-lower`, `json_made`), using a tag when needed.
/// A class instance is written by its class (`class_json_properties`).
pub(super) fn shaped_properties(
    checker: &mut Checker,
    records: &records::Records,
    udon_int: Option<P<Type>>,
    scope: &JsonScope<'_>,
    declared: P<Type>,
    outer: &mut Vec<ShapeId>,
) -> Option<JsonMade> {
    let shape = records.shape(checker, declared, udon_int)?;
    if records.class_type(shape).is_some() {
        return None;
    }
    let properties = made_properties(checker, records, udon_int, scope, declared, outer)?;
    Some(JsonMade {
        order: JsonOrder::Shape,
        shape,
        properties,
    })
}

/// Whether a record of `shape` can hold, through its fields and their arrays, another of it.
fn holds_itself(records: &records::Records, shape: ShapeId) -> bool {
    let mut seen = Vec::new();
    let mut pending = vec![shape];
    while let Some(at) = pending.pop() {
        let Some(record) = records.shapes.get(&at) else {
            continue;
        };
        for field in &record.fields {
            let held = match field.ty.payload {
                Some(PayloadKind::Object(held))
                | Some(PayloadKind::Array(ArrayElementKind::Object(held))) => held,
                _ => continue,
            };
            if held == shape {
                return true;
            }
            if !seen.contains(&held) {
                seen.push(held);
                pending.push(held);
            }
        }
    }
    false
}

/// Plans the writer of a shape that holds itself, once for the call.
fn again(
    checker: &mut Checker,
    records: &records::Records,
    udon_int: Option<P<Type>>,
    scope: &JsonScope<'_>,
    ty: P<Type>,
    shape: ShapeId,
) -> Option<()> {
    if records.class_type(shape).is_some() {
        return None;
    }
    if scope.again.borrow().contains_key(&shape) {
        return Some(());
    }
    scope.again.borrow_mut().insert(shape, None);
    let made = shaped_properties(checker, records, udon_int, scope, ty, &mut Vec::new())?;
    if made
        .properties
        .iter()
        .any(|property| property.kind.calls_to_json())
    {
        scope.to_json_refused.set(true);
        return None;
    }
    scope.again.borrow_mut().insert(shape, Some(made));
    Some(())
}

/// Whether writing an instance of the class calls a `toJSON`, one of its own or of a base.
fn declares_to_json(checker: &mut Checker, class: P<Node>) -> bool {
    to_json_member(checker, class).is_some_and(|(member, symbol)| {
        // A field that holds data is an ordinary property.
        !matches!(member.kind(), Kind::PropertyDeclaration | Kind::Parameter)
            || !is_data(checker, symbol)
    })
}

/// The `toJSON` member an instance of the class has, and its symbol.
fn to_json_member(checker: &mut Checker, class: P<Node>) -> Option<(P<Node>, P<tsrs_ast::Symbol>)> {
    let symbol = checker.symbol_at(class.name()?)?;
    let instance = checker.get_declared_type_of_symbol_exported(symbol);
    let property = to_json_of(checker, instance)?;
    Some((property.value_declaration()?, property))
}

/// The view `made` is held as, for an object written through the view of its base class.
fn viewed(made: &JsonMade) -> Option<crate::hir::ViewId> {
    match made.order {
        JsonOrder::Classes { view, .. } => Some(view),
        _ => None,
    }
}

/// The value of a property that holds an object written inside the text of another. Why a writer of
/// its own when a `toJSON` is called in it: it keeps the object it began with, as
/// `JSON.stringify` does, where the text in place reads it again through the objects that hold it.
fn nested_value(shape: ShapeId, order: JsonOrder, properties: Vec<JsonProperty>) -> JsonValueKind {
    if properties
        .iter()
        .any(|property| property.kind.calls_to_json())
    {
        JsonValueKind::Made(JsonMade {
            order,
            shape,
            properties,
        })
    } else {
        JsonValueKind::Object(properties)
    }
}

/// What the `toJSON` that writing a value calls belongs to.
#[derive(Clone, Copy)]
pub(super) enum ToJsonOwner {
    /// A source class, or an object literal whose `toJSON` method is a member of it.
    Member(P<Node>),
    /// A record whose `toJSON` property holds a function value, by the type it is held as.
    Field(P<Type>),
}

/// What declares the `toJSON` that writing a value of `ty` calls, with the layout of the value:
/// a source class (`to_json_class`), an object literal whose `toJSON` method is a member of it, or
/// a record with a field that holds the function.
/// Why the layout names the literal: `finish_to_json_literals` refuses the call when another
/// literal makes an object of that layout.
pub(super) fn to_json_owner(
    checker: &mut Checker,
    records: &records::Records,
    udon_int: Option<P<Type>>,
    scope: &JsonScope<'_>,
    ty: P<Type>,
) -> Option<(ToJsonOwner, ShapeId)> {
    if let Some((class, shape)) = to_json_class(checker, scope, ty) {
        return Some((ToJsonOwner::Member(class), shape));
    }
    let property = to_json_of(checker, ty)?;
    if let [method] = property.declarations()
        && let Some(name) = method.name()
        && let Some(start) = name.global_pos()
        && let Some(&shape) = scope
            .literal_methods
            .get(&SourceOffset(tsrs_scanner::skip_trivia(
                scope.source,
                start,
            )))
    {
        let literal = method.parent()?;
        return (literal.kind() == Kind::ObjectLiteralExpression
            && records.shape(checker, ty, udon_int) == Some(shape))
        .then_some((ToJsonOwner::Member(literal), shape));
    }
    // An optional property has `undefined` in its type, which has no call signature.
    let held = crate::check::element_types::symbol_type(checker, property);
    if checker
        .get_signatures_of_type_exported(held, SignatureKind::Call)
        .is_empty()
    {
        return None;
    }
    let shape = records.shape(checker, ty, udon_int)?;
    records
        .shapes
        .get(&shape)?
        .fields
        .iter()
        .any(|field| is_to_json_name(&field.name))
        .then_some((ToJsonOwner::Field(ty), shape))
}

/// `to_json_owner` for `this`: only where a `toJSON` could be called.
pub(super) fn this_to_json_owner(
    checker: &mut Checker,
    records: &records::Records,
    udon_int: Option<P<Type>>,
    scope: &JsonScope<'_>,
    ty: P<Type>,
) -> Option<(ToJsonOwner, ShapeId)> {
    let (owner, shape) = to_json_owner(checker, records, udon_int, scope, ty)?;
    let called = match owner {
        ToJsonOwner::Field(_) => true,
        ToJsonOwner::Member(owner) => {
            owner.kind() != Kind::ClassDeclaration || any_declares_to_json(checker, scope, owner)
        }
    };
    called.then_some((owner, shape))
}

/// Whether the class, or one below it, has a `toJSON`.
fn any_declares_to_json(checker: &mut Checker, scope: &JsonScope<'_>, class: P<Node>) -> bool {
    std::iter::once(class)
        .chain(below_in(scope.hierarchy, class))
        .any(|class| declares_to_json(checker, class))
}

/// The source class of `ty` when an instance of it, or of a class that extends it, is not written
/// as its properties: `JSON.stringify` calls its `toJSON` and writes what that returns
/// (ECMA-262 `SerializeJSONProperty`).
fn to_json_class(
    checker: &mut Checker,
    scope: &JsonScope<'_>,
    ty: P<Type>,
) -> Option<(P<Node>, ShapeId)> {
    let (class, _, shape) = *scope.source_shapes.iter().find(|(_, own, _)| *own == ty)?;
    (class.kind() == Kind::ClassDeclaration
        && (!below_in(scope.hierarchy, class).is_empty() || declares_to_json(checker, class)))
    .then_some((class, shape))
}

/// The writer of an object through its `toJSON`.
pub(super) fn to_json_made(
    checker: &mut Checker,
    records: &records::Records,
    udon_int: Option<P<Type>>,
    scope: &JsonScope<'_>,
    (owner, shape): (ToJsonOwner, ShapeId),
    outer: &mut Vec<ShapeId>,
) -> Option<JsonMade> {
    let made = called_to_json(checker, records, udon_int, scope, (owner, shape), outer);
    let involved = match owner {
        ToJsonOwner::Field(_) => true,
        ToJsonOwner::Member(owner) => {
            owner.kind() != Kind::ClassDeclaration || any_declares_to_json(checker, scope, owner)
        }
    };
    if made.is_none() && involved {
        scope.to_json_refused.set(true);
    }
    made
}

fn called_to_json(
    checker: &mut Checker,
    records: &records::Records,
    udon_int: Option<P<Type>>,
    scope: &JsonScope<'_>,
    (owner, shape): (ToJsonOwner, ShapeId),
    outer: &mut Vec<ShapeId>,
) -> Option<JsonMade> {
    let called = match owner {
        ToJsonOwner::Field(ty) => {
            let field = records
                .shapes
                .get(&shape)?
                .fields
                .iter()
                .find(|field| is_to_json_name(&field.name))?
                .identity;
            held_to_json(checker, udon_int, scope, ty, field)?
        }
        ToJsonOwner::Member(owner) => {
            if owner.kind() == Kind::ObjectLiteralExpression {
                let ty = crate::check::element_types::type_at(checker, owner);
                let property = to_json_of(checker, ty)?;
                scope.to_json_literals.borrow_mut().push((shape, owner));
                method_to_json(checker, udon_int, *property.declarations().first()?)?
            } else if below_in(scope.hierarchy, owner).is_empty() {
                class_to_json(checker, udon_int, scope, owner)?
            } else {
                return classes_to_json(checker, records, udon_int, scope, (owner, shape), outer);
            }
        }
    };
    returned_value(checker, records, udon_int, scope, called, shape, outer)
}

/// The writer of an object of `shape` whose `toJSON` the call of `call` runs.
fn returned_value(
    checker: &mut Checker,
    records: &records::Records,
    udon_int: Option<P<Type>>,
    scope: &JsonScope<'_>,
    (call, returned, keyed): (ToJsonCall, P<Type>, bool),
    shape: ShapeId,
    outer: &mut Vec<ShapeId>,
) -> Option<JsonMade> {
    let present = checker.get_non_nullable_type(returned);
    let mut nullable = false;
    if present != returned {
        // A `void` result is no union, and `null` alone has no present type to write.
        if returned.flags() != TypeFlags::Union || nullability::may_be_undefined(returned) {
            return None;
        }
        nullable = true;
    }
    let scalar = value_type(present, udon_int)
        .ok()
        .and_then(value_json_kind)
        .filter(|kind| {
            matches!(
                kind,
                JsonValueKind::Boolean | JsonValueKind::Number | JsonValueKind::String
            )
        });
    let kind = if let Some(kind) = scalar {
        kind
    } else if let Some(element) = scalar_array_element(checker, udon_int, scope, present)
        && !nullable
    {
        JsonValueKind::Array(element)
    } else {
        let result = records.shape(checker, present, udon_int)?;
        if nullable || records.class_type(result).is_some() || holds_itself(records, result) {
            return None;
        }
        let properties = made_properties(checker, records, udon_int, scope, present, outer)?;
        JsonValueKind::Made(JsonMade {
            // Why the shape's records for a function value: which function the field holds is
            // known only when it runs.
            order: match call {
                ToJsonCall::Method(function) => JsonOrder::Returns(function),
                ToJsonCall::Tagged { .. } | ToJsonCall::Viewed { .. } => JsonOrder::Shape,
            },
            shape: result,
            properties,
        })
    };
    Some(JsonMade {
        order: JsonOrder::ToJson { call, keyed },
        shape,
        properties: vec![JsonProperty {
            name: String::new(),
            target: ObjectFieldTarget { shape, field: 0 },
            kind,
            nullable,
            optional: false,
            constructed: false,
        }],
    })
}

/// The writer of a value held as the view of `class`, which others extend: each class the value
/// can have been built by writes it as `JSON.stringify` would, through its `toJSON` when it has
/// one and as its own properties when it has none.
fn classes_to_json(
    checker: &mut Checker,
    records: &records::Records,
    udon_int: Option<P<Type>>,
    scope: &JsonScope<'_>,
    (class, shape): (P<Node>, ShapeId),
    outer: &mut Vec<ShapeId>,
) -> Option<JsonMade> {
    let (_, own, _) = *scope
        .source_shapes
        .iter()
        .find(|(known, _, _)| *known == class)?;
    let view = records.view_type(own).and_then(|ty| ty.payload);
    let Some(PayloadKind::View(view)) = view else {
        // No value of the class's type is held as anything but the class itself.
        return built_json(checker, records, udon_int, scope, class, shape, outer);
    };
    let mut arms = Vec::new();
    for built in std::iter::once(class).chain(below_in(scope.hierarchy, class)) {
        // An abstract class is built by no `new`.
        if built.modifier_flags().contains(ModifierFlags::Abstract) {
            continue;
        }
        let (_, _, shape) = *scope
            .source_shapes
            .iter()
            .find(|(known, _, _)| *known == built)?;
        arms.push(built_json(
            checker, records, udon_int, scope, built, shape, outer,
        )?);
    }
    Some(JsonMade {
        order: JsonOrder::Classes { view, arms },
        shape,
        properties: Vec::new(),
    })
}

/// The writer of an instance built by `class` itself: through its `toJSON` when it has one, and
/// as its own properties when it has none.
fn built_json(
    checker: &mut Checker,
    records: &records::Records,
    udon_int: Option<P<Type>>,
    scope: &JsonScope<'_>,
    class: P<Node>,
    shape: ShapeId,
    outer: &mut Vec<ShapeId>,
) -> Option<JsonMade> {
    if declares_to_json(checker, class) {
        let called = class_to_json(checker, udon_int, scope, class)?;
        return returned_value(checker, records, udon_int, scope, called, shape, outer);
    }
    let (_, own, _) = *scope
        .source_shapes
        .iter()
        .find(|(known, _, _)| *known == class)?;
    if outer.contains(&shape) {
        return None;
    }
    outer.push(shape);
    let properties = class_json_properties_of(checker, records, udon_int, scope, own, outer, true)?;
    outer.pop();
    Some(JsonMade {
        order: JsonOrder::Declared,
        shape,
        properties,
    })
}

/// The call of the `toJSON` of an instance built by `class`, whose layout the writer reads: the
/// nearest method of its chain, or the function the nearest field of that name holds.
fn class_to_json(
    checker: &mut Checker,
    udon_int: Option<P<Type>>,
    scope: &JsonScope<'_>,
    class: P<Node>,
) -> Option<(ToJsonCall, P<Type>, bool)> {
    if base_first(scope.hierarchy, class)
        .iter()
        .any(|class| !class.type_parameters().is_empty())
    {
        return None;
    }
    let (member, _) = to_json_member(checker, class)?;
    if member.kind() == Kind::PropertyDeclaration {
        let (_, own, _) = *scope
            .source_shapes
            .iter()
            .find(|(known, _, _)| *known == class)?;
        let (_, field) = scope.fields.iter().find(|(seed, _)| *seed == member)?;
        return held_to_json(checker, udon_int, scope, own, *field);
    }
    method_to_json(checker, udon_int, member)
}

/// Whether a `toJSON` of `signature` takes the key: `None` when it takes anything else.
/// Why only a `string`: `JSON.stringify` passes the key as one.
fn takes_key(
    checker: &mut Checker,
    udon_int: Option<P<Type>>,
    signature: P<tsrs_checker::Signature>,
) -> Option<bool> {
    if signature.has_rest_parameter() || !signature.type_parameters().is_empty() {
        return None;
    }
    match signature.parameters().len() {
        0 => Some(false),
        1 => {
            let ty = checker.get_type_at_position_exported(signature, 0);
            // A `key?: string` is a `string | undefined` that is always given one.
            let present = ValueType {
                undefined: false,
                ..value_type(ty, udon_int).ok()?
            };
            (present == ValueType::plain(ScalarKind::String)).then_some(true)
        }
        _ => None,
    }
}

/// The call of a `toJSON` method, the type it returns and whether it takes the key.
fn method_to_json(
    checker: &mut Checker,
    udon_int: Option<P<Type>>,
    member: P<Node>,
) -> Option<(ToJsonCall, P<Type>, bool)> {
    let visibility = ModifierFlags::Public | ModifierFlags::Private | ModifierFlags::Protected;
    if member.kind() != Kind::MethodDeclaration
        || !member.type_parameters().is_empty()
        || !(member.modifier_flags() & !visibility).is_empty()
        || member.postfix_token().is_some()
        || member.body().is_none()
        || member.as_method_declaration().asterisk_token().is_some()
    {
        return None;
    }
    let function = member.name()?.global_pos()?;
    let signature = checker.get_signature_from_declaration_exported(member);
    Some((
        ToJsonCall::Method(crate::hir::FunctionId(function)),
        checker.get_return_type_of_signature_exported(signature),
        takes_key(checker, udon_int, signature)?,
    ))
}

/// The call of the function value the `toJSON` property of a record of `ty` holds, and the type
/// it returns. The property's signature says how every value in the field is held.
fn held_to_json(
    checker: &mut Checker,
    udon_int: Option<P<Type>>,
    scope: &JsonScope<'_>,
    ty: P<Type>,
    field: u32,
) -> Option<(ToJsonCall, P<Type>, bool)> {
    scope.held_to_json.set(true);
    let property = to_json_of(checker, ty)?;
    let held = crate::check::element_types::symbol_type(checker, property);
    let [signature] = checker.get_signatures_of_type_exported(held, SignatureKind::Call) else {
        return None;
    };
    let signature = *signature;
    let keyed = takes_key(checker, udon_int, signature)?;
    let call = if let Some((index, false)) = scope.tags.of(held) {
        let Some(FunctionViewSource::Node(declaration)) = scope.tags.declarations.get(index)?
        else {
            return None;
        };
        let start = super::super::super::function_tags::declaration_offset(*declaration)?;
        let name = SourceOffset(tsrs_scanner::skip_trivia(scope.source, start));
        let tagged = scope.tagged.signatures.iter().find(|tagged| {
            tagged.name == name && tagged.signature.parameters.len() == usize::from(keyed)
        })?;
        scope.json_dispatches.borrow_mut().insert(tagged.name);
        ToJsonCall::Tagged {
            field,
            dispatch: crate::hir::FunctionId(name.0),
        }
    } else {
        let (index, false) = scope.tags.view_of(held)? else {
            return None;
        };
        let view = crate::hir::ViewId(scope.tags.view_declarations.get(index)?.1.0);
        let closures = &scope.tagged.closures;
        let at = closures.iter().position(|closure| closure.view == view)?;
        // Why refused: a function held under a wider signature that takes nothing is passed
        // nothing, where `JSON.stringify` passes the key to whichever function it calls.
        if !keyed
            && scope
                .tagged
                .closure_supers
                .iter()
                .any(|&(from, to)| to == at && !closures[from].signature.parameters.is_empty())
        {
            return None;
        }
        ToJsonCall::Viewed {
            field,
            view,
            member: closures[at].member,
        }
    };
    Some((
        call,
        checker.get_return_type_of_signature_exported(signature),
        keyed,
    ))
}

/// The value of a property that holds an instance of a project class.
pub(super) fn instance_value(
    checker: &mut Checker,
    records: &records::Records,
    udon_int: Option<P<Type>>,
    scope: &JsonScope<'_>,
    ty: P<Type>,
    shape: ShapeId,
    outer: &mut Vec<ShapeId>,
) -> Option<JsonValueKind> {
    if let Some(class) = to_json_owner(checker, records, udon_int, scope, ty) {
        return to_json_made(checker, records, udon_int, scope, class, outer)
            .map(JsonValueKind::Made);
    }
    instance_json_properties(checker, records, udon_int, scope, ty, shape, outer)
        .map(|properties| nested_value(shape, JsonOrder::Declared, properties))
}

/// The objects of an array of records or of instances of a project class, written one after the
/// other. The elements are proved as a name of their type is: a record by the records the program
/// makes (`JsonOrder::Shape`), an instance by its class, which has no subclass.
pub(super) fn rows_made(
    checker: &mut Checker,
    records: &records::Records,
    udon_int: Option<P<Type>>,
    scope: &JsonScope<'_>,
    array: P<Type>,
    outer: &mut Vec<ShapeId>,
) -> Option<JsonRows> {
    if !declared_is_object_array(checker, scope, array) {
        return None;
    }
    let [element] = crate::type_arguments(checker, array) else {
        return None;
    };
    let element = *element;
    if let Some((_, _, shape)) = scope
        .source_shapes
        .iter()
        .find(|(_, own, _)| *own == element)
    {
        if let Some(class) = to_json_owner(checker, records, udon_int, scope, element) {
            return to_json_made(checker, records, udon_int, scope, class, outer)
                .map(JsonRows::Single);
        }
        let properties =
            instance_json_properties(checker, records, udon_int, scope, element, *shape, outer)?;
        return Some(JsonRows::Single(JsonMade {
            order: JsonOrder::Declared,
            shape: *shape,
            properties,
        }));
    }
    if let Some(owner) = to_json_owner(checker, records, udon_int, scope, element) {
        return to_json_made(checker, records, udon_int, scope, owner, outer).map(JsonRows::Single);
    }
    if let Some(shape) = records.shape(checker, element, udon_int) {
        if holds_itself(records, shape) {
            again(checker, records, udon_int, scope, element, shape)?;
            return Some(JsonRows::Again(shape));
        }
        let properties = made_properties(checker, records, udon_int, scope, element, outer)?;
        return Some(JsonRows::Single(JsonMade {
            order: JsonOrder::Shape,
            shape,
            properties,
        }));
    }
    closed_view_rows(checker, records, udon_int, scope, element, outer)
}

/// Only distinct, closed plain record layouts can share a row writer. The checked view's
/// implementations, not a source discriminator or the declared union by itself, are exhaustive.
fn closed_view_rows(
    checker: &mut Checker,
    records: &records::Records,
    udon_int: Option<P<Type>>,
    scope: &JsonScope<'_>,
    element: P<Type>,
    outer: &mut [ShapeId],
) -> Option<JsonRows> {
    if element.flags() != TypeFlags::Union || element.types().len() < 2 {
        return None;
    }
    let ValueType {
        payload: Some(PayloadKind::View(view)),
        null: false,
        undefined: false,
    } = records.view_type(element)?
    else {
        return None;
    };
    let layouts = scope.views.get(&view)?;
    if !layouts.members.is_empty() || layouts.implementations.len() != element.types().len() {
        return None;
    }
    let mut arms: Vec<JsonMade> = Vec::new();
    for arm in element.types() {
        let shape = records.known_shape(*arm)?;
        if !layouts.implementations.contains_key(&shape)
            || arms.iter().any(|made| made.shape == shape)
            || records.class_type(shape).is_some()
            || records.widened.contains(&shape)
        {
            return None;
        }
        let fields = &records.shapes.get(&shape)?.fields;
        if fields.iter().any(|field| {
            field.mutable
                || field.optional
                || field.ty.null
                || field.ty.undefined
                || field.role != records::FieldRole::Declared
                || !matches!(
                    value_json_kind(field.ty),
                    Some(
                        JsonValueKind::Boolean
                            | JsonValueKind::Number
                            | JsonValueKind::String
                            | JsonValueKind::Array(_)
                    )
                )
        }) || checker
            .get_properties_of_type_exported(*arm)
            .iter()
            .any(|property| {
                property.declarations().iter().any(|declaration| {
                    matches!(declaration.kind(), Kind::GetAccessor | Kind::SetAccessor)
                })
            })
        {
            return None;
        }
        // Admit only required own scalar fields and scalar array fields in the first slice.
        // Do not recurse into record-valued members or let a getter/call act as a field read.
        let mut writer_outer = outer.to_vec();
        let made = shaped_properties(checker, records, udon_int, scope, *arm, &mut writer_outer)?;
        if made.shape != shape
            || made.properties.len() != fields.len()
            || made.properties.iter().any(|property| {
                property.optional
                    || property.nullable
                    || !matches!(
                        property.kind,
                        JsonValueKind::Boolean
                            | JsonValueKind::Number
                            | JsonValueKind::String
                            | JsonValueKind::Array(_)
                    )
            })
        {
            return None;
        }
        arms.push(made);
    }
    arms.sort_unstable_by_key(|made| made.shape);
    Some(JsonRows::ClosedView { view, arms })
}

/// Whether the property only holds values that `JSON.stringify` does not call.
fn is_data(checker: &mut Checker, symbol: P<tsrs_ast::Symbol>) -> bool {
    let data = TypeFlags::StringLike
        | TypeFlags::NumberLike
        | TypeFlags::BooleanLike
        | TypeFlags::BigIntLike
        | TypeFlags::Undefined
        | TypeFlags::Null
        | TypeFlags::Never;
    let held = crate::check::element_types::symbol_type(checker, symbol);
    if held.flags() == TypeFlags::Union {
        held.types().iter().all(|arm| arm.flags().intersects(data))
    } else {
        held.flags().intersects(data)
    }
}

/// The layout determines which fields can be read, even when a narrower type hides some of
/// them. Only the lowered records determine their order. A type with properties outside the
/// layout (for example, a tuple with array methods) cannot be written as a record.
fn made_properties(
    checker: &mut Checker,
    records: &records::Records,
    udon_int: Option<P<Type>>,
    scope: &JsonScope<'_>,
    ty: P<Type>,
    outer: &mut Vec<ShapeId>,
) -> Option<Vec<JsonProperty>> {
    let shape = records.shape(checker, ty, udon_int)?;
    if outer.contains(&shape) {
        return None;
    }
    outer.push(shape);
    let mut properties = Vec::new();
    let symbols = checker.get_properties_of_type_exported(ty);
    let fields = &records.shapes[&shape].fields;
    // Preserve declaration order as the fallback for a shape with no local records.
    // Only a widened layout can carry additional properties outside the declared type.
    let listed = symbols.iter().map(|symbol| (symbol.name(), Some(*symbol)));
    // Why the layout: an object with a `toJSON` held as a narrower type shares its layout with
    // the objects of that type, which then has the field.
    if fields.iter().any(|field| is_to_json_name(&field.name))
        && !symbols.iter().any(|symbol| is_to_json_name(symbol.name()))
    {
        scope.to_json_refused.set(true);
        return None;
    }
    let extra = fields
        .iter()
        .filter(|field| {
            records.widened.contains(&shape)
                && !symbols.iter().any(|symbol| symbol.name() == field.name)
        })
        .map(|field| (field.name.as_str(), None));
    for (name, symbol) in listed.chain(extra) {
        if name == "__proto__" {
            return None;
        }
        let field = fields.iter().find(|field| field.name == name)?;
        // Why refused: the property may hold a function, which `JSON.stringify` calls.
        if is_to_json_name(name) && !symbol.is_some_and(|symbol| is_data(checker, symbol)) {
            scope.to_json_refused.set(true);
            return None;
        }
        let optional = field.optional || field.ty.undefined;
        let present = ValueType {
            null: false,
            undefined: false,
            ..field.ty
        };
        let kind = if let Some(kind) = value_json_kind(present) {
            kind
        } else if let Some(PayloadKind::View(view)) = present.payload {
            // Why only through a `toJSON`: the properties of an instance are those of the class it
            // was built by, which the view's one layout does not list.
            let nested = crate::check::element_types::symbol_type(checker, symbol?);
            let nested = checker.get_non_nullable_type(nested);
            let owner = to_json_owner(checker, records, udon_int, scope, nested)?;
            let made = to_json_made(checker, records, udon_int, scope, owner, outer)?;
            if viewed(&made) != Some(view) {
                return None;
            }
            JsonValueKind::Made(made)
        } else if matches!(present.payload, Some(PayloadKind::Object(_))) {
            let symbol = symbol?;
            let nested = crate::check::element_types::symbol_type(checker, symbol);
            let nested = checker.get_non_nullable_type(nested);
            // Why the class's own list: its keys are the ones its declaration defines, in that
            // order, whatever the type lists.
            if let Some((_, _, child)) = scope
                .source_shapes
                .iter()
                .find(|(_, own, _)| *own == nested)
            {
                instance_value(checker, records, udon_int, scope, nested, *child, outer)?
            } else if let Some(owner) = to_json_owner(checker, records, udon_int, scope, nested) {
                JsonValueKind::Made(to_json_made(
                    checker, records, udon_int, scope, owner, outer,
                )?)
            } else if let Some(shape) = records
                .shape(checker, nested, udon_int)
                .filter(|&shape| holds_itself(records, shape))
            {
                again(checker, records, udon_int, scope, nested, shape)?;
                JsonValueKind::Again(shape)
            } else {
                let shape = records.shape(checker, nested, udon_int)?;
                let properties = made_properties(checker, records, udon_int, scope, nested, outer)?;
                nested_value(shape, JsonOrder::Shape, properties)
            }
        } else if matches!(
            present.payload,
            Some(PayloadKind::Array(
                ArrayElementKind::Object(_) | ArrayElementKind::View(_)
            ))
        ) {
            let nested = crate::check::element_types::symbol_type(checker, symbol?);
            let nested = checker.get_non_nullable_type(nested);
            let rows = rows_made(checker, records, udon_int, scope, nested, outer)?;
            match (&rows, present.payload) {
                (
                    JsonRows::ClosedView { view, .. },
                    Some(PayloadKind::Array(ArrayElementKind::View(held))),
                ) if *view == held => {}
                (
                    JsonRows::Single(_) | JsonRows::Again(_),
                    Some(PayloadKind::Array(ArrayElementKind::Object(_))),
                ) => {}
                (
                    JsonRows::Single(made),
                    Some(PayloadKind::Array(ArrayElementKind::View(held))),
                ) if viewed(made) == Some(held) => {}
                _ => return None,
            }
            JsonValueKind::MadeRows(rows)
        } else {
            return None;
        };
        properties.push(JsonProperty {
            name: name.to_owned(),
            target: ObjectFieldTarget {
                shape,
                field: field.identity,
            },
            kind,
            nullable: field.ty.null,
            optional,
            constructed: false,
        });
    }
    outer.pop();
    Some(index_keys_first(properties))
}
