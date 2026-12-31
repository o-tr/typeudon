//! Reads of a place declared as a union of literals (`"a" | "zz" | "q"`, an enum) that the
//! checker narrowed to fewer of them. The checker keeps that narrowing across a call or a write
//! through another reference, and what it says of the literals decides which keys, cases and
//! narrower places the program is admitted with, so `analysis::stale_narrowings` refuses a read
//! that relies on it where the place may have changed.
//!
//! The same goes for a union of objects (`[number] | [number, number]`): a read that lost one of
//! them relies on the ones left.

use super::declared_types::{
    declared_type, declared_value, element_source_type, element_type, member_of, members,
    position_in,
};
use super::mixed_reads::{property_reference, read_span, reference};
use super::records::FieldRole;
use super::registration::SymbolAt;
use super::value_flow::{HeldObjects, Object};
use super::*;
use crate::files::GlobalPosition as _;
use crate::site::Site;
use crate::wrappers;
use tsrs_checker::LiteralValue;

/// A header selected from a narrowed immutable literal read relies on the
/// value at this occurrence, not on the physical type of its destination.
/// Keep that read for the ordinary stale-narrowing walk; this is a request
/// for the checked value, not a proof that the narrowing is still true.
pub(super) fn require_narrowed_literal(
    checker: &mut Checker,
    node: P<Node>,
    source: &str,
    checked: &mut CheckedSource,
    expected: &super::variants::TagLiteral,
) -> bool {
    if !matches!(expected, super::variants::TagLiteral::String(_))
        || super::held_literal::constant_at(checker, node).is_none()
    {
        return false;
    }
    let Some(Some(declared)) = declared_type(checker, node) else {
        return false;
    };
    let current = read_type(checker, node);
    let Some(count) = declared_literals(declared, false) else {
        return false;
    };
    if !narrows(declared, current, count)
        || super::variants::tag_literal(checker, current).as_ref() != Some(expected)
    {
        return false;
    }
    let (Some(read), Some(claim)) = (read_span(node, source), claimed_values(current)) else {
        return false;
    };
    checked.literal_reads.insert(read);
    checked.claimed_reads.insert(read, claim);
    checked
        .read_references
        .insert(read, reference(checker, node, &checked.reference_numbers));
    true
}

pub fn check_node(
    checker: &mut Checker,
    node: P<Node>,
    native_types: &[(P<Type>, NativeKind)],
    source: &str,
    elements: super::strict_reads::Elements<'_>,
    checked: &mut CheckedSource,
    metadata_error: &mut Option<anyhow::Error>,
) {
    if predicate_narrows_elements(checker, node) {
        metadata_error.get_or_insert_with(narrowed_elements);
        return;
    }
    if node.kind() == Kind::BindingElement {
        binding_element(checker, node, native_types, source, checked);
        return;
    }
    let Some(mut found) = declared_type(checker, node) else {
        return;
    };
    // Why the arm the checker sees for a token: `value_kind` follows a token replaced after
    // its kind was tested, and the walk cannot judge a read of its getter.
    if node.kind() == Kind::PropertyAccessExpression {
        let access = node.as_property_access_expression();
        if declared_value(checker, access.expression())
            .is_some_and(|object| holds_tokens(checker, object, native_types))
        {
            let object = checker.type_at(access.expression());
            found = member_of(checker, object, Some(access.name().text()), None);
        }
    }
    record_claim(checker, node, source, checked);
    let Some(declared_type) = found else {
        // Nothing says what the place may hold, so a literal read of it is judged as narrowed.
        let current = checker.type_at(node);
        if (literal_members(current) > 0
            || current.flags().intersects(TypeFlags::BooleanLiteral)
            || only_absent(current))
            && let Some(read) = read_span(node, source)
        {
            checked.literal_reads.insert(read);
            checked
                .read_references
                .insert(read, reference(checker, node, &checked.reference_numbers));
        }
        return;
    };
    let token = holds_tokens(checker, declared_type, native_types);
    // Why the arms of a token count like literals: which of them it was narrowed to decides
    // which getters are admitted.
    // Why without a bound for any other type, a `string` among them: a test or an assignment
    // narrows it to literals just as it narrows a union of them, and a key or a case then relies
    // on those.
    let spelled = declared_literals(declared_type, token);
    let declared = spelled.unwrap_or(usize::MAX);
    // Why the whole access: the name alone of `a.b` has the same type and no use of its own.
    let Some(read) = read_span(node, source) else {
        return;
    };
    let current = read_type(checker, node);
    // Why only a union of literals: a missing value of any other type is a value like another
    // where the code takes it, and what needs a present one asks for a proof of its own.
    let (declared_type, current) = if !token
        && (spelled.is_some()
            || members(&declared_type)
                .iter()
                .any(|member| member.flags().intersects(TypeFlags::BooleanLiteral)))
    {
        super::strict_reads::with_missing(checker, node, declared_type, current, elements)
    } else {
        (declared_type, current)
    };
    // Why at once and not left to the walk of the changes: it follows the place, and what such
    // a read relies on is in each element, where a `for...of` or a method reads it at no type
    // that could be compared.
    if narrows_elements(checker, declared_type, current) {
        metadata_error.get_or_insert_with(narrowed_elements);
        return;
    }
    let narrowed = if token {
        current != declared_type
    } else {
        narrows(declared_type, current, declared) || loses_truth(declared_type, current)
    };
    // Why any use: the lowering decides which reads are tests, a truth test among them.
    // A complete primitive domain can be tested for absence regardless of
    // how many literals it holds. Only the comparisons below distinguish
    // literals. A read missing any non-absent arm proves neither here.
    if (spelled.is_none() || !token && !narrowed)
        && (nullability::may_be_null(declared_type) || nullability::may_be_undefined(declared_type))
        && is_whole_primitive(declared_type, current)
    {
        checked
            .tests
            .insert(read, tested_place(node, declared_type, current, false));
        checked
            .read_references
            .insert(read, reference(checker, node, &checked.reference_numbers));
    }
    // Why apart from `narrowed`: `literals` counts neither, and whatever takes the read without
    // them relies on the value being there.
    // Why asked of the receiver as it is here too: a test of its discriminant can leave a member
    // that never is absent, and no test of the place made that narrowing.
    let own = (node.kind() == Kind::PropertyAccessExpression)
        .then(|| {
            let access = node.as_property_access_expression();
            let object = checker.type_at(access.expression());
            member_of(checker, object, Some(access.name().text()), None)
        })
        .flatten()
        .unwrap_or(declared_type);
    let dropped = drops_absent(declared_type, current)
        && (literal_members(current) > 0
            || drops_absent(own, current) && relies_on_presence(declared_type, current));
    // Why apart: a type that spells no literal is narrowed by the test itself, as `end === 0`
    // narrows a `number`, so the walk has to know which place that test is of. It is no
    // test of literals: the unequal side and the other forms of this read say nothing of which
    // literal the value is, and would end an outdated narrowing.
    let establishes = spelled.is_none() && !narrowed && !(dropped && literal_members(current) > 0);
    if declared < 2 && !dropped && !narrowed {
        return;
    }
    let used = wrappers::outer(node, wrappers::TYPED);
    let Some(parent) = used.parent() else {
        return;
    };
    let tested = match parent.kind() {
        Kind::TypeOfExpression => true,
        Kind::BinaryExpression => compares(parent),
        Kind::SwitchStatement => !narrowed,
        _ => false,
    };
    // Why not a `const`: nothing replaces its object, and what it was given is a read of its own.
    if !token
        && drops_object(checker, declared_type, current)
        && !reads_member(checker, used)
        && !super::absent_values::is_const_binding(checker, node)
    {
        // Why another value counts as a use: the test narrows it by the type of this one.
        let tested = crate::check::tested::is_condition(used)
            || tested
                && (parent.kind() != Kind::BinaryExpression
                    || compares_with_absent(checker, parent, used));
        if tested {
            return;
        }
        checked.literal_reads.insert(read);
    } else if establishes && (tested || !dropped) {
        let Ok(before) = value_type(current, None) else {
            return;
        };
        if !tested {
            return;
        }
        checked.tested_types.entry(read).or_insert(before);
        if parent.kind() == Kind::TypeOfExpression
            && (current != declared_type
                || matches!(before.payload, Some(crate::hir::PayloadKind::Mixed(_))))
        {
            checked.whole_kind_tests.insert(read, whole_kinds(current));
        }
        // Why comparisons alone: a `typeof` or a `switch` subject is narrowed by it.
        if parent.kind() == Kind::BinaryExpression && current == declared_type {
            checked.unnarrowed_tests.insert(read);
        }
    } else if tested {
        // A comparison of the token itself rests on no arm.
        if token {
            return;
        }
        // Why: a test of the only literal says nothing of which one the value is.
        if declared < 2 {
            return;
        }
        let Ok(before) = value_type(current, None) else {
            return;
        };
        // Why not over another record: this one knows no `udonint`.
        checked.tested_types.entry(read).or_insert(before);
        // Why: a test of a type that already lacks literals says nothing of them. Why any
        // member and not only a literal: a null or `typeof` test renews what such a type says,
        // and an arm that spells none, as `number` beside `"a"`, may be back by then.
        if parent.kind() == Kind::TypeOfExpression {
            checked.whole_kind_tests.insert(read, whole_kinds(current));
        }
        if narrowed || lacks_a_member(declared_type, current) {
            checked.narrowed_literal_tests.insert(read);
        } else {
            checked
                .tests
                .insert(read, tested_place(node, declared_type, current, true));
        }
    } else if narrowed || dropped {
        // Why every read, whatever its use could take: only the checker says what follows from the
        // value in a generic call, a template or a copy, so an outdated one is typed as declared
        // in the next attempt (`declared_reads`) instead of being judged by its use here.
        checked.literal_reads.insert(read);
        if matches!(current.flags(), TypeFlags::Null | TypeFlags::Undefined) {
            checked
                .presence_reads
                .insert(read, value_type(current, None).ok());
        } else if !narrowed {
            checked
                .presence_reads
                .insert(read, without_absence(declared_type, current));
        }
    } else {
        return;
    }
    checked
        .read_references
        .insert(read, reference(checker, node, &checked.reference_numbers));
}

/// The checked domain at an implicitly evaluated store target, not its write type.
pub(super) fn evaluated_target_domain(
    checker: &mut Checker,
    target: P<Node>,
) -> Option<crate::hir::TestedPlace> {
    // A logical assignment target is typed as a write, not as its
    // evaluated read. Ask the checker's actual incoming flow occurrence.
    // Without one, the declared write type proves nothing about exclusions.
    // The flow query is the checker's own property-read query. Do not
    // reconstruct the distinct local/capture flow-container or array rules.
    if target.kind() != Kind::PropertyAccessExpression {
        return None;
    }
    target.flow_node()?;
    let declared = declared_type(checker, target)??;
    let before = checker.get_flow_type_of_reference(target, declared);
    is_whole_primitive(declared, before).then(|| tested_place(target, declared, before, true))
}

/// The type at a read is what the rest of the compiler takes the value to be, so it is what a
/// test run checks the value against.
fn read_type(checker: &mut Checker, node: P<Node>) -> P<Type> {
    if node.parent().is_some_and(|parent| {
        parent.kind() == Kind::ShorthandPropertyAssignment && parent.name() == Some(node)
    }) {
        crate::check::element_types::shorthand_value_type(checker, node)
    } else {
        checker.type_at(node)
    }
}

fn record_claim(checker: &mut Checker, node: P<Node>, source: &str, checked: &mut CheckedSource) {
    // Why not a tuple's member: `push` changes its `length` and leaves its type, so the literal
    // type of the length is no fact of the value.
    if node.kind() == Kind::PropertyAccessExpression {
        let receiver = checker.type_at(node.as_property_access_expression().expression());
        if crate::check::arrays::is_tuple(receiver) {
            return;
        }
    }
    let current = read_type(checker, node);
    if let Some(read) = read_span(node, source)
        && let Some(values) = claimed_values(current)
    {
        checked.claimed_reads.insert(read, values);
    }
}

/// The values of a type made of primitives alone: `null` (`undefined` too), `true`, `false`,
/// `number`, `string`, `n:<bits of the Double>` and `s:<UTF-16 units>`. `None` for any other
/// type, whose values a test run cannot tell apart.
fn claimed_values(ty: P<Type>) -> Option<crate::hir::ClaimedType> {
    use crate::hir::Admitted;
    let mut values = Vec::new();
    let mut admits = Vec::new();
    let mut absent = false;
    // Why a limit: every read of the type keeps its own list, in builds without `--claims` too.
    if members(&ty).len() > 64 {
        return None;
    }
    for member in members(&ty) {
        let flags = member.flags();
        if nullability::is_nullish(*member) {
            absent = true;
        } else if flags.intersects(TypeFlags::StringLiteral) {
            let Some(LiteralValue::String(text)) = member.as_literal_type().value() else {
                return None;
            };
            if !exact_literal_string(text) {
                return None;
            }
            admits.push(Admitted::String(text.encode_utf16().collect()));
            let units = text.encode_utf16().map(|unit| format!("{unit:04x}"));
            values.push(format!("s:{}", units.collect::<String>()));
        } else if flags.intersects(TypeFlags::NumberLiteral) {
            let Some(LiteralValue::Number(number)) = member.as_literal_type().value() else {
                return None;
            };
            values.push(format!("n:{:x}", number.0.to_bits()));
            admits.push(Admitted::Number(number.0.to_bits()));
            // Why both: the literal type `0` holds `-0` too.
            if number.0 == 0.0 {
                values.push(format!("n:{:x}", (-number.0).to_bits()));
                admits.push(Admitted::Number((-number.0).to_bits()));
            }
        } else if flags.intersects(TypeFlags::BooleanLiteral) {
            let Some(LiteralValue::Boolean(truth)) = member.as_literal_type().value() else {
                return None;
            };
            values.push(truth.to_string());
        } else if flags == TypeFlags::String {
            values.push("string".to_string());
            admits.push(Admitted::AnyString);
        } else if flags == TypeFlags::Number {
            values.push("number".to_string());
            admits.push(Admitted::AnyNumber);
        } else {
            return None;
        }
    }
    values.sort_unstable();
    values.dedup();
    if values.is_empty() && !absent {
        return None;
    }
    if absent {
        values.push("null".to_string());
    }
    Some(crate::hir::ClaimedType {
        origin: (0, 0),
        observation: crate::hir::ReadObservation::Value,
        values: values.join(" ").into(),
        absent,
        admits: admits.into(),
    })
}

/// Whether `current` holds one of `true` and `false` where `declared_type` holds both.
fn loses_truth(declared_type: P<Type>, current: P<Type>) -> bool {
    let truths = |ty: P<Type>| {
        members(&ty)
            .iter()
            .filter(|member| member.flags().intersects(TypeFlags::BooleanLiteral))
            .count()
    };
    truths(current) == 1 && truths(declared_type) == 2
}

/// `const { u } = h`, which reads `h.u` at the type the checker narrowed it to and declares
/// `u` of it. The pattern's read is lowered with the element's span.
fn binding_element(
    checker: &mut Checker,
    node: P<Node>,
    native_types: &[(P<Type>, NativeKind)],
    source: &str,
    checked: &mut CheckedSource,
) {
    let Some(pattern) = node.parent().filter(|pattern| {
        matches!(
            pattern.kind(),
            Kind::ObjectBindingPattern | Kind::ArrayBindingPattern
        )
    }) else {
        return;
    };
    let Some(owner) = pattern.parent() else {
        return;
    };
    // A parameter pattern takes apart a value no test has narrowed.
    if owner.kind() != Kind::BindingElement && owner.initializer().is_none() {
        return;
    }
    let Some(name) = node.name().filter(|name| name.kind() == Kind::Identifier) else {
        return;
    };
    let Some(declared_type) = element_source_type(checker, node) else {
        let current = checker.type_at(name);
        if literal_members(current) > 0
            && let Some(read) = read_span(node, source)
        {
            checked.literal_reads.insert(read);
            checked
                .read_references
                .insert(read, reference(checker, node, &checked.reference_numbers));
        }
        return;
    };
    let initializer = owner.initializer();
    let property = initializer.and_then(|initializer| {
        let object = checker.type_at(initializer);
        if pattern.kind() == Kind::ObjectBindingPattern {
            let key = node.as_binding_element().property_name().unwrap_or(name);
            checker.get_property_of_type(object, key.text())
        } else {
            // A tuple position, which is stored as a field.
            checker.get_property_of_type(object, &position_in(pattern, node))
        }
    });
    let token = holds_tokens(checker, declared_type, native_types);
    let declared = declared_literals(declared_type, token).unwrap_or(usize::MAX);
    let current = checker.type_at(name);
    let narrowed = if token {
        current != declared_type
    } else {
        narrows(declared_type, current, declared) || loses_truth(declared_type, current)
    };
    // Why not beside a default: that is what takes the absent value.
    let dropped = drops_absent(declared_type, current)
        && (literal_members(current) > 0
            || node.initializer().is_none() && relies_on_presence(declared_type, current));
    if !narrowed && !dropped {
        return;
    }
    let Some(read) = read_span(node, source) else {
        return;
    };
    checked.literal_reads.insert(read);
    if !narrowed {
        checked
            .presence_reads
            .insert(read, without_absence(declared_type, current));
    }
    // Why no property for a nested element: the initializer of its pattern is the default, not
    // what it reads. Its own reference is then one no store has, so any store of the field or
    // the variable ends the narrowing.
    let reference = match initializer.zip(property) {
        Some((initializer, property)) if owner.kind() != Kind::BindingElement => {
            property_reference(checker, initializer, property, &checked.reference_numbers)
        }
        _ => reference(checker, node, &checked.reference_numbers),
    };
    checked.read_references.insert(read, reference);
}

/// Whether the binary expression `node` tests two values for equality.
fn compares(node: P<Node>) -> bool {
    matches!(
        node.as_binary_expression().operator_token().kind(),
        Kind::EqualsEqualsEqualsToken
            | Kind::ExclamationEqualsEqualsToken
            | Kind::EqualsEqualsToken
            | Kind::ExclamationEqualsToken
    )
}

/// Whether `ty` is the `DataToken` union, `null` and `undefined` aside.
fn holds_tokens(
    checker: &mut Checker,
    ty: P<Type>,
    native_types: &[(P<Type>, NativeKind)],
) -> bool {
    if !ty.flags().intersects(TypeFlags::Union) {
        return false;
    }
    let present = checker.get_non_nullable_type(ty);
    super::types::native_kind(checker, present, native_types) == Some(NativeKind::Token)
}

fn narrowed_elements() -> anyhow::Error {
    crate::hir::Unsupported::reject(
        "an array whose element type a test narrowed (as `every` with a type predicate does) is unsupported: test each element where it is read",
    )
}

/// Whether `node` is a function whose type predicate narrows the elements of an array it is given.
/// Why at the function: `filter` and `find` hand the narrowed rows of an array on at a new type,
/// without a read of any place that was narrowed.
fn predicate_narrows_elements(checker: &mut Checker, node: P<Node>) -> bool {
    if !tsrs_ast::is_function_like(node) || node.body().is_none() {
        return false;
    }
    let signature = checker.get_signature_from_declaration_exported(node);
    let Some(predicate) = checker.get_type_predicate_of_signature_exported(signature) else {
        return false;
    };
    let (Some(parameter), Some(target)) = (
        predicate
            .parameter_index()
            .and_then(|position| signature.parameters().get(position).copied()),
        predicate.type_(),
    ) else {
        return false;
    };
    let given = checker.get_type_of_symbol_exported(parameter);
    let given = checker.get_non_nullable_type(given);
    let target = checker.get_non_nullable_type(target);
    narrows_elements(checker, given, target)
}

/// Whether an array of `declared` is read with fewer literals for its elements, or as one without
/// `undefined`. Why the latter: what skips holes takes the element type for a proof that a missing
/// element is one, and a store through the declared type may follow the test. An `unknown[]` does not
/// count: only `every` narrows one, and that call asks what the array's stores hold.
fn narrows_elements(checker: &mut Checker, declared: P<Type>, current: P<Type>) -> bool {
    if current == declared {
        return false;
    }
    let (Some(element), Some(left)) = (
        element_type(checker, declared),
        element_type(checker, current),
    ) else {
        return false;
    };
    let count = declared_literals(element, false).unwrap_or(0);
    narrows(element, left, count)
        || loses_truth(element, left)
        || nullability::says_undefined(checker, element) && !nullability::may_be_undefined(left)
}

/// The number of literals `ty` is made of, `null` and `undefined` aside, or `None` where it
/// also holds something else. Booleans are left out: `boolean` is itself such a union.
fn literals(ty: P<Type>) -> Option<usize> {
    let members = if ty.flags().intersects(TypeFlags::Union) {
        ty.types()
    } else {
        std::slice::from_ref(&ty)
    };
    let mut count = 0;
    for member in members {
        let flags = member.flags();
        if nullability::is_nullish(*member) || flags.intersects(TypeFlags::Never) {
            continue;
        }
        if !flags.intersects(
            TypeFlags::StringLiteral | TypeFlags::NumberLiteral | TypeFlags::BigIntLiteral,
        ) {
            return None;
        }
        count += 1;
    }
    Some(count)
}

/// How many literals a read of `ty` can be narrowed out of. A union that holds other kinds beside
/// them (`"a" | "b" | number`) has no number of its own: a key or a case chosen by the literals
/// left of it relies on those.
fn declared_literals(ty: P<Type>, token: bool) -> Option<usize> {
    literals(ty)
        .or_else(|| token.then_some(2))
        .or_else(|| (literal_members(ty) > 0).then_some(usize::MAX))
}

/// Whether the type `current` of a read leaves out something of `declared_type` that a use of the
/// literals left relies on.
fn narrows(declared_type: P<Type>, current: P<Type>, declared: usize) -> bool {
    current != declared_type
        && match literals(current) {
            // Why none left counts too: what takes the read is then typed by its other
            // operands alone, as `u ?? "a"` of a `u` that is `null`.
            Some(count) => count < declared,
            // Why apart: other kinds are still there, and one literal less beside them is as
            // much relied on (`"b" | number` after `!== "a"`).
            // Which are gone, not how many: `number` can lend the current type another one.
            None => {
                // Booleans are literals too: once no other kind is left beside them, a
                // template of the value names its two texts.
                let boolean =
                    |member: &P<Type>| member.flags().intersects(TypeFlags::BooleanLiteral);
                let spelled = members(&declared_type).iter().any(boolean)
                    && members(&current).iter().all(|member| {
                        boolean(member) || is_literal(*member) || nullability::is_nullish(*member)
                    });
                let current = members(&current);
                members(&declared_type).iter().any(|member| {
                    (spelled && !nullability::is_nullish(*member) || is_literal(*member))
                        && !current.contains(member)
                })
            }
        }
}

/// Whether an arm of the union `declared` that is an object is excluded by `current`, the type of
/// a read of the place. Two of them can share a layout, `[number]` and `[number, number]` for
/// one, so nothing after the check tells them apart. Why no function: its layout tells it apart.
/// Why not where only primitives are left: the kind of the value tells an object from those.
fn drops_object(checker: &mut Checker, declared: P<Type>, current: P<Type>) -> bool {
    let left = members(&current);
    let mut present = left
        .iter()
        .filter(|arm| !nullability::is_nullish(**arm))
        .peekable();
    let primitives =
        present.peek().is_some() && present.all(|arm| arm.flags().intersects(TypeFlags::Primitive));
    current != declared
        && !primitives
        && declared.flags().intersects(TypeFlags::Union)
        && declared.types().iter().any(|&arm| {
            arm.flags().intersects(TypeFlags::Object)
                && !super::function_tags::is_function_value_type(checker, arm)
                && !checker.is_type_assignable_to_exported(arm, current)
        })
}

/// Whether `used` is only the object that a member is read of. Why that relies on nothing: the
/// member is a place of its own, and what it was declared to hold is asked of every arm. Why not
/// a position or a method of an array: those are typed by the arm that is left alone.
fn reads_member(checker: &mut Checker, used: P<Node>) -> bool {
    let Some(parent) = used.parent() else {
        return false;
    };
    let named = parent.kind() == Kind::PropertyAccessExpression;
    if !named && parent.kind() != Kind::ElementAccessExpression || parent.expression() != Some(used)
    {
        return false;
    }
    let called = parent.parent().is_some_and(|call| {
        call.kind() == Kind::CallExpression && call.as_call_expression().expression() == parent
    });
    if named && !called {
        return true;
    }
    let object = checker.type_at(used);
    let object = checker.get_non_nullable_type(object);
    !members(&object)
        .iter()
        .any(|&arm| checker.is_array_like_type_exported(arm))
}

/// Whether `binary` compares with a written `null` or `undefined`.
fn compares_with_absent(checker: &mut Checker, binary: P<Node>, used: P<Node>) -> bool {
    let binary = binary.as_binary_expression();
    let other = if binary.left() == used {
        binary.right()
    } else {
        binary.left()
    };
    only_absent(checker.type_at(other))
}

/// Whether `ty` holds nothing but `null` and `undefined`, or nothing at all.
fn only_absent(ty: P<Type>) -> bool {
    members(&ty).iter().all(|member| {
        nullability::is_nullish(*member) || member.flags().intersects(TypeFlags::Never)
    })
}

/// The kinds `ty` holds as the whole primitive, spelling no literal of them: a test of one of
/// them says all there is to know of the value, whatever literals the other kinds lost. Why of
/// the type before the test, not the declared one: the test keeps what an earlier narrowing
/// made of its kind, as `"a"` of a `string`.
fn whole_kinds(ty: P<Type>) -> Vec<ScalarKind> {
    let narrower_string =
        TypeFlags::StringLiteral | TypeFlags::TemplateLiteral | TypeFlags::StringMapping;
    let holds = |flags: TypeFlags| {
        members(&ty)
            .iter()
            .any(|member| member.flags().intersects(flags))
    };
    [
        (ScalarKind::String, TypeFlags::String, narrower_string),
        (
            ScalarKind::Number,
            TypeFlags::Number,
            TypeFlags::NumberLiteral,
        ),
        (
            ScalarKind::BigInt,
            TypeFlags::BigInt,
            TypeFlags::BigIntLiteral,
        ),
    ]
    .into_iter()
    .filter(|&(_, whole, narrower)| holds(whole) && !holds(narrower))
    .map(|(kind, _, _)| kind)
    .collect()
}

fn is_literal(ty: P<Type>) -> bool {
    ty.flags()
        .intersects(TypeFlags::StringLiteral | TypeFlags::NumberLiteral | TypeFlags::BigIntLiteral)
}

/// Whether `current` leaves out a member of `declared_type`, `null` and `undefined` aside.
fn lacks_a_member(declared_type: P<Type>, current: P<Type>) -> bool {
    let current = members(&current);
    members(&declared_type)
        .iter()
        .any(|member| !nullability::is_nullish(*member) && !current.contains(member))
}

/// Whether a read of the type `current`, which lacks `null` or `undefined` that the place
/// allows, relies on that. A literal left does. Otherwise only a primitive with no member gone:
/// an absent one is a value like another where the code takes it, while the use of an absent
/// object is refused unless something proves it present.
fn relies_on_presence(declared_type: P<Type>, current: P<Type>) -> bool {
    literal_members(current) > 0 || is_whole_primitive(declared_type, current)
}

/// Whether `current` is one primitive kind that lacks nothing of `declared_type` but what is
/// absent.
fn is_whole_primitive(declared_type: P<Type>, current: P<Type>) -> bool {
    !lacks_a_member(declared_type, current)
        && value_type(current, None)
            .is_ok_and(|ty| matches!(ty.payload, Some(crate::hir::PayloadKind::Scalar(_))))
}

/// `current` as stored, where only absence separates it from `declared_type`. Why no other
/// member may be gone: ruling out one of several objects says more than the kinds of the stored
/// form, which a write of that object would keep.
fn without_absence(declared_type: P<Type>, current: P<Type>) -> Option<crate::hir::ValueType> {
    (!lacks_a_member(declared_type, current))
        .then(|| value_type(current, None).ok())
        .flatten()
}

/// Whether `current` leaves out `null` or `undefined` that `declared_type` allows. Why each
/// apart: a `void` left in the type still admits `undefined` after `null` is gone.
fn drops_absent(declared_type: P<Type>, current: P<Type>) -> bool {
    nullability::may_be_null(declared_type) && !nullability::may_be_null(current)
        || nullability::may_be_undefined(declared_type) && !nullability::may_be_undefined(current)
}

/// The string, number and `bigint` literals among the members of `ty`.
fn literal_members(ty: P<Type>) -> usize {
    members(&ty)
        .iter()
        .filter(|member| is_literal(**member))
        .count()
}

/// What the checker's type `current` of the test's subject `node` leaves of its place.
fn tested_place(
    node: P<Node>,
    declared: P<Type>,
    current: P<Type>,
    literals: bool,
) -> crate::hir::TestedPlace {
    crate::hir::TestedPlace {
        literals,
        // Why the place too: what it never allows needs no test, whatever its stored form.
        null: nullability::may_be_null(current) || !nullability::may_be_null(declared),
        // Why not for an element: a hole or an index past the end is `undefined`, whatever
        // the array declares.
        undefined: nullability::may_be_undefined(current)
            || node.kind() != Kind::ElementAccessExpression
                && !nullability::may_be_undefined(declared),
    }
}

/// The checker spells a lone surrogate with a sentinel code point, not as itself.
pub(super) fn exact_literal_string(text: &str) -> bool {
    !text.contains(|c| ('\u{fdd0}'..='\u{fdef}').contains(&c))
}

pub struct FreshRecordProof<'a> {
    pub checker: &'a mut Checker,
    pub nodes: &'a [P<Node>],
    pub source: &'a str,
    pub records: &'a records::Records,
    pub facts: &'a ObjectFacts,
    pub held: &'a mut HeldObjects,
}

impl FreshRecordProof<'_> {
    /// Whether the member read `node` reads a fresh record's actual field value, at the checked
    /// field identity, and no holder writes that field after construction.
    pub fn member(
        &mut self,
        node: P<Node>,
        receiver: P<Node>,
        name: P<Node>,
        member: &str,
    ) -> bool {
        let Some(start) = name.global_pos() else {
            return false;
        };
        let offset = InstancePosition::authored(tsrs_scanner::skip_trivia(self.source, start));
        let Some(&target) = self.facts.object_field_references.get(&offset) else {
            return false;
        };
        let read_type = self.checker.type_at(node);
        let Some(objects) = self.held.of(self.checker, self.nodes, receiver) else {
            return false;
        };
        if objects.is_empty() {
            return false;
        }
        for object in objects {
            let Object::Literal(literal) = object else {
                return false;
            };
            if literal.kind() != Kind::ObjectLiteralExpression {
                return false;
            }
            let Some(site) = Site::of_tsrs_expr(self.source, literal) else {
                return false;
            };
            let Some(&shape) = self.facts.record_literals.get(&site) else {
                return false;
            };
            if shape != target.shape {
                return false;
            }
            let Some(record) = self.records.shapes.get(&shape) else {
                return false;
            };
            let Some(field) = record.field_named(member) else {
                return false;
            };
            if field.role != FieldRole::Declared || field.identity != target.field {
                return false;
            }
            if !self.literal_field(literal, member, read_type, 0)
                || !self.literal_unwritten(literal, member)
            {
                return false;
            }
        }
        true
    }

    /// Whether no holder writes `member` of the fresh literal `literal` after construction.
    fn literal_unwritten(&mut self, literal: P<Node>, member: &str) -> bool {
        let Some(allocation) = self.held.allocation(self.checker, self.nodes, literal) else {
            return false;
        };
        if allocation.writes.any {
            return false;
        }
        let Some(stores) = allocation.direct_stores() else {
            return false;
        };
        !allocation.writes.names.contains(member)
            && !stores.iter().any(|store| {
                matches!(
                    &store.part,
                    crate::check::shared_writes::flow::Step::Member(name) if name == member
                )
            })
    }

    /// Whether the last property of `literal` that can define `member` is a plain data property of
    /// a checked type within `read_type`, tracing provable spread sources and refusing an unknown
    /// overwrite, accessor or partial slot.
    fn literal_field(
        &mut self,
        literal: P<Node>,
        member: &str,
        read_type: P<Type>,
        depth: u32,
    ) -> bool {
        if depth > 16 {
            return false;
        }
        if !literal
            .properties()
            .iter()
            .any(|property| property.kind() == Kind::SpreadAssignment)
        {
            let Some(properties) = super::member_writes::plain_properties(literal) else {
                return false;
            };
            for (name, value) in properties.into_iter().rev() {
                if name != member {
                    continue;
                }
                if value.kind() == Kind::MethodDeclaration {
                    return false;
                }
                let value_type = self.checker.type_at(value);
                return self
                    .checker
                    .is_type_assignable_to_exported(value_type, read_type);
            }
            return false;
        }
        for &property in literal.properties().iter().rev() {
            if property.kind() == Kind::SpreadAssignment {
                let Some(operand) = property.expression() else {
                    return false;
                };
                let Some(objects) = self.held.of(self.checker, self.nodes, operand) else {
                    return false;
                };
                if objects.is_empty() {
                    return false;
                }
                let count = objects.len();
                let mut copies = 0usize;
                for object in objects {
                    let Object::Literal(source_literal) = object else {
                        return false;
                    };
                    if source_literal.kind() != Kind::ObjectLiteralExpression {
                        return false;
                    }
                    let Some(site) = Site::of_tsrs_expr(self.source, source_literal) else {
                        return false;
                    };
                    let Some(&shape) = self.facts.record_literals.get(&site) else {
                        return false;
                    };
                    let Some(record) = self.records.shapes.get(&shape) else {
                        return false;
                    };
                    let Some(field) = record.field_named(member) else {
                        continue;
                    };
                    if field.role != FieldRole::Declared || field.may_be_absent() {
                        return false;
                    }
                    if !self.literal_field(source_literal, member, read_type, depth + 1)
                        || !self.literal_unwritten(source_literal, member)
                    {
                        return false;
                    }
                    copies += 1;
                }
                if copies == count {
                    return true;
                }
                if copies != 0 {
                    return false;
                }
                continue;
            }
            let Some(name) = property.name() else {
                return false;
            };
            if name.kind() != Kind::Identifier && name.kind() != Kind::StringLiteral {
                return false;
            }
            if name.text() != member {
                continue;
            }
            let value = if property.kind() == Kind::PropertyAssignment {
                property.as_property_assignment().initializer()
            } else if property.kind() == Kind::ShorthandPropertyAssignment {
                name
            } else {
                return false;
            };
            let value_type = self.checker.type_at(value);
            return self
                .checker
                .is_type_assignable_to_exported(value_type, read_type);
        }
        false
    }
}
