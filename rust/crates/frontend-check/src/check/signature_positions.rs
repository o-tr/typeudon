//! How many argument positions a signature types. Why not its parameters: a rest parameter typed
//! as a tuple, `...[a, b]: [N, W]`, is one parameter and several positions. Every loop over a
//! signature's positions asks here.

use tsrs_checker::{Checker, Signature, TypeFlags};
use tsrs_core::P;

/// The positions that the parameters of `signature` give a type of their own. A rest parameter
/// of an array type is one, whose type every later argument has too.
pub(super) fn count(checker: &mut Checker, signature: P<Signature>) -> usize {
    let parameters = signature.parameters();
    let Some(&last) = parameters.last() else {
        return 0;
    };
    if !signature.has_rest_parameter() {
        return parameters.len();
    }
    let ty = crate::check::element_types::symbol_type(checker, last);
    let members = if ty.flags().intersects(TypeFlags::Union) {
        ty.types().to_vec()
    } else {
        vec![ty]
    };
    let elements = members
        .into_iter()
        .filter(|&member| tsrs_checker::is_tuple_type_exported(member))
        .filter_map(|member| member.target())
        .map(|tuple| tuple.as_tuple_type().element_flags().len())
        .max()
        .unwrap_or(1);
    parameters.len() - 1 + elements.max(1)
}

/// The positions of `taking` that a call through `passing` can fill: its own, and for a rest
/// parameter every one that `passing` has.
pub(super) fn filled(checker: &mut Checker, taking: P<Signature>, passing: P<Signature>) -> usize {
    let own = count(checker, taking);
    if checker.has_effective_rest_parameter_exported(taking) {
        own.max(count(checker, passing))
    } else {
        own
    }
}

/// The positions that both signatures type.
pub(super) fn shared(checker: &mut Checker, one: P<Signature>, other: P<Signature>) -> usize {
    filled(checker, one, other).min(filled(checker, other, one))
}
