//! Which reads of a union of literals may find nothing, and whether a test rules that out; and
//! the type that any value has where an element read keeps its `undefined`.
//!
//! The programs of the stages type an element read as present, so a test of its presence narrows
//! nothing there. The same text checked with `noUncheckedIndexedAccess` says both. Why elements
//! alone: storing one that may be missing in a variable or a member that excludes `undefined` is
//! refused where it is stored.
use super::registration::SymbolAt as _;
use super::shared_writes::flow::Unchecked;
use super::*;

/// The text with the option on, built when a read first asks.
pub type Strict = std::cell::OnceCell<Option<Unchecked>>;

/// What says whether an element read may find nothing.
#[derive(Clone, Copy)]
pub struct Elements<'a> {
    pub strict: &'a Strict,
    /// The host lists, whose reads fault instead.
    pub native: native_arrays::Targets,
}

/// What `question` answers of the type that `node` has with the option on, or `None` where the
/// strict program has no such node.
pub(super) fn type_of<R>(
    node: P<Node>,
    strict: &Strict,
    question: impl FnOnce(&mut Checker, P<Type>) -> R,
) -> Option<R> {
    strict
        .get_or_init(|| Unchecked::of(node))
        .as_ref()?
        .with_twin(node, |told, twin| {
            let ty = told.type_at(twin);
            question(told, ty)
        })
}

/// The type of the place that `node` reads and of the read itself, `declared` and `current` in
/// this program, each with the `undefined` that the option adds to it.
pub(super) fn with_missing(
    checker: &mut Checker,
    node: P<Node>,
    declared: P<Type>,
    current: P<Type>,
    elements: Elements<'_>,
) -> (P<Type>, P<Type>) {
    // Why cheap questions first: the first read that asks has the whole text checked again.
    if nullability::may_be_undefined(declared) || !reads_signature(checker, node, elements.native) {
        return (declared, current);
    }
    // Why at its constraint: an instance binds a type parameter that is open here.
    let missing = type_of(node, elements.strict, nullability::says_undefined)
        // Why present where nothing answers: the read then relies on a presence that a change can
        // end, which refuses at worst.
        .unwrap_or(false);
    let undefined = checker.get_undefined_type();
    let mut or_undefined = |ty| checker.get_union_type_exported(&[ty, undefined]);
    let place = or_undefined(declared);
    (
        place,
        if missing {
            or_undefined(current)
        } else {
            current
        },
    )
}

/// Whether the element access `node` is typed by an index signature, that of an array among them,
/// and not by a member that is always there. A host list is typed by one too, but a read outside it
/// faults.
fn reads_signature(checker: &mut Checker, node: P<Node>, native: native_arrays::Targets) -> bool {
    if node.kind() != Kind::ElementAccessExpression {
        return false;
    }
    let access = node.as_element_access_expression();
    let key = access.argument_expression();
    let name = literal_keys::constant_property(checker, key);
    let object = checker.type_at(access.expression());
    let object = checker.get_non_nullable_type(object);
    let arms = if object.flags().intersects(TypeFlags::Union) {
        object.types().to_vec()
    } else {
        vec![object]
    };
    let index = checker.number_type;
    arms.into_iter().any(|arm| {
        let member = name
            .as_deref()
            .is_some_and(|name| checker.get_property_of_type_exported(arm, name).is_some());
        !member
            && !native.faults_outside(arm)
            && checker.get_index_type_of_type(arm, index).is_some()
    })
}
