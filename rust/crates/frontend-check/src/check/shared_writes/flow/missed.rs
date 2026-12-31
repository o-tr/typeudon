//! Whether an expression can answer `undefined` where its type does not say so.
//!
//! The program that is followed here types an element read as present. With
//! `noUncheckedIndexedAccess` the same text says it may miss, through every declaration that is
//! inferred from such a read and every test that rules it out again.

use super::*;
use crate::check::declared_types::members;
use crate::check::shared_writes::widening::{is_primitive, is_reference, spread_length};
use crate::check::{InputProgram, unchecked_input_program};
use crate::files::GlobalPosition as _;

/// Why a limit: `interface L<T> { next?: L<T[]> }` names a new type at every step.
const DEPTH_LIMIT: usize = 8;

/// The same for a type a method writes. Why more: a parameter may be a class of a whole program,
/// which nests deeper than what one store gives and hides nothing.
const WRITTEN_DEPTH_LIMIT: usize = 64;

/// The program with the option on, and its expressions by their place in the text.
pub struct Unchecked {
    program: std::rc::Rc<InputProgram>,
    nodes: HashMap<(Option<u32>, Option<u32>, Kind), P<Node>>,
}

fn place_in_text(node: P<Node>) -> (Option<u32>, Option<u32>, Kind) {
    (node.global_pos(), node.global_end(), node.kind())
}

impl Flow<'_> {
    /// Whether what `written` gives a place of type `place` can be `undefined`, at any depth,
    /// where the place excludes it and the type here does not say so: an element read that
    /// nothing tests, or what is inferred from one. `present` where `written` gives its value
    /// only if it is one, as the left of `??` does.
    pub(super) fn may_be_missed(
        &mut self,
        written: P<Node>,
        place: P<Type>,
        present: bool,
    ) -> bool {
        // What an operator computes is never `undefined`.
        if matches!(origin(written), Origin::Primitive) {
            return false;
        }
        if self.unchecked.is_none() {
            self.unchecked = Unchecked::of(written).map(Box::new);
        }
        // Why true where the text does not answer: the store cannot then be shown present.
        let Some(unchecked) = self.unchecked.as_deref() else {
            return true;
        };
        let checker = &mut *self.checker;
        unchecked
            .with_twin(written, |told, twin| {
                let mut given = told.get_type_at_location(twin);
                let mut plain = checker.get_type_at_location(written);
                if present {
                    given = told.get_non_nullable_type(given);
                    plain = checker.get_non_nullable_type(plain);
                }
                let mut seen = HashSet::default();
                misses(checker, told, place, (plain, given), &mut seen, DEPTH_LIMIT)
            })
            .unwrap_or(true)
    }
}

impl Unchecked {
    /// The corresponding strict value has an additional undefined alternative alongside
    /// the same primitive category. Uses the existing checked twin, not another source graph.
    pub fn adds_undefined(
        &self,
        node: P<Node>,
        promise: bool,
        scalar: crate::hir::ScalarKind,
    ) -> bool {
        let allowed = match scalar {
            crate::hir::ScalarKind::Number => TypeFlags::NumberLike,
            crate::hir::ScalarKind::String => TypeFlags::StringLike,
            crate::hir::ScalarKind::Boolean => TypeFlags::BooleanLike,
            _ => return false,
        };
        self.with_twin(node, |checker, twin| {
            let ty = checker.get_type_at_location(twin);
            let mut absent = false;
            let arms = if promise {
                nullability::beside_undefined(ty)
            } else {
                vec![ty]
            };
            !arms.is_empty()
                && arms.into_iter().all(|ty| {
                    let value = if promise {
                        let Some(element) = checker.get_promised_type_of_promise(ty) else {
                            return false;
                        };
                        element
                    } else {
                        ty
                    };
                    absent |= nullability::may_be_undefined(value);
                    let present = nullability::beside_undefined(value);
                    !present.is_empty() && present.iter().all(|arm| arm.flags().intersects(allowed))
                })
                && absent
        })
        .unwrap_or(false)
    }

    pub fn with_twin<R>(
        &self,
        node: P<Node>,
        question: impl FnOnce(&mut Checker, P<Node>) -> R,
    ) -> Option<R> {
        let &twin = self.nodes.get(&place_in_text(node))?;
        let file = self.program.get_source_file(&crate::check::input_path())?;
        let mut checker = self
            .program
            .get_type_checker_for_file(&self.program.context, file);
        Some(question(&mut checker, twin))
    }

    /// Why built on the first question: it checks the whole text again, and few programs ask.
    pub fn of(node: P<Node>) -> Option<Self> {
        let source = tsrs_ast::get_source_file_of_node(Some(node))?;
        let program = unchecked_input_program(source.text());
        let file = program.get_source_file(&crate::check::input_path())?;
        let mut nodes = Vec::new();
        collect_nodes(file.as_node(), &mut nodes);
        let nodes = nodes
            .into_iter()
            .map(|node| (place_in_text(node), node))
            .collect();
        Some(Self { program, nodes })
    }
}

/// Whether `given`, the type `told` has with the option for what is `plain` without it, can hold a
/// missed read, at any depth, that `plain` does not mention.
pub fn hides_a_missed_read(
    checker: &mut Checker,
    told: &mut Checker,
    plain: P<Type>,
    given: P<Type>,
) -> bool {
    let mut seen = HashSet::default();
    misses(
        checker,
        told,
        plain,
        (plain, given),
        &mut seen,
        WRITTEN_DEPTH_LIMIT,
    )
}

/// Whether `given` can be a tuple of a length that neither `place` nor `plain` lists: the shorter
/// fallback of a read that `plain` takes to find its element.
fn hides_a_length(place: P<Type>, plain: P<Type>, given: P<Type>) -> bool {
    let lists = |ty: P<Type>, length| {
        members(&ty)
            .iter()
            .any(|&arm| !tsrs_checker::is_tuple_type_exported(arm) || spread_length(arm) == length)
    };
    members(&given).iter().any(|&arm| {
        tsrs_checker::is_tuple_type_exported(arm) && {
            let length = spread_length(arm);
            !lists(place, length) && !lists(plain, length)
        }
    })
}

/// Whether `given`, a type of `told`, has `undefined` where `place` excludes it and `plain`, the
/// type of the same value without the option, does not say so: itself, a type argument or a
/// member. What `plain` says, the judgement of types answers. A type nested deeper than `left` is
/// taken to have one. A tuple of a length that neither of the two lists counts as well.
fn misses(
    checker: &mut Checker,
    told: &mut Checker,
    place: P<Type>,
    (plain, given): (P<Type>, P<Type>),
    seen: &mut HashSet<(P<Type>, P<Type>, P<Type>)>,
    left: usize,
) -> bool {
    let types = (
        checker.get_non_nullable_type(place),
        checker.get_non_nullable_type(plain),
        told.get_non_nullable_type(given),
    );
    hides_a_length(types.0, types.1, types.2)
        || misses_apart(checker, told, place, (plain, given), seen, left)
}

/// `misses` of arms that a union was taken apart into. Why the lengths are not asked again: one
/// arm lists its own length and not those of the others.
fn misses_apart(
    checker: &mut Checker,
    told: &mut Checker,
    place: P<Type>,
    (plain, given): (P<Type>, P<Type>),
    seen: &mut HashSet<(P<Type>, P<Type>, P<Type>)>,
    left: usize,
) -> bool {
    if place.flags().intersects(TypeFlags::AnyOrUnknown) || !seen.insert((place, plain, given)) {
        return false;
    }
    if !nullability::may_be_undefined(place)
        && !nullability::may_be_undefined(plain)
        && nullability::may_be_undefined(given)
    {
        return true;
    }
    let place = checker.get_non_nullable_type(place);
    let plain = checker.get_non_nullable_type(plain);
    let given = told.get_non_nullable_type(given);
    if is_primitive(place) {
        return false;
    }
    if left == 0 {
        return true;
    }
    if place.flags().intersects(TypeFlags::Union) {
        // A value need only be shown present where every arm that could hold it asks.
        return place
            .types()
            .to_vec()
            .into_iter()
            .all(|place| misses_apart(checker, told, place, (plain, given), seen, left - 1));
    }
    if given.flags().intersects(TypeFlags::Union) || plain.flags().intersects(TypeFlags::Union) {
        let arms = |ty: P<Type>| {
            if ty.flags().intersects(TypeFlags::Union) {
                ty.types().to_vec()
            } else {
                vec![ty]
            }
        };
        let plains = arms(plain);
        return arms(given).into_iter().any(|given| {
            plains
                .iter()
                .any(|&plain| misses_apart(checker, told, place, (plain, given), seen, left - 1))
        });
    }
    if is_reference(place) && is_reference(plain) && is_reference(given) {
        let places = crate::type_arguments(checker, place).to_vec();
        let plains = crate::type_arguments(checker, plain).to_vec();
        let parts = crate::type_arguments(told, given).to_vec();
        // An array's one element stands for every cell of a tuple.
        let pairs: Vec<_> = plains.into_iter().zip(parts).enumerate().collect();
        if pairs.into_iter().any(|(at, pair)| {
            let place = match places[..] {
                [place] => Some(place),
                _ => places.get(at).copied(),
            };
            place.is_some_and(|place| misses(checker, told, place, pair, seen, left - 1))
        }) {
            return true;
        }
        if checker.is_array_type(place) || tsrs_checker::is_tuple_type_exported(place) {
            return false;
        }
    }
    for member in checker.get_properties_of_type_exported(place).to_vec() {
        let Some(part) = told.get_property_of_type_exported(given, member.name()) else {
            continue;
        };
        let Some(held) = checker.get_property_of_type_exported(plain, member.name()) else {
            continue;
        };
        let place = element_types::symbol_type(checker, member);
        let pair = (
            element_types::symbol_type(checker, held),
            element_types::symbol_type(told, part),
        );
        if misses(checker, told, place, pair, seen, left - 1) {
            return true;
        }
    }
    false
}
