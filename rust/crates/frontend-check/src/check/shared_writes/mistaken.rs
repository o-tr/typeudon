//! What a test makes TypeScript take an object for, though it can be of another type.
//!
//! `"v" in h` leaves of `h: Has | W` the arms that name `v`. An object held as `Has` can have a
//! `v` that `Has` does not name, so the holder then sees it as a `W` that it is not.

use super::*;
use crate::check::value_flow::{Origin, origin};
use tsrs_checker::SignatureKind;

/// A test of a place typed `held`.
pub(super) struct Tested {
    pub(super) held: P<Type>,
    /// Whether `held` is made of a type parameter, which any type can be given to.
    pub(super) open: bool,
    outcome: Outcome,
}

enum Outcome {
    /// The arms of `held` that are left where the test holds.
    Kept(Vec<P<Type>>),
    /// The arms that are left where `instanceof` of `class` holds, and where it does not.
    Instance {
        class: P<Type>,
        kept: Vec<P<Type>>,
        rest: Vec<P<Type>>,
    },
}

fn parts_of_union(checker: &mut Checker, ty: P<Type>) -> Vec<P<Type>> {
    let ty = checker.get_non_nullable_type(ty);
    if ty.flags().intersects(TypeFlags::Union) {
        ty.types().to_vec()
    } else {
        vec![ty]
    }
}

/// The arms of `ty`, those of its constraint for a parameter.
fn arms(checker: &mut Checker, ty: P<Type>) -> Vec<P<Type>> {
    let parts = parts_of_union(checker, ty);
    let mut arms = Vec::new();
    for part in parts {
        let constraint = part
            .flags()
            .intersects(TypeFlags::Instantiable)
            .then(|| checker.get_base_constraint_of_type_exported(part))
            .flatten()
            .map(|constraint| checker.get_non_nullable_type(constraint));
        match constraint {
            Some(union) if union.flags().intersects(TypeFlags::Union) => {
                arms.extend(union.types().iter().copied());
            }
            Some(constraint) => arms.push(constraint),
            None => arms.push(part),
        }
    }
    arms
}

/// What `node` tests, if it is a test that says less of the object than TypeScript takes it to.
/// Why no test of a literal member or of `null`: TypeScript drops only the arms that the value
/// tested cannot be in. Why no function that infers a predicate: its body has the test.
pub(super) fn tests_of(checker: &mut Checker, node: P<Node>) -> Vec<Tested> {
    let mut tests = by_key(checker, node);
    tests.extend(by_class(checker, node));
    tests.extend(by_type_name(checker, node));
    tests.extend(by_predicate(checker, node));
    tests
}

/// The type that `node` takes a value for by what is written alone: that of an assertion, of a
/// `declare` field, which retypes what the base stores, of the predicate of a function that it
/// calls, or of a place to whose type a test added what it found.
pub(super) fn assumed_by(checker: &mut Checker, node: P<Node>) -> Option<P<Type>> {
    if tsrs_ast::is_assertion_expression(node) {
        return Some(checker.get_type_at_location(node));
    }
    if node.kind() == Kind::PropertyDeclaration
        && tsrs_ast::has_syntactic_modifier(node, tsrs_ast::ModifierFlags::Ambient)
    {
        return Some(checker.get_type_at_location(node));
    }
    if node.kind() == Kind::CallExpression {
        let signature = checker.get_resolved_signature_exported(node);
        return checker
            .get_type_predicate_of_signature_exported(signature)?
            .type_();
    }
    if !tsrs_ast::is_expression_node(node) || !matches!(origin(node), Origin::Held) {
        return None;
    }
    let held = checker.get_type_at_location(node);
    // Why not `arms`, which gives a parameter its constraint: a test narrows `T` as `T & W`.
    parts_of_union(checker, held)
        .into_iter()
        .any(|arm| joins_types(checker, arm))
        .then_some(held)
}

/// Whether `ty` is an intersection of two types that each say something. Why not each one: a test
/// for `undefined` or `null` makes `T & {}` of a parameter `T`, which adds nothing to it.
fn joins_types(checker: &mut Checker, ty: P<Type>) -> bool {
    if !ty.flags().intersects(TypeFlags::Intersection) {
        return false;
    }
    let parts = ty.types().to_vec();
    let saying = parts.into_iter().filter(|&part| {
        !part.flags().intersects(TypeFlags::Object)
            || !checker.get_properties_of_type_exported(part).is_empty()
            || !checker.get_index_infos_of_type_exported(part).is_empty()
            || [SignatureKind::Call, SignatureKind::Construct]
                .into_iter()
                .any(|kind| {
                    !checker
                        .get_signatures_of_type_exported(part, kind)
                        .is_empty()
                })
    });
    saying.count() > 1
}

/// The operands of `node` where it is the binary expression that `operator` spells.
fn operands(node: P<Node>, operator: Kind) -> Option<(P<Node>, P<Node>)> {
    let binary = tsrs_ast::is_binary_expression(node).then(|| node.as_binary_expression())?;
    (binary.operator_token().kind() == operator).then(|| (binary.left(), binary.right()))
}

/// `typeof` of an object that some arms can be called as.
fn by_type_name(checker: &mut Checker, node: P<Node>) -> Option<Tested> {
    if node.kind() != Kind::TypeOfExpression {
        return None;
    }
    let held = checker.get_type_at_location(node.expression()?);
    keeping(checker, held, |checker, arm| {
        [SignatureKind::Call, SignatureKind::Construct]
            .into_iter()
            .any(|kind| {
                !checker
                    .get_signatures_of_type_exported(arm, kind)
                    .is_empty()
            })
    })
}

/// The test that leaves the arms of `held` that `keeps` names. `None` where it leaves all, or
/// none: TypeScript then adds to the type what it tested, as a member that can be anything.
fn keeping(
    checker: &mut Checker,
    held: P<Type>,
    mut keeps: impl FnMut(&mut Checker, P<Type>) -> bool,
) -> Option<Tested> {
    let all = arms(checker, held);
    let kept: Vec<_> = all
        .iter()
        .copied()
        .filter(|&arm| keeps(checker, arm))
        .collect();
    (!kept.is_empty() && kept.len() < all.len()).then_some(Tested {
        held,
        open: false,
        outcome: Outcome::Kept(kept),
    })
}

fn by_key(checker: &mut Checker, node: P<Node>) -> Vec<Tested> {
    let Some((key, object)) = operands(node, Kind::InKeyword) else {
        return Vec::new();
    };
    let held = checker.get_type_at_location(object);
    // Only an instance of the class that declares a private name has one.
    if key.kind() == Kind::PrivateIdentifier {
        return Vec::new();
    }
    let Some(name) = crate::check::literal_keys::constant_property(checker, key) else {
        // Why each arm alone: the key can be the one that only this arm names.
        let all = arms(checker, held);
        return all
            .iter()
            .filter(|_| all.len() > 1)
            .map(|&arm| Tested {
                held,
                open: false,
                outcome: Outcome::Kept(vec![arm]),
            })
            .collect();
    };
    keeping(checker, held, |checker, arm| {
        checker.get_property_of_type_exported(arm, &name).is_some()
            || !checker.get_index_infos_of_type_exported(arm).is_empty()
    })
    .into_iter()
    .collect()
}

fn by_class(checker: &mut Checker, node: P<Node>) -> Option<Tested> {
    let (object, class) = operands(node, Kind::InstanceOfKeyword)?;
    let held = checker.get_type_at_location(object);
    let constructor = checker.get_type_at_location(class);
    let made = checker
        .get_signatures_of_type_exported(constructor, SignatureKind::Construct)
        .first()
        .copied()?;
    let class = checker.get_return_type_of_signature_exported(made);
    let (kept, rest) = arms(checker, held)
        .into_iter()
        .partition(|&arm| stands_on(checker, arm, class));
    Some(Tested {
        held,
        open: false,
        outcome: Outcome::Instance { class, kept, rest },
    })
}

/// Whether `ty` is `class` or declared to extend it. Why not by its members: `instanceof` asks for
/// the class alone, and TypeScript keeps an arm by the same.
fn stands_on(checker: &mut Checker, ty: P<Type>, class: P<Type>) -> bool {
    inheritance::with_bases(checker, ty)
        .iter()
        .any(|base| base.symbol() == class.symbol())
}

/// A call of a function that says by its written type alone what a value is, as `Array.isArray`.
fn by_predicate(checker: &mut Checker, call: P<Node>) -> Option<Tested> {
    if call.kind() != Kind::CallExpression {
        return None;
    }
    let signature = checker.get_resolved_signature_exported(call);
    if signature
        .declaration()
        .is_none_or(|declaration| declaration.body().is_some())
    {
        return None;
    }
    let predicate = checker.get_type_predicate_of_signature_exported(signature)?;
    let given = predicate.type_()?;
    let argument = predicate
        .parameter_index()
        .and_then(|at| call.arguments().get(at).copied())?;
    let held = checker.get_type_at_location(argument);
    keeping(checker, held, |checker, arm| {
        checker.is_type_assignable_to_exported(arm, given)
    })
}

impl Tested {
    /// Every type that the test can leave an object under.
    pub(super) fn leaves(&self) -> Vec<P<Type>> {
        match &self.outcome {
            Outcome::Kept(kept) => kept.clone(),
            Outcome::Instance { class, kept, rest } => {
                kept.iter().chain(rest).chain([class]).copied().collect()
            }
        }
    }

    /// The arms that an object of type `from`, no union, is taken for though it fits none of them.
    fn mistaken<'a>(&'a self, checker: &mut Checker, from: P<Type>) -> &'a [P<Type>] {
        let left = match &self.outcome {
            Outcome::Kept(kept) => kept,
            // Why by the class: an object is an instance of what `new` names, which its type
            // there says. A type that is no class names an object of a literal, an instance held
            // as it is followed from its `new`.
            Outcome::Instance { class, kept, rest } => {
                if stands_on(checker, from, *class) {
                    kept
                } else {
                    rest
                }
            }
        };
        if left
            .iter()
            .any(|&arm| checker.is_type_assignable_to_exported(from, arm))
            || !self.open
                && !arms(checker, self.held)
                    .into_iter()
                    .any(|arm| checker.is_type_assignable_to_exported(from, arm))
        {
            return &[];
        }
        left
    }
}

/// Every type that a test in the program can take an object of type `from` for without its being
/// one.
pub(super) fn mistaken_for(checker: &mut Checker, tests: &[Tested], from: P<Type>) -> Vec<P<Type>> {
    let mut found: Vec<P<Type>> = Vec::new();
    for test in tests {
        for &arm in test.mistaken(checker, from) {
            if !found.contains(&arm) {
                found.push(arm);
            }
        }
        if let Outcome::Instance { class, .. } = &test.outcome
            && widening::is_reference(*class)
            && !crate::type_arguments(checker, *class).is_empty()
            && stands_on(checker, from, *class)
            && !found.contains(class)
        {
            // Why the class too, which it is one of: `instanceof` says nothing of the type
            // arguments, and gives it back with `any`, also from a `readonly` view.
            found.push(*class);
        }
    }
    found
}
