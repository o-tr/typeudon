//! The pairs of records that a value flows between with different layouts, found from the types
//! the checker gives the program, so that the first attempt already gives them one layout.
//! Why here and not from the refusal that a width mismatch raises later: each refusal names one
//! pair and costs a whole compilation, and a program can have several.
use super::*;
use crate::check::held_as::{Holders, LayoutHolder, held_expression, held_parts};
use crate::check::value_flow::{Origin, Sink, origin, sink};

/// How far into type arguments a flow is followed.
const DEPTH: u32 = 6;

impl Records {
    /// Every `(held, declared)` pair of record layouts that a value of one type reaches a place of
    /// the other with: an expression and the type its position expects, the two sides of an
    /// assignment, and the operand and result of an assertion.
    /// Why not an object literal (unless a call hands it to several layouts at once), an array literal, a conditional, a function or a `new`: the
    /// lowering builds a fresh one in the layout of its position, so it holds no wider record.
    /// Why not every union arm of the target: only the arms the value is assignable to receive it,
    /// and a layout merged for another arm would change code that has no mismatch.
    pub(super) fn width_pairs(
        &self,
        checker: &mut Checker,
        udon_int: Option<P<Type>>,
        nodes: &[P<Node>],
        structural_arguments: &HashSet<P<Node>>,
        exact: &HashSet<(P<Node>, P<Type>, P<Type>)>,
        decisions: &mut layout_decisions::LayoutDecisions,
    ) -> Vec<(ShapeId, ShapeId)> {
        let mut pairs = Vec::new();
        let mut flows = HashSet::default();
        let mut holders = Holders::default();
        for &node in nodes {
            let mut held = held_parts(checker, &mut holders, node);
            if tsrs_ast::is_expression(node) && is_held_itself(checker, structural_arguments, node)
            {
                held.extend(held_expression(checker, &mut holders, node));
            } else if let Some(pair) =
                self.object_union_literal_width(checker, node, udon_int, &mut holders)
                && !pairs.contains(&pair)
            {
                decisions.keep(node);
                pairs.push(pair);
            }
            // Where the checker types the value by no holder, a type inferred for it and what it
            // is joined with says nothing of where it goes. Not a spread: the array it fills
            // holds the very objects, typed or not.
            let untyped = tsrs_ast::is_expression(node)
                && !matches!(sink(node), Sink::Spread(_))
                && checker
                    .get_contextual_type_exported(node, tsrs_checker::ContextFlags::None)
                    .is_none();
            for held in held {
                let unheld = match held.layout {
                    LayoutHolder::Copied => true,
                    LayoutHolder::Intermediate => false,
                    LayoutHolder::Destination => held.joined && untyped,
                };
                // Why not such a Promise: nothing converts what it settles with where it is read.
                if unheld
                    && !(held.joined
                        && self.holds_promise(
                            checker,
                            udon_int,
                            held.holder,
                            &mut HashSet::default(),
                        ))
                {
                    continue;
                }
                // A handle stored in its own closed view keeps its exact layout.
                // Assignability to another member does not store it a second time.
                if exact.contains(&(node, held.value, held.holder)) {
                    continue;
                }
                // Why also a flow without a pair: a type that only a call of a generic names has a
                // layout in the copy alone.
                if held.value != held.holder && flows.insert((held.value, held.holder)) {
                    decisions.keep(node);
                }
                self.flow_pairs(
                    checker,
                    udon_int,
                    held.value,
                    held.holder,
                    &self.record_nodes,
                    &mut pairs,
                    0,
                );
            }
        }
        pairs
    }

    /// A literal held by one selected ordinary record arm of a mixed object
    /// union can require its original wider key set. This is an actual
    /// destination flow, not a cast or a contextual type that only checks a copy.
    fn object_union_literal_width(
        &self,
        checker: &mut Checker,
        node: P<Node>,
        udon_int: Option<P<Type>>,
        holders: &mut Holders,
    ) -> Option<(ShapeId, ShapeId)> {
        if node.kind() != Kind::ObjectLiteralExpression || crate::check::is_written(node) {
            return None;
        }
        let union = checker.get_contextual_type_exported(node, tsrs_checker::ContextFlags::None)?;
        if union.flags() != TypeFlags::Union
            || self.record_union(union)
            || !union
                .types()
                .iter()
                .any(|member| self.class_shape(*member).is_some())
        {
            return None;
        }
        // Object-view registration happens after record layout collection;
        // use its same provisional exact member census here.
        super::super::views::object_union_shapes(self, union)?;
        // The holder census reads the actual literal type once. The checker
        // can allocate another fresh object type for a second query of the
        // same source occurrence; use the value in this destination receipt.
        let flows = held_expression(checker, holders, node);
        let actual = flows.first()?.value;
        if flows.iter().any(|held| {
            held.layout != LayoutHolder::Destination
                || held.holder != union
                || held.joined
                || held.value != actual
        }) {
            return None;
        }
        let (selected, excess) = self.object_union_literal_record(checker, actual, union)?;
        if excess.is_empty() {
            return None;
        }
        let own = self.shape_at_object_literal(checker, node, udon_int)?;
        // The source layout is a fresh ordinary record, not another view arm.
        if union
            .types()
            .iter()
            .any(|member| self.known_shape(*member) == Some(own))
        {
            return None;
        }
        (own != selected).then_some((own, selected))
    }

    /// Whether a value of this type is or holds a Promise: in a type argument, or in a property
    /// of a record. Why not the properties of every object: a host class reaches thousands of
    /// types, none of them a project Promise.
    fn holds_promise(
        &self,
        checker: &mut Checker,
        udon_int: Option<P<Type>>,
        ty: P<Type>,
        seen: &mut HashSet<P<Type>>,
    ) -> bool {
        // Why a bound besides `seen`: a generic type can expand into new types without end.
        if seen.len() > 256 || !seen.insert(ty) {
            return false;
        }
        let parts = if ty.flags() == TypeFlags::Union {
            ty.types().to_vec()
        } else if ty.flags() != TypeFlags::Object {
            return false;
        } else if self.builtin_type(checker, ty)
            == Some(ValueType::builtin(crate::hir::BuiltinKind::Promise))
        {
            return true;
        } else if ty.object_flags().intersects(ObjectFlags::Reference) && ty.target().is_some() {
            crate::type_arguments(checker, ty).to_vec()
        } else if self.shape(checker, ty, udon_int).is_some() {
            checker
                .get_properties_of_type_exported(ty)
                .to_vec()
                .into_iter()
                .map(|property| checker.get_type_of_symbol_exported(property))
                .collect()
        } else {
            return false;
        };
        parts
            .into_iter()
            .any(|part| self.holds_promise(checker, udon_int, part, seen))
    }

    #[allow(clippy::too_many_arguments)]
    fn flow_pairs(
        &self,
        checker: &mut Checker,
        udon_int: Option<P<Type>>,
        from: P<Type>,
        to: P<Type>,
        project: &HashSet<P<Node>>,
        out: &mut Vec<(ShapeId, ShapeId)>,
        depth: u32,
    ) {
        if from == to || depth > DEPTH {
            return;
        }
        if from.flags() == TypeFlags::Union {
            for member in from.types().to_vec() {
                self.flow_pairs(checker, udon_int, member, to, project, out, depth + 1);
            }
            return;
        }
        if to.flags() == TypeFlags::Union {
            let members = to.types().to_vec();
            let held = match union_arms(checker, from, to, &members) {
                UnionArms::Alone(fits) => fits,
                UnionArms::Whole => members,
                UnionArms::Nowhere => return,
            };
            for member in held {
                self.flow_pairs(checker, udon_int, from, member, project, out, depth + 1);
            }
            return;
        }
        if to.flags() == TypeFlags::Intersection {
            for member in to.types().to_vec() {
                self.flow_pairs(checker, udon_int, from, member, project, out, depth + 1);
            }
            return;
        }
        if from.flags() != TypeFlags::Object || to.flags() != TypeFlags::Object {
            return;
        }
        if let (Some(held), Some(declared)) = (
            self.shape(checker, from, udon_int),
            self.shape(checker, to, udon_int),
        ) {
            if held != declared && !out.contains(&(held, declared)) {
                out.push((held, declared));
            }
            // A layout does not say what a Promise it holds settles with, so the records
            // behind such a property are paired here.
            for (held, declared) in crate::check::held_as::held_members(checker, from, to) {
                if self.holds_promise(checker, udon_int, declared, &mut HashSet::default()) {
                    self.flow_pairs(checker, udon_int, held, declared, project, out, depth + 1);
                }
            }
            return;
        }
        // Arrays, maps, sets and tuples pass their elements the same way.
        let arguments = crate::check::held_as::held_arguments(checker, from, to, project);
        for (held, declared) in arguments.into_iter().flatten() {
            self.flow_pairs(checker, udon_int, held, declared, project, out, depth + 1);
        }
    }
}

/// Whether a holder of `node` receives the object `node` is, so that the two layouts have to be
/// one. An operand that hands its value on answers for itself.
fn is_held_itself(
    checker: &mut Checker,
    structural_arguments: &HashSet<P<Node>>,
    node: P<Node>,
) -> bool {
    // An assertion's type is a claim about the value, not a place that holds it, and a
    // property's name is the place, not its value.
    if asserted(node) || names_a_property(node) {
        return false;
    }
    match origin(node) {
        // An assignment's value goes on past its target: `w = k = n`.
        Origin::Held | Origin::Stored => true,
        Origin::Wraps(_) => matches!(
            node.kind(),
            Kind::AsExpression | Kind::TypeAssertionExpression
        ),
        // The lowering builds a literal in the layout of its position. Not one proved against a
        // whole union, or handed to several layouts at once (the parameter of a call through a
        // union of functions is the intersection of theirs): it fits none of them as built.
        Origin::Literal => {
            structural_arguments.contains(&node)
                || matches!(sink(node), Sink::Argument(_))
                    && checker
                        .get_contextual_type_exported(node, tsrs_checker::ContextFlags::None)
                        .is_some_and(|to| to.flags() == TypeFlags::Intersection)
        }
        Origin::Either(..) | Origin::Each | Origin::Primitive => false,
    }
}

fn asserted(node: P<Node>) -> bool {
    matches!(sink(node), Sink::Through(parent) if matches!(
        parent.kind(),
        Kind::AsExpression | Kind::TypeAssertionExpression
    ))
}

fn names_a_property(node: P<Node>) -> bool {
    matches!(sink(node), Sink::Property { name, .. } if name == node)
        && node.parent().is_some_and(|parent| {
            parent.kind() == Kind::PropertyAssignment && parent.initializer() != Some(node)
        })
}
