//! The hull of the elements of an array that no other name reaches (`Term::Elem`).
//!
//! ```ts
//! const levels = new Int32Array(64);
//! levels[3] = 7;
//! const level = levels[3];
//! ```
//!
//! The hull starts as the fill of the allocation. A store joins the range of the stored value
//! into it, and a read at a position that holds an element has a value inside it. The hull
//! survives a branch only when every branch keeps it. How often a loop stores is not what a hull
//! can count: it survives a loop whose head holds it, or holds a relation that bounds the
//! elements (`envelopes`), which each store raises by how far its value is above them
//! (`Walk::above`). Why only private arrays (`private_arrays`): no alias and no callee can write an element,
//! so the stores the walk sees are all of them.
use super::relations::{DEPTH, Form, Term};
use super::*;
use lengths::Reference;

/// What a store into a fresh array of this kind keeps: the least and greatest element it holds
/// without wrapping, or `None` for an ordinary array, whose elements do not wrap.
#[derive(Clone, Copy, PartialEq)]
pub(super) struct ElementKind {
    kind: IntegerKind,
    pub(super) limit: Option<(i64, i64)>,
}

impl ElementKind {
    pub(super) fn stored(self, range: Range) -> Option<Range> {
        match (self.kind, range.kind) {
            (IntegerKind::Number, IntegerKind::Number | IntegerKind::Int32)
            | (IntegerKind::BigInt, IntegerKind::BigInt) => {}
            _ => return None,
        }
        if self
            .limit
            .is_some_and(|(least, greatest)| range.min < least || range.max > greatest)
        {
            return None;
        }
        range.cast(self.kind)
    }
}

/// The private arrays that start as a fresh allocation, with the limit of their element kind.
/// Why `Float32` and `Float64` are absent: a store rounds there, so the stored value is not the
/// value the range proves.
pub(super) fn analyze(
    program: &Program,
    names: &super::private_arrays::Names,
) -> HashMap<Reference, ElementKind> {
    struct Find<'a> {
        names: &'a super::private_arrays::Names,
        found: HashMap<Reference, ElementKind>,
    }
    impl Find<'_> {
        fn declare(&mut self, declaration: &Declaration) {
            if declaration.binding.mutable {
                return;
            }
            self.seed(
                Reference::Local(declaration.binding.id),
                &declaration.initializer,
            );
        }
        fn seed(&mut self, reference: Reference, initializer: &Expr) {
            if let Some((allocation, _)) = allocation(initializer)
                && let Some(element) = element_kind(allocation)
                && self.names.holds_only(&reference, allocation.id)
            {
                self.found.insert(reference, element);
            }
        }
    }
    impl Visit for Find<'_> {
        fn stmt(&mut self, stmt: &Stmt) {
            match &stmt.kind {
                StmtKind::Declare(declarations)
                | StmtKind::For {
                    init: Some(ForInit::Declarations(declarations)),
                    ..
                } => declarations.iter().for_each(|d| self.declare(d)),
                _ => {}
            }
            visit::walk_stmt(self, stmt);
        }
    }
    let mut find = Find {
        names,
        found: HashMap::default(),
    };
    visit::program(&mut find, program);
    for function in program
        .functions
        .values()
        .filter(|f| f.kind == CallableKind::Constructor)
    {
        if let Some(shape) = function.object_shape {
            for field in function.object_fields.iter().flatten() {
                if let Some(initializer) = &field.initializer {
                    find.seed(
                        Reference::Field(Box::new(Reference::This), shape, field.identity),
                        initializer,
                    );
                }
            }
        }
    }
    find.found
}

/// The allocation an initializer makes and the fill value it names (`None` for zero).
fn allocation(initializer: &Expr) -> Option<(&Expr, Option<&Expr>)> {
    match &initializer.kind {
        ExprKind::New { .. } => Some((initializer, None)),
        ExprKind::Call {
            target: CallTarget::Host(HostCall::ArrayFill),
            receiver: Some(receiver),
            arguments,
        } if matches!(receiver.kind, ExprKind::New { .. }) => match arguments.as_slice() {
            [fill] => Some((receiver, Some(fill))),
            _ => None,
        },
        _ => None,
    }
}

/// The element kind of a numeric array whose allocation the hull can follow.
fn element_kind(allocation: &Expr) -> Option<ElementKind> {
    let ExprKind::New { target, .. } = &allocation.kind else {
        return None;
    };
    let limit = match target {
        NewTarget::Array(
            ArrayElementKind::Scalar(ScalarKind::BigInt) | ArrayElementKind::Int64BigInt,
        ) => {
            return Some(ElementKind {
                kind: IntegerKind::BigInt,
                limit: None,
            });
        }
        NewTarget::Array(
            ArrayElementKind::Scalar(ScalarKind::Number) | ArrayElementKind::Int32Number,
        ) => None,
        NewTarget::TypedArray(kind) => Some(typed_limits(*kind)?),
        _ => return None,
    };
    Some(ElementKind {
        kind: IntegerKind::Number,
        limit,
    })
}

/// The values an element of an integer typed array can hold, whatever is stored; `None` for a
/// float one.
pub(super) fn typed_limits(kind: TypedArrayKind) -> Option<(i64, i64)> {
    match kind {
        TypedArrayKind::Uint8 | TypedArrayKind::Uint8Clamped => Some((0, 255)),
        TypedArrayKind::Int8 => Some((-128, 127)),
        TypedArrayKind::Uint16 | TypedArrayKind::Uint16Wide => Some((0, 65535)),
        TypedArrayKind::Int32 => Some((i64::from(i32::MIN), i64::from(i32::MAX))),
        TypedArrayKind::Uint32 => Some((0, i64::from(u32::MAX))),
        TypedArrayKind::Float32 | TypedArrayKind::Float64 => None,
    }
}

pub(super) fn key(array: &Expr) -> Option<Reference> {
    super::private_arrays::reference(array)
}

impl Walk<'_> {
    /// Starts the hull of a private array at the fill of its allocation.
    pub(super) fn seed_elems(&mut self, declaration: &Declaration, state: &mut State) {
        self.seed_element_reference(
            Reference::Local(declaration.binding.id),
            &declaration.initializer,
            state,
        );
    }
    pub(super) fn seed_element_reference(
        &mut self,
        reference: Reference,
        initializer: &Expr,
        state: &mut State,
    ) {
        let Some(element) = self.carriers.elements_of.get(&reference).copied() else {
            return;
        };
        let Some((allocation, fill)) = allocation(initializer) else {
            return;
        };
        let ExprKind::New { arguments, .. } = &allocation.kind else {
            return;
        };
        // Why the argument must be a length: `new Int32Array(source)` copies the elements of
        // `source`, and a Number range is what a length has.
        let [length] = arguments.as_slice() else {
            return;
        };
        if self
            .analysis
            .get(length.id)
            .is_none_or(|length| length.min < 0)
        {
            return;
        }
        let hull = match fill {
            None => Range::number(0.0).and_then(|range| range.cast(element.kind)),
            Some(fill) => self.analysis.raw(fill.id),
        };
        let Some(hull) = hull.and_then(|range| element.stored(range)) else {
            return;
        };
        state.drop_hulls(|held| *held == reference);
        state.elems_mut().insert(reference.clone(), hull);
    }
    /// Forgets the hull of the array a place or a call reaches, when the walk cannot follow what
    /// it does to the elements.
    pub(super) fn forget_elems(&self, array: &Expr, state: &mut State) {
        if let Some(reference) = key(array)
            && state.elems().get(&reference).is_some()
        {
            state.drop_hulls(|held| *held == reference);
        }
    }
    /// Joins the value a store wrote into the hull of its array, once the right side has run, and
    /// raises what the relations say the elements are at most. `above` says how far the value is
    /// at most above them, where the walk found that.
    pub(super) fn store_elems(
        &self,
        array: &Expr,
        stored: Option<Range>,
        above: Option<(Reference, i64)>,
        state: &mut State,
    ) {
        let Some(reference) = key(array) else {
            return;
        };
        let Some(hull) = state.elems().get(&reference).copied() else {
            return;
        };
        let value = stored
            .and_then(|stored| match self.carriers.elements_of.get(&reference) {
                Some(element) => element.stored(stored),
                // An array `overwrites` follows is one of Numbers.
                None => Some(stored),
            })
            .filter(|value| value.kind == hull.kind);
        let Some(value) = value else {
            state.drop_hulls(|held| *held == reference);
            return;
        };
        // Why the least of the hull too: the elements are at most no less than that, so no value
        // is further above them than it is above it.
        let by_range = value.max.checked_sub(hull.min);
        let by = match above {
            Some((array, by)) if array == reference => {
                Some(by_range.map_or(by, |other| by.min(other)))
            }
            _ => by_range,
        };
        match by {
            Some(by) => state.relations.raise_elements(&reference, by),
            None => state.relations.retain_elements(|held| *held != reference),
        }
        let joined = hull.join(value);
        state.elems_mut().insert(reference.clone(), joined);
        self.narrow_hull(&reference, state);
    }
    /// Keeps the hull of `array` within what the relations say its elements are at most.
    pub(super) fn narrow_hull(&self, array: &Reference, state: &mut State) {
        let Some(hull) = state.elems().get(array).copied() else {
            return;
        };
        let term = Term::Elem(array.clone());
        if !state
            .relations
            .iter()
            .any(|(key, _)| key.iter().any(|(held, _)| *held == term))
        {
            return;
        }
        if let Some(most) = self.upper(&Form::term(term), state, DEPTH)
            && let Some(most) = i64::try_from(most).ok()
            && most < hull.max
            && most >= hull.min
        {
            state
                .elems_mut()
                .insert(array.clone(), Range { max: most, ..hull });
        }
    }
    /// How far what a combining write stores into `array` is at most above its elements, where it
    /// adds `operand` to the one it read or takes it away.
    pub(super) fn above_old(
        &self,
        array: &Expr,
        operator: Option<BinaryOperator>,
        operand: Option<Range>,
    ) -> Option<(Reference, i64)> {
        let by = match operator? {
            BinaryOperator::Addition => operand?.max,
            BinaryOperator::Subtraction => operand?.min.checked_neg()?,
            _ => return None,
        };
        Some((key(array)?, by))
    }
    /// Notes how far the value of `expr`, which was just walked, is at most above the elements of
    /// an array, for the store that takes it. A hull only rises until it starts again, which
    /// removes the margins (`replace_elements`), so what holds where a value was read holds where
    /// it is stored.
    pub(super) fn note_above(&mut self, expr: &Expr, value: Option<Range>, state: &State) {
        let found = self.above_of(expr, value, state);
        match found {
            Some(found) => {
                self.above.insert(expr.id, found);
            }
            None => {
                self.above.remove(&expr.id);
            }
        }
    }
    fn above_of(
        &self,
        expr: &Expr,
        value: Option<Range>,
        state: &State,
    ) -> Option<(Reference, i64)> {
        // The value of either of two arms: each is above the elements by its own margin, or by
        // what its range says where only the other was read from them.
        let either = |first: &Expr, second: &Expr| {
            let (one, two) = (self.above.get(&first.id), self.above.get(&second.id));
            let array = &one.or(two)?.0;
            let least = state.elems().get(array)?.min;
            let margin = |found: Option<&(Reference, i64)>, arm: &Expr| match found {
                Some((other, by)) if other == array => Some(*by),
                _ => match arm.kind {
                    // Why nothing for `undefined`: it is not stored as a number.
                    ExprKind::Literal(Literal::Undefined) => None,
                    _ => self.analysis.raw(arm.id)?.max.checked_sub(least),
                },
            };
            Some((array.clone(), margin(one, first)?.max(margin(two, second)?)))
        };
        match &expr.kind {
            ExprKind::Index(typeudon_hir::IndexRead { array, index, .. }) => {
                self.defined_hull(array, index, state)?;
                Some((key(array)?, 0))
            }
            ExprKind::Local(local) => state.relations.above_elements(*local),
            ExprKind::Binary {
                operator: operator @ (BinaryOperator::Addition | BinaryOperator::Subtraction),
                left,
                right,
            } if value.is_some_and(|value| value.kind == IntegerKind::Number) => {
                let other = |arm: &Expr| self.analysis.raw(arm.id);
                match (self.above.get(&left.id), *operator) {
                    (Some((array, by)), BinaryOperator::Addition) => {
                        Some((array.clone(), by.checked_add(other(right)?.max)?))
                    }
                    (Some((array, by)), _) => {
                        Some((array.clone(), by.checked_sub(other(right)?.min)?))
                    }
                    (None, BinaryOperator::Addition) => {
                        let (array, by) = self.above.get(&right.id)?;
                        Some((array.clone(), by.checked_add(other(left)?.max)?))
                    }
                    (None, _) => None,
                }
            }
            ExprKind::Logical { left, right, .. } => either(left, right),
            ExprKind::Conditional { yes, no, .. } => either(yes, no),
            ExprKind::Assign {
                operator: AssignmentOperator::Assign,
                value,
                ..
            } => self.above.get(&value.id).cloned(),
            _ => None,
        }
    }
    /// Records that `local`, which was just given `value`, is as far above the elements of an
    /// array as the value was.
    pub(super) fn relate_element_read(&self, local: BindingId, value: &Expr, state: &mut State) {
        let Some((array, by)) = self.above.get(&value.id) else {
            return;
        };
        let own = Term::Value(Reference::Local(local));
        if state.values().get(&local).is_none() || state.elems().get(array).is_none() {
            return;
        }
        let form = Form::difference(&own, &Term::Elem(array.clone())).with_constant(-by);
        state.relations.at_most_zero(&form);
    }
    /// The range of an element read that finds one, from the hull of its array.
    pub(super) fn stored_element(
        &self,
        array: &Expr,
        index: &Expr,
        state: &State,
    ) -> Option<Range> {
        self.element_inside(array, index)
            .then(|| self.defined_hull(array, index, state))
            .flatten()
    }
    /// The range of an element read where it finds one, from the hull of its array.
    pub(super) fn defined_hull(&self, array: &Expr, index: &Expr, state: &State) -> Option<Range> {
        let reference = key(array)?;
        let hull = state.elems().get(&reference).copied()?;
        self.inside_hull(&reference, index, state).then_some(hull)
    }
}
