//! A projection, not a tag test. For a union of primitives the range of its
//! Number arm is useful after dispatch even when no range describes the union.
use super::*;
use crate::hir;
use hir::visit::{self, Visit};

impl Analysis {
    /// The union locals whose Number arm is bounded at every write (`bounded_writes`).
    pub fn joined_number_arms(
        &self,
        program: &Program,
        index: &hir::flow::Index<'_>,
        types: impl Fn(ExprId) -> Option<ValueType>,
    ) -> HashSet<BindingId> {
        bounded_writes(program, index, self, &types)
    }

    /// Whether every Number `expression` can hold has a range where it is defined, for a value
    /// that may hold no Number at all. Why `value_when_defined`: the box a write stores holds the
    /// Number only when the value is present, and an absent one has no arm to read.
    fn number_arms_bounded(
        &self,
        expression: &Expr,
        ty: impl Fn(ExprId) -> Option<ValueType>,
    ) -> bool {
        let mut work = vec![expression];
        while let Some(value) = work.pop() {
            if let ExprKind::Conditional { yes, no, .. } = &value.kind {
                work.extend([yes.as_ref(), no.as_ref()]);
                continue;
            }
            let Some(ty) = ty(value.id) else {
                return false;
            };
            let bounded = match ty.payload {
                Some(PayloadKind::Scalar(ScalarKind::Number)) => {
                    self.value_when_defined(value.id).is_some()
                }
                None
                | Some(PayloadKind::Scalar(
                    ScalarKind::String | ScalarKind::Boolean | ScalarKind::BigInt,
                )) => true,
                _ => false,
            };
            if !bounded {
                return false;
            }
        }
        true
    }

    /// Whether the update leaves a bounded Number: the walk held one where it ran. The recorded
    /// value is the old one for a postfix update, so both neighbours of it have to be safe.
    fn update_bounded(&self, update: ExprId) -> bool {
        use typeudon_semantics::js_value::MAX_SAFE_INTEGER_I64 as SAFE;
        self.get(update)
            .is_some_and(|range| range.min > -SAFE && range.max < SAFE)
    }
}

/// The locals of a union with a Number arm whose every write supplies a Number the range solve
/// bounds: the declaration's initializer, each plain `=` and each update. A read of such a local,
/// whichever write reached it, holds a Number arm with a proof, so the integer printer serves its
/// text.
///
/// Why only these writes: a `for-of` binding writes a value no expression of its own names, and
/// the join of a write we cannot see is not a proof.
fn bounded_writes(
    program: &Program,
    index: &hir::flow::Index<'_>,
    ranges: &Analysis,
    types: &dyn Fn(ExprId) -> Option<ValueType>,
) -> HashSet<BindingId> {
    struct Check<'a> {
        ranges: &'a Analysis,
        types: &'a dyn Fn(ExprId) -> Option<ValueType>,
        /// Whether every write of the local seen so far is bounded.
        arms: HashMap<BindingId, bool>,
    }
    impl Check<'_> {
        fn write(&mut self, binding: BindingId, bounded: bool) {
            *self.arms.entry(binding).or_insert(true) &= bounded;
        }
        fn assignment(&mut self, binding: BindingId, value: &Expr) {
            let bounded = self.ranges.number_arms_bounded(value, self.types);
            self.write(binding, bounded);
        }
    }
    impl Visit for Check<'_> {
        fn stmt(&mut self, stmt: &Stmt) {
            let declarations = match &stmt.kind {
                StmtKind::Declare(declarations) => Some(declarations),
                StmtKind::For {
                    init: Some(ForInit::Declarations(declarations)),
                    ..
                } => Some(declarations),
                _ => None,
            };
            for declaration in declarations.into_iter().flatten() {
                self.assignment(declaration.binding.id, &declaration.initializer);
            }
            visit::walk_stmt(self, stmt);
        }
        fn expr(&mut self, expr: &Expr) {
            match &expr.kind {
                ExprKind::Assign {
                    operator: AssignmentOperator::Assign,
                    target: Place::Local(binding),
                    value,
                } => self.assignment(*binding, value),
                ExprKind::Update {
                    target: Place::Local(binding),
                    ..
                } => {
                    let bounded = self.ranges.update_bounded(expr.id);
                    self.write(*binding, bounded);
                }
                _ => {}
            }
            visit::walk_expr(self, expr);
        }
    }
    let mut check = Check {
        ranges,
        types,
        arms: HashMap::default(),
    };
    visit::program(&mut check, program);
    check
        .arms
        .into_iter()
        .filter(|(binding, bounded)| {
            *bounded
                && index.mentions(*binding).writes.iter().all(|write| {
                    matches!(
                        write.kind,
                        hir::flow::WriteKind::Initialiser
                            | hir::flow::WriteKind::Assign(AssignmentOperator::Assign)
                            | hir::flow::WriteKind::Update(_)
                    )
                })
        })
        .map(|(binding, _)| binding)
        .collect()
}
