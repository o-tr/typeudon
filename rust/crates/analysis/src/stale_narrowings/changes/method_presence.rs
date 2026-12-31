//! Whether an optional interface method that a class lacks is there where it is called: the test
//! that found it on the receiver, and no change of what the receiver names since.

use super::destroyed::{Nullish, unwrapped};
use super::flow::{Present, path};
use crate::hir::{
    visit::{self, Visit},
    *,
};
use typeudon_hir::constant::literal_truthy;
use typeudon_hir::{HashMap, HashSet, Unsupported};

/// The methods some class of their view lacks: the helper that calls each, with the one that
/// tests for it.
pub fn partial(program: &Program) -> HashMap<FunctionId, FunctionId> {
    let mut methods = HashMap::default();
    for view in program.objects.views.values() {
        for (id, member) in &view.members {
            if let ViewMember::Method {
                function,
                present: Some(present),
                ..
            } = member
                && view.implementations.values().any(|targets| {
                    targets
                        .get(id)
                        .is_none_or(|target| matches!(target, ViewTarget::Absent))
                })
            {
                methods.insert(*function, *present);
            }
        }
    }
    methods
}

/// What the walk knows of the calls of [`partial`] methods.
#[derive(Default)]
pub(super) struct Methods {
    calls: HashMap<FunctionId, FunctionId>,
    tests: HashSet<FunctionId>,
    reached: HashSet<ExprId>,
    unproven: HashSet<ExprId>,
}

impl Methods {
    pub(super) fn new(calls: HashMap<FunctionId, FunctionId>) -> Self {
        let tests = calls.values().copied().collect();
        Self {
            calls,
            tests,
            ..Self::default()
        }
    }

    /// The method that `expr` having a value `admits` accepts shows to be there, where `admits`
    /// takes every literal that may have it. Why through a choice of two literals: a test of the
    /// member is lowered as one.
    pub(super) fn found(&self, expr: &Expr, admits: &dyn Fn(&Literal) -> bool) -> Option<Present> {
        match &unwrapped(expr).kind {
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                arguments,
                ..
            } if self.tests.contains(function)
                && admits(&Literal::Boolean(true))
                && !admits(&Literal::Boolean(false)) =>
            {
                let receiver = path(unwrapped(arguments.first()?))?;
                Some(Present::Method(receiver, *function))
            }
            ExprKind::Conditional { test, yes, no } => {
                let (ExprKind::Literal(yes), ExprKind::Literal(no)) = (&yes.kind, &no.kind) else {
                    return None;
                };
                (admits(yes) && !admits(no)).then(|| self.found(test, &may_be_truthy))?
            }
            _ => None,
        }
    }

    /// Records whether the method `expr` calls, if it is a partial one, is among `present`.
    /// `None` where control does not reach.
    pub(super) fn call(&mut self, expr: &Expr, present: Option<&HashSet<(Present, Nullish)>>) {
        let ExprKind::Call {
            target: CallTarget::Project { function, .. },
            arguments,
            ..
        } = &expr.kind
        else {
            return;
        };
        let Some(&test) = self.calls.get(function) else {
            return;
        };
        self.reached.insert(expr.id);
        let Some(present) = present else {
            return;
        };
        // Why before the arguments run: the receiver they follow is the object already read.
        let tested = arguments
            .first()
            .and_then(|receiver| path(unwrapped(receiver)))
            .is_some_and(|receiver| {
                present.contains(&(Present::Method(receiver, test), Nullish::Undefined))
            });
        if !tested {
            self.unproven.insert(expr.id);
        }
    }

    /// Refuses a call of a partial method that the walk did not prove on every path to it.
    pub(super) fn refuse(&self, program: &Program) -> Result<(), Unsupported> {
        if self.calls.is_empty() {
            return Ok(());
        }
        let mut search = Unproven {
            methods: self,
            found: None,
        };
        visit::program(&mut search, program);
        match search.found {
            None => Ok(()),
            Some(origin) => Err(Unsupported {
                shapes: Vec::new(),
                reason: "a call of an optional interface method that a class does not declare, without `?.`: no test of it is shown to still hold here, so write `receiver.method?.()`"
                    .to_string(),
                ask: None,
                origin,
            }),
        }
    }
}

struct Unproven<'a> {
    methods: &'a Methods,
    found: Option<Origin>,
}

impl Visit for Unproven<'_> {
    fn expr(&mut self, expr: &Expr) {
        if let ExprKind::Call {
            target: CallTarget::Project { function, .. },
            ..
        } = &expr.kind
            && self.methods.calls.contains_key(function)
            // Why those not reached too: nothing was shown of them.
            && (!self.methods.reached.contains(&expr.id)
                || self.methods.unproven.contains(&expr.id))
        {
            self.found.get_or_insert(expr.origin);
        }
        visit::walk_expr(self, expr);
    }
}

/// Whether `if` may take its branch for `literal`.
pub(super) fn may_be_truthy(literal: &Literal) -> bool {
    literal_truthy(literal) != Some(false)
}
