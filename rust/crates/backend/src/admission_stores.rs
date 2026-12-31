//! Admission of the store payload-fit refusals that the pre-emission `StoreFacts` settle.
//!
//! Why after `admission_places`: a write to a read-only or carrier place is refused by the
//! place rule before the store value is checked, as it was when the emitter took the target
//! before its value. A fact whose source/destination/adaptation/density presence is not
//! established stays with the emitter's live check (the `store_facts` residual).
#![allow(clippy::disallowed_macros, clippy::disallowed_methods)]
use super::*;
use hir::visit::{self, Visit};

pub(super) fn check(program: &Program, facts: &ProgramFacts<'_>) -> Result<()> {
    let mut check = Check {
        facts: &facts.store_facts,
        refusal: None,
    };
    visit::initializers(&mut check, program);
    for function in program.functions.values() {
        visit::function(&mut check, function);
    }
    check.refusal.map_or(Ok(()), Err)
}

struct Check<'a> {
    facts: &'a StoreFacts,
    refusal: Option<anyhow::Error>,
}

impl Check<'_> {
    fn refuse(&mut self, fact: &StoreFact) {
        let Some(failure) = fact.refusal else {
            return;
        };
        let error = match fact.boundary {
            StoreBoundary::Slot => match failure {
                StoreRefusal::Undefined => typeudon_hir::Unsupported::reject(
                    "a value that may be undefined, such as an array element the compiler cannot prove in bounds, is stored where the declared type excludes undefined; copy it into a local and test the local (`const v = a[i]; if (v !== undefined) ...`), or declare it as `T | undefined`",
                ),
                StoreRefusal::Null => typeudon_hir::Unsupported::reject(
                    "a value that may be null is stored where the declared type excludes null; declare it as `T | null` or check it first",
                ),
                StoreRefusal::NumberForSingle => nullable::number_for_single_error(),
                StoreRefusal::WidthSubtyping => width_subtyping(fact),
                StoreRefusal::DoesNotFit => store_fit::StoreMismatch::Slot.error(),
                StoreRefusal::PushUndefined | StoreRefusal::LogicalDoesNotFit => return,
            },
            StoreBoundary::ObjectField => match failure {
                StoreRefusal::Undefined => typeudon_hir::Unsupported::reject(
                    "a value that may be undefined, such as an array element the compiler cannot prove in bounds, is stored where the declared type excludes undefined; copy it into a local and test the local (`const v = a[i]; if (v !== undefined) ...`), or declare it as `T | undefined`",
                ),
                StoreRefusal::WidthSubtyping => width_subtyping(fact),
                StoreRefusal::DoesNotFit => store_fit::StoreMismatch::ObjectField.error(),
                _ => return,
            },
            StoreBoundary::ArrayElement => match failure {
                StoreRefusal::Undefined => nullable::absent_refusal(),
                StoreRefusal::NumberForSingle => nullable::number_for_single_error(),
                StoreRefusal::WidthSubtyping => width_subtyping(fact),
                StoreRefusal::DoesNotFit => store_fit::StoreMismatch::ArrayStore.error(),
                _ => return,
            },
            StoreBoundary::ArrayAppend => match failure {
                StoreRefusal::NumberForSingle => nullable::number_for_single_error(),
                StoreRefusal::WidthSubtyping => width_subtyping(fact),
                StoreRefusal::PushUndefined => typeudon_hir::Unsupported::reject(
                    "array push requires the actual element kind and permitted presence: the value may be undefined, which an array without holes cannot hold",
                ),
                StoreRefusal::DoesNotFit => match fact.append {
                    Some(ArrayAppendKind::Push) => store_fit::StoreMismatch::ArrayPush.error(),
                    Some(ArrayAppendKind::Unshift) => {
                        store_fit::StoreMismatch::ArrayUnshift.error()
                    }
                    Some(ArrayAppendKind::Splice) => store_fit::StoreMismatch::ArraySplice.error(),
                    Some(ArrayAppendKind::Fill) => store_fit::StoreMismatch::ArrayFill.error(),
                    None => return,
                },
                StoreRefusal::Undefined | StoreRefusal::Null | StoreRefusal::LogicalDoesNotFit => {
                    return;
                }
            },
            StoreBoundary::LogicalSlot => match failure {
                StoreRefusal::LogicalDoesNotFit => store_fit::StoreMismatch::LogicalSlot.error(),
                _ => return,
            },
        };
        self.refusal
            .get_or_insert_with(|| hir::in_construct(error, "expression", fact.origin));
    }
}

fn width_subtyping(fact: &StoreFact) -> anyhow::Error {
    let source = fact.adapted.or(fact.source).unwrap_or(ValueType::UNKNOWN);
    let destination = fact.destination.unwrap_or(ValueType::UNKNOWN);
    typeudon_hir::width_subtyping(source, destination)
}

impl Visit for Check<'_> {
    fn expr(&mut self, expr: &Expr) {
        for fact in self.facts.facts(expr.id) {
            self.refuse(fact);
        }
        visit::walk_expr(self, expr);
    }
}
