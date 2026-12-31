//! Admission of the object places whose mutability the shape settles: a write to a
//! read-only field, a `delete` of one, and a reassignment of a field that holds a nested
//! object reference. The typed place facts (`place_facts`) establish the mutability from
//! the shape alone, so no emitted value is needed.
//!
//! Why a walk over every statement, branches included: see `admission_carriers`. A place
//! of the initializing class is not decided here: whether its write precedes the
//! constructor's publication of the receiver is emission state, and the emitter's guard
//! keeps that one decision.
#![allow(clippy::disallowed_macros, clippy::disallowed_methods)]
use super::place_facts::{PlaceMutability, PlaceStorageKind};
use super::*;
use hir::visit::{self, Visit};

pub(super) fn check<'p>(program: &'p Program, facts: &ProgramFacts<'p>) -> Result<()> {
    let mut check = Check {
        program,
        index: &facts.index,
        places: &facts.place_facts,
        refusal: None,
    };
    visit::initializers(&mut check, program);
    for function in program.functions.values() {
        visit::function(&mut check, function);
    }
    check.refusal.map_or(Ok(()), Err)
}

struct Check<'a, 'p> {
    program: &'p Program,
    index: &'a hir::flow::Index<'p>,
    places: &'a PlaceFacts,
    refusal: Option<anyhow::Error>,
}

impl Check<'_, '_> {
    fn checked_delete(&mut self, expr: &Expr) {
        let valid = self.index.owned_record_delete(expr).is_some_and(|receipt| {
            let hir::flow::FieldKey::Object(shape, field) = receipt.field else {
                return false;
            };
            self.program
                .objects
                .optional_fields
                .contains(&(shape, field))
                && self.places.fact(receipt.payload.id).is_some_and(|fact| {
                    fact.storage == PlaceStorageKind::ObjectField
                        && fact.mutability == PlaceMutability::Writable
                })
                && self.places.fact(expr.id).is_some_and(|fact| {
                    fact.storage == PlaceStorageKind::ObjectPresence
                        && fact.mutability == PlaceMutability::Writable
                })
        });
        if !valid {
            self.refusal.get_or_insert_with(|| {
                hir::in_construct(
                    hir::Unsupported::reject(
                        "checked record deletion requires paired writes to one writable optional property",
                    ),
                    "expression",
                    expr.origin,
                )
            });
        }
    }

    fn write(&mut self, expr: &Expr) {
        let Some(fact) = self.places.fact(expr.id) else {
            return;
        };
        let error = if let (PlaceMutability::Readonly, Some(rule)) =
            (fact.mutability, fact.storage.readonly_object_rule())
        {
            rule.error()
        } else {
            match (fact.storage, fact.mutability) {
                (
                    PlaceStorageKind::ObjectField | PlaceStorageKind::ObjectPresence,
                    PlaceMutability::ObjectReference,
                ) => typeudon_hir::Unsupported::reject("object references cannot be reassigned"),
                _ => return,
            }
        };
        self.refusal
            .get_or_insert_with(|| hir::in_construct(error, "expression", expr.origin));
    }
}

impl Visit for Check<'_, '_> {
    fn expr(&mut self, expr: &Expr) {
        if let Some(place) = expr.written_place() {
            if matches!(
                place,
                Place::Field {
                    target: FieldTarget::ObjectPresence {
                        effect: hir::PropertyPresenceEffect::CheckedRecordDelete,
                        ..
                    },
                    ..
                }
            ) {
                self.checked_delete(expr);
            }
            self.write(expr);
        }
        if matches!(
            expr.kind,
            ExprKind::Get {
                target: FieldTarget::ObjectPresence {
                    effect: hir::PropertyPresenceEffect::CheckedRecordDelete,
                    ..
                },
                ..
            }
        ) {
            self.checked_delete(expr);
        }
        visit::walk_expr(self, expr);
    }
}
