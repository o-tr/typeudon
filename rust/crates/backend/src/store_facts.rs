//! Pre-emission store adaptation and fit facts, built from the refined expression types and
//! typed place facts.
//!
//! A store's adapted value and fit verdict are computed by `store_fit`, the same pure decision
//! the emitter applies. This table records the decision for the source-level stores admission
//! decides: assignment/update places, nullable literals and array method arguments. A case
//! the pre-emission facts cannot settle carries a named reason instead of guessing; the emitter
//! keeps its live check for those residuals (internal copies, density-dependent array presence,
//! unknown refined types, adaptation side effects and the initializing receiver).
use super::*;
use hir::visit::{self, Visit};

/// Why a store's adapted type or fit is not established before emission.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StoreUnknown {
    SourceType,
    DestinationType,
    InitializingPlace,
    DensityPresence,
    Adaptation,
    UnsupportedPlace,
}

impl StoreUnknown {
    pub fn text(self) -> &'static str {
        match self {
            Self::SourceType => "the stored value's refined type is not established",
            Self::DestinationType => "the destination type is not established",
            Self::InitializingPlace => {
                "the destination is an initializing receiver place whose publication state is emission state"
            }
            Self::DensityPresence => {
                "the array's admitted element presence depends on its density at emission"
            }
            Self::Adaptation => {
                "the store adaptation is not established from the pre-emission facts"
            }
            Self::UnsupportedPlace => "this store kind has no pre-emission fit decision",
        }
    }
}

/// Which array method stores the appended values.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArrayAppendKind {
    Push,
    Unshift,
    Splice,
    Fill,
}

/// A refusal the pre-emission facts decide for a store.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StoreRefusal {
    Undefined,
    Null,
    NumberForSingle,
    WidthSubtyping,
    DoesNotFit,
    PushUndefined,
    LogicalDoesNotFit,
}

/// One store decision before emission.
#[derive(Clone, Debug, PartialEq)]
pub struct StoreFact {
    pub boundary: store_fit::StoreBoundary,
    pub append: Option<ArrayAppendKind>,
    pub origin: Origin,
    pub source: Option<ValueType>,
    pub destination: Option<ValueType>,
    pub adapted: Option<ValueType>,
    pub refusal: Option<StoreRefusal>,
    pub unknown: Option<StoreUnknown>,
}

/// The store facts of one program, keyed by the expression that performs the store.
#[derive(Clone, Default)]
pub struct StoreFacts {
    sites: HashMap<ExprId, Vec<StoreFact>>,
}

impl StoreFacts {
    pub(super) fn build(program: &Program, semantic: &SemanticTypes, places: &PlaceFacts) -> Self {
        let mut build = Build {
            program,
            semantic,
            places,
            sites: HashMap::default(),
        };
        visit::initializers(&mut build, program);
        for function in program.functions.values() {
            visit::function(&mut build, function);
        }
        Self { sites: build.sites }
    }

    pub fn facts(&self, id: ExprId) -> &[StoreFact] {
        self.sites.get(&id).map_or(&[], Vec::as_slice)
    }

    pub fn all(&self) -> impl Iterator<Item = (ExprId, &StoreFact)> {
        self.sites
            .iter()
            .flat_map(|(&id, facts)| facts.iter().map(move |fact| (id, fact)))
    }
}

struct Build<'a> {
    program: &'a Program,
    semantic: &'a SemanticTypes,
    places: &'a PlaceFacts,
    sites: HashMap<ExprId, Vec<StoreFact>>,
}

impl Build<'_> {
    fn source(&self, id: ExprId) -> Option<ValueType> {
        self.semantic.semantic(id)
    }

    fn destination(&self, place: &PlaceFact) -> Option<ValueType> {
        place.payload
    }

    fn record(&mut self, site: ExprId, fact: StoreFact) {
        self.sites.entry(site).or_default().push(fact);
    }

    fn base_fact(&self, boundary: store_fit::StoreBoundary, origin: Origin) -> StoreFact {
        StoreFact {
            boundary,
            append: None,
            origin,
            source: None,
            destination: None,
            adapted: None,
            refusal: None,
            unknown: None,
        }
    }

    /// Adapts `source` at `boundary` and tests it against `destination`. `density` is the
    /// array's density when the destination is an array element or append; `None` means the
    /// presence it admits is not established before emission.
    fn decide(
        &self,
        mut fact: StoreFact,
        source: ValueType,
        destination: ValueType,
        scalar_storage: store_fit::ScalarStorage,
        density_unknown: bool,
        logical: bool,
    ) -> StoreFact {
        // The selected append kind already belongs to this store fact.
        // No second caller flag can disagree with that shared identity.
        let push = fact.append == Some(ArrayAppendKind::Push);
        fact.source = Some(source);
        fact.destination = Some(destination);
        let plan = match store_fit::adapt(
            self.program,
            fact.boundary,
            source,
            destination,
            (!logical).then_some(scalar_storage),
        ) {
            Ok(plan) => plan,
            Err(_) => {
                fact.unknown = Some(StoreUnknown::Adaptation);
                return fact;
            }
        };
        fact.adapted = Some(plan.ty);
        if logical {
            if !destination.accepts(plan.ty) {
                fact.refusal = Some(StoreRefusal::LogicalDoesNotFit);
            }
            return fact;
        }
        if density_unknown {
            // Presence is the only thing density can change. A payload mismatch against the
            // element's present types is therefore a definite refusal; a presence-only
            // difference stays with the emitter until the density is known.
            let source = plan.ty.present();
            let destination = destination.present();
            let refusal = if push {
                store_fit::push_failure(source, destination).map(|failure| match failure {
                    store_fit::PushFailure::NumberForSingle => StoreRefusal::NumberForSingle,
                    store_fit::PushFailure::WidthSubtyping => StoreRefusal::WidthSubtyping,
                    store_fit::PushFailure::Undefined => StoreRefusal::PushUndefined,
                    store_fit::PushFailure::DoesNotFit => StoreRefusal::DoesNotFit,
                })
            } else {
                store_fit::array_failure(source, destination).map(|failure| match failure {
                    store_fit::ArrayFailure::NumberForSingle => StoreRefusal::NumberForSingle,
                    store_fit::ArrayFailure::WidthSubtyping => StoreRefusal::WidthSubtyping,
                    store_fit::ArrayFailure::DoesNotFit => StoreRefusal::DoesNotFit,
                })
            };
            if refusal.is_some() {
                fact.refusal = refusal;
            } else {
                fact.unknown = Some(StoreUnknown::DensityPresence);
            }
            return fact;
        }
        match fact.boundary {
            store_fit::StoreBoundary::Slot => {
                if let Some(failure) = store_fit::copy_failure(plan.ty, destination) {
                    fact.refusal = Some(match failure {
                        store_fit::CopyFailure::Undefined => StoreRefusal::Undefined,
                        store_fit::CopyFailure::Null => StoreRefusal::Null,
                        store_fit::CopyFailure::NumberForSingle => StoreRefusal::NumberForSingle,
                        store_fit::CopyFailure::WidthSubtyping => StoreRefusal::WidthSubtyping,
                        store_fit::CopyFailure::DoesNotFit => StoreRefusal::DoesNotFit,
                    });
                }
            }
            store_fit::StoreBoundary::ObjectField => {
                if let Some(failure) = store_fit::object_field_failure(plan.ty, destination) {
                    fact.refusal = Some(match failure {
                        store_fit::ObjectFailure::Undefined => StoreRefusal::Undefined,
                        store_fit::ObjectFailure::WidthSubtyping => StoreRefusal::WidthSubtyping,
                        store_fit::ObjectFailure::DoesNotFit => StoreRefusal::DoesNotFit,
                    });
                }
            }
            store_fit::StoreBoundary::ArrayElement | store_fit::StoreBoundary::ArrayAppend => {
                let failure = if push {
                    store_fit::push_failure(plan.ty, destination).map(|failure| match failure {
                        store_fit::PushFailure::NumberForSingle => StoreRefusal::NumberForSingle,
                        store_fit::PushFailure::WidthSubtyping => StoreRefusal::WidthSubtyping,
                        store_fit::PushFailure::Undefined => StoreRefusal::PushUndefined,
                        store_fit::PushFailure::DoesNotFit => StoreRefusal::DoesNotFit,
                    })
                } else {
                    store_fit::array_failure(plan.ty, destination).map(|failure| match failure {
                        store_fit::ArrayFailure::NumberForSingle => StoreRefusal::NumberForSingle,
                        store_fit::ArrayFailure::WidthSubtyping => StoreRefusal::WidthSubtyping,
                        store_fit::ArrayFailure::DoesNotFit => StoreRefusal::DoesNotFit,
                    })
                };
                fact.refusal = failure;
            }
            store_fit::StoreBoundary::LogicalSlot => {
                if !destination.accepts(plan.ty) {
                    fact.refusal = Some(StoreRefusal::LogicalDoesNotFit);
                }
            }
        }
        fact
    }

    fn assign(&mut self, expr: &Expr, operator: AssignmentOperator, target: &Place, value: &Expr) {
        let Some(place) = self.places.fact(expr.id) else {
            return;
        };
        if place.mutability == PlaceMutability::Initializing {
            let mut fact = self.base_fact(store_fit::StoreBoundary::Slot, expr.origin);
            fact.unknown = Some(StoreUnknown::InitializingPlace);
            self.record(expr.id, fact);
            return;
        }
        let (boundary, density_unknown, logical) = match place.storage {
            PlaceStorageKind::Slot if operator.to_logical_operator().is_some() => {
                (store_fit::StoreBoundary::LogicalSlot, false, true)
            }
            PlaceStorageKind::Slot => (store_fit::StoreBoundary::Slot, false, false),
            PlaceStorageKind::ObjectField => (store_fit::StoreBoundary::ObjectField, false, false),
            PlaceStorageKind::ArrayElement => {
                let Some(array_ty) = (match target {
                    Place::Index { array, .. } => self.semantic.semantic(array.id),
                    _ => None,
                }) else {
                    let mut fact =
                        self.base_fact(store_fit::StoreBoundary::ArrayElement, expr.origin);
                    fact.unknown = Some(StoreUnknown::DestinationType);
                    self.record(expr.id, fact);
                    return;
                };
                let Some(PayloadKind::Array(element)) = array_ty.payload else {
                    let mut fact =
                        self.base_fact(store_fit::StoreBoundary::ArrayElement, expr.origin);
                    fact.unknown = Some(StoreUnknown::UnsupportedPlace);
                    self.record(expr.id, fact);
                    return;
                };
                let density = match target {
                    Place::Index { array, .. } => self
                        .semantic
                        .fact(array.id)
                        .and_then(|fact| fact.array_density),
                    _ => None,
                };
                let destination = match density {
                    Some(density) => store_fit::array_admitted_type(element, density),
                    None => element.value_type(),
                };
                let logical = operator.to_logical_operator().is_some();
                let mut fact = self.base_fact(store_fit::StoreBoundary::ArrayElement, expr.origin);
                let source = if logical {
                    self.source(value.id)
                } else if operator == AssignmentOperator::Assign {
                    self.source(value.id).or_else(|| self.source(expr.id))
                } else {
                    self.source(expr.id).or_else(|| self.source(value.id))
                };
                let Some(source) = source else {
                    fact.destination = Some(destination);
                    fact.unknown = Some(StoreUnknown::SourceType);
                    self.record(expr.id, fact);
                    return;
                };
                let fact = self.decide(
                    fact,
                    source,
                    destination,
                    store_fit::ScalarStorage::Array(element),
                    density.is_none(),
                    logical,
                );
                self.record(expr.id, fact);
                return;
            }
            _ => return,
        };
        let mut fact = self.base_fact(boundary, expr.origin);
        let Some(destination) = self.destination(place) else {
            fact.unknown = Some(StoreUnknown::DestinationType);
            self.record(expr.id, fact);
            return;
        };
        let source = if logical {
            self.source(value.id)
        } else if operator == AssignmentOperator::Assign {
            self.source(value.id).or_else(|| self.source(expr.id))
        } else {
            self.source(expr.id).or_else(|| self.source(value.id))
        };
        let Some(source) = source else {
            fact.destination = Some(destination);
            fact.unknown = Some(StoreUnknown::SourceType);
            self.record(expr.id, fact);
            return;
        };
        let fact = self.decide(
            fact,
            source,
            destination,
            store_fit::ScalarStorage::Slot(destination),
            density_unknown,
            logical,
        );
        self.record(expr.id, fact);
    }

    fn array_call(&mut self, expr: &Expr, receiver: &Expr, arguments: &[Expr], host: HostCall) {
        let Some(receiver_ty) = self.semantic.semantic(receiver.id) else {
            let mut fact = self.base_fact(store_fit::StoreBoundary::ArrayAppend, expr.origin);
            fact.unknown = Some(StoreUnknown::DestinationType);
            self.record(expr.id, fact);
            return;
        };
        let Some(PayloadKind::Array(element)) = receiver_ty.payload else {
            let mut fact = self.base_fact(store_fit::StoreBoundary::ArrayAppend, expr.origin);
            fact.unknown = Some(StoreUnknown::UnsupportedPlace);
            self.record(expr.id, fact);
            return;
        };
        let density = self
            .semantic
            .fact(receiver.id)
            .and_then(|fact| fact.array_density);
        let stored = typeudon_externs::host_effects::host_effect(&host)
            .receiver_elements
            .operands(arguments);
        let destination = match (host, density) {
            (HostCall::ArrayFill, Some(density)) => store_fit::array_fill_type(element, density),
            (_, Some(density)) => store_fit::array_admitted_type(element, density),
            _ => element.value_type(),
        };
        let append = match host {
            HostCall::ArrayPush => ArrayAppendKind::Push,
            HostCall::ArrayUnshift => ArrayAppendKind::Unshift,
            HostCall::ArraySplice => ArrayAppendKind::Splice,
            HostCall::ArrayFill => ArrayAppendKind::Fill,
            _ => unreachable!("array_call handles only array append hosts"),
        };
        for argument in stored {
            let mut fact = self.base_fact(store_fit::StoreBoundary::ArrayAppend, expr.origin);
            fact.append = Some(append);
            let Some(source) = self.source(argument.id) else {
                fact.destination = Some(destination);
                fact.unknown = Some(StoreUnknown::SourceType);
                self.record(expr.id, fact);
                continue;
            };
            let fact = self.decide(
                fact,
                source,
                destination,
                store_fit::ScalarStorage::Array(element),
                density.is_none(),
                false,
            );
            self.record(expr.id, fact);
        }
    }
}

impl Visit for Build<'_> {
    fn expr(&mut self, expr: &Expr) {
        match &expr.kind {
            // Density can change whether a read misses, but never authorizes an
            // explicit undefined write to an array declared to hold T | null.
            ExprKind::Array { element, items } if !element.admits_undefined() => {
                let destination = store_fit::array_admitted_type(*element, ArrayDensity::Sparse);
                for item in items {
                    let value = match item {
                        ArrayItem::Element(value) | ArrayItem::Guarded { value, .. } => value,
                        ArrayItem::Spread(_) => continue,
                    };
                    let mut fact =
                        self.base_fact(store_fit::StoreBoundary::ArrayElement, value.origin);
                    fact.destination = Some(destination);
                    fact.source = self.source(value.id);
                    match fact.source {
                        Some(source) if source.undefined => {
                            fact.refusal = Some(StoreRefusal::Undefined)
                        }
                        Some(_) => continue,
                        None => fact.unknown = Some(StoreUnknown::SourceType),
                    }
                    self.record(expr.id, fact);
                }
            }
            ExprKind::Assign {
                operator,
                target,
                value,
            } => self.assign(expr, *operator, target, value),
            ExprKind::Call {
                target: CallTarget::Host(host),
                receiver: Some(receiver),
                arguments,
            } if matches!(
                host,
                HostCall::ArrayPush
                    | HostCall::ArrayUnshift
                    | HostCall::ArraySplice
                    | HostCall::ArrayFill
            ) =>
            {
                self.array_call(expr, receiver, arguments, *host)
            }
            _ => {}
        }
        visit::walk_expr(self, expr);
    }
}
