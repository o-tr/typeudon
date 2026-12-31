use super::*;
use crate::store_facts::StoreFacts;
use analysis::absent_properties::{Gaps, Holder, Slot, reaching_required_reads};
use typeudon_hir::diagnostics::Diagnostics;

/// What the program throws and what it prints of a caught value. Why a pair of flags and not a
/// fact: a throw site is seen only as it is emitted, and the text of a caught value may be emitted
/// before the throw that matters, so the two are compared once emission is complete.
#[derive(Default)]
pub(super) struct CaughtText {
    /// Some caught value is converted to text.
    pub(super) used: std::sync::atomic::AtomicBool,
    /// Some throw carries a value whose text a caught value cannot recover.
    pub(super) unprintable: std::sync::atomic::AtomicBool,
}
impl CaughtText {
    pub(super) fn check(&self) -> Result<()> {
        use std::sync::atomic::Ordering::Relaxed;
        if !(!(self.used.load(Relaxed) && self.unprintable.load(Relaxed))) {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::TheTextOfACaughtValueRequires,
                format_args!(
                    "the text of a caught value requires every thrown value to be an Error, a string, a number, a boolean, null or undefined, or an object of a program that declares no `toString`, `valueOf` or computed member: this program also throws another kind of value, whose text a catch cannot recover"
                ),
            ));
        };
        Ok(())
    }
}
/// Which optional record properties may hold a present `undefined`, and which spreads cannot
/// carry one. Why a check once emission is complete: a store that makes a property present with
/// `undefined` may be emitted after the spread that reads it.
#[derive(Default)]
pub(super) struct PresentUndefined {
    state: std::sync::Mutex<PresentUndefinedState>,
}
type PropertyKey = (ShapeId, FieldId);
#[derive(Default)]
struct PresentUndefinedState {
    /// Properties some store may leave present with `undefined`, with the object stored on.
    stored: HashSet<Slot>,
    /// Properties some record literal leaves absent.
    absent: HashSet<Slot>,
    /// A spread or copy that gives the second property the first one's presence and value.
    copied: HashSet<(Slot, Slot)>,
    /// Properties some spread merges into a slot that cannot hold `undefined`.
    unrepresentable: HashSet<PropertyKey>,
}
impl PresentUndefined {
    fn state(&self) -> std::sync::MutexGuard<'_, PresentUndefinedState> {
        self.state.lock().unwrap_or_else(|e| e.into_inner())
    }
    pub(super) fn store(&self, key: PropertyKey, holder: Holder) {
        self.state().stored.insert((key, holder));
    }
    pub(super) fn leave_absent(&self, key: PropertyKey, holder: Holder) {
        self.state().absent.insert((key, holder));
    }
    pub(super) fn copy(&self, from: Slot, to: Slot) {
        self.state().copied.insert((from, to));
    }
    pub(super) fn unrepresentable(&self, key: PropertyKey) {
        self.state().unrepresentable.insert(key);
    }
    pub(super) fn check(&self, program: &Program) -> Result<()> {
        let required = &program.objects.required_fields;
        let state = self.state();
        let close = |mut reach: HashSet<PropertyKey>| {
            loop {
                let before = reach.len();
                for ((from, _), (to, _)) in &state.copied {
                    if reach.contains(from) {
                        reach.insert(*to);
                    }
                }
                if reach.len() == before {
                    break reach;
                }
            }
        };
        let reach = close(state.stored.iter().map(|(key, _)| *key).collect());
        // Why an object built without the property counts too: a type predicate or a method
        // parameter can take such an object as the type that requires it.
        let absent = close(
            state
                .stored
                .iter()
                .chain(&state.absent)
                .map(|(key, _)| *key)
                .collect(),
        );
        let suspect: HashSet<PropertyKey> = required
            .keys()
            .filter(|key| absent.contains(key))
            .copied()
            .collect();
        // Why the objects are told apart only now: the points-to solve is for the programs that
        // the properties of the layouts alone would refuse.
        let broken = if suspect.is_empty() {
            None
        } else {
            let gaps = Gaps {
                missing: state.stored.union(&state.absent).copied().collect(),
                copies: state.copied.clone(),
            };
            reaching_required_reads(
                program,
                &suspect,
                &program.objects.unmarked_required_fields,
                &gaps,
            )
            .iter()
            .filter_map(|key| required.get(key))
            .min()
        };
        if let Some(name) = broken {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::ARequiredPropertyThatMayBeUndefined,
                format_args!(
                    "a required property that may be undefined: `{name}` is read through a type that declares it required, from an object on which this program may make it `undefined` or leave it out; declare it `{name}?: T` or `{name}: T | undefined` where it is read, or give every object that reaches the read the property"
                ),
            ));
        }
        if !(state.unrepresentable.is_disjoint(&reach)) {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::ASpreadOverAnEarlierValueOf,
                format_args!(
                    "a spread over an earlier value of a property whose type excludes undefined cannot take a source property that this program may leave present with undefined: Node would store the undefined, and the type has no slot for it; declare the property as `T | undefined`"
                ),
            ));
        };
        Ok(())
    }
}
/// The facts that read the expression types, rebuilt once the frame contracts exist.
pub(super) struct Settled {
    expr_types: SemanticTypes,
    joined_number_arms: HashSet<BindingId>,
}
pub(super) struct ProgramFacts<'p> {
    /// What lies where in the program being emitted, which the emitter asks about the statements
    /// of a block and the expressions of a store.
    pub(super) index: typeudon_hir::flow::Index<'p>,
    pub(super) caught_text: CaughtText,
    primitive_results: std::sync::OnceLock<HashMap<ExprId, ValueType>>,
    /// Some call of the Number printer has no call expression in the program.
    pub(super) implicit_printer: std::sync::atomic::AtomicBool,
    /// Code outside the Number printer source called a function of it.
    pub(super) number_helpers_called: std::sync::atomic::AtomicBool,
    pub(super) present_undefined: PresentUndefined,
    pub(super) tail_await_functions: HashSet<FunctionId>,
    pub(super) suspending_functions: HashSet<FunctionId>,
    /// Where each function may have suspended, after which an array may have shrunk.
    pub(super) suspension: analysis::suspension::Analysis,
    /// The classes whose one live instance keeps its fields in fixed heap cells.
    pub(super) fixed_objects: HashSet<ShapeId>,
    /// The fields that a constructor leaves without a value until their first store.
    pub(super) unset_fields: HashSet<FieldId>,
    /// The array fields of those classes whose descriptor cells have plain copies.
    pub(super) shadow_fields: HashSet<FieldId>,
    /// The constant module arrays whose descriptor cells have plain copies.
    pub(super) shadow_modules: HashSet<BindingId>,
    /// Local arrays whose length stays in a typed cell (`analysis::length_owned`).
    pub(super) owned_lengths: HashSet<BindingId>,
    pub(super) awaited_child_calls: bool,
    /// Some call starts a Promise that settles later: a Promise cell may be pending where it is read.
    pub(super) pending_cells: bool,
    /// Some Promise cell may be rejected, so each one records whether anything observes it.
    pub(super) tracks_rejections: bool,
    /// Another behaviour can call into this program and take a throw back, so a packet built here
    /// can reach its rejection handlers.
    pub(super) callable_from_outside: bool,
    pub(super) module_calls: module_calls::Analysis,
    pub(super) inlining: HashMap<FunctionId, usize>,
    /// The sliced callees an inline expansion replaces (`inlining::sliced_expandable`).
    pub(super) inlined_sliced: HashSet<FunctionId>,
    pub(super) scalar_summaries: Mutex<HashMap<FunctionId, Arc<scalar_summaries::Summary>>>,
    pub(super) array_mutation: Arc<array_mutation::Analysis>,
    byte_words: std::sync::OnceLock<byte_words::Analysis>,
    pub(super) shared_proofs: HashMap<FunctionId, proof::Analysis>,
    pub(super) exceptions: exception_flow::Analysis,
    pub(super) proofs: Mutex<proof::Engine<'p>>,
    pub(super) call_graph: Arc<call_graph::Analysis>,
    pub(super) reference_requirements: reference_parameters::Requirements,
    pub(super) local_presence: refine::Analysis,
    pub(super) index_text: analysis::canonical_index_text::Analysis,
    pub(super) field_facts: proof::FieldFacts,
    pub(super) array_extents: Arc<array_extents::Analysis>,
    pub(super) array_loops: array_loops::Analysis,
    pub(super) grid_rows: grid_rows::Analysis,
    /// The alias components of the arrays of scalars and the layout each needs.
    pub(super) array_layout: array_layout::Analysis,
    /// By array operand: the number of elements every array of its Int32 family has at least,
    /// each of them present (`array_families::Analysis::prefix_operands`).
    pub(super) family_prefixes: HashMap<ExprId, u32>,
    /// The least length each array parameter holds at entry over every call that can reach it.
    pub(super) parameter_minima: HashMap<BindingId, u32>,
    /// The array operands whose arrays are held as an Int64 backing.
    pub(super) int64_array_operands: HashSet<ExprId>,
    pub(super) ascii_strings: HashSet<ExprId>,
    pub(super) integer_ranges: Arc<integer_ranges::Analysis>,
    /// Exact operand demands from the shared solver before wrapped reads widen the intervals.
    pub(super) bitwise_demands: Arc<analysis::numeric_demand::BitwiseDemands>,
    /// Where Node can hold `-0`, which the ranges do not tell.
    pub(super) negative_zero: Arc<analysis::negative_zero::Analysis>,
    /// The carriers each Number local and parameter can be held in (`analysis::numeric_storage`).
    pub(super) storage: Arc<analysis::numeric_storage::Storage>,
    pub(super) assigned_locals: HashSet<BindingId>,
    /// Union locals whose every write has a bounded Number arm (`Analysis::joined_number_arms`).
    pub(super) joined_number_arms: HashSet<BindingId>,
    /// The refined type of every expression, established before emission from the program
    /// and the facts above (see `expr_types`). Built here, on the program the transforms
    /// left, so its ids are exactly the ids emission reads.
    pub(super) expr_types: SemanticTypes,
    /// The typed facts of every assignment target, built from the program and the refined
    /// expression types above (see `place_facts`). Admission reads the mutability here;
    /// the emitter reads nothing.
    pub(super) place_facts: PlaceFacts,
    /// The pre-emission store adaptation/fit facts built from the expression types and place
    /// facts above (see `store_facts`). Admission reads them; the emitter applies the shared
    /// `store_fit` decision to its live values.
    pub(super) store_facts: StoreFacts,
    settled: std::sync::OnceLock<Settled>,
    /// The type-audit sink of this emission, when it is the audit one.
    #[cfg(feature = "type-audit")]
    pub(super) type_audit: Option<Arc<Mutex<TypeAuditData>>>,
}

/// The analyses that decide which arrays of Numbers are held in an Int32 backing, which the facts
/// of the program retyped by that decision reuse. Why they are not solved again on the retyped
/// program: its Int32 arrays are no longer the arrays of Numbers whose element reads the range
/// solve assumes a range for, so a second solve would prove less than the first.
#[derive(Clone)]
pub(super) struct Solved {
    array_mutation: Arc<array_mutation::Analysis>,
    array_extents: Arc<array_extents::Analysis>,
    ranges: Arc<integer_ranges::Analysis>,
    bitwise_demands: Arc<analysis::numeric_demand::BitwiseDemands>,
    array_families: Arc<analysis::integer_ranges::array_families::Analysis>,
    negative_zero: Arc<analysis::negative_zero::Analysis>,
    storage: Arc<analysis::numeric_storage::Storage>,
}

/// What one solve of a program leaves for the next solve of the same program at another effort.
#[derive(Default)]
pub(super) struct Kept {
    walks: Option<integer_ranges::Retained>,
    /// The array analyses, which read the program alone and so are the same at every effort.
    arrays: Option<(Arc<array_mutation::Analysis>, Arc<array_extents::Analysis>)>,
}

impl Solved {
    /// The range solve reads the program or its one program-owned singleton view,
    /// selected through the same original HIR index (`analysis::behaviour_object`).
    pub(super) fn new(
        program: &Program,
        diagnostics: &Diagnostics,
        budget: &typeudon_hir::budget::CompilationBudget,
        effort: &integer_ranges::Effort,
        mut kept: Option<&mut Kept>,
        narrowed: &mut bool,
    ) -> Self {
        // Why the setup of the range solve runs beside the array analyses: it reads the program
        // alone, and the solve that follows reads both.
        let arrays = kept.as_deref().and_then(|kept| kept.arrays.clone());
        let index = typeudon_hir::flow::Index::build(program);
        let view = analysis::behaviour_object::view_with_index(&index);
        let ranged = view.as_deref().unwrap_or(program);

        // Why a second proof: the object fields it reads are those of the view.
        let ranged_fields =
            (!std::ptr::eq(program, ranged)).then(|| proof::PreparedFieldProof::new(ranged));
        let ((array_mutation, array_extents, field_proof), prepared) = parallel::install(|| {
            parallel::join(
                || {
                    if let Some((mutation, extents)) = arrays {
                        return (
                            mutation,
                            extents,
                            proof::PreparedFieldProof::from_index(index),
                        );
                    }
                    // Why the presence walk runs here: the stores of a value no path leaves
                    // absent keep an array hole free, which the extents prove reads from.
                    let present = refine::stored_values(index.answers()).present_values();
                    let mutation = array_mutation::analyze_with_index(&index, Some(&present));
                    let field_proof = proof::PreparedFieldProof::from_index(index);
                    let extents = array_extents::analyze_with_field_proof(
                        &field_proof,
                        &mutation,
                        present,
                        Default::default(),
                        |_| false,
                    );
                    (Arc::new(mutation), Arc::new(extents), field_proof)
                },
                || integer_ranges::prepare_with_budget(ranged, diagnostics, budget),
            )
        });
        let earlier = kept.as_deref_mut().and_then(|kept| kept.walks.take());
        let (solution, walks) = integer_ranges::solve_with_effort(
            ranged,
            prepared,
            &array_extents,
            &|intervals, covered| {
                ranged_fields
                    .as_ref()
                    .unwrap_or(&field_proof)
                    .integer_field_ranges(&array_extents, intervals, covered)
            },
            diagnostics,
            *effort,
            earlier,
        );
        if let Some(kept) = kept {
            kept.walks = Some(walks.clone());
            kept.arrays = Some((Arc::clone(&array_mutation), Arc::clone(&array_extents)));
        }
        let integer_ranges::Solution {
            ranges,
            array_families,
            negative_zero,
            demands,
            mut storage,
            narrowed: solve_narrowed,
            ..
        } = solution;
        if let Some(view) = &view {
            storage.install_module_fields(view);
        }
        *narrowed |= solve_narrowed;
        // Why the extents are taken again: what they carry to returns, parameters and rows
        // starts from lengths only the solve knows, such as what a loop leaves.
        let lengths = ranges.local_lengths();
        let array_extents = if lengths.is_empty() {
            array_extents
        } else {
            Arc::new(array_extents::analyze_with_field_proof(
                &field_proof,
                &array_mutation,
                refine::stored_values(field_proof.answers()).present_values(),
                lengths,
                |read| ranges.fully_covered_at(read),
            ))
        };
        Self {
            array_mutation,
            array_extents,
            ranges: Arc::new(ranges),
            bitwise_demands: Arc::new(demands.into_bitwise_demands()),
            array_families: Arc::new(array_families),
            negative_zero: Arc::new(negative_zero),
            storage: Arc::new(storage),
        }
    }
    pub(super) fn storage(&self) -> &Arc<analysis::numeric_storage::Storage> {
        &self.storage
    }
    pub(super) fn record_census(&self, diagnostics: &Diagnostics) {
        self.array_families.record_census(diagnostics);
    }

    /// The program with the arrays that qualify for an Int32 backing retyped, if any does.
    pub(super) fn retyped(&self, program: &Program) -> Option<Program> {
        analysis::array_layout::element_retype::retyped(&self.array_families, program)
    }
}

impl<'p> ProgramFacts<'p> {
    pub(super) fn byte_words(&self) -> &byte_words::Analysis {
        self.byte_words
            .get_or_init(|| super::byte_words::analyze(self))
    }
    pub(super) fn primitive_result(&self, id: ExprId) -> Option<ValueType> {
        self.primitive_results
            .get_or_init(|| analysis::exception_flow::direct_primitive_results(&self.index))
            .get(&id)
            .copied()
    }

    /// Whether the function is eligible for a sliced region under this emission mode.
    pub(super) fn sliced_function(&self, function: FunctionId, sliced: bool) -> bool {
        sliced && self.suspending_functions.contains(&function)
    }

    /// The query that decides element presence from the analyses, as the expression types ask it.
    pub(super) fn element_presence(
        &self,
        arrays_may_shrink: bool,
    ) -> analysis::element_presence::ElementPresence<'_> {
        analysis::element_presence::ElementPresence {
            loops: &self.array_loops,
            grids: &self.grid_rows,
            layout: &self.array_layout,
            ranges: &self.integer_ranges,
            mutation: &self.array_mutation,
            extents: &self.array_extents,
            fields: &self.field_facts,
            family_prefixes: &self.family_prefixes,
            parameter_minima: &self.parameter_minima,
            arrays_may_shrink,
            suspension: &self.suspension,
            index: &self.index,
        }
    }

    /// The expression types, then the place facts that settle the assignment results those types
    /// left as place residuals, then the arms joined from them; `parameters` bounds what
    /// each parameter's calls store.
    fn tables(
        &self,
        parameters: &HashMap<BindingId, ValueType>,
    ) -> (SemanticTypes, PlaceFacts, HashSet<BindingId>) {
        let program = self.index.program();
        let mut expr_types = SemanticTypes::build(
            program,
            &self.local_presence,
            expr_types::Proofs {
                ranges: &self.integer_ranges,
                parameters,
                presence: self.element_presence(program.arrays_may_shrink),
            },
            &self.array_layout,
            &self.storage,
        );
        let place_facts = PlaceFacts::build(program, &expr_types);
        place_facts.apply_assignment_results(&mut expr_types);
        let joined_number_arms =
            self.integer_ranges
                .joined_number_arms(program, &self.index, |id| expr_types.semantic(id));
        (expr_types, place_facts, joined_number_arms)
    }

    /// Rebuilds the facts that read the expression types once the frame contracts bound what
    /// each parameter's calls store. Why a rebuild after contract collection and not a join
    /// before it: the argument types of a call are settled by expanding the call, and the
    /// contracts are what that expansion records. Why a second set beside the first and not
    /// a replacement: contract collection borrows the facts for the program's whole lifetime,
    /// so the facts it read stay as they were, and only emission reads the settled ones.
    pub(super) fn settle_parameter_storage(&self, bounds: &HashMap<BindingId, ValueType>) {
        let (expr_types, _, joined_number_arms) = self.tables(bounds);
        let _ = self.settled.set(Settled {
            expr_types,
            joined_number_arms,
        });
        // The audit's semantic side is the table settled before emission, recorded once here,
        // before the emitter runs: the observed side accumulates beside it.
        #[cfg(feature = "type-audit")]
        if let Some(audit) = &self.type_audit {
            let mut guard = audit
                .lock()
                .unwrap_or_else(|poisoned| poisoned.into_inner());
            if guard.semantic.is_none() {
                guard.semantic = Some(self.expr_types().clone());
            }
            if guard.places.is_none() {
                guard.places = Some(self.place_facts.clone());
            }
            if guard.store_facts.is_none() {
                guard.store_facts = Some(self.store_facts.clone());
            }
        }
    }
    pub(super) fn expr_types(&self) -> &SemanticTypes {
        self.settled
            .get()
            .map_or(&self.expr_types, |settled| &settled.expr_types)
    }
    pub(super) fn joined_number_arms(&self) -> &HashSet<BindingId> {
        self.settled
            .get()
            .map_or(&self.joined_number_arms, |settled| {
                &settled.joined_number_arms
            })
    }

    /// Runs every whole-program analysis once, in dependency order.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn build(
        index: typeudon_hir::flow::Index<'p>,
        await_facts: async_await::AwaitFacts,
        solved: Solved,
        diagnostics: &Diagnostics,
        async_budget: bool,
        budget: &typeudon_hir::budget::CompilationBudget,
        audit: &AuditArg,
        allow_result_contracts: bool,
    ) -> Result<(Self, Option<async_budget_safety::Answer>)> {
        let program = index.program();
        #[cfg(not(feature = "type-audit"))]
        let _ = audit;
        if let Some(origin) = analysis::typed_array_views::analyze_with_index(&index).aliased() {
            return Err(crate::refusals::reject_at(
                crate::refusals::RuleId::TypedArraySubarrayView,
                "typed array subarray is a view of its source: it is compiled as a copy only when no write can reach the source or the view, and this program may write to one of them",
                origin,
            ));
        }
        let Solved {
            array_mutation,
            array_extents,
            ranges: integer_ranges,
            bitwise_demands,
            array_families,
            negative_zero,
            storage,
        } = solved;
        let tracked_shapes = array_layout::followed_classes(program);
        // Why the analyses run side by side: each reads the program, the solved ranges and the
        // analyses before it, and writes nothing shared, so their order cannot show in the result.
        // The results are checked below in the order the analyses used to run, so the first error
        // does not depend on which finished first.
        // Why not left to the sides below: either may need it, and when both ask at once each would
        // solve it. A program where neither asks pays for one solve.
        refine::stored_values(index.answers());
        let (proof_side, rest) = parallel::install(|| {
            parallel::join(
                || {
                    proof_side(
                        &index,
                        &integer_ranges,
                        &array_extents,
                        &array_mutation,
                        budget,
                    )
                },
                || {
                    let call_graph = index.project_call_graph();
                    let async_inputs = async_budget.then(|| {
                        async_budget_safety::Inputs::new(
                            program,
                            &await_facts.suspend,
                            &call_graph,
                            &index,
                        )
                    });
                    let escape_cell = std::sync::OnceLock::new();
                    let escapes = || {
                        escape_cell.get_or_init(|| escape_answers(program, async_inputs.as_ref()))
                    };

                    let (loops_side, (fixed_objects, (reference_requirements, leaves))) = parallel::fork!(
                        || {
                            array_side(
                                program,
                                &index,
                                &call_graph,
                                &array_mutation,
                                &array_extents,
                                &integer_ranges,
                                &tracked_shapes,
                                &await_facts.suspend,
                                diagnostics,
                                &escapes,
                                allow_result_contracts,
                            )
                        },
                        || {
                            analysis::receiver_objects::analyze(
                                program,
                                &call_graph,
                                &index,
                                &await_facts.suspend,
                                diagnostics,
                            )
                        },
                        || reference_parameters::analyze(
                            program,
                            &index,
                            &call_graph,
                            &array_mutation
                        ),
                        || {
                            let whole_program = &escapes().0;
                            parallel::fork!(
                                || module_calls::analyze(program, &index, budget),
                                || assigned_locals::analyze(&index),
                                || element_values::ascii_strings(index.answers(), whole_program),
                            )
                        },
                    );
                    let async_answer = async_inputs.map(|inputs| async_budget_safety::Answer {
                        inputs,
                        escape: escape_cell.into_inner().unwrap().1.unwrap(),
                    });
                    (
                        call_graph,
                        loops_side,
                        fixed_objects,
                        reference_requirements,
                        leaves,
                        async_answer,
                    )
                },
            )
        });
        let (proof_engine, shared_proofs, exception_effects, field_facts) = proof_side;
        let (
            call_graph,
            (array_loops, checked, (grid_rows, array_layout), local_presence, index_text),
            fixed_objects,
            reference_requirements,
            (module_calls, (assigned_locals, ascii_strings)),
            async_answer,
        ) = rest;
        let exception_effects = exception_effects?;
        checked?;
        let shadows = analysis::shadow_fields::analyze(program, &fixed_objects);
        let owned_lengths = analysis::length_owned::analyze(program, |id| call_graph.recursive(id));
        // Built last, from the finished facts it reads: the presence refinements, the loop
        // and density facts, the opaque witnesses and the numeric
        // carriers. It walks the program once; admission and the emitter then read it
        // instead of recomputing the refinements they share.
        let family_prefixes = array_families.prefix_operands();
        let parameter_minima = array_extents.parameter_minima(program);
        let suspension = analysis::suspension::Analysis::build(program, &index);
        let inlining =
            inlining::analyze(program, budget, |id| exception_effects.call_has_throws(id));
        let inlined_sliced =
            inlining::sliced_expandable(program, &inlining, |id| call_graph.recursive(id));
        let mut facts = ProgramFacts {
            index,
            caught_text: CaughtText::default(),
            primitive_results: Default::default(),
            implicit_printer: std::sync::atomic::AtomicBool::new(false),
            number_helpers_called: std::sync::atomic::AtomicBool::new(false),
            present_undefined: PresentUndefined::default(),
            unset_fields: object::unset_fields(program),
            shadow_fields: shadows.fields,
            shadow_modules: shadows.modules,
            owned_lengths,
            fixed_objects,
            tail_await_functions: await_facts.tail,
            suspending_functions: await_facts.suspend,
            suspension,
            awaited_child_calls: await_facts.child_calls,
            pending_cells: await_facts.pending_cells,
            callable_from_outside: program.entries.iter().any(|entry| match &entry.label {
                hir::EntryLabel::Event(_) => false,
                // The method hands back a Promise, which its caller reads the rejection of.
                hir::EntryLabel::Transport {
                    async_peer: true, ..
                } => true,
                _ => exception_effects.escapes(entry.method),
            }),
            tracks_rejections: await_facts.rejected_cells
                || await_facts
                    .started
                    .iter()
                    .chain(&await_facts.combined)
                    .any(|function| exception_effects.escapes(*function)),
            module_calls,
            inlined_sliced,
            inlining,
            scalar_summaries: Mutex::new(HashMap::default()),
            shared_proofs,
            exceptions: exception_effects,
            assigned_locals,
            joined_number_arms: HashSet::default(),
            proofs: Mutex::new(proof_engine),
            reference_requirements,
            call_graph,
            local_presence,
            index_text,
            field_facts,
            integer_ranges,
            bitwise_demands,
            negative_zero,
            storage,
            array_extents,
            array_loops,
            grid_rows,
            array_layout,
            family_prefixes,
            parameter_minima,
            int64_array_operands: array_families.int64_operands(),
            ascii_strings,
            array_mutation,
            byte_words: std::sync::OnceLock::new(),
            expr_types: SemanticTypes::default(),
            place_facts: PlaceFacts::default(),
            store_facts: StoreFacts::default(),
            settled: std::sync::OnceLock::new(),
            #[cfg(feature = "type-audit")]
            type_audit: audit.clone(),
        };
        // Why here: whether a read is inside its array takes the ranges and extents, and those
        // read the first answer.
        if facts.array_mutation.stores_unproven_read()
            && let Some(settled) = facts.array_mutation.without_unproven_reads(
                program,
                // Why not `present_values`: a missing element is an `undefined`, and a test for that
                // one leaves the walk with a possible `null`.
                &refine::stored_values(facts.index.answers())
                    .never_absent_values()
                    .0,
                &facts.element_presence(program.arrays_may_shrink),
            )
        {
            facts.array_layout.settle_unproven_reads(&settled);
            facts.array_mutation = Arc::new(settled);
        }
        // Built last, from the finished facts it reads: the presence refinements, the loop
        // and density facts, the opaque witnesses and the numeric
        // carriers. It walks the program once; admission and the emitter then read it
        // instead of recomputing the refinements they share.
        (
            facts.expr_types,
            facts.place_facts,
            facts.joined_number_arms,
        ) = facts.tables(&HashMap::default());
        facts.store_facts = StoreFacts::build(program, &facts.expr_types, &facts.place_facts);
        Ok((facts, async_answer))
    }
}

/// The proof engine and what the shared proofs feed: exception effects and field facts.
fn proof_side<'p>(
    index: &typeudon_hir::flow::Index<'p>,
    integer_ranges: &Arc<integer_ranges::Analysis>,
    array_extents: &Arc<array_extents::Analysis>,
    array_mutation: &Arc<array_mutation::Analysis>,
    budget: &typeudon_hir::budget::CompilationBudget,
) -> (
    proof::Engine<'p>,
    HashMap<FunctionId, proof::Analysis>,
    Result<exception_flow::Analysis>,
    proof::FieldFacts,
) {
    let program = index.program();
    let mut proof_engine = proof::Engine::with_index(index, Arc::clone(integer_ranges));
    let baseline = proof::analyze_program_with_engine(&mut proof_engine);
    let shared_proofs = baseline.functions;
    let (exception_effects, field_facts) = parallel::join(
        || exception_flow::analyze(program, &shared_proofs, integer_ranges, budget),
        || {
            proof::analyze_fields(
                index,
                array_extents,
                &shared_proofs,
                &baseline.calls,
                array_mutation,
            )
        },
    );
    (proof_engine, shared_proofs, exception_effects, field_facts)
}

/// The whole-program escape answer and the async answer.
type EscapeAnswers = (analysis::escape::Escape, Option<analysis::escape::Escape>);

/// Run the consumers' configurations from one plan over this generation of HIR.
fn escape_answers(
    program: &Program,
    async_inputs: Option<&async_budget_safety::Inputs>,
) -> EscapeAnswers {
    use analysis::escape::{EscapePlan, WholeProgram};
    let whole = WholeProgram::of(program);
    let mut configs = vec![whole.config()];
    configs.extend(async_inputs.map(|inputs| inputs.config()));
    let mut answers = EscapePlan::new(program).analyze_many(&configs).into_iter();
    (answers.next().unwrap(), answers.next())
}

/// What `array_side` answers: loops, completion, the presence check, owned presence, the grid
/// rows with the density selection, and the local presence refinements.
type ArraySide = (
    array_loops::Analysis,
    Result<()>,
    (grid_rows::Analysis, array_layout::Analysis),
    refine::Analysis,
    analysis::canonical_index_text::Analysis,
);

/// The array analyses in the order each reads the one before, with the presence facts they share.
#[allow(clippy::too_many_arguments)]
fn array_side<'e>(
    program: &Program,
    index: &typeudon_hir::flow::Index<'_>,
    call_graph: &call_graph::Analysis,
    array_mutation: &Arc<array_mutation::Analysis>,
    array_extents: &Arc<array_extents::Analysis>,
    integer_ranges: &Arc<integer_ranges::Analysis>,
    tracked_shapes: &HashSet<ShapeId>,
    suspending: &HashSet<FunctionId>,
    diagnostics: &Diagnostics,
    escapes: &(dyn Fn() -> &'e EscapeAnswers + Sync),
    allow_result_contracts: bool,
) -> ArraySide {
    let array_loops = array_loops::analyze(program, integer_ranges);
    // Why before the density selection: a stored local or module
    // value that no path leaves absent is not a hole source.
    let local_presence = refine::analyze_with_object_owners(index, &escapes().0);
    let present_reads = local_presence.defined_reads();
    let index_text =
        analysis::canonical_index_text::analyze(index, integer_ranges, &local_presence);
    let layout_bodies = call_graph.retained_with_initialisers();
    let array_layout = array_layout::analyze_with_index(
        index,
        &array_layout::Inputs {
            extents: array_extents,
            ranges: integer_ranges,
            calls: call_graph,
            loops: &array_loops,
            mutations: array_mutation,
            fixed_objects: tracked_shapes,
            present_reads: &present_reads,
            index_text: &index_text,
            diagnostics,
            allow_result_contracts,
            // The shared retained-body reachability includes every authored behaviour method and
            // its callees beside actual runtime field/persistent initializer roots.
            live: Some(&|function| layout_bodies.contains(&function)),
        },
    );
    // Why after the density selection: a read of a scalar array inside a
    // counted loop is present where the array has no hole, which the
    // selection decides.
    let checked = analysis::exceptions::check(
        program,
        analysis::exceptions::ArrayPresence {
            index,
            object_owners: &escapes().0,
            loops: &array_loops,
            suspending,
            hole_free: array_layout.hole_free_locals(),
            unproven_reads: array_mutation.stores_unproven_read(),
            ranges: Some(integer_ranges),
        },
    );
    let grid_rows = grid_rows::analyze(
        program,
        array_layout.sparse_allocations(),
        &escapes().0,
        array_extents,
    );
    (
        array_loops,
        checked,
        (grid_rows, array_layout),
        local_presence,
        index_text,
    )
}
