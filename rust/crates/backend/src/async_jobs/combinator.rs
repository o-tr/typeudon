//! `await Promise.all([...])` and `await Promise.race([...])` over direct calls of project async
//! functions, as an expression statement.
//!
//! ECMAScript starts every element in order, registers a reaction on each element's Promise, and
//! settles the combinator's Promise from inside a reaction, so the awaiting function resumes one
//! job after the reaction that settled it, which itself runs one job after its element settled.
//! The same two hops are made here: an element's completion queues a join node (the reaction)
//! instead of the parent, and the join node queues the parent when it is the one that settles the
//! combinator. An element that has already completed when the array is built queues its join node
//! after every element has been started, in element order, as `Promise.all` registers its
//! reactions only after the array literal is evaluated.
use super::*;
use crate::async_await::{
    AsyncProjectCall, combinator_element_kind, combinator_results, direct_async_project_call,
    discarded_combinator_type,
};
use typeudon_externs::KnownExtern;

use crate::promise_cell::{PACKET_CELL, PENDING_CELL, REJECTED_CELL, TAG_CELL, VALUE_CELL};

/// The cell of a join node that holds the shared state of its combinator.
const JOIN_STATE: usize = 4;
/// The shared state is the number of elements still to fulfill and whether the combinator has
/// settled.
const STATE_REMAINING: usize = 0;
const STATE_SETTLED: usize = 1;
/// The join nodes of a `Promise.all` whose results are collected, one cell each in element order.
/// Every join node holds its element's value, and the last to fulfill hands the state to the
/// awaiting parent, which reads the values from the nodes.
const STATE_JOINS: usize = 2;
/// Of a combinator over an array value, the array of results of a `Promise.all`, in the place of
/// the join nodes, and in each join node the element's cell and its index.
const STATE_RESULTS: usize = 2;
const JOIN_SOURCE: usize = 2;
const JOIN_INDEX: usize = 3;

impl Emitter<'_> {
    /// An object that is held only while the combinator starts its elements. With a slice budget a
    /// job's snapshot holds every slot of the frames its yield can reach, and a later resumption of
    /// a loser element would restore these slots after the combinator is long gone, leaving the
    /// join nodes reachable; no resumption needs them, as the elements start without yielding.
    ///
    /// A recursive element or operand starts a new activation of the function that holds these
    /// slots, so they are saved with the frame around that call, as the recursion needs; the join nodes of the
    /// elements started so far must survive it, so the whole combinator takes this form. A loser
    /// resumed later then restores them, which keeps its join nodes alive until it finishes.
    fn transient_object_slot(&mut self, recursive: bool) -> SlotId {
        let slot = self.object_slot();
        if !recursive {
            self.slots.stack_scratch.insert(slot);
        }
        slot
    }

    fn reenters(&self, calls: &[AsyncProjectCall<'_>]) -> bool {
        // Why the enclosing functions too: an operand can call one of them again.
        calls
            .iter()
            .map(|&(_, function, _, _)| function)
            .chain(self.call.calls.iter().copied())
            .any(|function| self.call_may_start_again(function))
    }

    pub(super) fn suspend_combinator(
        &mut self,
        race: bool,
        results: bool,
        elements: &[Expr],
        density: ArrayDensity,
    ) -> Result<Value> {
        let name = if race { "race" } else { "all" };
        let calls = self.combinator_calls(name, elements)?;
        let types = combinator_results(self.program, name, &calls, results, false)?;
        let recursive = self.reenters(&calls);
        if !self.mode.outlined {
            let (winner, values) = self.run_combinator_inline(&calls)?;
            if results && !race {
                let kind =
                    combinator_element_kind(values.first().context("empty Promise.all")?.ty)?;
                return self.array_of_values(kind, &values, density);
            }
            return Ok(match discarded_combinator_type(results) {
                Some(ty) => Value::absent(ty),
                None => winner.map_or_else(|| Value::absent(ValueType::UNDEFINED), after_wait),
            });
        }
        let parent = *self.call.calls.last().context("await outside function")?;
        debug_assert!(
            self.facts.suspending_functions.contains(&parent),
            "an await lies in an async function, which analysis lists as suspending"
        );
        let atomic_start = self.label();
        self.mark(&atomic_start);
        self.prepare_async_jobs();
        let join_handler = self.async_jobs.as_ref().unwrap().handlers.len();
        self.async_jobs
            .as_mut()
            .unwrap()
            .handlers
            .push(PendingHandler {
                join_element: Some(JoinElement {
                    race,
                    results,
                    cell: false,
                    collected: None,
                    held: None,
                }),
                ..Default::default()
            });
        let join_tag = self
            .int32_literal(
                i32::try_from(join_handler)
                    .context("too many items for an Int32 count or index")?,
            )
            .0;
        let jobs = self.async_jobs.as_ref().unwrap();
        let queue = jobs.queue;
        let current = jobs.current;
        let waiting = jobs.waiting.expect("child-await state");
        let mut indices = HashMap::default();
        let state = self.transient_object_slot(recursive);
        let collects = results && !race;
        let size = self
            .int32_literal(
                i32::try_from(STATE_JOINS + if collects { calls.len() } else { 0 })
                    .context("too many items for an Int32 count or index")?,
            )
            .0;
        self.abi_extern(KnownExtern::ObjectCtor.signature(), &[size], state);
        let count = self
            .int32_literal(
                i32::try_from(calls.len()).context("too many items for an Int32 count or index")?,
            )
            .0;
        self.store_frame_slot(&mut indices, state, STATE_REMAINING, count)?;
        self.store_frame_slot(&mut indices, state, STATE_SETTLED, queue.falsity)?;
        let cursor = self.transient_object_slot(recursive);
        self.copy(queue.empty, cursor);
        let mut joins = Vec::new();
        let mut observes_rejection = false;
        for (target, function, receiver, arguments) in calls {
            observes_rejection |= self.facts.exceptions.escapes(function);
            let (join, immediate) = self.start_combinator_element(
                target,
                receiver,
                arguments,
                (state, join_tag, cursor, false, recursive),
                &joins,
                &mut indices,
            )?;
            if collects {
                self.store_frame_slot(&mut indices, state, STATE_JOINS + joins.len(), join)?;
            }
            joins.push((join, immediate));
        }
        let join_slots: Vec<SlotId> = joins.iter().map(|(join, _)| *join).collect();
        for (join, immediate) in joins {
            self.queue_completed_join(queue, join, immediate)?;
            self.copy(queue.empty, join);
        }
        self.copy(queue.empty, state);
        self.copy(queue.empty, cursor);
        // Only a join node resumes the parent, whatever the elements did.
        self.copy(queue.truth, waiting);
        let resume = self.label();
        let address = self.address_slot();
        self.buffer.relocations.push(instruction::LabelAddress {
            slot: address,
            label: resume,
        });
        let save = self.async_save_label(parent);
        self.store_frame_slot(&mut indices, current, JOB_RESUME_ADDRESS, address)?;
        if let Some(budget) = self.async_jobs.as_ref().unwrap().budget {
            self.copy(queue.truth, budget.awaiting);
            self.store_frame_slot(&mut indices, current, JOB_AWAITED_AT_SUSPEND, queue.truth)?;
        }
        self.buffer.code.push(Instruction::Jump(save));
        let atomic_end = self.label();
        self.mark(&atomic_end);
        self.call.atomic_regions.push((atomic_start, atomic_end));
        self.mark(&resume);
        // The parent's slots are restored from a save made while a yielded element was running, so
        // the state and the join nodes come back past the clears above.
        for slot in join_slots.iter().chain([&state, &cursor]) {
            self.copy(queue.empty, *slot);
        }
        if collects {
            self.load_child_outcome(
                current,
                observes_rejection,
                Value::absent(ValueType::UNDEFINED),
                &mut indices,
            )?;
            return self.collect_combinator_results(
                current,
                types[0],
                types.len(),
                density,
                &mut indices,
            );
        }
        let result = match discarded_combinator_type(results) {
            Some(ty) => Value::absent(ty),
            None => self.allocate(types[0]),
        };
        self.load_child_outcome(current, observes_rejection, result, &mut indices)?;
        Ok(result)
    }

    /// The direct calls of project async functions that a combinator waits for.
    fn combinator_calls<'e>(
        &mut self,
        name: &str,
        elements: &'e [Expr],
    ) -> Result<Vec<AsyncProjectCall<'e>>> {
        let mut calls = Vec::new();
        for element in elements {
            let Some(call) = direct_async_project_call(self.program, element) else {
                return Err(crate::refusals::reject(
                    crate::refusals::RuleId::PromiseNameIsNotSupportedOverAnything,
                    format_args!(
                        "Promise.{name} is not supported over anything but direct calls of project async functions"
                    ),
                ));
            };
            calls.push(call);
        }
        Ok(calls)
    }

    /// Not emitted as a job: the elements run in order, as the awaited call of a child does.
    /// Returns the first element's value and every element's value.
    fn run_combinator_inline(
        &mut self,
        calls: &[AsyncProjectCall<'_>],
    ) -> Result<(Option<Value>, Vec<Value>)> {
        let mut winner = None;
        let mut values = Vec::new();
        for &(target, function, receiver, arguments) in calls {
            self.mode.allowed_async_call = Some(function);
            let value = self.call(target, receiver, arguments);
            self.mode.allowed_async_call = None;
            let value = value?;
            values.extend(value);
            winner = winner.or(value);
        }
        Ok((winner, values))
    }

    /// `Promise.all(held)` or `Promise.race(held)` over an array of Promise cells: a cell that
    /// join nodes, one per element of the array as it is now, settle. Each node is a waiter of its
    /// element's cell, or is queued here when that cell is settled, so the reactions run in the
    /// order that ECMAScript registers them in.
    pub(crate) fn start_held_combinator(
        &mut self,
        race: bool,
        results: bool,
        held: ValueType,
        array: &Expr,
        density: ArrayDensity,
    ) -> Result<Value> {
        let name = if race { "race" } else { "all" };
        let array = self.expression(array)?;
        let length = match array.ty.payload {
            Some(PayloadKind::Array(ArrayElementKind::Promise)) if !array.ty.nullable() => {
                self.dense_array_length(array)?
            }
            _ => None,
        };
        let Some(length) = length else {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::PromiseNameIsNotSupportedOverAnArray,
                format_args!(
                    "Promise.{name} is not supported over an array value that is not an array of Promises without holes"
                ),
            ));
        };
        if !self.mode.outlined {
            // The contract pass only needs the Promise's type.
            return self.settled_promise(false, &[]);
        }
        let collected = match held.payload {
            Some(PayloadKind::Array(kind)) if results && !race => Some(kind),
            _ => None,
        };
        let atomic_start = self.label();
        self.mark(&atomic_start);
        self.prepare_async_jobs();
        let join_handler = self.async_jobs.as_ref().unwrap().handlers.len();
        self.async_jobs
            .as_mut()
            .unwrap()
            .handlers
            .push(PendingHandler {
                join_element: Some(JoinElement {
                    race,
                    results: results && race,
                    cell: true,
                    collected: None,
                    held: Some(HeldElement {
                        collected: collected.map(|kind| (kind, density)),
                    }),
                }),
                ..Default::default()
            });
        let join_tag = self
            .int32_literal(
                i32::try_from(join_handler)
                    .context("too many items for an Int32 count or index")?,
            )
            .0;
        let queue = self.async_jobs.as_ref().unwrap().queue;
        let budget = self.async_jobs.as_ref().unwrap().budget;
        let mut indices = HashMap::default();
        let state = self.object_slot();
        let size = self.int32_literal(3).0;
        self.abi_extern(KnownExtern::ObjectCtor.signature(), &[size], state);
        self.store_frame_slot(&mut indices, state, STATE_REMAINING, length.0)?;
        self.store_frame_slot(&mut indices, state, STATE_SETTLED, queue.falsity)?;
        let values = match collected {
            Some(kind) => {
                let values = self.unfilled_array(kind, length, density)?;
                self.store_frame_slot(&mut indices, state, STATE_RESULTS, values.slot())?;
                Some(values)
            }
            None => None,
        };
        let cell = self.allocate(ValueType::builtin(BuiltinKind::Promise));
        let size = self.int32_literal(crate::promise_cell::CELLS);
        self.abi_extern(KnownExtern::ObjectCtor.signature(), &[size.0], cell.slot());
        self.store_frame_slot(&mut indices, cell.slot(), REJECTED_CELL, queue.falsity)?;
        self.store_frame_slot(&mut indices, cell.slot(), PENDING_CELL, queue.truth)?;
        // An `all` over no element has fulfilled already; a `race` over none never settles.
        let done = self.label();
        if !race {
            let some = self.label();
            let none = self.temporary(ScalarKind::Boolean).slot;
            self.abi_extern(
                KnownExtern::IntEq.signature(),
                &[length.0, queue.zero],
                none,
            );
            self.push(none);
            self.buffer.code.push(Instruction::JumpIfFalse(some));
            self.store_frame_slot(&mut indices, cell.slot(), PENDING_CELL, queue.falsity)?;
            let value = values.unwrap_or_else(|| Value::absent(ValueType::UNDEFINED));
            let tag = self.tag(value);
            self.store_frame_slot(&mut indices, cell.slot(), TAG_CELL, tag)?;
            if let Some(payload) = value.payload {
                self.store_frame_slot(&mut indices, cell.slot(), VALUE_CELL, payload)?;
            }
            self.buffer.code.push(Instruction::Jump(done));
            self.mark(&some);
        }
        let index = self.int32_temporary();
        self.copy(queue.zero, index.0);
        let top = self.label();
        let body = self.label();
        self.mark(&top);
        let last = self.temporary(ScalarKind::Boolean).slot;
        self.abi_extern(KnownExtern::IntEq.signature(), &[index.0, length.0], last);
        self.push(last);
        self.buffer.code.push(Instruction::JumpIfFalse(body));
        self.buffer.code.push(Instruction::Jump(done));
        self.mark(&body);
        let source = self.dense_array_element(array, index)?.slot();
        let join = self.object_slot();
        let size = self.int32_literal(13).0;
        self.new_job_node(queue, size, join);
        self.store_frame_slot(&mut indices, join, NODE_TAG, join_tag)?;
        self.store_frame_slot(&mut indices, join, JOIN_STATE, state)?;
        self.store_frame_slot(&mut indices, join, JOIN_SOURCE, source)?;
        self.store_frame_slot(&mut indices, join, JOIN_INDEX, index.0)?;
        self.store_frame_slot(&mut indices, join, JOB_PARENT, cell.slot())?;
        self.store_frame_slot(&mut indices, join, JOB_FAILED, queue.falsity)?;
        if budget.is_some() {
            self.store_frame_slot(&mut indices, join, JOB_AWAITED_AT_SUSPEND, queue.falsity)?;
        }
        let boxed = self.boxed_slot();
        let pending = self.temporary(ScalarKind::Boolean).slot;
        self.load_frame_slot(&mut indices, source, boxed, PENDING_CELL, pending)?;
        let settled = self.label();
        let next = self.label();
        self.push(pending);
        self.buffer.code.push(Instruction::JumpIfFalse(settled));
        self.append_waiter(source, join, true, &mut indices)?;
        self.buffer.code.push(Instruction::Jump(next));
        self.mark(&settled);
        self.observe_cell(source)?;
        self.copy(join, queue.node);
        let first = self.label();
        let queued = self.label();
        self.enqueue_async_job(queue, first, queued)?;
        self.mark(&next);
        self.abi_extern(
            KnownExtern::IntAdd.signature(),
            &[index.0, queue.one],
            index.0,
        );
        self.buffer.code.push(Instruction::Jump(top));
        self.mark(&done);
        for slot in [state, join, source, queue.node] {
            self.copy(queue.empty, slot);
        }
        let atomic_end = self.label();
        self.mark(&atomic_end);
        self.call.atomic_regions.push((atomic_start, atomic_end));
        Ok(cell)
    }

    /// `Promise.race([...])` or `Promise.all([...])` whose Promise is stored, passed or returned:
    /// the elements start here, in order, and the Promise is a cell that the first element to settle
    /// (the last to fulfill, for `all`) settles from its join node, which then queues the jobs that
    /// wait for the cell. The cell holds the winner's value of a `race` and no value for `all`.
    pub(super) fn start_combinator_promise(
        &mut self,
        race: bool,
        results: bool,
        elements: &[Expr],
        density: ArrayDensity,
    ) -> Result<Value> {
        let name = if race { "race" } else { "all" };
        let calls = self.combinator_calls(name, elements)?;
        // Only the winner of a `race` that is used moves to the cell; an `all` carries no value.
        let types = combinator_results(self.program, name, &calls, race && results, true)?;
        let recursive = self.reenters(&calls);
        if !self.mode.outlined {
            // The contract pass only needs the elements' effects and the Promise's type.
            let (winner, _) = self.run_combinator_inline(&calls)?;
            let value = winner
                .filter(|_| race && results)
                .unwrap_or_else(|| Value::absent(ValueType::UNDEFINED));
            return self.settled_promise(false, &[value]);
        }
        let atomic_start = self.label();
        self.mark(&atomic_start);
        self.prepare_async_jobs();
        let join_handler = self.async_jobs.as_ref().unwrap().handlers.len();
        self.async_jobs
            .as_mut()
            .unwrap()
            .handlers
            .push(PendingHandler {
                join_element: Some(JoinElement {
                    race,
                    results: race && results,
                    cell: true,
                    collected: None,
                    held: None,
                }),
                ..Default::default()
            });
        let join_tag = self
            .int32_literal(
                i32::try_from(join_handler)
                    .context("too many items for an Int32 count or index")?,
            )
            .0;
        let queue = self.async_jobs.as_ref().unwrap().queue;
        let mut indices = HashMap::default();
        let state = self.transient_object_slot(recursive);
        // The join nodes of an `all` whose value is read are kept for the node that settles the cell
        // to build the array from.
        let collects = !race && results;
        let size = self
            .int32_literal(
                i32::try_from(STATE_JOINS + if collects { calls.len() } else { 0 })
                    .context("too many items for an Int32 count or index")?,
            )
            .0;
        self.abi_extern(KnownExtern::ObjectCtor.signature(), &[size], state);
        let count = self
            .int32_literal(
                i32::try_from(calls.len()).context("too many items for an Int32 count or index")?,
            )
            .0;
        self.store_frame_slot(&mut indices, state, STATE_REMAINING, count)?;
        self.store_frame_slot(&mut indices, state, STATE_SETTLED, queue.falsity)?;
        let cursor = self.transient_object_slot(recursive);
        let mut joins = Vec::new();
        for (target, _, receiver, arguments) in calls {
            let (join, immediate) = self.start_combinator_element(
                target,
                receiver,
                arguments,
                (state, join_tag, cursor, true, recursive),
                &joins,
                &mut indices,
            )?;
            if collects {
                self.store_frame_slot(&mut indices, state, STATE_JOINS + joins.len(), join)?;
            }
            joins.push((join, immediate));
        }
        // The winner's tag moves to the cell as the element wrote it, so only a plain scalar, whose
        // tag every writer stores, is carried; a Promise with no value carries the undefined tag.
        if !(race && results && types[0] != ValueType::UNDEFINED)
            && let Some(join) =
                &mut self.async_jobs.as_mut().unwrap().handlers[join_handler].join_element
        {
            join.results = false;
            // Elements of different or no result type have no one array to read: the cell carries no
            // value, and an await that reads one is refused where it is checked.
            if collects
                && types.iter().all(|ty| *ty == types[0])
                && combinator_element_kind(types[0]).is_ok()
            {
                join.collected = Some((types[0], types.len(), density));
            }
        }
        let cell = self.allocate(ValueType::builtin(BuiltinKind::Promise));
        let length = self.int32_literal(crate::promise_cell::CELLS);
        self.abi_extern(
            KnownExtern::ObjectCtor.signature(),
            &[length.0],
            cell.slot(),
        );
        self.store_frame_slot(&mut indices, cell.slot(), REJECTED_CELL, queue.falsity)?;
        self.store_frame_slot(&mut indices, cell.slot(), PENDING_CELL, queue.truth)?;
        for (join, immediate) in joins {
            // No job runs before this returns, so a join node that was queued already finds its cell.
            self.store_frame_slot(&mut indices, join, JOB_PARENT, cell.slot())?;
            self.queue_completed_join(queue, join, immediate)?;
            self.copy(queue.empty, join);
        }
        self.copy(queue.empty, state);
        self.copy(queue.empty, cursor);
        self.copy(queue.empty, queue.node);
        let atomic_end = self.label();
        self.mark(&atomic_end);
        self.call.atomic_regions.push((atomic_start, atomic_end));
        Ok(cell)
    }

    /// The array of the values of a `Promise.all`, read from the join nodes that the last element
    /// to fulfill handed to the resumed parent through its result cell.
    fn collect_combinator_results(
        &mut self,
        current: SlotId,
        ty: ValueType,
        count: usize,
        density: ArrayDensity,
        indices: &mut HashMap<usize, SlotId>,
    ) -> Result<Value> {
        let queue = self.async_jobs.as_ref().unwrap().queue;
        let boxed = self.boxed_slot();
        let state = self.object_slot();
        self.load_frame_slot(indices, current, boxed, JOB_RESULT_PAYLOAD, state)?;
        self.store_frame_slot(indices, current, JOB_RESULT_PAYLOAD, queue.empty)?;
        let join = self.object_slot();
        let mut values = Vec::new();
        for index in 0..count {
            self.load_frame_slot(indices, state, boxed, STATE_JOINS + index, join)?;
            let value = self.allocate(ty);
            self.load_child_outcome(join, false, value, indices)?;
            values.push(value);
        }
        self.copy(queue.empty, join);
        self.copy(queue.empty, state);
        self.array_of_values(combinator_element_kind(ty)?, &values, density)
    }

    /// Starts one element: runs the call up to its first wait, and gives it a join node as its
    /// parent. Returns the join node and a flag that says the element had already completed, so
    /// the caller queues the node once every element has started.
    fn start_combinator_element(
        &mut self,
        target: CallTarget,
        receiver: Option<&Expr>,
        arguments: &[Expr],
        (state, join_tag, cursor, parent_is_cell, recursive): (SlotId, SlotId, SlotId, bool, bool),
        started: &[(SlotId, SlotId)],
        indices: &mut HashMap<usize, SlotId>,
    ) -> Result<(SlotId, SlotId)> {
        let CallTarget::Project { function, .. } = target else {
            unreachable!("elements are project calls")
        };
        let observes_rejection = self.facts.exceptions.escapes(function);
        // An operand that throws after an earlier element started leaves that element running with
        // a join node as its parent, and ECMAScript has no combinator then: the join must not
        // resume the parent, which handles the exception instead, and only reports the element's
        // rejection, which nothing else reads.
        let abandoned = self.label();
        let done = self.label();
        if !started.is_empty() {
            self.control.handlers.push(self.destination(abandoned));
        }
        let receiver_value = self.call_receiver(target, receiver, arguments);
        let argument_values = receiver_value.and_then(|receiver| {
            self.arguments(arguments)
                .map(|arguments| (receiver, arguments))
        });
        if !started.is_empty() {
            self.control.handlers.pop();
            self.buffer.code.push(Instruction::Jump(done));
            self.mark(&abandoned);
            let truth = self.async_jobs.as_ref().unwrap().queue.truth;
            self.store_frame_slot(indices, state, STATE_SETTLED, truth)?;
            let queue = self.async_jobs.as_ref().unwrap().queue;
            // No join node of a combinator that waits runs with nothing left to wait for.
            self.store_frame_slot(indices, state, STATE_REMAINING, queue.zero)?;
            for &(join, immediate) in started {
                self.queue_completed_join(queue, join, immediate)?;
                self.copy(queue.empty, join);
            }
            for slot in [state, cursor] {
                self.copy(queue.empty, slot);
            }
            self.raise()?;
            self.mark(&done);
        }
        let (receiver_value, argument_values) = argument_values?;
        let jobs = self.async_jobs.as_ref().unwrap();
        let queue = jobs.queue;
        let current = jobs.current;
        let pending = jobs.pending;
        let waiting = jobs.waiting.expect("child-await state");
        let child_suspends = self.facts.suspending_functions.contains(&function);
        let handler_index = jobs.handlers.len();
        let id =
            i32::try_from(handler_index).context("too many items for an Int32 count or index")?;
        self.async_jobs
            .as_mut()
            .unwrap()
            .handlers
            .push(PendingHandler {
                result: ValueType::UNDEFINED,
                suspending: child_suspends.then_some(function),
                resume_parent: true,
                ..Default::default()
            });
        let join = self.transient_object_slot(recursive);
        let size = self.int32_literal(13).0;
        self.new_job_node(queue, size, join);
        self.store_frame_slot(indices, join, NODE_TAG, join_tag)?;
        // A cell is the join node's parent once the combinator has started every element.
        if !parent_is_cell {
            self.store_frame_slot(indices, join, JOB_PARENT, current)?;
        }
        self.store_frame_slot(indices, join, JOIN_STATE, state)?;
        self.store_frame_slot(indices, join, JOB_FAILED, queue.falsity)?;
        let budget = self.async_jobs.as_ref().unwrap().budget;
        if budget.is_some() {
            self.store_frame_slot(indices, join, JOB_AWAITED_AT_SUSPEND, queue.falsity)?;
        }
        let node = self.transient_object_slot(recursive);
        let size = self.int32_literal(13).0;
        self.new_job_node(queue, size, node);
        self.store_frame_slot(indices, node, JOB_PARENT, join)?;
        if budget.is_some() {
            self.store_frame_slot(indices, node, JOB_AWAITED_AT_SUSPEND, queue.falsity)?;
        }
        let previous_in_head = if let Some(budget) = budget {
            let saved = self.temporary(ScalarKind::Boolean).slot;
            self.copy(budget.in_head_slice, saved);
            let at_head = self.temporary(ScalarKind::Boolean).slot;
            self.abi_extern(
                KnownExtern::ReferenceEquals.signature(),
                &[current, queue.head],
                at_head,
            );
            let keep = self.label();
            self.push(at_head);
            self.buffer.code.push(Instruction::JumpIfFalse(keep));
            self.copy(queue.truth, budget.in_head_slice);
            self.mark(&keep);
            Some((saved, budget.in_head_slice))
        } else {
            None
        };
        let previous = self.transient_object_slot(recursive);
        let previous_pending = self.temporary(ScalarKind::Boolean).slot;
        let previous_waiting = self.temporary(ScalarKind::Boolean).slot;
        self.copy(current, previous);
        self.copy(pending, previous_pending);
        self.copy(waiting, previous_waiting);
        self.copy(node, current);
        self.copy(queue.falsity, pending);
        self.copy(queue.falsity, waiting);
        let (value, failed, packet) = self.observed_evaluated_call(
            target,
            receiver_value,
            argument_values,
            observes_rejection,
            observes_rejection,
        )?;
        let value = value.unwrap_or_else(|| Value::absent(ValueType::UNDEFINED));
        self.async_jobs.as_mut().unwrap().handlers[handler_index].result = value.ty;
        let child_pending = self.temporary(ScalarKind::Boolean).slot;
        let child_waiting = self.temporary(ScalarKind::Boolean).slot;
        self.copy(pending, child_pending);
        self.copy(waiting, child_waiting);
        self.copy(previous, current);
        self.copy(queue.empty, previous);
        self.copy(previous_pending, pending);
        self.copy(previous_waiting, waiting);
        if let Some((saved, flag)) = previous_in_head {
            self.copy(saved, flag);
        }
        let immediate = self.temporary(ScalarKind::Boolean).slot;
        let completed = self.label();
        let suspended = self.label();
        let finished = self.label();
        self.push(child_pending);
        self.buffer.code.push(Instruction::JumpIfFalse(completed));
        self.buffer.code.push(Instruction::Jump(suspended));
        self.mark(&completed);
        self.copy(queue.truth, immediate);
        self.store_immediate_child_result(join, failed, packet, value, indices)?;
        self.buffer.code.push(Instruction::Jump(finished));
        self.mark(&suspended);
        self.copy(queue.falsity, immediate);
        let tag = self.int32_literal(deferred_tag(id)?).0;
        self.store_frame_slot(indices, node, NODE_TAG, tag)?;
        let first = self.label();
        let enqueued = self.label();
        self.push(child_waiting);
        self.buffer.code.push(Instruction::JumpIfFalse(first));
        self.buffer.code.push(Instruction::Jump(enqueued));
        self.mark(&first);
        self.copy(node, queue.node);
        if budget.is_some() {
            self.place_awaited_child(current, queue, enqueued, Some(cursor), indices)?;
        }
        let again = self.label();
        self.enqueue_async_job(queue, again, enqueued)?;
        self.retarget_prefix_scan_for_child(current, node, indices)?;
        self.mark(&finished);
        self.copy(queue.empty, node);
        Ok((join, immediate))
    }

    /// Queues the join node of an element that had completed when it was started.
    fn queue_completed_join(
        &mut self,
        queue: QueueCells,
        join: SlotId,
        immediate: SlotId,
    ) -> Result<()> {
        let skip = self.label();
        self.push(immediate);
        self.buffer.code.push(Instruction::JumpIfFalse(skip));
        // Why not `note_prefix_scan_enqueue`: a join node queued while a callee that awaits the
        // combinator is started from an entry moved the scan boundary onto it and delayed the
        // chains queued before it by a job.
        self.copy(join, queue.node);
        let first = self.label();
        let done = self.label();
        self.enqueue_async_job(queue, first, done)?;
        self.mark(&skip);
        Ok(())
    }

    /// The reaction of a combinator element: the first one to reject, or to fulfill when no other
    /// is awaited for, settles the combinator and queues its awaiting parent, or settles the Promise
    /// cell that is its parent and queues the jobs that wait for the cell.
    pub(super) fn emit_join_element(
        &mut self,
        jobs: &AsyncJobs,
        join: JoinElement,
        boxed: SlotId,
        end: LabelId,
    ) -> Result<()> {
        let JoinElement {
            race,
            results,
            cell: settles_cell,
            collected,
            held,
        } = join;
        let queue = jobs.queue;
        let mut indices = HashMap::default();
        let state = self.object_slot();
        let parent = self.object_slot();
        self.load_frame_slot(&mut indices, queue.head, boxed, JOIN_STATE, state)?;
        self.load_frame_slot(&mut indices, queue.head, boxed, JOB_PARENT, parent)?;
        if held.is_some() {
            // The element's cell is settled; the node takes its outcome as a child leaves it.
            let source = self.object_slot();
            self.load_frame_slot(&mut indices, queue.head, boxed, JOIN_SOURCE, source)?;
            let moved = self.boxed_slot();
            for (from, to) in [
                (REJECTED_CELL, JOB_FAILED),
                (PACKET_CELL, JOB_PACKET),
                (VALUE_CELL, JOB_RESULT_PAYLOAD),
                (TAG_CELL, JOB_RESULT_TAG),
            ] {
                self.load_frame_slot(&mut indices, source, boxed, from, moved)?;
                self.store_frame_slot(&mut indices, queue.head, to, moved)?;
            }
            self.copy(queue.empty, moved);
            self.copy(queue.empty, source);
        }
        let settled = self.temporary(ScalarKind::Boolean).slot;
        self.load_frame_slot(&mut indices, state, boxed, STATE_SETTLED, settled)?;
        let release = self.label();
        let open = self.label();
        self.push(settled);
        self.buffer.code.push(Instruction::JumpIfFalse(open));
        // An abandoned combinator's element rejects like any Promise that nothing reads.
        let remaining = self.int32_temporary().0;
        self.load_frame_slot(&mut indices, state, boxed, STATE_REMAINING, remaining)?;
        let abandoned = self.temporary(ScalarKind::Boolean).slot;
        self.abi_extern(
            KnownExtern::IntEq.signature(),
            &[remaining, queue.zero],
            abandoned,
        );
        self.push(abandoned);
        self.buffer.code.push(Instruction::JumpIfFalse(release));
        let rejected = self.temporary(ScalarKind::Boolean).slot;
        self.load_frame_slot(&mut indices, queue.head, boxed, JOB_FAILED, rejected)?;
        self.push(rejected);
        self.buffer.code.push(Instruction::JumpIfFalse(release));
        let reason = self.object_slot();
        self.load_frame_slot(&mut indices, queue.head, boxed, JOB_PACKET, reason)?;
        self.track_rejected_packet(reason)?;
        self.copy(queue.empty, reason);
        self.buffer.code.push(Instruction::Jump(release));
        self.mark(&open);
        let failed = self.temporary(ScalarKind::Boolean).slot;
        self.load_frame_slot(&mut indices, queue.head, boxed, JOB_FAILED, failed)?;
        let fulfilled = self.label();
        let settle = self.label();
        self.push(failed);
        self.buffer.code.push(Instruction::JumpIfFalse(fulfilled));
        let packet = self.object_slot();
        self.load_frame_slot(&mut indices, queue.head, boxed, JOB_PACKET, packet)?;
        if settles_cell {
            self.store_frame_slot(&mut indices, parent, REJECTED_CELL, queue.truth)?;
            self.store_frame_slot(&mut indices, parent, PACKET_CELL, packet)?;
        } else {
            self.store_frame_slot(&mut indices, parent, JOB_FAILED, queue.truth)?;
            self.store_frame_slot(&mut indices, parent, JOB_PACKET, packet)?;
        }
        self.copy(queue.empty, packet);
        self.buffer.code.push(Instruction::Jump(settle));
        self.mark(&fulfilled);
        let collected_values = match held {
            Some(HeldElement {
                collected: Some((kind, density)),
            }) => {
                let values = self.allocate(ValueType::array(kind));
                let mut values = values;
                values.array_density = density;
                self.load_frame_slot(&mut indices, state, boxed, STATE_RESULTS, values.slot())?;
                let index = self.int32_temporary();
                self.load_frame_slot(&mut indices, queue.head, boxed, JOIN_INDEX, index.0)?;
                let value = self.allocate(kind.value_type());
                self.load_child_outcome(queue.head, false, value, &mut indices)?;
                self.fill_array_element(values, index, value)?;
                Some(values)
            }
            _ => None,
        };
        if !race {
            let remaining = self.int32_temporary().0;
            self.load_frame_slot(&mut indices, state, boxed, STATE_REMAINING, remaining)?;
            self.abi_extern(
                KnownExtern::IntSub.signature(),
                &[remaining, queue.one],
                remaining,
            );
            self.store_frame_slot(&mut indices, state, STATE_REMAINING, remaining)?;
            let last = self.temporary(ScalarKind::Boolean).slot;
            self.abi_extern(
                KnownExtern::IntEq.signature(),
                &[remaining, queue.zero],
                last,
            );
            let more = self.label();
            self.push(last);
            self.buffer.code.push(Instruction::JumpIfFalse(release));
            self.buffer.code.push(Instruction::Jump(more));
            self.mark(&more);
        }
        if settles_cell {
            self.store_frame_slot(&mut indices, parent, REJECTED_CELL, queue.falsity)?;
            if results {
                // The winner's value moves to the cell.
                let value = self.boxed_slot();
                for (from, to) in [(JOB_RESULT_PAYLOAD, VALUE_CELL), (JOB_RESULT_TAG, TAG_CELL)] {
                    self.load_frame_slot(&mut indices, queue.head, boxed, from, value)?;
                    self.store_frame_slot(&mut indices, parent, to, value)?;
                }
            } else {
                let tag = self.tag(Value::absent(ValueType::UNDEFINED));
                self.store_frame_slot(&mut indices, parent, TAG_CELL, tag)?;
                if let Some(values) = collected_values {
                    self.store_frame_slot(&mut indices, parent, VALUE_CELL, values.slot())?;
                    let present = self.tag(values);
                    self.store_frame_slot(&mut indices, parent, TAG_CELL, present)?;
                } else if let Some((ty, count, density)) = collected {
                    // Every element has fulfilled, so each join node holds its value.
                    let join = self.object_slot();
                    let mut values = Vec::new();
                    for index in 0..count {
                        self.load_frame_slot(
                            &mut indices,
                            state,
                            boxed,
                            STATE_JOINS + index,
                            join,
                        )?;
                        let value = self.allocate(ty);
                        self.load_child_outcome(join, false, value, &mut indices)?;
                        values.push(value);
                    }
                    self.copy(queue.empty, join);
                    let array =
                        self.array_of_values(combinator_element_kind(ty)?, &values, density)?;
                    self.store_frame_slot(&mut indices, parent, VALUE_CELL, array.slot())?;
                    // A waiter that reads the cell as `number[] | undefined` tests the tag.
                    let present = self.tag(array);
                    self.store_frame_slot(&mut indices, parent, TAG_CELL, present)?;
                }
            }
        } else {
            self.store_frame_slot(&mut indices, parent, JOB_FAILED, queue.falsity)?;
            if results && race {
                // The winner's value moves to the parent, which reads it as it does a child's.
                let cell = self.boxed_slot();
                for index in [JOB_RESULT_PAYLOAD, JOB_RESULT_TAG] {
                    self.load_frame_slot(&mut indices, queue.head, boxed, index, cell)?;
                    self.store_frame_slot(&mut indices, parent, index, cell)?;
                }
            } else if results {
                // The values stay in the join nodes, which the state holds, for the parent to collect.
                self.store_frame_slot(&mut indices, parent, JOB_RESULT_PAYLOAD, state)?;
            }
        }
        self.mark(&settle);
        self.store_frame_slot(&mut indices, state, STATE_SETTLED, queue.truth)?;
        if settles_cell {
            self.store_frame_slot(&mut indices, parent, PENDING_CELL, queue.falsity)?;
            // The waiters take the outcome from the cell, whichever way it settled.
            let outcome_failed = self.temporary(ScalarKind::Boolean).slot;
            self.load_frame_slot(&mut indices, parent, boxed, REJECTED_CELL, outcome_failed)?;
            let outcome_tag = self.boxed_slot();
            let outcome_value = self.boxed_slot();
            let outcome_packet = self.boxed_slot();
            self.load_frame_slot(&mut indices, parent, boxed, TAG_CELL, outcome_tag)?;
            self.load_frame_slot(&mut indices, parent, boxed, VALUE_CELL, outcome_value)?;
            self.load_frame_slot(&mut indices, parent, boxed, PACKET_CELL, outcome_packet)?;
            self.queue_cell_waiters(
                jobs.queue,
                parent,
                (
                    outcome_failed,
                    outcome_tag,
                    Some(outcome_value),
                    Some(outcome_packet),
                ),
                boxed,
                &mut indices,
            )?;
            self.track_rejection_if(outcome_failed, parent)?;
            for slot in [outcome_tag, outcome_value, outcome_packet] {
                self.copy(queue.empty, slot);
            }
        } else {
            self.store_frame_slot(&mut indices, parent, NODE_NEXT, queue.empty)?;
            self.copy(parent, queue.node);
            let first = self.label();
            let done = self.label();
            self.enqueue_async_job(queue, first, done)?;
        }
        self.mark(&release);
        self.copy(queue.empty, parent);
        self.copy(queue.empty, state);
        self.buffer.code.push(Instruction::Jump(end));
        Ok(())
    }
}
