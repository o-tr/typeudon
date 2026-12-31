use super::*;
use crate::async_await::{completion_type, require_settled};
use instruction::continuation_queue::{self, QueueCells};
use typeudon_externs::KnownExtern;
use typeudon_hir_passes::lift_promise_handlers::{Feed, feed};

mod cell;
mod combinator;
mod dispatch;
mod shared;
mod snapshot;
pub(crate) mod then;
pub(crate) mod unobserved;

const EVENT: &str = "__typeudon_async_jobs";
// Negative IDs already identify suspended work; reserve the largest positive ID.
const DIRECT_REACTION_ID: i32 = i32::MAX;
// Cells 0 and 1 mean the same in every kind of node. Past them the layout depends on the node
// kind and on the budget and waiting variants, so the cells are named per role below, not as one
// sequence.
const NODE_NEXT: usize = 0;
const NODE_TAG: usize = 1;
// A node carries its outcome in cells 2 and 3: the value a fulfillment passes on, or the rejected
// flag and the exception packet of a rejection. Each node holds one or the other, so the pairs
// share cells and are named by the outcome a site handles.
const NODE_VALUE_PAYLOAD: usize = 2;
const NODE_VALUE_TAG: usize = 3;
const NODE_REJECTED: usize = 2;
const NODE_REJECTION_PACKET: usize = 3;
// Cell 4 is the continuation address of a direct-entry node; in a job frame that suspends it is the
// saved slots instead (`JOB_SAVED_SLOTS`), so the two get different names for the same cell.
const NODE_DIRECT_ADDRESS: usize = 4;
// The cells of a job frame that awaits a child, which the child fills in when it settles. The
// cells between the tag and these differ with the budget and waiting variants, so they stay
// numeric.
const JOB_SAVED_SLOTS: usize = 4;
const JOB_RESUME_ADDRESS: usize = 5;
// The budget variant keeps two copies of the `awaiting` flag, named for when each is written: cell
// 6 where a job suspends on an await (a new node starts false), cell 7 each time the job's slots
// are saved. What the scheduler does with the difference is not asserted by the names.
const JOB_AWAITED_AT_SUSPEND: usize = 6;
const JOB_AWAITING_AT_SAVE: usize = 7;
const JOB_RESULT_PAYLOAD: usize = 8;
const JOB_RESULT_TAG: usize = 9;
const JOB_PARENT: usize = 10;
const JOB_FAILED: usize = 11;
const JOB_PACKET: usize = 12;

// A capture is stored as a payload cell followed by a tag cell, so capture `index` of a group that
// starts at `first` occupies `first + 2 * index` and the cell after it. The layouts differ only in
// where the first capture sits.
const NODE_CAPTURES: usize = 4;
const NODE_DIRECT_CAPTURES: usize = NODE_DIRECT_ADDRESS + 1;

fn capture_payload_cell(first: usize, index: usize) -> usize {
    first + 2 * index
}

fn capture_tag_cell(first: usize, index: usize) -> usize {
    capture_payload_cell(first, index) + 1
}

/// The first cell after `count` captures that start at `first`.
fn captures_end(first: usize, count: usize) -> usize {
    capture_payload_cell(first, count)
}

fn handler_capture_offset(suspending: bool, waiting: bool, budget: bool) -> usize {
    if !suspending {
        NODE_CAPTURES
    } else if waiting {
        JOB_PACKET + 1
    } else if budget {
        JOB_AWAITING_AT_SAVE + 1
    } else {
        JOB_RESUME_ADDRESS + 1
    }
}

#[derive(Clone)]
pub(super) struct AsyncJobs {
    queue: QueueCells,
    shared: Option<shared::SharedScheduler>,
    event: LabelId,
    again: LabelId,
    handlers: Vec<PendingHandler>,
    current: SlotId,
    pending: SlotId,
    waiting: Option<SlotId>,
    awaited_rejection: SlotId,
    saves: HashMap<FunctionId, LabelId>,
    /// Where a restore reads its snapshot from and where it returns to. A restore is a routine
    /// entered through the address in the snapshot's first cell, so a guard that saves only the
    /// slots live at it restores only those.
    restore: SlotId,
    back: SlotId,
    snapshots: HashMap<FunctionId, Vec<SlotId>>,
    budget: Option<AsyncBudget>,
    /// Set once a synchronous call enters its callee with no job node: the cells a guard that
    /// yields in such a callee allocates its node from.
    lazy_nodes: Option<instruction::slicing::LazyNode>,
}

#[derive(Clone, Copy)]
struct AsyncBudget {
    remaining: SlotId,
    allowance: SlotId,
    yielding: SlotId,
    awaiting: SlotId,
    index: SlotId,
    /// Whether the code running inline is part of the slice of the job at the head of the queue,
    /// including the levels a child await enters: a node such as a child's takes the place of that
    /// job in the queue, not of the level that creates it.
    in_head_slice: SlotId,
    /// Last inline child placed behind the running head during this dispatch.
    prefix_tail: Option<SlotId>,
    scan: Option<PrefixScan>,
    clock: Option<SliceClock>,
}

/// A slice that ends by time: an exhausted budget reads the clock and, within the limit,
/// refills itself and carries on.
#[derive(Clone, Copy)]
struct SliceClock {
    now: SlotId,
    /// The reading at the start of the event.
    start: SlotId,
    elapsed: SlotId,
    /// Seconds an event may run before its slice ends.
    limit: SlotId,
}

#[derive(Clone, Copy)]
struct PrefixScan {
    started: SlotId,
    active: SlotId,
    end: SlotId,
}

#[derive(Clone)]
struct PendingHandler {
    body: Option<PromiseHandlerBody>,
    parameter: Option<Binding>,
    result: ValueType,
    captures: Vec<(BindingId, ValueType)>,
    deferred: bool,
    suspending: Option<FunctionId>,
    resume_parent: bool,
    /// The parent is a Promise cell that the node settles instead of a job that it resumes.
    settle_cell: bool,
    rejection_only: bool,
    relay_to: Option<i32>,
    /// The job that a `Promise.all` or `Promise.race` element queues when its Promise settles
    /// (`true` for `race`): the reaction that settles the combinator's own Promise.
    /// A combinator element's join node: whether the combinator is `race`, and whether the awaited
    /// value is used, so the winner's result moves to the awaiting parent.
    join_element: Option<JoinElement>,
    /// The job that reports the rejected cells nothing observed once no other job is queued.
    reports_unobserved: bool,
    alternate: Option<AlternateHandler>,
    continuation: Option<ChainNext>,
    direct_entry: Option<LabelId>,
    chain_status: Option<usize>,
    /// The node of a `then` given to a Promise cell that may be pending reads the settled cell when
    /// it runs, instead of carrying an outcome stored when it was queued.
    cell_outcome: Option<CellOutcome>,
}

/// A combinator element's join node.
#[derive(Clone, Copy)]
struct JoinElement {
    race: bool,
    /// The awaited value is used, so the winner's result moves on.
    results: bool,
    /// The combinator's Promise is a cell that the node settles, not an await that it resumes.
    cell: bool,
    /// The cell of a `Promise.all` holds the array of this many values of this kind, which the
    /// node that settles it builds once, so every waiter reads the one array.
    collected: Option<(ValueType, usize, ArrayDensity)>,
    held: Option<HeldElement>,
}

/// A join node of a combinator over an array value, whose element is a Promise cell that the node
/// reads when it runs.
#[derive(Clone, Copy)]
struct HeldElement {
    /// The elements of the array that a `Promise.all` settles with, when it is read.
    collected: Option<(ArrayElementKind, ArrayDensity)>,
}

/// Where the node of a handler on a Promise cell keeps the cell and takes the outcome.
#[derive(Clone, Copy)]
struct CellOutcome {
    cell_index: usize,
    ty: ValueType,
    status: usize,
    has_status: bool,
    has_alternate: bool,
    stores_value: bool,
}

impl Default for PendingHandler {
    /// A handler with no body that does nothing and passes no value on; each construction site
    /// states only what makes its handler different.
    fn default() -> Self {
        Self {
            body: None,
            parameter: None,
            result: ValueType::UNKNOWN,
            captures: Vec::new(),
            deferred: false,
            suspending: None,
            resume_parent: false,
            settle_cell: false,
            rejection_only: false,
            relay_to: None,
            join_element: None,
            reports_unobserved: false,
            alternate: None,
            continuation: None,
            direct_entry: None,
            chain_status: None,
            cell_outcome: None,
        }
    }
}

#[derive(Clone)]
struct ChainNext {
    target: LabelId,
    environment_index: usize,
    capture_start: usize,
    captures: Vec<ValueType>,
    output_type: ValueType,
    carry_rejection: bool,
}

struct PreparedChain<'a> {
    handler: &'a PromiseHandler,
    captures: Vec<(BindingId, Value)>,
    rejection_only: bool,
}

fn chain_catches(chain: &[PreparedChain<'_>]) -> bool {
    chain.last().is_some_and(|stage| stage.rejection_only)
}

fn chain_passes_value(root_rejection_only: bool, chain: &[PreparedChain<'_>]) -> bool {
    root_rejection_only && !chain.is_empty()
}

// Sharing the value cells with the status, as a terminal rejection handler does, would overwrite
// the value the next stage needs.
fn chain_has_status(
    root_rejection_only: bool,
    root_has_alternate: bool,
    chain: &[PreparedChain<'_>],
) -> bool {
    !root_has_alternate && (chain_catches(chain) || chain_passes_value(root_rejection_only, chain))
}

fn alternate_extent(alternate: &Option<PreparedAlternate<'_>>) -> usize {
    alternate
        .as_ref()
        .map_or(0, |(_, _, values)| 2 * values.len() + 2)
}

fn chain_result(handler: &PromiseHandler) -> Result<ValueType> {
    match feed(handler) {
        Feed::Value(result) => Ok(result),
        Feed::NotExpression => Err(crate::refusals::reject(
            crate::refusals::RuleId::IntermediatePromiseHandlersRequireAnExpressionResult,
            format_args!("intermediate Promise handlers require an expression result"),
        )),
        Feed::NotPrimitive => Err(crate::refusals::reject(
            crate::refusals::RuleId::IntermediatePromiseHandlerResultsRequirePrimitiveValues,
            format_args!("intermediate Promise handler results require primitive values"),
        )),
    }
}

#[derive(Clone)]
struct AlternateHandler {
    delayed: bool,
    delayed_id: Option<i32>,
    body: PromiseHandlerBody,
    parameter: Option<Binding>,
    captures: Vec<(BindingId, ValueType)>,
}

type PreparedHandler = (Option<Binding>, Vec<(BindingId, Value)>);
struct DiscardFrame<'a> {
    chain: &'a [PreparedChain<'a>],
    alternate: &'a Option<PreparedAlternate<'a>>,
    captures: &'a [(BindingId, Value)],
    parameter: &'a Option<Binding>,
    rejection_only: bool,
    value: Value,
    failed: Option<SlotId>,
    packet: Option<SlotId>,
    /// No handler of the chain takes a rejection, which can happen: its reason is reported.
    unhandled: bool,
}
/// Everything `enqueue_discard_then` needs from the call that produced the promise.
struct DiscardThen<'a> {
    frame: DiscardFrame<'a>,
    handler: &'a PromiseHandler,
    /// The async function whose call produced the Promise; a ready Promise has none.
    function: Option<FunctionId>,
    delayed: bool,
    outer_awaited_rejection: Option<SlotId>,
    /// The Promise cell the handlers observe, of a program where a cell may still be pending.
    cell: Option<(Value, ValueType)>,
}
/// What a registered then-call stores in its node once the awaited call returns.
struct ThenOutcome {
    node: SlotId,
    status: usize,
    has_status: bool,
    has_alternate: bool,
    failed: Option<SlotId>,
    packet: Option<SlotId>,
    value: Value,
    stores_value: bool,
}

type PreparedAlternate<'a> = (&'a PromiseHandler, Option<Binding>, Vec<(BindingId, Value)>);

fn handler_has_return(index: &hir::flow::Index, body: &PromiseHandlerBody) -> bool {
    // Why only a block: an expression body has no statement of its own to return from, and the
    // handlers nested in it are asked for their own body.
    matches!(body, PromiseHandlerBody::Block(_))
        && index.contains(hir::flow::Kind::Return, index.handler_span(body))
}

fn rethrow_parameter(
    index: &hir::flow::Index,
    body: &PromiseHandlerBody,
    parameter: Option<&Binding>,
) -> Option<BindingId> {
    let id = parameter?.id;
    index.throws_in(id, index.handler_span(body)).then_some(id)
}

struct PromiseCallbacks<'a> {
    handler: &'a PromiseHandler,
    captures: &'a [(BindingId, Value)],
    rejection_only: bool,
    delayed: bool,
    alternate: Option<(&'a PromiseHandler, &'a [(BindingId, Value)])>,
    chain: &'a [PreparedChain<'a>],
    unhandled: bool,
}

/// What admission knows of the value an `await` resumes with: what final emission gives it.
/// Why no array length: emission carries none across a suspension, during which other jobs run,
/// so a check that admission passed with one would be asked again without it and end in an
/// internal error instead of a refusal.
fn after_wait(mut value: Value) -> Value {
    value.array_bounds = ArrayBounds::UNKNOWN;
    value
}

impl Emitter<'_> {
    /// Raises the flag while a tail `await` waits for its Promise and returns the value to put
    /// back afterwards, so only a rejection of that Promise leaves it raised: every other
    /// failure rejects the function at once. A single flag is shared by nested calls, so each
    /// user restores what it found rather than clearing it, which would lose an outer wait.
    pub(super) fn begin_awaited_settlement(&mut self) -> SlotId {
        self.set_awaited_rejection(true)
    }

    /// Clears the flag for the call a registration is about to observe and returns the value to
    /// restore once the registration has read it.
    pub(super) fn isolate_awaited_rejection(&mut self) -> SlotId {
        self.set_awaited_rejection(false)
    }

    pub(super) fn restore_awaited_rejection(&mut self, saved: SlotId) {
        let flag = self.async_jobs.as_ref().unwrap().awaited_rejection;
        self.copy(saved, flag);
    }

    fn set_awaited_rejection(&mut self, raised: bool) -> SlotId {
        self.prepare_async_jobs();
        let jobs = self.async_jobs.as_ref().unwrap();
        let (flag, value) = (
            jobs.awaited_rejection,
            if raised {
                jobs.queue.truth
            } else {
                jobs.queue.falsity
            },
        );
        let saved = self.temporary(ScalarKind::Boolean).slot;
        self.copy(flag, saved);
        self.copy(value, flag);
        saved
    }

    pub(super) fn job_queue(&self) -> Option<QueueCells> {
        self.async_jobs.as_ref().map(|jobs| jobs.queue)
    }

    /// Outlined functions may allocate their jobs after initialization has
    /// already been emitted. Reserve the checkpoint before either entry layout.
    pub(super) fn prepare_module_jobs(&mut self) {
        let index = &self.facts.index;
        if index.promise_reactions().is_empty()
            && index.promise_starts().is_empty()
            && !self.facts.tracks_rejections
            && !self
                .program
                .functions
                .values()
                .any(|function| function.is_async)
        {
            return;
        }
        self.prepare_async_jobs();
    }

    /// A private queue belongs to module evaluation until this checkpoint.
    /// Only runnable nodes are linked. Pending cells retain their waiters.
    pub(super) fn module_checkpoint(&mut self) {
        let Some(jobs) = &self.async_jobs else { return };
        let Some((delayed, done)) = jobs.queue.checkpoint else {
            return;
        };
        let (queue, event, sliced) = (jobs.queue, jobs.event, jobs.budget.is_some());
        self.push(queue.active);
        self.buffer.code.push(Instruction::JumpIfFalse(done));
        self.buffer.code.push(Instruction::Jump(event));
        self.mark(&done);
        self.copy(queue.truth, delayed);
        if sliced {
            // The first ordinary event starts with the same allowance as later entries.
            self.reset_async_budget();
        }
    }

    pub(super) fn prepare_async_jobs(&mut self) {
        if self.async_jobs.is_some() {
            return;
        }
        let head = self.object_slot();
        let tail = self.object_slot();
        let node = self.object_slot();
        let current = self.object_slot();
        let pending = self.temporary(ScalarKind::Boolean).slot;
        let waiting = self
            .facts
            .awaited_child_calls
            .then(|| self.temporary(ScalarKind::Boolean).slot);
        let active = self.temporary(ScalarKind::Boolean).slot;
        let awaited_rejection = self.temporary(ScalarKind::Boolean).slot;
        let flag = self.temporary(ScalarKind::Boolean).slot;
        let empty = self.object_slot();
        let zero = self.int32_literal(0).0;
        let one = self.int32_literal(1).0;
        let two = self.int32_literal(2).0;
        let truth = self.literal(ScalarKind::Boolean, "true".into()).slot;
        let falsity = self.literal(ScalarKind::Boolean, "false".into()).slot;
        let owner = self.heap_cell("async_owner", "VRCUdonUdonBehaviour");
        self.buffer.owner_slots.insert(owner);
        let event_name = self.literal(ScalarKind::String, EVENT.into()).slot;
        let timing = self.heap_cell("async_timing", "VRCUdonCommonEnumsEventTiming");
        self.buffer.heap[timing.0].initializer = Some("0".into());
        let event = self.label();
        let again = self.label();
        self.slots.stack_scratch.extend([
            head,
            tail,
            node,
            active,
            flag,
            empty,
            zero,
            one,
            two,
            truth,
            falsity,
            owner,
            event_name,
            timing,
            current,
            pending,
            awaited_rejection,
        ]);
        self.slots.stack_scratch.extend(waiting);
        for (signature, inputs) in [
            (KnownExtern::ObjectCtor.signature(), 1),
            (KnownExtern::ObjectSet.signature(), 3),
            (KnownExtern::ObjectGet.signature(), 2),
            (KnownExtern::ReferenceEquals.signature(), 2),
            (
                KnownExtern::InterfacesIUdonEventReceiverSendCustomEventDelayedFrames.signature(),
                4,
            ),
        ] {
            self.buffer.extern_inputs.insert(signature.into(), inputs);
        }
        let shared = self.prepare_shared_scheduler();
        let restore = self.object_slot();
        let back = self.address_slot();
        // The rejection tracker copies the queue descriptor at construction.
        // Every producer must see the same scheduling phase from the start.
        let checkpoint = (shared.is_none() && !self.program.modules.is_empty()).then(|| {
            let delayed = self.literal(ScalarKind::Boolean, "false".into()).slot;
            self.slots.stack_scratch.insert(delayed);
            (delayed, self.label())
        });
        self.async_jobs = Some(AsyncJobs {
            shared,
            queue: QueueCells {
                shared: shared.map(|s| s.queue),
                head,
                tail,
                node,
                active,
                checkpoint,
                flag,
                empty,
                zero,
                one,
                two,
                truth,
                falsity,
                owner,
                event_name,
                timing,
            },
            event,
            again,
            handlers: Vec::new(),
            current,
            pending,
            waiting,
            awaited_rejection,
            saves: HashMap::default(),
            restore,
            back,
            snapshots: HashMap::default(),
            budget: None,
            lazy_nodes: None,
        });
        self.prepare_unobserved();
    }

    pub(super) fn configure_async_budget(
        &mut self,
        budget: u32,
        time_ms: Option<u32>,
    ) -> Result<()> {
        ensure!(budget > 0, "slice budget must be positive");
        self.prepare_async_jobs();
        let remaining = self.heap_cell("async_remaining", "SystemInt64");
        let allowance = self
            .literal(ScalarKind::UdonLong, i64::from(budget).to_string())
            .slot;
        let yielding = self.temporary(ScalarKind::Boolean).slot;
        let awaiting = self.temporary(ScalarKind::Boolean).slot;
        let in_head_slice = self.temporary(ScalarKind::Boolean).slot;
        let index = self.int32_literal(5).0;
        let handlers = self.facts.index.handler_jobs();
        let roots = self
            .methods
            .values()
            .filter(|method| method.is_async)
            .map(|method| method.id)
            .chain(handlers.calls.iter().copied());
        let reachable = self.facts.call_graph.reachable_from(roots);
        let nested = reachable.into_iter().any(|id| {
            let body = self
                .facts
                .index
                .stmts_span(&self.methods[&id].body.statements);
            self.facts
                .index
                .contains(hir::flow::Kind::PromiseThen, body)
        });
        let prefix_tail = (nested || self.facts.pending_cells).then(|| {
            let tail = self.object_slot();
            self.slots.stack_scratch.insert(tail);
            tail
        });
        let scan = {
            let started = self.temporary(ScalarKind::Boolean).slot;
            let active = self.temporary(ScalarKind::Boolean).slot;
            let end = self.object_slot();
            self.slots.stack_scratch.extend([started, active, end]);
            Some(PrefixScan {
                started,
                active,
                end,
            })
        };
        self.slots.stack_scratch.extend([
            remaining,
            allowance,
            yielding,
            awaiting,
            in_head_slice,
            index,
        ]);
        let clock = time_ms.map(|milliseconds| {
            let now = self.heap_cell("async_now", "SystemDouble");
            let start = self.heap_cell("async_start", "SystemDouble");
            let elapsed = self.heap_cell("async_elapsed", "SystemDouble");
            let seconds = f64::from(milliseconds) / 1000.0;
            let limit = self
                .literal(ScalarKind::Number, format!("{:016x}", seconds.to_bits()))
                .slot;
            self.slots
                .stack_scratch
                .extend([now, start, elapsed, limit]);
            SliceClock {
                now,
                start,
                elapsed,
                limit,
            }
        });
        self.async_jobs.as_mut().unwrap().budget = Some(AsyncBudget {
            remaining,
            allowance,
            yielding,
            awaiting,
            index,
            in_head_slice,
            prefix_tail,
            scan,
            clock,
        });
        if clock.is_some() {
            for (signature, inputs) in [
                (KnownExtern::Clock.signature(), 0),
                (KnownExtern::DoubleSub.signature(), 2),
                (KnownExtern::DoubleLess.signature(), 2),
            ] {
                self.buffer.extern_inputs.insert(signature.into(), inputs);
            }
        }
        for signature in [
            KnownExtern::Int64GreaterThan.signature(),
            KnownExtern::Int64Sub.signature(),
            KnownExtern::Int64Addition.signature(),
        ] {
            self.buffer.extern_inputs.insert(signature.into(), 2);
        }
        Ok(())
    }

    /// The slice budget the program was compiled with, which `allowance` holds.
    fn async_allowance(&self, budget: AsyncBudget) -> i64 {
        self.buffer.heap[budget.allowance.0]
            .initializer
            .as_deref()
            .and_then(|text| text.parse().ok())
            .expect("the allowance is an Int64 literal")
    }

    pub(super) fn reset_async_budget(&mut self) {
        let jobs = self.async_jobs.as_ref().unwrap();
        let budget = jobs.budget.unwrap();
        let falsity = jobs.queue.falsity;
        let (pending, waiting) = (jobs.pending, jobs.waiting);
        self.copy(budget.allowance, budget.remaining);
        self.copy(falsity, budget.yielding);
        self.copy(falsity, pending);
        if let Some(waiting) = waiting {
            self.copy(falsity, waiting);
        }
        self.copy(falsity, budget.in_head_slice);
        self.start_slice_clock(budget);
    }

    /// Reads the clock for the event that starts here.
    ///
    /// Why the budget is an argument and not read from the emitter: the dispatcher holds the job
    /// state while it emits, so the emitter has none then, and the scheduler's events would keep
    /// the start time of the entry that queued them.
    pub(in crate::async_jobs) fn start_slice_clock(&mut self, budget: AsyncBudget) {
        if let Some(clock) = budget.clock {
            self.abi_extern(KnownExtern::Clock.signature(), &[], clock.start);
        }
    }

    pub(super) fn async_budget_slots(&self) -> instruction::slicing::AsyncBudget {
        let jobs = self.async_jobs.as_ref().unwrap();
        let budget = jobs.budget.unwrap();
        instruction::slicing::AsyncBudget {
            remaining: budget.remaining,
            yielding: budget.yielding,
            awaiting: budget.awaiting,
            current: jobs.current,
            truth: jobs.queue.truth,
            falsity: jobs.queue.falsity,
            index: budget.index,
            lazy: jobs.lazy_nodes,
            clock: budget.clock.map(|clock| instruction::slicing::SliceClock {
                now: clock.now,
                start: clock.start,
                elapsed: clock.elapsed,
                limit: clock.limit,
                allowance: budget.allowance,
            }),
        }
    }

    pub(super) fn async_save_label(&mut self, function: FunctionId) -> LabelId {
        self.prepare_async_jobs();
        let candidate = self.label();
        *self
            .async_jobs
            .as_mut()
            .unwrap()
            .saves
            .entry(function)
            .or_insert(candidate)
    }

    pub(super) fn suspend_await(&mut self, argument: &Expr) -> Result<Value> {
        if let ExprKind::Call {
            target: target @ CallTarget::Project { function, .. },
            receiver,
            arguments,
        } = &argument.kind
            && self.methods[function].is_async
        {
            return self.suspend_async_child(*target, receiver.as_deref(), arguments);
        }
        if let ExprKind::Call {
            target:
                CallTarget::Host(HostCall::PromiseCombinator {
                    race,
                    results,
                    held: None,
                }),
            arguments,
            ..
        } = &argument.kind
        {
            let density = array::literal_density(&self.facts.array_layout, argument.id);
            return self.suspend_combinator(*race, *results, arguments, density);
        }
        if let ExprKind::Call {
            target: CallTarget::Host(HostCall::PromiseCellValue(ty, read)),
            receiver: Some(cell),
            ..
        } = &argument.kind
        {
            return self.suspend_cell(cell, *ty, *read);
        }
        let value = self.tail_await_value(argument)?;
        self.suspend_value(value)
    }

    /// Waits one job and resumes with `value`, which the caller has read before the suspension.
    pub(super) fn suspend_value(&mut self, value: Value) -> Result<Value> {
        require_settled(value.ty)?;
        if !self.mode.outlined {
            return Ok(after_wait(value));
        }
        let atomic_start = self.label();
        self.mark(&atomic_start);
        let function = *self.call.calls.last().context("await outside function")?;
        debug_assert!(
            self.facts.suspending_functions.contains(&function),
            "an await lies in an async function, which analysis lists as suspending"
        );
        self.prepare_async_jobs();
        let mut result = self.allocate(value.ty);
        // The same array after the wait as before it, so a flag-free one stays flag-free and a
        // sparse one keeps its flags.
        result.array_density = value.array_density;
        self.copy_value(value, result)?;
        let resume = self.label();
        let address = self.address_slot();
        self.buffer.relocations.push(instruction::LabelAddress {
            slot: address,
            label: resume,
        });
        let save = self.async_save_label(function);
        let jobs = self.async_jobs.as_ref().unwrap();
        let current = jobs.current;
        if let Some(budget) = jobs.budget {
            let truth = jobs.queue.truth;
            self.copy(truth, budget.awaiting);
            self.store_frame_slot(
                &mut HashMap::default(),
                current,
                JOB_AWAITED_AT_SUSPEND,
                truth,
            )?;
        }
        self.store_frame_slot(
            &mut HashMap::default(),
            current,
            JOB_RESUME_ADDRESS,
            address,
        )?;
        self.buffer.code.push(Instruction::Jump(save));
        let atomic_end = self.label();
        self.mark(&atomic_end);
        self.call.atomic_regions.push((atomic_start, atomic_end));
        self.mark(&resume);
        Ok(result)
    }

    fn save_child_caller(
        &mut self,
        parent: FunctionId,
        synchronous: bool,
        resume: LabelId,
        indices: &mut HashMap<usize, SlotId>,
    ) -> Result<()> {
        let address = self.address_slot();
        self.buffer.relocations.push(instruction::LabelAddress {
            slot: address,
            label: resume,
        });
        let save = self.async_save_label(parent);
        let jobs = self.async_jobs.as_ref().unwrap();
        let (queue, current) = (jobs.queue, jobs.current);
        if let Some(budget) = jobs.budget {
            if synchronous {
                self.copy(queue.falsity, budget.awaiting);
            } else {
                self.copy(queue.truth, budget.awaiting);
                self.store_frame_slot(indices, current, JOB_AWAITED_AT_SUSPEND, queue.truth)?;
            }
        }
        self.store_frame_slot(indices, current, JOB_RESUME_ADDRESS, address)?;
        self.buffer.code.push(Instruction::Jump(save));
        Ok(())
    }

    /// A budget cut in the synchronous part of a launch also stops its caller. Unlike an
    /// awaited call the child already owns its completion (a cell or a handler), so the caller
    /// needs only its continuation, never the child's result or exception.
    fn enqueue_launch(
        &mut self,
        child_pending: SlotId,
        done: LabelId,
        indices: &mut HashMap<usize, SlotId>,
    ) -> Result<()> {
        let jobs = self.async_jobs.as_ref().unwrap();
        let queue = jobs.queue;
        let current = jobs.current;
        let first = self.label();
        let owner = self
            .call
            .region_owner
            .or_else(|| self.call.calls.last().copied());
        let budget = self.async_jobs.as_ref().unwrap().budget;
        if let Some(parent) = owner.filter(|id| self.facts.suspending_functions.contains(id))
            && let Some(budget) = budget
            && let Some(cursor) = budget.prefix_tail
        {
            let ordinary = self.label();
            self.push(child_pending);
            self.buffer.code.push(Instruction::JumpIfFalse(ordinary));
            let awaited = self.temporary(ScalarKind::Boolean).slot;
            let boxed = self.boxed_slot();
            self.load_frame_slot(indices, queue.node, boxed, JOB_AWAITING_AT_SAVE, awaited)?;
            let cut = self.label();
            self.push(awaited);
            self.buffer.code.push(Instruction::JumpIfFalse(cut));
            self.buffer.code.push(Instruction::Jump(ordinary));
            self.mark(&cut);
            let placed = self.label();
            self.place_awaited_child(current, queue, placed, Some(cursor), indices)?;
            let start = self.label();
            self.enqueue_async_job(queue, start, placed)?;
            if !self.methods[&parent].is_async {
                let size = self.int32_literal(13).0;
                self.materialize_job_node(queue, size, current);
            }
            let resume = self.label();
            self.save_child_caller(parent, true, resume, indices)?;
            self.mark(&resume);
            self.buffer.code.push(Instruction::Jump(done));
            self.mark(&ordinary);
        } else {
            self.note_prefix_scan_enqueue(queue);
        }
        self.enqueue_async_job(queue, first, done)
    }

    /// With a slice budget, a child that yielded takes the queue position of the job whose slice
    /// is running; a child that awaited goes to the back (`append`). The elements of a combinator
    /// share a `cursor`: each one that yielded goes behind the previous one, so they keep the
    /// order they started in instead of reversing at the head.
    fn place_awaited_child(
        &mut self,
        current: SlotId,
        queue: QueueCells,
        skip_enqueue: LabelId,
        cursor: Option<SlotId>,
        indices: &mut HashMap<usize, SlotId>,
    ) -> Result<()> {
        let boxed = self.boxed_slot();
        let source_await = self.temporary(ScalarKind::Boolean).slot;
        let at_head = self.temporary(ScalarKind::Boolean).slot;
        let append = self.label();
        let check_head = self.label();
        self.load_frame_slot(
            indices,
            queue.node,
            boxed,
            JOB_AWAITING_AT_SAVE,
            source_await,
        )?;
        self.push(source_await);
        self.buffer.code.push(Instruction::JumpIfFalse(check_head));
        self.buffer.code.push(Instruction::Jump(append));
        self.mark(&check_head);
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[current, queue.head],
            at_head,
        );
        let in_head_slice = self
            .async_jobs
            .as_ref()
            .unwrap()
            .budget
            .unwrap()
            .in_head_slice;
        let decided = self.label();
        self.push(in_head_slice);
        self.buffer.code.push(Instruction::JumpIfFalse(decided));
        self.copy(queue.truth, at_head);
        self.mark(&decided);
        // A callee that has no node yet has a null `current`, which equals the head of a queue
        // that is empty: an event that starts the job itself has no job to take the place of.
        let queued = self.label();
        let head_missing = self.temporary(ScalarKind::Boolean).slot;
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[queue.head, queue.empty],
            head_missing,
        );
        self.push(head_missing);
        self.buffer.code.push(Instruction::JumpIfFalse(queued));
        self.copy(queue.falsity, at_head);
        self.mark(&queued);
        self.push(at_head);
        self.buffer.code.push(Instruction::JumpIfFalse(append));
        // The node takes the place of the job whose slice is running, which is the head even
        // when this level is a child entered inline from it.
        let next = self.object_slot();
        let after = match cursor {
            Some(cursor) => {
                let after = self.object_slot();
                self.copy(queue.head, after);
                let fresh = self.temporary(ScalarKind::Boolean).slot;
                self.abi_extern(
                    KnownExtern::ReferenceEquals.signature(),
                    &[cursor, queue.empty],
                    fresh,
                );
                let advance = self.label();
                let keep = self.label();
                self.push(fresh);
                self.buffer.code.push(Instruction::JumpIfFalse(advance));
                self.buffer.code.push(Instruction::Jump(keep));
                self.mark(&advance);
                self.copy(cursor, after);
                self.mark(&keep);
                after
            }
            None => queue.head,
        };
        self.load_frame_slot(indices, after, boxed, NODE_NEXT, next)?;
        self.store_frame_slot(indices, queue.node, NODE_NEXT, next)?;
        self.store_frame_slot(indices, after, NODE_NEXT, queue.node)?;
        let not_tail = self.label();
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[after, queue.tail],
            at_head,
        );
        self.push(at_head);
        self.buffer.code.push(Instruction::JumpIfFalse(not_tail));
        self.copy(queue.node, queue.tail);
        self.mark(&not_tail);
        if let Some(cursor) = cursor {
            self.copy(queue.node, cursor);
            self.copy(queue.empty, after);
        }
        self.copy(queue.empty, next);
        self.copy(queue.empty, boxed);
        self.buffer.code.push(Instruction::Jump(skip_enqueue));
        self.mark(&append);
        self.copy(queue.empty, boxed);
        Ok(())
    }

    /// A child that completed without suspending hands its outcome to the parent's node.
    fn store_immediate_child_result(
        &mut self,
        current: SlotId,
        failed: Option<SlotId>,
        packet: Option<SlotId>,
        value: Value,
        indices: &mut HashMap<usize, SlotId>,
    ) -> Result<()> {
        if let Some(failed) = failed {
            self.store_frame_slot(indices, current, JOB_FAILED, failed)?;
        }
        if let Some(packet) = packet {
            self.store_frame_slot(indices, current, JOB_PACKET, packet)?;
            let empty = self.null_object();
            self.copy(empty, packet);
        }
        if let Some(slot) = value.payload {
            self.store_frame_slot(indices, current, JOB_RESULT_PAYLOAD, slot)?;
        }
        if let Some(slot) = value.tag {
            self.store_frame_slot(indices, current, JOB_RESULT_TAG, slot)?;
        }
        Ok(())
    }

    /// After the parent resumes: a failed child raises its rejection here, and a successful one
    /// leaves its result in the await's slots.
    fn load_child_outcome(
        &mut self,
        current: SlotId,
        observes_rejection: bool,
        result: Value,
        indices: &mut HashMap<usize, SlotId>,
    ) -> Result<()> {
        let boxed = self.boxed_slot();
        if observes_rejection {
            let failed = self.temporary(ScalarKind::Boolean).slot;
            self.load_frame_slot(indices, current, boxed, JOB_FAILED, failed)?;
            let normal = self.label();
            self.push(failed);
            self.buffer.code.push(Instruction::JumpIfFalse(normal));
            self.load_frame_slot(
                indices,
                current,
                boxed,
                JOB_PACKET,
                self.control.pending_exception.0,
            )?;
            self.raise()?;
            self.mark(&normal);
        }
        if let Some(slot) = result.payload {
            self.load_frame_slot(indices, current, boxed, JOB_RESULT_PAYLOAD, slot)?;
        }
        if let Some(slot) = result.tag {
            self.load_frame_slot(indices, current, boxed, JOB_RESULT_TAG, slot)?;
        }
        Ok(())
    }

    pub(super) fn suspend_sync_child(
        &mut self,
        target: CallTarget,
        receiver: Option<Value>,
        arguments: Vec<Value>,
    ) -> Result<Option<Value>> {
        let CallTarget::Project { function, .. } = target else {
            unreachable!()
        };
        let atomic_start = self.label();
        self.mark(&atomic_start);
        let value = self.suspend_child(target, receiver, arguments, true, atomic_start)?;
        Ok(matches!(self.methods[&function].return_kind, ReturnKind::Value(_)).then_some(value))
    }

    fn suspend_async_child(
        &mut self,
        target: CallTarget,
        receiver: Option<&Expr>,
        arguments: &[Expr],
    ) -> Result<Value> {
        let CallTarget::Project { function, .. } = target else {
            unreachable!()
        };
        require_settled(completion_type(self.methods[&function].return_kind))?;
        if !self.mode.outlined {
            self.mode.allowed_async_call = Some(function);
            let value = self.call(target, receiver, arguments);
            self.mode.allowed_async_call = None;
            return Ok(value?.map_or_else(
                || Value::absent(completion_type(ReturnKind::Void)),
                after_wait,
            ));
        }
        // In the original await path operands are atomic. When synchronous callees can
        // suspend, evaluate operands in the parent region before opening the transport.
        let atomic_start = self.label();
        if self.program.sliced_callees.is_empty() {
            self.mark(&atomic_start);
        }
        let receiver = self.call_receiver(target, receiver, arguments)?;
        let arguments = self.arguments(arguments)?;
        if !self.program.sliced_callees.is_empty() {
            self.mark(&atomic_start);
        }
        self.suspend_child(target, receiver, arguments, false, atomic_start)
    }

    fn suspend_child(
        &mut self,
        target: CallTarget,
        receiver_value: Option<Value>,
        argument_values: Vec<Value>,
        synchronous: bool,
        atomic_start: LabelId,
    ) -> Result<Value> {
        let CallTarget::Project { function, .. } = target else {
            unreachable!()
        };
        let observes_rejection = self.facts.exceptions.escapes(function);
        let parent = match self.call.region_owner {
            Some(owner) => owner,
            None => *self.call.calls.last().context("await outside function")?,
        };
        self.prepare_async_jobs();
        let jobs = self.async_jobs.as_ref().unwrap();
        let queue = jobs.queue;
        let current = jobs.current;
        let pending = jobs.pending;
        let waiting = jobs.waiting.expect("child-await state");
        let has_budget = jobs.budget.is_some();
        let handler_index = jobs.handlers.len();
        let child_suspends = self.facts.suspending_functions.contains(&function);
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
        let size = self.int32_literal(13).0;
        let mut indices = HashMap::default();
        // A callee that yields allocates its own node (the guard that yields does), so a call that
        // returns without one costs no allocation and no stores. Why only synchronous calls: an
        // awaited child's node holds the result the immediate path stores.
        let lazy = synchronous && has_budget;
        if lazy {
            self.prepare_lazy_nodes(size);
        } else {
            self.new_job_node(queue, size, queue.node);
            self.store_frame_slot(&mut indices, queue.node, JOB_PARENT, current)?;
            if has_budget {
                self.store_frame_slot(
                    &mut indices,
                    queue.node,
                    JOB_AWAITED_AT_SUSPEND,
                    queue.falsity,
                )?;
            }
        }
        let previous = self.object_slot();
        // A lazy call is entered with the queue state at rest: the entries and the dispatcher
        // leave `pending`, `waiting` and `in_head_slice` false before a slice runs, and a call
        // that returns restores them, so there is nothing to save, clear or compute here.
        let eager_state = if lazy {
            None
        } else {
            let previous_pending = self.temporary(ScalarKind::Boolean).slot;
            let previous_waiting = self.temporary(ScalarKind::Boolean).slot;
            let previous_in_head = if let Some(budget) = self.async_jobs.as_ref().unwrap().budget {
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
            self.copy(pending, previous_pending);
            self.copy(waiting, previous_waiting);
            Some((previous_pending, previous_waiting, previous_in_head))
        };
        self.copy(current, previous);
        self.copy(if lazy { queue.empty } else { queue.node }, current);
        if !lazy {
            self.copy(queue.falsity, pending);
            self.copy(queue.falsity, waiting);
        }
        let (value, failed, packet) = self.observed_evaluated_call(
            target,
            receiver_value,
            argument_values,
            observes_rejection,
            observes_rejection,
        )?;
        let value = value.unwrap_or_else(|| Value::absent(completion_type(ReturnKind::Void)));
        self.async_jobs.as_mut().unwrap().handlers[handler_index].result = value.ty;
        let mut result = self.allocate(value.ty);
        // Why the density even when the child may suspend: it belongs to the array the child
        // returns, and the bounds are what a mutation between the two can change.
        result.array_density = value.array_density;
        if synchronous {
            result.array_bounds = value.array_bounds;
        }
        if !synchronous {
            self.copy_value(value, result)?;
        }
        self.copy(current, queue.node);
        let child_pending = self.temporary(ScalarKind::Boolean).slot;
        let child_waiting = self.temporary(ScalarKind::Boolean).slot;
        self.copy(pending, child_pending);
        self.copy(previous, current);
        self.copy(queue.empty, previous);
        let immediate = self.label();
        let completed = self.label();
        if let Some((previous_pending, previous_waiting, previous_in_head)) = eager_state {
            self.copy(waiting, child_waiting);
            self.copy(previous_pending, pending);
            self.copy(previous_waiting, waiting);
            if let Some((saved, flag)) = previous_in_head {
                self.copy(saved, flag);
            }
        }
        self.push(child_pending);
        self.buffer.code.push(Instruction::JumpIfFalse(immediate));
        if lazy {
            self.copy(waiting, child_waiting);
            self.copy(queue.falsity, pending);
            self.copy(queue.falsity, waiting);
            // The caller is a callee entered without a node when `current` is null: it gets
            // its own now, because the child's node needs a parent and the caller yields next.
            // An async function always has its node.
            if !self.methods[&parent].is_async {
                self.materialize_job_node(queue, size, current);
            }
            self.store_frame_slot(&mut indices, queue.node, JOB_PARENT, current)?;
            self.store_frame_slot(
                &mut indices,
                queue.node,
                JOB_AWAITED_AT_SUSPEND,
                queue.falsity,
            )?;
        }
        let tag = self.int32_literal(deferred_tag(id)?).0;
        self.store_frame_slot(&mut indices, queue.node, NODE_TAG, tag)?;
        let skip_enqueue = self.label();
        let first = self.label();
        let enqueue = self.label();
        self.push(child_waiting);
        self.buffer.code.push(Instruction::JumpIfFalse(enqueue));
        self.buffer.code.push(Instruction::Jump(skip_enqueue));
        self.mark(&enqueue);
        if has_budget {
            let cursor = self
                .async_jobs
                .as_ref()
                .unwrap()
                .budget
                .unwrap()
                .prefix_tail;
            self.place_awaited_child(current, queue, skip_enqueue, cursor, &mut indices)?;
        }
        self.enqueue_async_job(queue, first, skip_enqueue)?;
        self.retarget_prefix_scan_for_child(current, queue.node, &mut indices)?;
        self.copy(queue.truth, waiting);
        self.mark(&immediate);
        if synchronous {
            self.push(child_pending);
            self.buffer.code.push(Instruction::JumpIfFalse(completed));
        }
        let store_immediate = self.label();
        let stored = self.label();
        self.push(child_pending);
        self.buffer
            .code
            .push(Instruction::JumpIfFalse(store_immediate));
        self.buffer.code.push(Instruction::Jump(stored));
        self.mark(&store_immediate);
        self.store_immediate_child_result(current, failed, packet, value, &mut indices)?;
        self.mark(&stored);
        let resume = self.label();
        self.save_child_caller(parent, synchronous, resume, &mut indices)?;
        let atomic_end = self.label();
        self.mark(&atomic_end);
        self.call.atomic_regions.push((atomic_start, atomic_end));
        self.mark(&resume);
        self.load_child_outcome(current, observes_rejection, result, &mut indices)?;
        if synchronous {
            let done = self.label();
            self.buffer.code.push(Instruction::Jump(done));
            self.mark(&completed);
            if let Some(failed) = failed {
                self.push(failed);
                let normal = self.label();
                self.buffer.code.push(Instruction::JumpIfFalse(normal));
                let packet = packet.expect("synchronous child exception");
                self.copy(packet, self.control.pending_exception.0);
                let empty = self.null_object();
                self.copy(empty, packet);
                self.raise()?;
                self.mark(&normal);
            }
            self.copy_value(value, result)?;
            self.mark(&done);
        }
        Ok(result)
    }

    fn materialize_job_node(&mut self, queue: QueueCells, size: SlotId, current: SlotId) {
        let has_node = self.label();
        let missing = self.temporary(ScalarKind::Boolean).slot;
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[current, queue.empty],
            missing,
        );
        self.push(missing);
        self.buffer.code.push(Instruction::JumpIfFalse(has_node));
        self.new_job_node(queue, size, current);
        self.mark(&has_node);
    }

    fn prepare_lazy_nodes(&mut self, size: SlotId) {
        let jobs = self.async_jobs.as_ref().unwrap();
        if jobs.lazy_nodes.is_some() {
            return;
        }
        let queue = jobs.queue;
        let lazy = instruction::slicing::LazyNode {
            empty: queue.empty,
            length: if queue.shared.is_some() {
                self.int32_literal(14).0
            } else {
                size
            },
            owner: queue.shared.is_some().then_some((size, queue.owner)),
        };
        self.async_jobs.as_mut().unwrap().lazy_nodes = Some(lazy);
    }

    pub(super) fn observed_async_call(
        &mut self,
        target: CallTarget,
        receiver: Option<&Expr>,
        arguments: &[Expr],
        observe_rejection: bool,
        keep_reason: bool,
    ) -> Result<(Option<Value>, Option<SlotId>, Option<SlotId>)> {
        self.observed_call(target, observe_rejection, keep_reason, |emitter, target| {
            emitter.call(target, receiver, arguments)
        })
    }
    /// Observes the rejection of an async call whose receiver and arguments the caller has already
    /// evaluated, so a failure in them cannot be mistaken for a rejection of the call.
    fn observed_evaluated_call(
        &mut self,
        target: CallTarget,
        receiver: Option<Value>,
        arguments: Vec<Value>,
        observe_rejection: bool,
        keep_reason: bool,
    ) -> Result<(Option<Value>, Option<SlotId>, Option<SlotId>)> {
        self.observed_call(target, observe_rejection, keep_reason, |emitter, target| {
            emitter.invoke_project(target, receiver, arguments)
        })
    }
    fn observed_call(
        &mut self,
        target: CallTarget,
        observe_rejection: bool,
        keep_reason: bool,
        call: impl FnOnce(&mut Self, CallTarget) -> Result<Option<Value>>,
    ) -> Result<(Option<Value>, Option<SlotId>, Option<SlotId>)> {
        let CallTarget::Project { function, .. } = target else {
            unreachable!()
        };
        let failed = observe_rejection.then(|| self.temporary(ScalarKind::Boolean).slot);
        let packet = keep_reason.then(|| self.exception_packet_slot());
        if let Some(packet) = packet {
            let empty = self.null_object();
            self.copy(empty, packet);
        }
        let exceptional = self.label();
        let done = self.label();
        if let Some(failed) = failed {
            let falsity = self.literal(ScalarKind::Boolean, "false".into()).slot;
            self.copy(falsity, failed);
            self.control.handlers.push(self.destination(exceptional));
        }
        self.mode.allowed_async_call = Some(function);
        let result = call(self, target);
        self.mode.allowed_async_call = None;
        if let Some(failed) = failed {
            self.control.handlers.pop();
            self.buffer.code.push(Instruction::Jump(done));
            self.mark(&exceptional);
            let truth = self.literal(ScalarKind::Boolean, "true".into()).slot;
            self.copy(truth, failed);
            if let Some(packet) = packet {
                self.copy(self.control.pending_exception.0, packet);
            }
            let empty = self.null_object();
            self.copy(empty, self.control.pending_exception.0);
            if self.mode.outlined {
                self.copy(empty, self.call.frames[&function].exception_packet.0);
            }
            self.mark(&done);
        }
        Ok((result?, failed, packet))
    }
}

/// The instructions a run of code executes, labels not counted.
pub(super) fn executed(code: &[Instruction]) -> usize {
    code.iter()
        .filter(|op| !matches!(op, Instruction::Label(_)))
        .count()
}

/// The tag of a node waiting on the handler `id`: the negation of the handler's id plus one, so it
/// differs from the handler's own tag. The largest id is reserved for `DIRECT_REACTION_ID`, which
/// has no deferred form.
fn deferred_tag(id: i32) -> Result<i32> {
    id.checked_add(1)
        .and_then(i32::checked_neg)
        .context("too many async handlers")
}
