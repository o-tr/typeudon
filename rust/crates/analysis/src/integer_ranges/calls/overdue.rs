//! Which contracts have moved in so many rounds that they are widened whatever the dependency
//! graph says of them.
use super::*;

/// The rounds a contract may change in before it widens. A contract on a cycle the graph sees
/// ends its climb through the thresholds well within this, and so does the longest chain
/// met so far, at 59.
const ROUNDS: u32 = 256;

/// Why the rounds are counted besides the cycles of the graph: the graph has to name every way a
/// walk can carry one contract into another, and a single one it misses leaves a contract that
/// grows by a step per round with nothing to end it.
#[derive(Default)]
pub(super) struct Overdue {
    moved: HashSet<FunctionId>,
    rounds: HashMap<FunctionId, u32>,
}
impl Overdue {
    pub(super) fn moved(&mut self, function: FunctionId) {
        self.moved.insert(function);
    }
    pub(super) fn end_round(&mut self) {
        for function in self.moved.drain() {
            *self.rounds.entry(function).or_default() += 1;
        }
    }
    pub(super) fn is(&self, function: FunctionId) -> bool {
        self.rounds
            .get(&function)
            .is_some_and(|&rounds| rounds >= ROUNDS)
    }
}

/// How a call joins the contract of its callee.
pub(super) struct Calls<'a> {
    program: &'a Program,
    graph: &'a super::super::call_graph::Analysis,
    cycles: &'a dependencies::Cycles,
    thresholds: &'a Thresholds,
}
impl<'a> Calls<'a> {
    pub(super) fn new(
        program: &'a Program,
        graph: &'a super::super::call_graph::Analysis,
        cycles: &'a dependencies::Cycles,
        thresholds: &'a Thresholds,
    ) -> Self {
        Self {
            program,
            graph,
            cycles,
            thresholds,
        }
    }
    pub(super) fn join(&self, summary: &mut Summary, call: &Site, overdue: bool) -> bool {
        let function = call.function;
        // A callee on a call cycle moves the fields its own relations are about, like one whose
        // inputs feed back into themselves.
        let widens = overdue || self.cycles.input(function);
        let snaps = widens || self.graph.recursive(function);
        summary.inputs(
            call,
            self.program.functions[&function].parameters.len(),
            widens.then_some(self.thresholds),
            snaps.then_some(self.thresholds),
            if overdue {
                0
            } else {
                exact_joins(self.graph, function)
            },
        )
    }
}
