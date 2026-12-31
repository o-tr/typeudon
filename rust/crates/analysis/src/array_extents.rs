//! Flow-sensitive lower bounds for local allocations and immutable parameters.
//! Origins are allocation ExprIds or incoming parameter identities, not heap slots.
//! Shrinking calls retain facts only for isolated origins or non-shrinking frames.
mod ownership;
use crate::array_kinds::{Kinds, copy_sources};
use crate::completion_flow::{SwitchWalk, no_fallthrough, switch_paths};
use crate::hir::visit::{self, Visit};
use crate::hir::*;
use typeudon_hir::actions::AssignedLocals;
use typeudon_hir::definitions::Definitions;
use typeudon_hir::flow::Answers;
use typeudon_hir::{HashMap, HashSet, StmtId};

// A lower bound is the least of up to two terms, each a constant plus, optionally, one
// immutable parameter's incoming minimum. Two terms are what a join of an incoming parameter
// with a reassigned array needs; dropping parameter terms is conservative.
#[derive(Clone, Copy, PartialEq, Eq, Default)]
struct Term {
    constant: u32,
    parameter: Option<BindingId>,
}
#[derive(Clone, Copy, Default, PartialEq)]
struct Bound {
    first: Term,
    second: Option<Term>,
}
impl Bound {
    fn constant(constant: u32) -> Self {
        Self {
            first: Term {
                constant,
                parameter: None,
            },
            second: None,
        }
    }
    fn parameter(binding: BindingId) -> Self {
        Self {
            first: Term {
                constant: 0,
                parameter: Some(binding),
            },
            second: None,
        }
    }
    fn least(self, parameter: &mut impl FnMut(BindingId) -> u32) -> u32 {
        self.terms()
            .map(|term| {
                let incoming = term.parameter.map_or(0, &mut *parameter);
                term.constant.saturating_add(incoming).min(i32::MAX as u32)
            })
            .min()
            .unwrap_or(0)
    }
    fn terms(self) -> impl Iterator<Item = Term> {
        std::iter::once(self.first).chain(self.second)
    }
    // The constant part every term guarantees.
    fn floor(self) -> u32 {
        self.terms().map(|term| term.constant).min().unwrap_or(0)
    }
    fn add(self, other: Self) -> Self {
        // A sum of two-term bounds would need four terms; the floor of the addend is a sound
        // lower bound for it, as is dropping a parameter term.
        let other = if other.second.is_some() {
            Self::constant(other.floor()).first
        } else {
            other.first
        };
        let sum = |term: Term| Term {
            constant: term
                .constant
                .saturating_add(other.constant)
                .min(i32::MAX as u32),
            parameter: term.parameter.or(other.parameter),
        };
        Self {
            first: sum(self.first),
            second: self.second.map(sum),
        }
    }
    fn join(self, other: Self) -> Self {
        let mut terms: Vec<Term> = Vec::with_capacity(4);
        for term in self.terms().chain(other.terms()) {
            match terms
                .iter_mut()
                .find(|known| known.parameter == term.parameter)
            {
                Some(known) => known.constant = known.constant.min(term.constant),
                None => terms.push(term),
            }
        }
        match terms[..] {
            [first] => Self {
                first,
                second: None,
            },
            [first, second] => Self {
                first,
                second: Some(second),
            },
            _ => Self::constant(self.floor().min(other.floor())),
        }
    }
}
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Origin {
    Allocation(ExprId),
    Parameter(BindingId),
    // The array a field read produced, bounded by the arrays written to the field. The walk keeps
    // the origin only for a read the mutation analysis found stable.
    Read(ExprId),
    // The array a binding holds after paths that bound it to different arrays met. Each merge
    // takes a fresh number, so an alias of an earlier merge keeps its own length.
    Merged(u32),
}
#[derive(Default)]
pub struct Analysis {
    reads: HashMap<ExprId, Bound>,
    /// `reads` before the reads of arrays that other code can alias are dropped. Why kept: with no
    /// operation that shortens an array anywhere in the program, a bound found for an aliased
    /// array still holds, since an alias can only lengthen it.
    aliased_reads: HashMap<ExprId, Bound>,
    initialized_reads: HashMap<ExprId, u32>,
    /// The least length the range solve proved at a read, which holds whatever the walk here
    /// follows.
    solved: HashMap<ExprId, u32>,
    /// The initialized prefix an immutable module array holds from its initializer on, for the
    /// reads that no presence-clearing write reaches (`array_mutation` decides which).
    module_prefixes: HashMap<BindingId, u32>,
    /// The initialized prefix of an array whose elements the walk knows from its construction (a
    /// literal, an argument, a module initializer) and that other code may still touch. Why apart
    /// from `initialized_reads`: that one is trusted without any further check, while this one
    /// holds only where `array_mutation::presence_preserved` says no write clears a position.
    gated_reads: HashMap<ExprId, u32>,
    /// The initialized prefix of an array each argument gave at every direct call, by callee.
    /// Rebuilt by every round of the walk.
    argument_prefixes: Vec<(FunctionId, Vec<Option<u32>>)>,
    /// The least initialized prefix an immutable required array parameter holds at entry, from
    /// what every direct call passes. The previous round's, so that every round starts from facts
    /// that were derived soundly; a parameter that has none holds no known prefix.
    parameter_prefixes: HashMap<BindingId, u32>,
    /// The expressions the flow of the program shows to be neither `null` nor `undefined`.
    present_values: HashSet<ExprId>,
    /// The expressions a fill may write without leaving an `undefined` element: never visited
    /// as `undefined`, and not dependent on an array element that may be absent.
    never_undefined_values: HashSet<ExprId>,
    /// Compound target reads proved defined by the same stored-value walk.
    defined_targets: HashSet<ExprId>,
    defined_local_reads: HashSet<ExprId>,
    field_minima: HashMap<ExprId, u32>,
    field_prefixes: HashMap<ExprId, u32>,
    stable_initialized_reads: HashMap<ExprId, u32>,
    /// The fixed-length arrays the walk found, whose length no code changes: the mutation analysis does
    /// not follow them, so nothing it says about a stable array applies.
    fixed_origins: HashSet<Origin>,
    owned_arrays: HashSet<BindingId>,
    /// Initial sizes at fresh expressions and isolated, size-preserving reads only.
    list_reads: HashMap<ExprId, u32>,
    owned_initializers: HashSet<ExprId>,
    isolated_reads: HashSet<ExprId>,
    /// The length the type of a read fixes (a fixed tuple), which no write of the program changes.
    tuple_rows: HashMap<ExprId, u32>,
    fresh_factories: HashMap<FunctionId, u32>,
    /// The least length of the array a function returns, where no operation of the program
    /// shortens that array: the array it returns is no shorter than it was at the return.
    returned_lengths: HashMap<FunctionId, u32>,
    /// The least initialized prefix the returned array has while `presence_preserved` holds.
    returned_prefixes: HashMap<FunctionId, u32>,
    /// The initialized prefix recorded at each return expression in the current round.
    return_prefixes: HashMap<ExprId, u32>,
    /// The parameter whose array a function returns grown by at least a constant, for every
    /// return: the call result is then no shorter than the argument passed plus that constant.
    returned_parameters: HashMap<FunctionId, (usize, u32)>,
    /// The bindings whose arrays no code of the program shortens (`array_mutation`); `None` when
    /// no array is shortened anywhere. Why here: the range solve takes this analysis and no other
    /// mutation fact, and a length relation over such an array survives every call.
    stable_arrays: Option<HashSet<BindingId>>,
    /// The object fields some read of which may hold an array that code shortens; `None` when no
    /// array is shortened anywhere.
    shrinkable_fields: Option<HashSet<(ShapeId, FieldId)>>,
    /// Whether `stable_arrays` was set; the default analysis shortens everything.
    mutation_known: bool,
    /// `array_mutation::Analysis::stores_unproven_read`, where no prefix then shows a position
    /// present.
    read_stored: bool,
    /// The compound statements other events may run in the middle of, where some code shortens
    /// an array: such an event may shorten one the statement does not name.
    suspending: HashSet<StmtId>,
    /// The `try` statements that may wait or call a sliced callee.
    try_suspends: HashSet<StmtId>,
}
impl Analysis {
    /// Whether no code of the program shortens an array this binding holds.
    pub fn stable_array(&self, id: BindingId) -> bool {
        self.mutation_known
            && self
                .stable_arrays
                .as_ref()
                .is_none_or(|stable| stable.contains(&id))
    }
    /// Whether no code of the program shortens an array this field holds.
    pub fn stable_field(&self, shape: ShapeId, field: FieldId) -> bool {
        self.mutation_known
            && self
                .shrinkable_fields
                .as_ref()
                .is_none_or(|shrinkable| !shrinkable.contains(&(shape, field)))
    }
    pub fn isolated_read(&self, read: ExprId) -> bool {
        self.isolated_reads.contains(&read)
    }
    /// Whether the type of the read fixes its length, which nothing shortens.
    pub fn tuple_row(&self, read: ExprId) -> bool {
        self.tuple_rows.contains_key(&read)
    }
    pub(crate) fn value_present(&self, value: &Expr) -> bool {
        self.present_values.contains(&value.id)
    }
    pub(crate) fn value_never_undefined(&self, value: &Expr) -> bool {
        self.never_undefined_values.contains(&value.id)
    }
    /// Every indexed explicit or implicit local read has an evaluated receipt.
    pub(crate) fn local_reads_defined(&self, reads: &[ExprId], targets: &[ExprId]) -> bool {
        reads.iter().all(|id| self.defined_local_reads.contains(id))
            && targets.iter().all(|id| self.defined_targets.contains(id))
    }
    pub(crate) fn target_defined(&self, target: &Expr) -> bool {
        self.defined_targets.contains(&target.id)
    }
    pub fn stable_initialized_prefix(&self, read: ExprId) -> Option<u32> {
        self.stable_initialized_reads.get(&read).copied()
    }
    pub fn stores_unproven_read(&self) -> bool {
        self.read_stored
    }
    pub fn initialized_prefix(&self, read: ExprId) -> Option<u32> {
        self.initialized_reads.get(&read).copied()
    }
    /// The prefix a read has at best, valid only where presence is preserved.
    pub fn gated_prefix(&self, read: ExprId) -> Option<u32> {
        self.gated_reads.get(&read).copied()
    }

    /// The least length of the array `source` gives, a parameter it names counting as `parameter`.
    /// Why the unfiltered reads where nothing shortens an array: see `aliased_reads`.
    fn length_of(
        &self,
        source: &Source,
        shrinks: bool,
        parameter: &mut impl FnMut(BindingId) -> u32,
    ) -> u32 {
        match source {
            Source::Read(id) => {
                let reads = if shrinks {
                    &self.reads
                } else {
                    &self.aliased_reads
                };
                let walked = reads.get(id).map_or(0, |bound| bound.least(parameter));
                walked.max(self.solved.get(id).copied().unwrap_or(0))
            }
            Source::Field(id) => self.field_minima.get(id).copied().unwrap_or(0),
            Source::Fresh(length) => *length,
            Source::Call(function) => self.returned_lengths.get(function).copied().unwrap_or(0),
        }
    }
    /// The least length each array parameter of a function that only call expressions enter holds at
    /// entry: the least of what every call passes, with a parameter an argument names resolved the
    /// same way. A parameter of a function something else can enter, one no call reaches, or one
    /// a call leaves without an argument is unbounded below, so it resolves to 0.
    /// Why a descending fixpoint: a recursive call passes the caller's own parameter, whose bound
    /// is what the iteration is still lowering.
    pub fn parameter_minima(&self, program: &Program) -> HashMap<BindingId, u32> {
        let open = crate::call_graph::open_functions_following_dispatch(program);
        let mut sites = CallSites {
            program,
            open: &open,
            sites: Vec::new(),
        };
        visit::program(&mut sites, program);
        let mut bound: HashMap<BindingId, u32> = HashMap::default();
        let mut reached: HashSet<BindingId> = HashSet::default();
        for (callee, arguments) in &sites.sites {
            for (index, parameter) in program.functions[callee].parameters.iter().enumerate() {
                match arguments.get(index) {
                    Some(_) => {
                        reached.insert(parameter.binding);
                    }
                    None => {
                        bound.insert(parameter.binding, 0);
                    }
                }
            }
        }
        for function in program.functions.values().filter(|f| open.contains(&f.id)) {
            for parameter in &function.parameters {
                bound.insert(parameter.binding, 0);
            }
        }
        for binding in &reached {
            bound.entry(*binding).or_insert(i32::MAX as u32);
        }
        let mut stable = false;
        for _ in 0..64 {
            stable = true;
            for (callee, arguments) in &sites.sites {
                for (index, parameter) in program.functions[callee].parameters.iter().enumerate() {
                    let Some(argument) = arguments.get(index) else {
                        continue;
                    };
                    let current = bound[&parameter.binding];
                    let passed = self
                        .length_of(argument, program.arrays_may_shrink, &mut |binding| {
                            bound.get(&binding).copied().unwrap_or(0)
                        })
                        .min(current);
                    if passed < current {
                        bound.insert(parameter.binding, passed);
                        stable = false;
                    }
                }
            }
            if stable {
                break;
            }
        }
        if !stable {
            bound.clear();
        }
        bound
    }

    /// The least prefix each parameter of a function that only direct calls enter holds at entry:
    /// the least of what the calls of the last round passed. A call that passed an array with no
    /// known prefix, or no argument, leaves the parameter without one.
    fn entry_prefixes(
        &self,
        program: &Program,
        open: &HashSet<FunctionId>,
    ) -> HashMap<BindingId, u32> {
        // Why the count: a site the walk did not enter has no recorded argument, and would
        // otherwise not lower the least.
        let mut sites = CallSites {
            program,
            open,
            sites: Vec::new(),
        };
        visit::program(&mut sites, program);
        let mut expected: HashMap<FunctionId, usize> = HashMap::default();
        for (callee, _) in &sites.sites {
            *expected.entry(*callee).or_default() += 1;
        }
        let mut seen: HashMap<FunctionId, usize> = HashMap::default();
        for (callee, _) in &self.argument_prefixes {
            *seen.entry(*callee).or_default() += 1;
        }
        let mut least: HashMap<BindingId, Option<u32>> = HashMap::default();
        for (callee, prefixes) in &self.argument_prefixes {
            if open.contains(callee) || seen.get(callee) != expected.get(callee) {
                continue;
            }
            for (index, parameter) in program.functions[callee].parameters.iter().enumerate() {
                let passed = prefixes.get(index).copied().flatten();
                let entry = least.entry(parameter.binding).or_insert(passed);
                *entry = entry.zip(passed).map(|(a, b)| a.min(b));
            }
        }
        least
            .into_iter()
            .filter_map(|(binding, prefix)| Some((binding, prefix.filter(|prefix| *prefix > 0)?)))
            .collect()
    }

    /// The allocation itself, before any binding or join. Only a fixed
    /// allocation can give the emitter a bound to carry with the value.
    pub fn fixed_allocation_minimum(&self, id: ExprId) -> Option<u32> {
        if !self.fixed_origins.contains(&Origin::Allocation(id)) {
            return None;
        }
        self.reads.get(&id).map(|bound| bound.floor())
    }

    pub fn minimum(
        &self,
        read: ExprId,
        mut parameter: impl FnMut(BindingId) -> u32,
    ) -> Option<u32> {
        self.reads
            .get(&read)
            .map(|bound| bound.least(&mut parameter))
            .into_iter()
            .chain(self.tuple_rows.get(&read).copied())
            .chain(self.solved.get(&read).copied())
            .max()
    }
}
#[derive(Clone, Default)]
struct State {
    // A settled cell retains the value it was given even if the caller
    // rebinds its local. Never evaluate the operand again at the read.
    settled: HashMap<ExprId, (Origin, Bound)>,
    // Snapshots dropped by a wait or summary cannot return through another join path.
    invalid_settled: HashSet<ExprId>,
    bindings: HashMap<BindingId, Origin>,
    lengths: HashMap<Origin, Bound>,
    initialized: HashMap<Origin, u32>,
    // The origins whose prefix in `initialized` is gated (see `Analysis::gated_reads`).
    gated: HashSet<Origin>,
    constants: HashMap<BindingId, u32>,
    merges: u32,
    terminated: bool,
}
impl State {
    // A loop or exception summary can skip an intervening wait. A minimum
    // captured for a cell must not outlive that path's prefix facts.
    fn forget_prefixes(&mut self) {
        self.initialized.clear();
        self.invalid_settled.extend(self.settled.keys().copied());
        self.settled.clear();
    }

    fn bind(&mut self, binding: BindingId, origin: Option<Origin>) {
        self.bindings.remove(&binding);
        if let Some(origin) = origin {
            self.bindings.insert(binding, origin);
        }
    }
    /// At a statement boundary no expression is holding a temporary origin. The only origins
    /// another statement can refer to are those held by local bindings. Rebuild from those roots
    /// rather than cloning every field read or allocation the preceding expressions evaluated.
    fn discard_unbound_origins(&mut self) {
        let mut lengths = HashMap::default();
        let mut initialized = HashMap::default();
        for origin in self.bindings.values() {
            if let Some(&length) = self.lengths.get(origin) {
                lengths.insert(*origin, length);
            }
            if let Some(&prefix) = self.initialized.get(origin) {
                initialized.insert(*origin, prefix);
            }
        }
        self.lengths = lengths;
        self.initialized = initialized;
    }
    fn join(mut left: Self, right: Self) -> Self {
        if left.terminated {
            return right;
        }
        if right.terminated {
            return left;
        }
        // A binding that held different arrays on the two paths holds a merged array whose
        // length is the shorter of the two.
        let mut merged = Vec::new();
        left.bindings.retain(|binding, origin| {
            let Some(other) = right.bindings.get(binding) else {
                return false;
            };
            if other == origin {
                return true;
            }
            if let (Some(a), Some(b)) = (left.lengths.get(origin), right.lengths.get(other)) {
                merged.push((*binding, a.join(*b)));
            }
            false
        });
        left.lengths.retain(|origin, length| {
            if let Some(other) = right.lengths.get(origin) {
                *length = length.join(*other);
                true
            } else {
                false
            }
        });
        // Numbers taken on different paths may coincide; a binding that holds such an origin
        // on both paths is bounded by the shorter of the two, which stays a lower bound.
        left.merges = left.merges.max(right.merges);
        for (binding, length) in merged {
            let origin = Origin::Merged(left.merges);
            left.merges += 1;
            left.bindings.insert(binding, origin);
            left.lengths.insert(origin, length);
        }
        // Gated on either path: the facts of an origin are only as strong as the weaker path's.
        left.gated.extend(right.gated.iter().copied());
        left.initialized.retain(|origin, prefix| {
            if let Some(other) = right.initialized.get(origin) {
                *prefix = (*prefix).min(*other);
                true
            } else {
                false
            }
        });
        left.invalid_settled
            .extend(right.invalid_settled.iter().copied());
        for (id, fact) in right.settled {
            if let Some(existing) = left.settled.get(&id) {
                if *existing != fact {
                    left.settled.remove(&id);
                    left.invalid_settled.insert(id);
                }
            } else {
                left.settled.insert(id, fact);
            }
        }
        left.settled
            .retain(|id, _| !left.invalid_settled.contains(id));
        left.constants
            .retain(|binding, value| right.constants.get(binding) == Some(value));
        left
    }
}
/// Whether evaluating the expression can run a call or construct an object, which may change an
/// array an earlier operand read.
fn has_call(expr: &Expr) -> bool {
    struct Calls(bool);
    impl Visit for Calls {
        fn expr(&mut self, expr: &Expr) {
            if matches!(expr.kind, ExprKind::Call { .. } | ExprKind::New { .. }) {
                self.0 = true;
            }
            visit::walk_expr(self, expr);
        }
    }
    let mut calls = Calls(false);
    calls.expr(expr);
    calls.0
}
/// The elements an immutable module array starts with, all present: an array literal of present
/// values, or a constant that names such an array. Why initialization order is enough: a module
/// constant is initialized before any function reads it, and the binding cannot be reassigned.
fn module_initial_prefixes(
    program: &Program,
    present: &HashSet<ExprId>,
) -> HashMap<BindingId, u32> {
    let mut prefixes: HashMap<BindingId, u32> = HashMap::default();
    let definitions = Definitions::of(program);
    for declaration in program.modules.iter().filter(|d| !d.binding.mutable) {
        match &definitions.root(declaration).initializer.kind {
            ExprKind::Array { items, .. }
                if items.iter().all(|item| match item {
                    ArrayItem::Element(value) => present.contains(&definitions.resolve(value).id),
                    ArrayItem::Spread(_) | ArrayItem::Guarded { .. } => false,
                }) =>
            {
                if let Ok(length) = u32::try_from(items.len())
                    && length > 0
                    && length <= i32::MAX as u32
                {
                    prefixes.insert(declaration.binding.id, length);
                }
            }
            _ => {}
        }
    }
    prefixes
}

fn constant(expr: &Expr, state: &State) -> Option<u32> {
    match expr.kind {
        ExprKind::Local(binding) => state.constants.get(&binding).copied(),
        _ => constant_count(expr),
    }
}

/// Positions added on normal completion. A hole has one source operand, but
/// contributes a position regardless of the value (or width) of any element.
/// A dense walk that emits no hole append cannot reach that arm.
pub(crate) fn appended_positions(target: &CallTarget, arguments: &[Expr]) -> Option<usize> {
    match target {
        CallTarget::Host(HostCall::ArrayPush) => Some(arguments.len()),
        CallTarget::Host(HostCall::ArrayPushHole) => Some(1),
        CallTarget::Host(_) | CallTarget::Project { .. } => None,
    }
}

/// Initial item count, independent of the backing storage capacity.
fn list_length(target: &NewTarget, arguments: &[Expr]) -> Option<u32> {
    match target {
        NewTarget::ListOf(_) => u32::try_from(arguments.len()).ok(),
        NewTarget::List(_) => constant_count(arguments.first()?),
        _ => None,
    }
}

/// A constant that is a length or a count.
fn constant_count(expr: &Expr) -> Option<u32> {
    let value = typeudon_hir::constant::closed(expr)?.integer()?;
    u32::try_from(value)
        .ok()
        .filter(|value| *value <= i32::MAX as u32)
}

/// What the stored values show of the expressions of a program.
#[derive(Clone)]
struct StoredPresence {
    never_undefined: HashSet<ExprId>,
    targets: HashSet<ExprId>,
    local_reads: HashSet<ExprId>,
}

fn stored_presence(answers: &Answers<'_>) -> StoredPresence {
    let program = answers.program();
    let flow = crate::refine::stored_values(answers);
    let (candidates, _) = flow.never_absent_values();
    let targets = flow.defined_targets();
    let local_reads = flow.defined_reads();
    if candidates.is_empty() {
        return StoredPresence {
            never_undefined: HashSet::default(),
            targets,
            local_reads,
        };
    }
    let stores = crate::refine::Stores::of(answers, &HashSet::default(), &HashSet::default());
    #[derive(Default)]
    struct ById(HashMap<ExprId, Expr>);
    impl Visit for ById {
        fn expr(&mut self, expr: &Expr) {
            self.0.insert(expr.id, expr.clone());
            visit::walk_expr(self, expr);
        }
    }
    let mut by_id = ById::default();
    visit::program(&mut by_id, program);
    let values = candidates
        .into_iter()
        .filter(|id| {
            by_id.0.get(id).is_some_and(|value| {
                let absence = stores.absence(value);
                !absence.stored && absence.elements.is_empty()
            })
        })
        .collect();
    StoredPresence {
        never_undefined: values,
        targets,
        local_reads,
    }
}

/// `present` holds the expressions the presence analysis certified (`refine::Analysis::present_values`).
pub fn analyze(
    program: &Program,
    mutations: &super::array_mutation::Analysis,
    present: HashSet<ExprId>,
) -> Analysis {
    let field_proof = crate::proof::PreparedFieldProof::new(program);
    analyze_with_field_proof(&field_proof, mutations, present, Default::default(), |_| {
        false
    })
}

/// [`analyze`] of the program `field_proof` was prepared from, for a caller that asks more field
/// proofs of the same program.
pub fn analyze_with_field_proof(
    field_proof: &crate::proof::PreparedFieldProof<'_>,
    mutations: &super::array_mutation::Analysis,
    present: HashSet<ExprId>,
    solved: HashMap<ExprId, u32>,
    covered: impl Fn(ExprId) -> bool,
) -> Analysis {
    let program = field_proof.program();
    let open = crate::call_graph::open_functions(program);
    let (field_minima, field_prefixes) = field_proof.array_bounds(&Analysis::default(), mutations);
    let StoredPresence {
        never_undefined: never_undefined_values,
        targets: defined_targets,
        local_reads: defined_local_reads,
    } = StoredPresence::clone(&field_proof.answers().of(stored_presence));
    let mut analysis = Analysis {
        solved,
        present_values: present,
        never_undefined_values,
        defined_targets,
        defined_local_reads,
        field_minima,
        field_prefixes,
        ..Analysis::default()
    };
    analysis.module_prefixes = module_initial_prefixes(program, &analysis.present_values);
    analysis.stable_arrays = mutations.stable_bindings();
    analysis.shrinkable_fields = shrinkable_fields(program, mutations);
    analysis.mutation_known = true;
    analysis.read_stored = mutations.stores_unproven_read();
    analysis.try_suspends = crate::suspension::suspending_tries(program);
    if program.arrays_may_shrink {
        analysis.suspending = crate::suspension::suspending_statements(program);
    }
    analysis.tuple_rows = program
        .tuple_rows
        .iter()
        .map(|(&id, &length)| (id, u32::try_from(length).unwrap_or(u32::MAX)))
        .collect();
    let kinds = Kinds::new(program);
    for _ in 0..=program.functions.len() {
        // The facts of a round come from the factory prefixes the previous round settled on and
        // from nothing else. Carrying a read's fact over from an earlier round would keep what was
        // derived from smaller prefixes (a loop the walk does not enter is never revisited), and
        // would be sound only if no round ever derived less than the one before it.
        analysis.reads.clear();
        analysis.initialized_reads.clear();
        analysis.gated_reads.clear();
        analysis.argument_prefixes.clear();
        analysis.isolated_reads.clear();
        analysis.stable_initialized_reads.clear();
        analysis.list_reads.clear();
        analysis.return_prefixes.clear();
        let owned = ownership::collect(
            program,
            &analysis.fresh_factories,
            &analysis.present_values,
            &mut analysis.list_reads,
        );
        analysis.owned_arrays = owned.keys().copied().collect();
        analysis.owned_initializers = owned
            .values()
            .map(|candidate| candidate.initializer)
            .collect();
        for candidate in owned.values() {
            for &read in &candidate.reads {
                analysis
                    .stable_initialized_reads
                    .entry(read)
                    .and_modify(|prefix| *prefix = (*prefix).max(candidate.baseline))
                    .or_insert(candidate.baseline);
            }
        }
        for function in program.functions.values() {
            let mut state = State::default();
            for parameter in &function.parameters {
                // Why no stability test for a typed array: its length never changes.
                // Why a default too: the entry bound of a parameter is the length of the array the
                // call passed or the default built, which is what a call site resolves it to.
                if (matches!(parameter.ty.payload, Some(PayloadKind::TypedArray(_)))
                    || (matches!(parameter.ty.payload, Some(PayloadKind::Array(_)))
                        && (mutations.function_stable(function.id)
                            || mutations.stable_binding(parameter.binding))))
                {
                    let origin = Origin::Parameter(parameter.binding);
                    state.bind(parameter.binding, Some(origin));
                    if matches!(parameter.ty.payload, Some(PayloadKind::TypedArray(_))) {
                        analysis.fixed_origins.insert(origin);
                    }
                    state
                        .lengths
                        .insert(origin, Bound::parameter(parameter.binding));
                    if let Some(&prefix) = analysis.parameter_prefixes.get(&parameter.binding) {
                        state.initialized.insert(origin, prefix);
                        state.gated.insert(origin);
                    }
                }
            }
            let mut walk = Walk(
                &mut analysis,
                mutations,
                mutations.function_stable(function.id),
                true,
                Some(&kinds),
            );
            // Immutable required array parameters carry symbolic incoming minima;
            // defaults and object field initializers do not create local origins.
            walk.block(&function.body, &mut state);
        }
        analysis.aliased_reads = analysis.reads.clone();
        let mut changed = false;
        for function in program.functions.values() {
            let Some(returns) = returned_values(function) else {
                continue;
            };
            // Why per return: a program that shortens arrays somewhere still keeps the length of
            // an array no shortening operation can reach, and the caller may shorten what it gets.
            let least = returns
                .iter()
                .map(|(id, value)| {
                    // Why a local or fresh array needs no stability test here: whatever shortens
                    // it after the return is a shortening of the array the caller reads, and every
                    // read of it is tested for stability where it is used.
                    if program.arrays_may_shrink
                        && !mutations.stable_expr(*id)
                        && !matches!(value, Source::Fresh(_) | Source::Read(_))
                    {
                        0
                    } else {
                        analysis.length_of(value, program.arrays_may_shrink, &mut |_| 0)
                    }
                })
                .min()
                .filter(|least| *least > 0);
            if let Some(least) = least
                && analysis.returned_lengths.get(&function.id) != Some(&least)
            {
                analysis.returned_lengths.insert(function.id, least);
                changed = true;
            }
        }
        for function in program.functions.values() {
            let Some(returns) = returned_values(function) else {
                continue;
            };
            let reads = if program.arrays_may_shrink {
                &analysis.reads
            } else {
                &analysis.aliased_reads
            };
            let mut found: Option<(BindingId, u32)> = None;
            let mut consistent = !returns.is_empty();
            for (id, source) in &returns {
                let bound = match source {
                    Source::Read(read)
                        if !program.arrays_may_shrink || mutations.stable_expr(*id) =>
                    {
                        reads.get(read)
                    }
                    // Why the call's own read: it holds the argument's bound the walk found.
                    Source::Call(_) if !program.arrays_may_shrink || mutations.stable_expr(*id) => {
                        reads.get(id)
                    }
                    _ => None,
                };
                let Some(bound) = bound else {
                    consistent = false;
                    break;
                };
                let Some(binding) = bound.first.parameter else {
                    consistent = false;
                    break;
                };
                if bound
                    .second
                    .is_some_and(|term| term.parameter != Some(binding))
                {
                    consistent = false;
                    break;
                }
                let constant = bound.floor();
                found = match found {
                    None => Some((binding, constant)),
                    Some((other, least)) if other == binding => {
                        Some((binding, least.min(constant)))
                    }
                    Some(_) => {
                        consistent = false;
                        break;
                    }
                };
            }
            let entry = found
                .filter(|_| consistent)
                .and_then(|(binding, constant)| {
                    let index = function
                        .parameters
                        .iter()
                        .position(|parameter| parameter.binding == binding)?;
                    Some((index, constant))
                });
            if analysis.returned_parameters.get(&function.id).copied() != entry {
                match entry {
                    Some(entry) => analysis.returned_parameters.insert(function.id, entry),
                    None => analysis.returned_parameters.remove(&function.id),
                };
                changed = true;
            }
        }
        for candidate in owned.values().filter(|candidate| candidate.factory) {
            let prefix = candidate
                .returns
                .iter()
                .map(|read| {
                    // The range walk may prove a complete growing array
                    // at this exact return. Its lower length is then an
                    // initialized prefix, transported by this same owned
                    // factory census (never by the declared return type).
                    let solved = if covered(*read) {
                        analysis.solved.get(read).copied().unwrap_or(0)
                    } else {
                        0
                    };
                    analysis
                        .stable_initialized_reads
                        .get(read)
                        .copied()
                        .unwrap_or(0)
                        .max(solved)
                })
                .min()
                .unwrap_or(0);
            if analysis.fresh_factories.get(&candidate.function) != Some(&prefix) {
                analysis.fresh_factories.insert(candidate.function, prefix);
                changed = true;
            }
        }
        let mut returned_prefixes = HashMap::default();
        for function in program.functions.values() {
            let Some(returns) = returned_values(function) else {
                continue;
            };
            let prefix = returns
                .iter()
                .map(|(id, _)| analysis.return_prefixes.get(id).copied().unwrap_or(0))
                .min()
                .unwrap_or(0);
            if prefix > 0 {
                returned_prefixes.insert(function.id, prefix);
            }
        }
        if returned_prefixes != analysis.returned_prefixes {
            analysis.returned_prefixes = returned_prefixes;
            changed = true;
        }
        // Why again each round: the minimum of a field holding an array an initializer builds
        // in a loop is the length the walk found for the local written to it.
        let (field_minima, field_prefixes) = field_proof.array_bounds(&analysis, mutations);
        if field_minima != analysis.field_minima || field_prefixes != analysis.field_prefixes {
            analysis.field_minima = field_minima;
            analysis.field_prefixes = field_prefixes;
            changed = true;
        }
        let prefixes = analysis.entry_prefixes(program, &open);
        if prefixes != analysis.parameter_prefixes {
            analysis.parameter_prefixes = prefixes;
            changed = true;
        }
        if !changed {
            break;
        }
    }
    analysis
}
struct Walk<'a>(
    &'a mut Analysis,
    &'a super::array_mutation::Analysis,
    bool,
    /// Whether the body of a loop is visited, which the unit tests of single statements skip.
    bool,
    Option<&'a Kinds>,
);
struct ExtentCases<'w, 'a, 'c> {
    walk: &'w mut Walk<'a>,
    cases: &'c [SwitchCase],
}
impl SwitchWalk for ExtentCases<'_, '_, '_> {
    type State = State;

    fn cases(&self) -> &[SwitchCase] {
        self.cases
    }

    fn test(&mut self, case: usize, state: Option<State>) -> Option<State> {
        let mut state = state?;
        self.walk.expr(self.cases[case].test.as_ref()?, &mut state);
        // The tested value is not a later expression's array origin.
        state.discard_unbound_origins();
        Some(state)
    }

    fn body(&mut self, case: usize, state: Option<State>) -> Option<State> {
        let mut state = state?;
        for statement in &self.cases[case].body {
            self.walk.stmt(statement, &mut state);
        }
        (!state.terminated).then_some(state)
    }

    fn join(&self, left: Option<State>, right: Option<State>) -> Option<State> {
        match (left, right) {
            (Some(left), Some(right)) => Some(State::join(left, right)),
            (state, None) | (None, state) => state,
        }
    }
}
impl Walk<'_> {
    fn block(&mut self, block: &Block, state: &mut State) {
        for stmt in &block.statements {
            self.stmt(stmt, state);
        }
        for binding in &block.bindings {
            state.bindings.remove(&binding.id);
        }
    }
    fn stmt(&mut self, stmt: &Stmt, state: &mut State) {
        if state.terminated {
            return;
        }
        match &stmt.kind {
            StmtKind::Try {
                body,
                catch,
                finalizer,
                ..
            } => {
                // Reset origins as well as bounds: aliases can be rebound
                // before throwing, and a successful fill may not complete.
                // Why the body starts from the state at entry: every statement of it runs after
                // that state and the walk follows the assignments between. A catch or finally
                // block may start after any of them: it keeps the arrays the statement does not
                // rebind, as long as nothing in it shortens an array.
                let mut body_state = state.clone();
                self.block(body, &mut body_state);
                let mut after = state.clone();
                let shrink_free = self.keeps_lengths(stmt);
                Self::forget_loop(stmt, &mut after, shrink_free);
                // Why restored: an array no run shrinks keeps the length it had at entry, whatever
                // the statement shortens elsewhere.
                if !shrink_free {
                    for (origin, length) in &mut after.lengths {
                        let stable = match origin {
                            Origin::Allocation(id) => self.1.stable_expr(*id),
                            Origin::Parameter(binding) => self.1.stable_binding(*binding),
                            _ => false,
                        };
                        if stable && let Some(entry) = state.lengths.get(origin) {
                            *length = *entry;
                        }
                    }
                }
                let mut branches = Vec::new();
                for block in catch.iter().chain(finalizer.iter()) {
                    let mut branch = after.clone();
                    self.block(block, &mut branch);
                    branches.push(branch);
                }
                if !self.0.try_suspends.contains(&stmt.id) {
                    let mut settled = state.settled.clone();
                    let mut conflicts = HashSet::default();
                    for branch in std::iter::once(&body_state).chain(branches.iter()) {
                        for (id, fact) in &branch.settled {
                            if conflicts.contains(id) {
                                continue;
                            }
                            match settled.get(id) {
                                Some(existing) if existing != fact => {
                                    conflicts.insert(*id);
                                }
                                Some(_) => {}
                                None => {
                                    settled.insert(*id, *fact);
                                }
                            }
                        }
                    }
                    for id in conflicts {
                        settled.remove(&id);
                        after.invalid_settled.insert(id);
                    }
                    for id in settled.keys() {
                        after.invalid_settled.remove(id);
                    }
                    after.settled = settled;
                }
                *state = after;
            }
            StmtKind::Throw(value) => {
                self.expr(value, state);
                state.terminated = true;
            }
            StmtKind::Block(block) => self.block(block, state),
            StmtKind::Declare(declarations) => {
                for declaration in declarations {
                    let origin = self.expr(&declaration.initializer, state);
                    let id = declaration.binding.id;
                    state.bind(id, origin);
                    if !declaration.binding.mutable
                        && let Some(n) = constant(&declaration.initializer, state)
                    {
                        state.constants.insert(id, n);
                    }
                }
            }
            StmtKind::Eval(value) => {
                self.expr(value, state);
            }
            StmtKind::Return(value) => {
                if let Some(value) = value {
                    let origin = self.expr(value, state);
                    if let Some(origin) = origin
                        && let Some(&prefix) = state.initialized.get(&origin)
                        && prefix > 0
                        && self.1.presence_preserved(value.id)
                    {
                        self.0
                            .return_prefixes
                            .entry(value.id)
                            .and_modify(|known| *known = (*known).min(prefix))
                            .or_insert(prefix);
                    }
                }
                state.terminated = true;
            }
            StmtKind::Break | StmtKind::Continue => state.terminated = true,
            StmtKind::Empty => {}
            StmtKind::If { test, yes, no } => {
                self.expr(test, state);
                // The condition's value is discarded, so its temporary origins must not be
                // carried into every nested branch's snapshot.
                state.discard_unbound_origins();
                let mut a = state.clone();
                // Why the test narrows no length here: a later operand can shorten the array an
                // earlier one measured. The range walk follows the operands in order, and what it
                // proves reaches a read through `solved`.
                self.stmt(yes, &mut a);
                if let Some(no) = no {
                    self.stmt(no, state);
                }
                *state = State::join(a, std::mem::take(state));
            }
            StmtKind::While { .. }
            | StmtKind::DoWhile { .. }
            | StmtKind::For { .. }
            | StmtKind::ForOf { .. }
            | StmtKind::Switch { .. } => {
                let walked = self.visit_loop_body(stmt, state);
                let shrink_free = walked && self.keeps_lengths(stmt);
                Self::forget_loop(stmt, state, shrink_free);
            }
        }
    }
    /// Whether no array gets shorter while the statement runs: neither its own code nor, at a
    /// suspension, another event's.
    fn keeps_lengths(&self, stmt: &Stmt) -> bool {
        self.3 && !self.0.suspending.contains(&stmt.id) && self.1.statement_shrink_free(stmt)
    }
    /// Walks a loop with the lengths the arrays had on entry, which hold on every iteration when
    /// nothing in the loop, a call included, shortens an array and the bindings the loop assigns
    /// are left out. Why not the prefix facts: a store or push in the body changes how much of an
    /// array is initialized, and the next iteration starts from that. The state after the loop is
    /// settled by `forget_loop`; this one is discarded.
    fn visit_loop_body(&mut self, stmt: &Stmt, state: &State) -> bool {
        // Why a suspending `switch` is walked and a suspending loop is not: a case runs in order,
        // where the `await` arm drops what was known, but a later pass of a loop starts after the
        // wait of an earlier one. Code generation counts the whole loop as after that wait, and
        // would refuse a store recorded here as inside instead of giving its array holes.
        let in_order = matches!(stmt.kind, StmtKind::Switch { .. });
        if !(self.keeps_lengths(stmt) || in_order && self.3 && self.1.statement_shrink_free(stmt)) {
            return false;
        }
        let mut writes = AssignedLocals::default();
        writes.stmt(stmt);
        let mut entry = state.clone();
        entry
            .bindings
            .retain(|binding, _| !writes.0.contains(binding));
        entry
            .constants
            .retain(|binding, _| !writes.0.contains(binding));
        let kept: HashSet<Origin> = entry.bindings.values().copied().collect();
        entry.lengths.retain(|origin, _| kept.contains(origin));
        entry.forget_prefixes();
        match &stmt.kind {
            StmtKind::While { test, body } => {
                self.expr(test, &mut entry);
                self.stmt(body, &mut entry);
            }
            // Why the body first: the first iteration runs it before the test, so a length the
            // test grows is not yet there when the body stores.
            // The test is walked from the entry state, not the state the body ends in: a
            // `continue` reaches it from the middle of the body, and the end of the body can
            // describe only the paths that did not.
            StmtKind::DoWhile { body, test } => {
                let mut tested = entry.clone();
                self.stmt(body, &mut entry);
                self.expr(test, &mut tested);
            }
            StmtKind::For {
                init,
                test,
                update,
                body,
            } => {
                match init {
                    Some(ForInit::Declarations(declarations)) => {
                        for declaration in declarations {
                            let origin = self.expr(&declaration.initializer, &mut entry);
                            // Why not bound when the loop assigns it: the update clause rebinds
                            // it, so later iterations hold another array than the initializer.
                            if !writes.0.contains(&declaration.binding.id) {
                                entry.bind(declaration.binding.id, origin);
                            }
                        }
                    }
                    Some(ForInit::Expression(expression)) => {
                        self.expr(expression, &mut entry);
                    }
                    None => {}
                }
                if let Some(test) = test {
                    self.expr(test, &mut entry);
                }
                // Why the update does not follow the body: see the do-while arm.
                let mut updated = entry.clone();
                self.stmt(body, &mut entry);
                if let Some(update) = update {
                    self.expr(update, &mut updated);
                }
            }
            StmtKind::ForOf { iterable, body, .. } => {
                self.expr(iterable, &mut entry);
                self.stmt(body, &mut entry);
            }
            StmtKind::Switch {
                discriminant,
                cases,
            } => {
                self.expr(discriminant, &mut entry);
                entry.discard_unbound_origins();
                // The caller forgets the end state independently; only the
                // case entrances and normal fallthrough affect these reads.
                switch_paths(&mut ExtentCases { walk: self, cases }, Some(entry));
            }
            _ => {}
        }
        true
    }
    // What the analysis knows after a statement it does not follow. An allocation site can
    // denote a different object on each iteration, so it is never reused inside the body; a
    // binding the statement does not assign still holds the array it held before, and only the
    // length of that array can have changed, down to nothing. Why the array stays with a length of
    // zero: the range walk records the lengths of the locals that have an extent here. A statement
    // that shortens no array (`shrink_free`) leaves the lengths of those arrays as lower bounds,
    // which only an assignment could change.
    fn forget_loop(stmt: &Stmt, state: &mut State, shrink_free: bool) {
        let mut writes = AssignedLocals::default();
        writes.stmt(stmt);
        state
            .bindings
            .retain(|binding, _| !writes.0.contains(binding));
        state
            .constants
            .retain(|binding, _| !writes.0.contains(binding));
        let kept: HashSet<Origin> = state.bindings.values().copied().collect();
        state.lengths.retain(|origin, _| kept.contains(origin));
        if !shrink_free {
            for length in state.lengths.values_mut() {
                *length = Bound::constant(0);
            }
        }
        state.forget_prefixes();
    }
    fn place(&mut self, place: &Place, state: &mut State) {
        match place {
            Place::Field { receiver, .. } => {
                if let Some(receiver) = receiver {
                    self.expr(receiver, state);
                }
            }
            Place::Index { array, index } => {
                let origin = self.expr(array, state);
                // Why only a store: a store through `this.field[i]` has no alias whose read could
                // carry the length, while a length read of the field keeps the facts it had.
                if matches!(
                    array.kind,
                    ExprKind::Get {
                        target: FieldTarget::Object { .. } | FieldTarget::Behavior(_),
                        ..
                    }
                ) && let Some(origin) = origin
                    && let Some(length) = state.lengths.get(&origin)
                {
                    self.0.reads.insert(array.id, *length);
                }
                self.expr(index, state);
                if has_call(index) {
                    self.0.gated_reads.remove(&array.id);
                }
            }
            Place::Local(_) | Place::Module(_) => {}
        }
    }
    fn expr(&mut self, expr: &Expr, state: &mut State) -> Option<Origin> {
        let origin = self.expr_inner(expr, state);
        // The cell does not convey the source's hole flags to the density
        // solve. Limit the transferable minimum to the prefix known present
        // and preserved. The wait still discards presence itself.
        if self.1.settled_operand(expr.id)
            && self.1.presence_preserved(expr.id)
            && let Some(origin) = origin
            && let Some(&prefix) = state.initialized.get(&origin)
            && let Some(&length) = state.lengths.get(&origin)
        {
            let minimum = Bound::constant(prefix.min(length.floor()));
            state.settled.insert(expr.id, (origin, minimum));
            state.invalid_settled.remove(&expr.id);
        }
        let isolated = self.0.owned_initializers.contains(&expr.id)
            || matches!(expr.kind, ExprKind::Local(binding) if self.0.owned_arrays.contains(&binding));
        let fixed = origin.is_some_and(|origin| self.0.fixed_origins.contains(&origin));
        // Why a call that returns a length is kept: the read of the local that takes the array
        // is tested for stability where it is used, and no operation of the walk shortens it.
        let returned = matches!(
            &expr.kind,
            ExprKind::Call { target: CallTarget::Project { function, .. }, .. }
                if self.0.returned_lengths.contains_key(function)
                    || self.0.returned_parameters.contains_key(function)
        );
        if self.2 || self.1.stable_expr(expr.id) || isolated || fixed || returned {
            return origin;
        }
        if let Some(origin) = origin {
            state.lengths.remove(&origin);
            state.initialized.remove(&origin);
        }
        self.0.reads.remove(&expr.id);
        self.0.initialized_reads.remove(&expr.id);
        self.0.gated_reads.remove(&expr.id);
        self.0.stable_initialized_reads.remove(&expr.id);
        None
    }
    fn array_literal_extent(
        &mut self,
        id: ExprId,
        items: &[ArrayItem],
        state: &mut State,
    ) -> Origin {
        let mut minimum = Bound::default();
        for item in items {
            let count = match item {
                ArrayItem::Element(value) => {
                    self.expr(value, state);
                    Bound::constant(1)
                }
                ArrayItem::Spread(value) => self
                    .expr(value, state)
                    .and_then(|origin| state.lengths.get(&origin).copied())
                    .unwrap_or_default(),
                ArrayItem::Guarded { test, value, .. } => self.guarded_item(test, value, state),
            };
            minimum = minimum.add(count);
        }
        state.lengths.insert(Origin::Allocation(id), minimum);
        // Why also as a read: `[a, b][i]` reads the array where it is written.
        self.0.reads.insert(id, minimum);
        self.literal_prefix(id, items, state);
        Origin::Allocation(id)
    }
    // The initialized prefix of an array literal: the elements before the first one that may be
    // absent.
    fn literal_prefix(&mut self, id: ExprId, items: &[ArrayItem], state: &mut State) {
        let prefix = items
            .iter()
            .take_while(|item| {
                matches!(item, ArrayItem::Element(value)
                    if self.0.present_values.contains(&value.id))
            })
            .count();
        if prefix > 0 {
            let origin = Origin::Allocation(id);
            state
                .initialized
                .insert(origin, u32::try_from(prefix).unwrap_or(u32::MAX));
            state.gated.insert(origin);
        }
    }
    // `fill(value)` of a present value stores every position up to the length.
    fn fill_prefix(
        &mut self,
        target: &CallTarget,
        arguments: &[Expr],
        origin: Origin,
        state: &mut State,
    ) {
        if matches!(target, CallTarget::Host(HostCall::ArrayFill))
            && arguments.len() == 1
            && self.0.present_values.contains(&arguments[0].id)
            && let Some(length) = state.lengths.get(&origin)
        {
            let filled = length.floor();
            if filled > 0 {
                // Why not for an origin with an ungated prefix: that one covers only what it was
                // proven for, and a raised prefix would be trusted past it.
                if state.initialized.contains_key(&origin) && !state.gated.contains(&origin) {
                    return;
                }
                state.gated.insert(origin);
                let prefix = state.initialized.entry(origin).or_insert(0);
                *prefix = (*prefix).max(filled);
            }
        }
    }
    // A read of an immutable module array: its initializer fixes the prefix.
    fn module_read(
        &mut self,
        expr: &Expr,
        binding: BindingId,
        state: &mut State,
    ) -> Option<Origin> {
        // Why the binding must be stable: the prefix is a length fact of the initializer, and a
        // shortening through an alias or a call (`alias.pop()`) leaves presence intact but takes
        // the positions away, so initialization order alone does not keep it.
        if !self.1.stable_binding(binding) {
            return None;
        }
        let prefix = self.0.module_prefixes.get(&binding).copied()?;
        // An origin of its own, so that a local that takes the array on keeps the prefix.
        let origin = Origin::Allocation(expr.id);
        self.0.gated_reads.insert(expr.id, prefix);
        state.initialized.insert(origin, prefix);
        state.gated.insert(origin);
        Some(origin)
    }
    /// The least length and whether the new array has fixed storage.
    /// A copy of whole arrays is as long as all of them and the elements appended to them.
    fn copy_length(
        &self,
        target: &CallTarget,
        receiver: Option<Origin>,
        source: Option<&Expr>,
        argument_origins: &[Option<Origin>],
        arguments: &[Expr],
        state: &State,
    ) -> Option<(Bound, bool)> {
        let length =
            |origin: Option<Origin>| origin.and_then(|origin| state.lengths.get(&origin).copied());
        let length = match target {
            CallTarget::Host(host @ HostCall::List(_))
                if matches!(
                    crate::fault_contracts::isolated_list_result(*host, arguments.len()),
                    Some(crate::fault_contracts::Output::NativeArrayCopy)
                ) =>
            {
                return Some((Bound::constant(*self.0.list_reads.get(&source?.id)?), true));
            }
            CallTarget::Host(host) => {
                let copy = copy_sources(self.4?, host, source?, arguments)?;
                if !copy.whole {
                    return None;
                }
                let mut total = length(receiver)?;
                for (argument, origin) in arguments.iter().zip(argument_origins) {
                    total = total.add(
                        if copy
                            .elements
                            .iter()
                            .any(|element| element.id == argument.id)
                        {
                            Bound::constant(1)
                        } else {
                            length(*origin).unwrap_or_default()
                        },
                    );
                }
                Some(total)
            }
            _ => None,
        }?;
        Some((length, false))
    }
    /// The origin of the array a `new` expression allocates, with the length it starts with.
    fn allocation(
        &mut self,
        id: ExprId,
        target: &NewTarget,
        arguments: &[Expr],
        state: &mut State,
    ) -> Option<Origin> {
        // A mutable list never becomes an array origin. Its initial size
        // applies only to this expression and the reads ownership isolated.
        if let Some(size) = list_length(target, arguments) {
            self.0.list_reads.insert(id, size);
            return None;
        }
        let origin = Origin::Allocation(id);
        let length = match target {
            NewTarget::Array(_) | NewTarget::TypedArray(_) => arguments
                .first()
                .and_then(|arg| constant(arg, state))
                .unwrap_or(0),
            NewTarget::TypedArrayLiteral(_) => u32::try_from(arguments.len()).unwrap_or(0),
            NewTarget::ArrayFromNative(_) => 0,
            _ => return None,
        };
        if matches!(
            target,
            NewTarget::TypedArray(_) | NewTarget::TypedArrayLiteral(_)
        ) {
            self.0.fixed_origins.insert(origin);
        }
        state.lengths.insert(origin, Bound::constant(length));
        // Why the allocation itself: an element read of a fresh typed array has no name to read.
        if self.0.fixed_origins.contains(&origin) {
            self.0.reads.insert(id, Bound::constant(length));
        }
        Some(origin)
    }
    fn conditional(
        &mut self,
        test: &Expr,
        yes: &Expr,
        no: &Expr,
        state: &mut State,
    ) -> Option<Origin> {
        self.expr(test, state);
        let mut a = state.clone();
        let mut b = state.clone();
        let left = self.expr(yes, &mut a);
        let right = self.expr(no, &mut b);
        // Why a merged origin: the value is one array of either path, no shorter than
        // the shorter of the two, as a binding that met two arrays holds.
        let merged = match (left, right) {
            (Some(l), Some(r))
                if l != r
                    && !self.0.fixed_origins.contains(&l)
                    && !self.0.fixed_origins.contains(&r) =>
            {
                a.lengths
                    .get(&l)
                    .zip(b.lengths.get(&r))
                    .map(|(l, r)| l.join(*r))
            }
            _ => None,
        };
        *state = State::join(a, b);
        if left == right {
            left
        } else if let Some(length) = merged {
            let origin = Origin::Merged(state.merges);
            state.merges += 1;
            state.lengths.insert(origin, length);
            Some(origin)
        } else {
            None
        }
    }
    fn assign(
        &mut self,
        expr: &Expr,
        operator: &AssignmentOperator,
        target: &Place,
        value: &Expr,
        state: &mut State,
    ) -> Option<Origin> {
        self.place(target, state);
        // The place is always evaluated, but a logical assignment may
        // skip both RHS effects and the store into its target.
        let skipped = operator
            .to_logical_operator()
            .is_some()
            .then(|| state.clone());
        let origin = self.expr(value, state);
        // The store happens after the value is evaluated, which a call can change the array
        // under: the prefix the place's array read saw is stale for it.
        if let Place::Index { array, .. } = target
            && has_call(value)
        {
            self.0.gated_reads.remove(&array.id);
        }
        if let Place::Local(binding) = target {
            state.bind(
                *binding,
                if *operator == AssignmentOperator::Assign {
                    origin
                } else {
                    None
                },
            );
        }
        if let Some(skipped) = skipped {
            *state = State::join(skipped, std::mem::take(state));
        }
        if *operator == AssignmentOperator::Assign {
            // Why the assignment itself: `(array = [x])[0]` names no binding to read from.
            if let Some(length) = origin.and_then(|origin| state.lengths.get(&origin)) {
                self.0.reads.insert(expr.id, *length);
            }
            origin
        } else {
            None
        }
    }
    /// Invalidate the facts that a suspension can make stale, irrespective of its result.
    fn forget_at_wait(state: &mut State) {
        state.bindings.clear();
        state.lengths.clear();
        state.forget_prefixes();
        state.constants.clear();
    }

    fn guarded_item(&mut self, test: &Expr, value: &Expr, state: &mut State) -> Bound {
        self.expr(test, state);
        let mut run = state.clone();
        self.expr(value, &mut run);
        let idle = state.clone();
        *state = State::join(idle, run);
        Bound::default()
    }
    fn await_extent(&mut self, expr: &Expr, argument: &Expr, state: &mut State) -> Option<Origin> {
        let origin = self.expr(argument, state);
        // Other events can run during the wait. Retain only the value the shared
        // continuation flow proves the await resumes with, never element presence,
        // density or other pre-suspension local facts.
        let length = match self.1.resumed_value(argument.id) {
            Some(crate::exception_flow::Fulfillment::Settled(operands)) => {
                let mut facts = Vec::with_capacity(operands.len());
                let mut complete = !operands.is_empty();
                for operand in &operands {
                    if let Some(fact) = state.settled.get(operand).copied() {
                        facts.push(fact);
                    } else {
                        complete = false;
                        break;
                    }
                }
                if complete {
                    let minimum = facts
                        .iter()
                        .map(|(_, bound)| bound.floor())
                        .min()
                        .unwrap_or(0);
                    let first = facts[0].0;
                    let same_origin = facts.iter().all(|(origin, _)| *origin == first);
                    let origin = if same_origin {
                        first
                    } else {
                        let merged = Origin::Merged(state.merges);
                        state.merges += 1;
                        merged
                    };
                    Some((origin, Bound::constant(minimum)))
                } else {
                    None
                }
            }
            Some(crate::exception_flow::Fulfillment::Started(function)) => {
                let minimum = self
                    .0
                    .returned_lengths
                    .get(&function)
                    .copied()
                    .unwrap_or(0)
                    .min(
                        self.0
                            .returned_prefixes
                            .get(&function)
                            .copied()
                            .unwrap_or(0),
                    );
                if minimum > 0 {
                    let origin = Origin::Merged(state.merges);
                    state.merges += 1;
                    Some((origin, Bound::constant(minimum)))
                } else {
                    None
                }
            }
            None => {
                // With no operation of the program able to shorten an array,
                // a length proved before the suspension still holds after it,
                // whatever spelling produced the awaited array.
                if self.0.mutation_known && self.0.stable_arrays.is_none() {
                    origin.and_then(|origin| {
                        state
                            .lengths
                            .get(&origin)
                            .copied()
                            .map(|length| (origin, length))
                    })
                } else if self.1.closed_stable_origin(argument.id)
                    && self.1.closed_stable_origin(expr.id)
                {
                    // A closed stable origin holds even where other arrays shorten.
                    origin.and_then(|origin| {
                        state
                            .lengths
                            .get(&origin)
                            .copied()
                            .map(|length| (origin, length))
                    })
                } else {
                    None
                }
            }
        };
        Self::forget_at_wait(state);
        // The result may keep its old origin; do not keep an earlier prefix gate.
        state.gated.clear();
        length.map(|(origin, length)| {
            state.lengths.insert(origin, length);
            self.0.reads.insert(expr.id, length);
            origin
        })
    }
    fn expr_inner(&mut self, expr: &Expr, state: &mut State) -> Option<Origin> {
        match &expr.kind {
            ExprKind::SetCaughtScalar { value, .. } => {
                self.expr(value, state);
                None
            }
            ExprKind::Await(argument) => self.await_extent(expr, argument, state),
            ExprKind::PromiseThen {
                promise: argument, ..
            } => {
                self.expr(argument, state);
                Self::forget_at_wait(state);
                None
            }
            ExprKind::ViewUpcast { value, .. }
            | ExprKind::ViewDowncast { value, .. }
            | ExprKind::MixedNarrow { value, .. }
            | ExprKind::NumberText { value, .. }
            | ExprKind::ViewIs { value, .. } => {
                self.expr(value, state);
                None
            }
            ExprKind::Local(binding) => {
                let origin = *state.bindings.get(binding)?;
                if let Some(length) = state.lengths.get(&origin) {
                    self.0.reads.insert(expr.id, *length);
                    if self.0.owned_arrays.contains(binding) {
                        self.0.isolated_reads.insert(expr.id);
                    }
                }
                if let Some(&prefix) = state.initialized.get(&origin)
                    && state.gated.contains(&origin)
                {
                    self.0.gated_reads.insert(expr.id, prefix);
                } else if let Some(&prefix) = state.initialized.get(&origin) {
                    self.0.initialized_reads.insert(expr.id, prefix);
                }
                if self.0.owned_arrays.contains(binding)
                    && !state.gated.contains(&origin)
                    && let Some(&prefix) = state.initialized.get(&origin)
                {
                    self.0.stable_initialized_reads.insert(expr.id, prefix);
                }
                Some(origin)
            }
            ExprKind::Array { items, .. } => Some(self.array_literal_extent(expr.id, items, state)),
            ExprKind::Assign {
                operator,
                target,
                value,
            } => self.assign(expr, operator, target, value, state),
            ExprKind::Update { target, .. } => {
                self.place(target, state);
                if let Place::Local(binding) = target {
                    state.bind(*binding, None);
                }
                None
            }
            ExprKind::Call {
                target,
                receiver,
                arguments,
            } => {
                let origin = receiver
                    .as_ref()
                    .and_then(|receiver| self.expr(receiver, state));
                let mut prefixes = Vec::with_capacity(arguments.len());
                let mut argument_origins = Vec::with_capacity(arguments.len());
                for argument in arguments {
                    let origin = self.expr(argument, state);
                    argument_origins.push(origin);
                    prefixes
                        .push(origin.and_then(|origin| state.initialized.get(&origin).copied()));
                }
                if let Some((fresh, fixed)) = self.copy_length(
                    target,
                    origin,
                    receiver.as_deref(),
                    &argument_origins,
                    arguments,
                    state,
                ) {
                    let result = Origin::Allocation(expr.id);
                    state.lengths.insert(result, fresh);
                    if fixed {
                        self.0.fixed_origins.insert(result);
                        self.0.reads.insert(expr.id, fresh);
                    }
                    return Some(result);
                }
                if let CallTarget::Project { function, .. } = target {
                    self.0.argument_prefixes.push((*function, prefixes));
                }
                if let CallTarget::Project { function, .. } = target
                    && let Some(&(index, constant)) = self.0.returned_parameters.get(function)
                    && let Some(Some(argument)) = argument_origins.get(index)
                    && let Some(&length) = state.lengths.get(argument)
                {
                    let length = length.add(Bound::constant(constant));
                    let origin = Origin::Allocation(expr.id);
                    state.lengths.insert(origin, length);
                    if let Some(&prefix) = state.initialized.get(argument)
                        && self.1.presence_preserved(expr.id)
                    {
                        state.initialized.insert(origin, prefix);
                        state.gated.insert(origin);
                    }
                    self.0.reads.insert(expr.id, length);
                    return Some(origin);
                }
                if let CallTarget::Project { function, .. } = target
                    && let Some(&length) = self.0.returned_lengths.get(function)
                    && !self.0.fresh_factories.contains_key(function)
                {
                    let origin = Origin::Allocation(expr.id);
                    state.lengths.insert(origin, Bound::constant(length));
                    if let Some(&prefix) = self.0.returned_prefixes.get(function)
                        && prefix > 0
                        && self.1.presence_preserved(expr.id)
                    {
                        let prefix = prefix.min(length);
                        if prefix > 0 {
                            state.initialized.insert(origin, prefix);
                            state.gated.insert(origin);
                        }
                    }
                    // Why the call itself: `f()[i]` names no binding the length could be read from.
                    self.0.reads.insert(expr.id, Bound::constant(length));
                    return Some(origin);
                }
                if let CallTarget::Project { function, .. } = target
                    && let Some(&prefix) = self.0.fresh_factories.get(function)
                {
                    let origin = Origin::Allocation(expr.id);
                    state.lengths.insert(origin, Bound::constant(prefix));
                    state.initialized.insert(origin, prefix);
                    self.0.reads.insert(expr.id, Bound::constant(prefix));
                    return Some(origin);
                }
                // Receiver identity is captured before arguments can reassign a
                // binding. Project calls cannot shrink arrays in this program.
                if let Some(count) = appended_positions(target, arguments)
                    && let Some(length) = origin.and_then(|origin| state.lengths.get_mut(&origin))
                {
                    *length = length.add(Bound::constant(count.try_into().unwrap_or(u32::MAX)));
                }
                if matches!(
                    target,
                    CallTarget::Host(HostCall::ArrayShift | HostCall::ArrayPop)
                ) && let Some(origin) = origin
                    && let Some(length) = state.lengths.get_mut(&origin)
                {
                    *length = Bound::constant(length.floor().saturating_sub(1));
                    if let Some(prefix) = state.initialized.get_mut(&origin) {
                        *prefix = (*prefix).saturating_sub(1).min(length.floor());
                    }
                }
                // These methods return the receiver without changing its length. A
                // known initialized prefix alone does not prove that the suffix
                // is initialized: reversal and copyWithin can move a hole into it.
                if matches!(
                    target,
                    CallTarget::Host(
                        HostCall::ArrayFill | HostCall::ArrayReverse | HostCall::ArrayCopyWithin
                    )
                ) {
                    if let Some(origin) = origin {
                        if !matches!(target, CallTarget::Host(HostCall::ArrayFill))
                            || arguments
                                .first()
                                .is_none_or(|value| !self.0.present_values.contains(&value.id))
                        {
                            state.initialized.remove(&origin);
                        }
                        if let Some(length) = state.lengths.get(&origin) {
                            self.0.reads.insert(expr.id, *length);
                        }
                        self.fill_prefix(target, arguments, origin, state);
                    }
                    return origin;
                }
                None
            }
            ExprKind::Conditional { test, yes, no } => self.conditional(test, yes, no, state),
            ExprKind::Logical { left, right, .. } => {
                self.expr(left, state);
                let mut branch = state.clone();
                self.expr(right, &mut branch);
                *state = State::join(state.clone(), branch);
                None
            }
            ExprKind::Unary { argument, .. } => {
                self.expr(argument, state);
                None
            }
            ExprKind::Binary { left, right, .. } => {
                for operand in [left, right] {
                    let origin = self.expr(operand, state);
                    // Why dropped here: an operator consumes its operand, so nothing names the
                    // array a field read produced for it, and an expression of n such reads would
                    // hold n of them on every path it forks.
                    if matches!(operand.kind, ExprKind::Get { .. })
                        && origin == Some(Origin::Read(operand.id))
                    {
                        state.lengths.remove(&Origin::Read(operand.id));
                    }
                }
                None
            }
            ExprKind::New { target, arguments } => {
                for arg in arguments {
                    self.expr(arg, state);
                }
                self.allocation(expr.id, target, arguments, state)
            }
            ExprKind::Get { receiver, target } => {
                if let Some(value) = receiver {
                    self.expr(value, state);
                }
                if matches!(
                    target,
                    FieldTarget::Object { .. } | FieldTarget::Behavior(_)
                ) {
                    let origin = Origin::Read(expr.id);
                    // Why the length comes from the field's writes: an alias of the read holds
                    // the array the field holds, which is no shorter than every array written to it.
                    let minimum = self.0.field_minima.get(&expr.id).copied().unwrap_or(0);
                    state.lengths.insert(origin, Bound::constant(minimum));
                    if let Some(&prefix) = self.0.field_prefixes.get(&expr.id)
                        && prefix > 0
                        && minimum > 0
                    {
                        state.initialized.insert(origin, prefix.min(minimum));
                        state.gated.insert(origin);
                    }
                    return Some(origin);
                }
                None
            }
            ExprKind::Index(typeudon_hir::IndexRead { array, index, .. }) => {
                self.expr(array, state);
                self.expr(index, state);
                // The read follows the index, which a call can change the array under.
                if has_call(index) {
                    self.0.gated_reads.remove(&array.id);
                }
                None
            }
            ExprKind::Record { fields, .. } => {
                for field in fields {
                    self.expr(field.value(), state);
                }
                None
            }
            ExprKind::Template { expressions, .. } => {
                for value in expressions {
                    self.expr(value, state);
                }
                None
            }
            ExprKind::Module(binding) => self.module_read(expr, *binding, state),
            ExprKind::Literal(_)
            | ExprKind::This
            | ExprKind::Caught(_)
            | ExprKind::CaughtIsError(_) => None,
        }
    }
}

struct CallSites<'a> {
    program: &'a Program,
    open: &'a HashSet<FunctionId>,
    sites: Vec<(FunctionId, Vec<Source>)>,
}
impl Visit for CallSites<'_> {
    fn expr(&mut self, expr: &Expr) {
        if let ExprKind::Call {
            target: CallTarget::Project { function, .. },
            arguments,
            ..
        } = &expr.kind
            && !self.open.contains(function)
            && self.program.functions.contains_key(function)
        {
            // Why the default stands for a left-out argument: it is the array the parameter then
            // holds, so it bounds the entry length as an argument does.
            let parameters = &self.program.functions[function].parameters;
            let passed = parameters
                .iter()
                .enumerate()
                .map_while(|(index, parameter)| {
                    let given = arguments.get(index).filter(|argument| {
                        !matches!(argument.kind, ExprKind::Literal(Literal::Undefined))
                    });
                    match (given, &parameter.initialization) {
                        (Some(argument), _) => Some(Source::of(argument)),
                        (None, ParameterInit::Default(default)) => Some(Source::of(default)),
                        (None, _) => arguments.get(index).map(Source::of),
                    }
                });
            self.sites.push((*function, passed.collect()));
        }
        visit::walk_expr(self, expr);
    }
}

/// Where the length of an array an argument or a `return` gives comes from.
enum Source {
    /// A read of a local, whose bound the walk recorded.
    Read(ExprId),
    /// A read of a field, no shorter than every array written to the field.
    Field(ExprId),
    /// An array the expression builds, of this many elements (0 where it builds none).
    Fresh(u32),
    /// The result of a call, which is no shorter than what the callee returns.
    Call(FunctionId),
}
impl Source {
    fn of(expr: &Expr) -> Self {
        match &expr.kind {
            // An await's extent is the result of the shared flow proof, not its spelling.
            ExprKind::Local(_) | ExprKind::Await(_) => Self::Read(expr.id),
            ExprKind::Get {
                target: FieldTarget::Object { .. } | FieldTarget::Behavior(_),
                ..
            }
            | ExprKind::Module(_) => Self::Field(expr.id),
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                ..
            } => Self::Call(*function),
            _ => Self::Fresh(crate::array_arguments::fresh_length(expr).unwrap_or(0)),
        }
    }
}
/// The values a function returns, or `None` where it can also complete without one, so that no
/// call of it is known to give an array.
fn returned_values(function: &Function) -> Option<Vec<(ExprId, Source)>> {
    let mut returns = Returns {
        values: Vec::new(),
        bare: false,
    };
    visit::function(&mut returns, function);
    (!returns.bare && no_fallthrough(&function.body.statements)).then_some(returns.values)
}
struct Returns {
    values: Vec<(ExprId, Source)>,
    bare: bool,
}
impl Visit for Returns {
    fn stmt(&mut self, stmt: &Stmt) {
        match &stmt.kind {
            StmtKind::Return(Some(value)) => self.values.push((value.id, Source::of(value))),
            StmtKind::Return(None) => self.bare = true,
            _ => {}
        }
        visit::walk_stmt(self, stmt);
    }
}

/// The object fields that a read of which `array_mutation` cannot show unshortened; `None` where
/// nothing is shortened. Why by read: a field holds whatever arrays are stored into it, and the
/// expression that reads it is what the origin walk answers for.
fn shrinkable_fields(
    program: &Program,
    mutations: &super::array_mutation::Analysis,
) -> Option<HashSet<(ShapeId, FieldId)>> {
    mutations.stable_bindings()?;
    struct Reads<'a>(
        &'a super::array_mutation::Analysis,
        HashSet<(ShapeId, FieldId)>,
    );
    impl Visit for Reads<'_> {
        fn expr(&mut self, expr: &Expr) {
            if let ExprKind::Get {
                target: FieldTarget::Object { shape, field },
                ..
            } = &expr.kind
                && !self.0.stable_expr(expr.id)
            {
                self.1.insert((*shape, *field));
            }
            visit::walk_expr(self, expr);
        }
    }
    let mut reads = Reads(mutations, HashSet::default());
    visit::program(&mut reads, program);
    Some(reads.1)
}
