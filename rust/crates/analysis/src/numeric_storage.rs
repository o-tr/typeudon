//! Which cells can hold a Number local.
//!
//! A carrier is legal for a local when a cell of that kind reproduces everything its readers
//! observe of every value written to it. Two independent facts decide it: the abstract value of
//! each write (an integer interval, and whether it can be `-0`; `RangeFacts`) and the demand of
//! the local (`numeric_demand`: what the readers can tell of the value). `Double` is always legal
//! and is not listed; a missing fact or an unlisted write form leaves it the only one.
//!
//! The carriers:
//!
//! - `Int32`: every write is an exact Int32, and no write can be `-0` unless the readers cannot
//!   tell the zeros (`Demand` below `Exact`) and the write is a statement, whose value nobody reads;
//! - `UInt32`: the same for `[0, 2^32)`;
//! - `Int32Bits`: the cell holds `ToInt32(value)`; the readers look only at bits, and the writes
//!   keep it congruent to the exact value modulo 2^32 (statements, whose sums the range domain bounds);
//! - `Int32Clamped`: the cell holds `min(value, i32::MAX)`; the writes are non-negative and an
//!   addition stops at the cap, and the readers outside Int32 only compare below it.
//!
//! Why one walk of the whole program and not one per declaration: a binding is declared once and
//! visible only in its scope, so every write the walk meets is one the per-declaration scan of
//! its scope would have met.
use crate::effects::assigns_within;
use crate::hir::literals::{NegativeZero, int32_value};
use crate::hir::visit::{self, Visit};
use crate::hir::*;
use crate::integer_range::Range;
use crate::integer_ranges::Analysis as Ranges;
use crate::negative_zero;
use crate::numeric_demand::{Demand, Demands, Locus};
use typeudon_hir::diagnostics::Diagnostics;
use typeudon_hir::{HashMap, HashSet};

mod bigint;
mod counters;
mod entries;
mod fields;
pub(crate) use entries::ExactEntries;

pub use bigint::{bit_operator, costly_operation};
pub use counters::{CounterLoop, indexable_array, length_minus_offset};

/// The cell a Number is kept in.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Carrier {
    Double,
    Int32,
    UInt32,
    Int32Bits,
    Int32Clamped,
}

/// What selection asks of the range domain, and all it asks. Stages that read fields and elements
/// add their questions here, so most of them touch no file the range effort owns.
pub trait RangeFacts {
    fn unobserved_entry(&self, binding: BindingId) -> bool;
    /// The interval of an integer-valued expression.
    fn interval(&self, expr: &Expr) -> Option<Range>;
    fn ordered_counter_limit(&self, expr: &Expr) -> bool;
    /// The interval of the payload alone, without evidence of presence.
    fn when_defined(&self, expr: &Expr) -> Option<Range>;
    /// Whether the expression never runs, so that no bound on its value is needed.
    fn unreached(&self, expr: &Expr) -> bool;
    /// The published interval of an expression, unfiltered by kind: a caller asking about a bigint
    /// checks `Range::kind` itself.
    fn bigint_interval(&self, expr: &Expr) -> Option<Range>;
    /// Whether Node can hold the expression as `-0`.
    fn may_be_negative_zero(&self, expr: &Expr) -> bool;
    /// Whether a binding is known never to hold negative zero.
    fn binding_never_negative_zero(&self, binding: BindingId) -> bool;
    /// What every store of a field keeps true of it, when the stores were proved.
    fn field(&self, shape: ShapeId, field: FieldId) -> Option<FieldValue>;
    /// The bigint fields of class instances every store keeps a safe integer, so that an Int64
    /// cell holds exactly what the decimal text would.
    fn int64_fields(&self) -> HashSet<(ShapeId, FieldId)>;
    /// Whether this array operand reads elements held in an Int32 backing, so an element read
    /// can stay Int32 without a conversion.
    fn int32_array_operand(&self, array: ExprId) -> bool;
}

/// The Value of a field: the interval every store stays in, and whether one can be `-0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FieldValue {
    pub range: Range,
    pub may_be_negative_zero: bool,
}

/// The facts of `integer_ranges` and `negative_zero`.
pub struct Measured<'a> {
    pub ranges: &'a Ranges,
    pub zeros: &'a negative_zero::Analysis,
    pub fields: &'a HashMap<(ShapeId, FieldId), FieldValue>,
    pub int64_fields: &'a HashSet<(ShapeId, FieldId)>,
    pub int32_array_operands: &'a HashSet<ExprId>,
    pub unobserved_entries: &'a HashSet<BindingId>,
}

impl RangeFacts for Measured<'_> {
    fn unobserved_entry(&self, binding: BindingId) -> bool {
        self.unobserved_entries.contains(&binding)
    }
    fn interval(&self, expr: &Expr) -> Option<Range> {
        self.ranges.get(expr.id)
    }
    fn ordered_counter_limit(&self, expr: &Expr) -> bool {
        self.ranges.ordered_counter_limit(expr.id)
    }
    fn when_defined(&self, expr: &Expr) -> Option<Range> {
        self.ranges.value_when_defined(expr.id)
    }
    fn unreached(&self, expr: &Expr) -> bool {
        self.ranges.expression_unreached(expr.id)
    }
    fn bigint_interval(&self, expr: &Expr) -> Option<Range> {
        self.ranges.raw(expr.id)
    }
    fn may_be_negative_zero(&self, expr: &Expr) -> bool {
        !self.zeros.never_negative_zero(expr, self.ranges)
    }
    fn binding_never_negative_zero(&self, binding: BindingId) -> bool {
        self.zeros.binding(binding)
    }
    fn field(&self, shape: ShapeId, field: FieldId) -> Option<FieldValue> {
        self.fields.get(&(shape, field)).copied()
    }
    fn int64_fields(&self) -> HashSet<(ShapeId, FieldId)> {
        self.int64_fields.clone()
    }
    fn int32_array_operand(&self, array: ExprId) -> bool {
        self.int32_array_operands.contains(&array)
    }
}

/// How often, weighted by loop depth and by conditional arms, a local is written from an
/// expression that is naturally one carrier and read where one carrier is wanted. Selection prices
/// the conversions a cell would add against these (`backend::numeric_prices`). Why a natural
/// carrier by expression shape and not by labelling: the labelling of expressions is a later
/// stage, and until then these shapes are what the backend's operators produce without a
/// conversion.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Sites {
    pub writes_int32: u64,
    pub writes_uint32: u64,
    pub writes_double: u64,
    pub reads_int32: u64,
    pub reads_double: u64,
    /// Scalar producers whose settled values can be emitted in either carrier.
    pub flexible_writes: u64,
    /// An optional integer use whose arithmetic result leaves as Double.
    pub double_boundary_reads: u64,
    /// A native step whose saving is not accounted for by a conversion count.
    pub unpriced_steps: bool,
}

impl Sites {
    fn forward(&mut self, weight: u64) {
        self.reads_double = self.reads_double.saturating_sub(weight);
        self.reads_int32 += weight;
    }

    fn write(&mut self, natural: Natural, weight: u64) {
        match natural {
            Natural::Int32 => self.writes_int32 += weight,
            Natural::UInt32 => self.writes_uint32 += weight,
            Natural::Double => self.writes_double += weight,
        }
    }
}

/// The carriers a local can be held in besides `Double`. The conditions of the declaration are
/// part of it: the start value, a `const` that folds, a `let` that nothing writes.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Legal {
    pub int32: bool,
    /// An inert undefined declaration is never observed before a replacement.
    pub unobserved_entry: bool,
    /// The Int32 cell is legal without the zero relaxation, which is what the plans before the
    /// demand analysis admitted.
    pub int32_strict: bool,
    /// An unchanged Number may keep its producer's Int32 view beside the presence tag.
    /// This does not license an untagged Int32 local.
    pub int32_when_defined: bool,
    pub uint32: bool,
    pub bits: bool,
    pub clamped: bool,
    /// Some write of the unsigned cell comes from a cell (an element read or an unsigned shift
    /// that leaves Int32), so that the cell is not converted at every write.
    pub native_uint32: bool,
    pub sites: Sites,
}

impl Legal {
    pub fn any(self) -> bool {
        self.int32 || self.uint32 || self.bits || self.clamped
    }
}

/// What a parameter's writes allow, and whether its value at entry fits an Int32.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ParameterLegal {
    pub int32: bool,
    /// A wrapping Int32 cell is legal: the body only moves the parameter and reads it as a
    /// `ToInt32` operand, and the function is not async and has no default initializer.
    pub bits: bool,
    pub written: bool,
    /// Every call of a closed function passes the parameter as an exact Int32 that is never
    /// `-0`, so an Int32 carrier holds the value at entry.
    pub entry: bool,
    /// How the body reads the parameter: where an Int32 operand is wanted, and where a Double.
    pub sites: Sites,
}

/// Why no integer carrier holds a local, for `--why`.
#[derive(Clone, Debug)]
pub struct Blame {
    pub origin: Origin,
    pub because: Option<Origin>,
    pub reason: String,
}

#[derive(Default)]
pub struct Storage {
    /// The loci that may hold the signed reading of a Number outside Int32.
    wrapped: HashSet<Locus>,
    locals: HashMap<BindingId, Legal>,
    parameters: HashMap<BindingId, ParameterLegal>,
    blame: HashMap<BindingId, Blame>,
    fields: HashMap<(ShapeId, FieldId), Carrier>,
    /// The fields whose Int32 cell is legal only by the zero relaxation, with the conversions it
    /// would add; the backend prices them against the Double (`backend::numeric_prices`).
    relaxed_fields: HashMap<(ShapeId, FieldId), Sites>,
    /// What the readers and writers of each Behaviour field want.
    behaviour_sites: HashMap<FieldId, Sites>,
    /// Exact original module identities of the program-owned singleton projection.
    module_fields: HashMap<BindingId, crate::behaviour_object::ModuleField>,
    /// The bigint parameters held as Int64 cells (`bigint`).
    int64_entries: HashSet<BindingId>,
    /// The bigint block locals held as Int64 cells (`bigint`).
    int64_locals: HashSet<BindingId>,
    /// The bigint fields held as boxed Int64 cells.
    int64_fields: HashSet<(ShapeId, FieldId)>,
    /// The counted loops whose counter takes an Int32 cell, by the counter's binding.
    counters: HashMap<BindingId, CounterLoop>,
}

/// Weighted argument reads by exact callee parameter. Parallel edges are distinct uses.
type Forwarded = HashMap<BindingId, Vec<(BindingId, u64)>>;

impl Storage {
    /// Entry prices can only move toward Int32. Remove a parameter's incoming reads as
    /// soon as it wins so cycles cannot charge a use twice or bootstrap themselves.
    fn forward_reads(&mut self, mut pending: Forwarded) {
        let mut ready: Vec<_> = pending
            .extract_if(|to, _| self.int32_entry(*to))
            .map(|(_, reads)| reads)
            .collect();
        while let Some(reads) = ready.pop() {
            for (from, weight) in reads {
                if let Some(parameter) = self.parameters.get_mut(&from) {
                    parameter.sites.forward(weight);
                    if self.int32_entry(from)
                        && let Some(reads) = pending.remove(&from)
                    {
                        ready.push(reads);
                    }
                } else if let Some(local) = self.locals.get_mut(&from) {
                    local.sites.forward(weight);
                }
            }
        }
    }

    /// The Int32 counter plan of the loop that declares `binding`, when it has one.
    pub fn wrapped(&self) -> &HashSet<Locus> {
        &self.wrapped
    }

    pub fn counter(&self, binding: BindingId) -> Option<CounterLoop> {
        self.counters.get(&binding).copied()
    }
    /// The cell of a mutable Number field of class instances (`Double` when none was chosen).
    pub fn field(&self, shape: ShapeId, field: FieldId) -> Carrier {
        self.fields
            .get(&(shape, field))
            .copied()
            .unwrap_or(Carrier::Double)
    }
    /// The sites of a field whose Int32 cell is legal only because no reader can tell `-0`.
    pub fn relaxed_field(&self, shape: ShapeId, field: FieldId) -> Option<Sites> {
        self.relaxed_fields.get(&(shape, field)).copied()
    }
    pub fn behaviour_sites(&self, field: FieldId) -> Option<Sites> {
        self.behaviour_sites.get(&field).copied()
    }
    /// Installs the original source bindings corresponding to this solve's singleton view.
    pub fn install_module_fields(&mut self, view: &crate::behaviour_object::View) {
        self.module_fields.extend(
            view.module_fields()
                .iter()
                .map(|(binding, field)| (*binding, *field)),
        );
    }
    pub fn module_field(&self, binding: BindingId) -> Option<crate::behaviour_object::ModuleField> {
        self.module_fields.get(&binding).copied()
    }
    /// The fields held in an Int32 cell.
    pub fn int32_fields(&self) -> HashSet<(ShapeId, FieldId)> {
        self.fields
            .iter()
            .filter(|(_, carrier)| **carrier == Carrier::Int32)
            .map(|(key, _)| *key)
            .collect()
    }
    pub fn local(&self, binding: BindingId) -> Legal {
        self.locals.get(&binding).copied().unwrap_or_default()
    }
    pub fn parameter(&self, binding: BindingId) -> ParameterLegal {
        self.parameters.get(&binding).copied().unwrap_or_default()
    }
    /// Whether the parameter is held as an Int32: every call passes an exact Int32, and the body
    /// either writes it (its cell replaces the Double) or its Int32 reads outweigh the one
    /// conversion at entry. Each wanted read of the Double would convert it again with the same
    /// conversion, so the two prices cancel and the weights alone are compared. A tie takes the
    /// Int32: the caller often passes one already, which makes the entry conversion free.
    pub fn int32_entry(&self, binding: BindingId) -> bool {
        let parameter = self.parameter(binding);
        parameter.entry && (parameter.written || parameter.sites.reads_int32 >= ENTRY_WEIGHT)
    }
    /// Whether a bigint parameter is converted once at entry and computed in Int64: every call
    /// passes a safe integer, and the body takes it as an operand of arithmetic or a comparison.
    pub fn int64_entry(&self, binding: BindingId) -> bool {
        self.int64_entries.contains(&binding)
    }
    /// Whether a bigint local of a block is held in an Int64 cell.
    pub fn int64_local(&self, binding: BindingId) -> bool {
        self.int64_locals.contains(&binding)
    }
    /// Whether a bigint field of class instances keeps its payload as a boxed Int64.
    pub fn int64_field(&self, shape: ShapeId, field: FieldId) -> bool {
        self.int64_fields.contains(&(shape, field))
    }
    /// Whether any bigint field is held as a boxed Int64.
    pub fn has_int64_fields(&self) -> bool {
        !self.int64_fields.is_empty()
    }
    pub fn blame(&self, binding: BindingId) -> Option<&Blame> {
        self.blame.get(&binding)
    }
}

/// The weight of a site that runs once per call of its function.
pub const ENTRY_WEIGHT: u64 = 16;

pub fn analyze(
    program: &Program,
    facts: &Measured<'_>,
    candidates: &HashSet<(ShapeId, FieldId)>,
    statement_facts: Option<&typeudon_hir::flow::StatementFacts<'_>>,
    diagnostics: &Diagnostics,
) -> (Demands, Storage) {
    let mut entries = ExactEntries::new(facts);
    let demands = crate::numeric_demand::solve(program, facts.ranges, Some(&mut entries));
    let mut fields = fields::select(facts, &demands, candidates);
    let definitions = typeudon_hir::definitions::Definitions::of(program);
    let mut collect = Collect {
        definitions: &definitions,
        program,
        facts,
        demands: &demands,
        statement_facts,
        tracked: HashMap::default(),
        eval: HashSet::default(),
        for_statements: HashSet::default(),
        why: diagnostics.missed.enabled(),
        entries: &entries.int32,
        int64_entries: &entries.int64,
        used_int64_entries: HashSet::default(),
        depth: 0,
        arms: 0,
        wants_int32: HashSet::default(),
        double_boundary_reads: HashSet::default(),
        shares: HashMap::default(),
        forwarded: HashMap::default(),
        fields: &mut fields,
        int64_locals: bigint::Locals::default(),
    };
    visit::initializers(&mut collect, program);
    for function in program.functions.values() {
        collect.function(function);
    }
    let int64_locals = std::mem::take(&mut collect.int64_locals);
    let used_int64_entries = std::mem::take(&mut collect.used_int64_entries);
    let (mut storage, modular) = collect.finish();
    storage.counters = counters::analyze(program, facts, &storage, statement_facts);
    storage.int64_entries = used_int64_entries;
    storage.int64_locals = int64_locals.planned();
    storage.int64_fields = facts.int64_fields();
    let wide = fields.install(&mut storage);
    storage.wrapped = settle_wrapping(&mut storage, &demands, wide, &modular);
    (demands, storage)
}

/// A wrapping cell whose locus may differ from its Number holds the number's low 32 bits read as
/// signed, and a plain copy of it carries that on. Such a cell is admitted only where neither
/// the locus nor any copy is read as a Number, and every locus it reaches is returned, so the
/// range facts of their reads can be widened to cover the signed reading.
fn settle_wrapping(
    storage: &mut Storage,
    demands: &Demands,
    mut roots: Vec<Locus>,
    modular: &HashSet<BindingId>,
) -> HashSet<Locus> {
    let locals = storage
        .locals
        .iter()
        .filter(|(binding, legal)| legal.bits && modular.contains(binding))
        .map(|(binding, _)| Locus::Local(*binding));
    let parameters = storage
        .parameters
        .iter()
        .filter(|(binding, legal)| legal.bits && modular.contains(binding))
        .map(|(binding, _)| Locus::Local(*binding));
    roots.extend(locals.chain(parameters));
    let wrapped = demands.wrapping_copies(&roots);
    for root in roots {
        if !wrapped.contains(&root) {
            match root {
                Locus::Local(binding) => {
                    if let Some(local) = storage.locals.get_mut(&binding) {
                        local.bits = false;
                    }
                    if let Some(parameter) = storage.parameters.get_mut(&binding) {
                        parameter.bits = false;
                    }
                }
                Locus::Field(shape, field) => {
                    storage.fields.remove(&(shape, field));
                }
                Locus::Return(_) => {}
            }
        }
    }
    // A copy of a wrapped number is exact in no other cell.
    for locus in &wrapped {
        if let Locus::Local(binding) = locus {
            if let Some(local) = storage.locals.get_mut(binding) {
                local.int32 = false;
                local.int32_strict = false;
                local.uint32 = false;
                local.clamped = false;
            }
            if let Some(parameter) = storage.parameters.get_mut(binding) {
                parameter.int32 = false;
            }
        }
    }
    wrapped
}

/// What the facts say of the value a local starts with.
struct Start {
    unobserved_entry: bool,
    int32_when_defined: bool,
    origin: Origin,
    range: Option<Range>,
    may_be_negative_zero: bool,
    /// A signed bitwise result without singleton integral operands is
    /// produced in Int32 even when coerced word facts prove a singleton.
    computed_word: bool,
}

impl Start {
    fn fits_int32(&self) -> bool {
        self.range.is_some_and(Range::fits_int32)
    }
    fn exact_int32(&self, blind: bool) -> bool {
        self.fits_int32() && (blind || !self.may_be_negative_zero)
    }
    fn exact_uint32(&self, blind: bool) -> bool {
        self.range
            .is_some_and(|r| r.min >= 0 && r.max <= i64::from(u32::MAX))
            && (blind || !self.may_be_negative_zero)
    }
}

/// What the walk learns of one local or parameter.
struct Tracked {
    mutable: bool,
    parameter: bool,
    /// The readers cannot tell `-0` from `+0`.
    blind: bool,
    /// The start value, for a local.
    start: Option<Start>,
    written: bool,
    int32: bool,
    int32_strict: bool,
    uint32: bool,
    bits: bool,
    clamped: bool,
    produced: bool,
    bits_writes: usize,
    clamped_writes: usize,
    sites: Sites,
    /// The first write that kept the Int32 cell out, for `--why`.
    blame: Option<(Origin, &'static str)>,
    /// Some write stores a number outside Int32, which a wrapping cell holds modulo 2^32.
    modular: bool,
}

struct Collect<'a> {
    definitions: &'a typeudon_hir::definitions::Definitions<'a>,
    program: &'a Program,
    facts: &'a dyn RangeFacts,
    demands: &'a Demands,
    statement_facts: Option<&'a typeudon_hir::flow::StatementFacts<'a>>,
    tracked: HashMap<BindingId, Tracked>,
    /// The expressions that stand as `StmtKind::Eval` statements.
    eval: HashSet<ExprId>,
    /// The initializer and update expressions of `for` statements.
    for_statements: HashSet<ExprId>,
    why: bool,
    /// The parameters every call passes as an exact Int32 that is never `-0`.
    entries: &'a HashSet<BindingId>,
    /// Exact bigint entry parameters, and those a direct arithmetic or comparison operand reads.
    int64_entries: &'a HashSet<BindingId>,
    used_int64_entries: HashSet<BindingId>,
    /// Loops between the walk and the function entry, and the conditional arms it is under.
    depth: u32,
    arms: u32,
    /// The reads whose parent computes in Int32: an index, a bitwise operand, a comparison or a
    /// sum with an Int32 operand.
    wants_int32: HashSet<ExprId>,
    double_boundary_reads: HashSet<ExprId>,
    /// For an operand of a sum an Int32 consumer wants, how many operands share the one
    /// conversion the sum asks for: each is credited its part of the read.
    shares: HashMap<ExprId, u64>,
    forwarded: Forwarded,
    fields: &'a mut fields::Selection,
    int64_locals: bigint::Locals,
}

/// The carrier an expression is produced in without a conversion.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Natural {
    Int32,
    UInt32,
    Double,
}

impl Collect<'_> {
    fn range(&self, expr: &Expr) -> Option<Range> {
        self.facts.interval(expr)
    }
    fn within(&self, expr: &Expr, min: i64, max: i64) -> bool {
        self.range(expr)
            .is_some_and(|range| range.min >= min && range.max <= max)
    }
    fn fits_int32(&self, expr: &Expr) -> bool {
        self.range(expr).is_some_and(Range::fits_int32)
    }
    /// An exact Int32 that Node holds as `-0` only where the readers cannot tell.
    fn exact_int32(&self, expr: &Expr, blind: bool) -> bool {
        self.fits_int32(expr) && (blind || !self.facts.may_be_negative_zero(expr))
    }
    fn exact_uint32(&self, expr: &Expr, blind: bool) -> bool {
        self.within(expr, 0, i64::from(u32::MAX))
            && (blind || !self.facts.may_be_negative_zero(expr))
    }
    fn leaves_room(&self, expr: &Expr) -> bool {
        match self.range(expr) {
            Some(range) => {
                range.fits_int32()
                    && range.min != i64::from(i32::MIN)
                    && range.max != i64::from(i32::MAX)
            }
            None => self.facts.unreached(expr),
        }
    }
    fn non_negative(&self, expr: &Expr) -> bool {
        self.range(expr).is_some_and(|range| range.min >= 0)
    }
    fn non_negative_int32(&self, expr: &Expr) -> bool {
        self.fits_int32(expr) && self.range(expr).is_some_and(|range| range.min >= 0)
    }

    /// An expression whose value is read from, or leaves, a UInt32 cell: an element read whose
    /// proven range leaves Int32 can only come from a Uint32 backing (or an unsigned shift), so
    /// the local that holds it keeps the cell instead of converting it to a Double and back.
    fn uint32_produced(&self, expr: &Expr) -> bool {
        let beyond_int32 = |expr: &Expr| {
            self.range(expr)
                .is_some_and(|range| range.max > i64::from(i32::MAX))
        };
        match &expr.kind {
            // The element read of `entries[i] ?? K` has no range of its own where the index may
            // leave the array, but the merge does.
            ExprKind::Logical {
                operator: LogicalOperator::Coalesce,
                left,
                right,
            } => {
                self.uint32_produced(left)
                    || self.uint32_produced(right)
                    || (matches!(left.kind, ExprKind::Index(_)) && beyond_int32(expr))
            }
            ExprKind::Conditional { yes, no, .. } => {
                self.uint32_produced(yes) || self.uint32_produced(no)
            }
            // A call result beyond Int32 was a Double in the callee's return slot, and its caller
            // reads it through the same bitwise operators.
            ExprKind::Call { .. }
            | ExprKind::Index(_)
            | ExprKind::Binary {
                operator: BinaryOperator::ShiftRightZeroFill,
                ..
            } => beyond_int32(expr),
            _ => false,
        }
    }

    /// A store into an object field: the carrier its value is produced in, and whether the
    /// assignment's own value, which is the stored expression, can show a `-0` to a reader.
    fn field_assign(
        &mut self,
        expr: &Expr,
        key: (ShapeId, FieldId),
        operator: AssignmentOperator,
        value: &Expr,
    ) {
        use AssignmentOperator as Op;
        if !self.fields.priced(key) {
            return;
        }
        let statement = self.eval.contains(&expr.id) || self.for_statements.contains(&expr.id);
        let produced = if operator == Op::Assign { value } else { expr };
        if !statement && self.facts.may_be_negative_zero(produced) {
            self.fields.observe_zero(key);
            if !self.fields.priced(key) {
                return;
            }
        }
        let weight = self.weight();
        let bitwise = matches!(
            operator,
            Op::BitwiseAnd | Op::BitwiseOR | Op::BitwiseXor | Op::ShiftLeft | Op::ShiftRight
        );
        let natural = (operator == Op::Assign).then(|| self.natural(value));
        let sites = self.fields.sites(key);
        match operator {
            Op::Assign => sites.write(natural.expect("assign"), weight),
            _ if bitwise => {
                sites.writes_int32 += weight;
                sites.reads_int32 += weight;
            }
            _ => {
                sites.writes_double += weight;
                sites.reads_double += weight;
            }
        }
    }

    fn register(&mut self, binding: &Binding, start: &Expr) {
        if binding.declared.payload != Some(PayloadKind::Scalar(ScalarKind::Number))
            || binding.declared.null
        {
            return;
        }
        let blind = self.demands.of(Locus::Local(binding.id)) != Demand::Exact;
        let produced = self.uint32_produced(start);
        let range = self.range(start);
        let natural = self.natural(start);
        let weight = self.weight();
        let flexible_start = self.flexible_number(start);
        let start = Start {
            unobserved_entry: binding.mutable && self.facts.unobserved_entry(binding.id),
            int32_when_defined: range.is_none()
                && natural == Natural::Int32
                && self.definitions.declaration(binding.id).is_some()
                && self
                    .facts
                    .when_defined(start)
                    .is_some_and(Range::fits_int32)
                && !self.facts.may_be_negative_zero(start),
            origin: start.origin,
            range,
            may_be_negative_zero: range.is_some() && self.facts.may_be_negative_zero(start),
            computed_word: {
                let integral_singleton =
                    |expr: &Expr| self.range(expr).is_some_and(|r| r.min == r.max);
                match &start.kind {
                    ExprKind::Unary {
                        operator: UnaryOperator::BitwiseNot,
                        argument,
                    } => !integral_singleton(argument),
                    ExprKind::Binary {
                        operator:
                            BinaryOperator::BitwiseAnd
                            | BinaryOperator::BitwiseOR
                            | BinaryOperator::BitwiseXor
                            | BinaryOperator::ShiftLeft
                            | BinaryOperator::ShiftRight,
                        left,
                        right,
                    } => !integral_singleton(left) || !integral_singleton(right),
                    _ => false,
                }
            },
        };
        let unobserved = start.unobserved_entry;
        let mut tracked = Tracked::new(binding.mutable, false, blind, Some(start), produced);
        if !unobserved {
            tracked.sites.write(natural, weight);
            if natural == Natural::Int32 && flexible_start {
                tracked.sites.flexible_writes += weight;
            }
        }
        self.tracked.insert(binding.id, tracked);
    }

    /// How often a site runs relative to the others: `8^depth` for a loop depth capped at 4,
    /// halved under each conditional arm. The weights only rank alternatives; a wrong weight
    /// costs speed, never correctness.
    fn weight(&self) -> u64 {
        (8u64.pow(self.depth.min(4)) * ENTRY_WEIGHT) >> self.arms.min(4)
    }

    /// Representation-neutral Number values. A conditional's test still runs
    /// as authored; only the two independently flexible result values join.
    fn flexible_number(&self, expr: &Expr) -> bool {
        if let Some((yes, no)) = expr.conditional_arms() {
            return self.flexible_number(yes) && self.flexible_number(no);
        }
        matches!(expr.direct_literal(), Some(Literal::Number(value)) if int32_value(*value, NegativeZero::Refused).is_some())
    }

    /// The carrier the expression is produced in without a conversion, by its shape.
    fn natural(&self, expr: &Expr) -> Natural {
        use BinaryOperator as Op;
        match &expr.kind {
            ExprKind::Literal(Literal::Number(number)) => {
                if int32_value(*number, NegativeZero::Zero).is_some() {
                    Natural::Int32
                } else {
                    Natural::Double
                }
            }
            ExprKind::Unary {
                operator: UnaryOperator::BitwiseNot,
                ..
            }
            | ExprKind::Binary {
                operator:
                    Op::BitwiseAnd | Op::BitwiseOR | Op::BitwiseXor | Op::ShiftLeft | Op::ShiftRight,
                ..
            } => Natural::Int32,
            ExprKind::Binary {
                operator: Op::ShiftRightZeroFill,
                ..
            } => Natural::UInt32,
            ExprKind::Binary {
                operator: operator @ (Op::Addition | Op::Subtraction | Op::Multiplication),
                left,
                right,
            } if self.fits_int32(expr)
                && self.natural(left) == Natural::Int32
                && self.natural(right) == Natural::Int32
                // Why a product needs non-negative factors: an Int32 product has no `-0`, so the
                // operators compute one in Int32 only where the factors cannot make it.
                && (*operator != Op::Multiplication
                    || (self.non_negative(left) && self.non_negative(right))) =>
            {
                Natural::Int32
            }
            // The cell an optimistic reading of the local would give it, so that a chain of
            // locals is judged as it will be held.
            ExprKind::Local(id) => match self.tracked.get(id) {
                Some(tracked)
                    if tracked.int32
                        && (!tracked.parameter || self.entries.contains(id))
                        && tracked.start.as_ref().is_none_or(|start| {
                            start.range.is_some()
                                || start.int32_when_defined
                                || start.unobserved_entry
                        }) =>
                {
                    Natural::Int32
                }
                _ => Natural::Double,
            },
            ExprKind::Index(read) => {
                // An element read through an Int32 backing already holds an Int32 cell, even
                // where the index may miss and the read itself is nullable; `??` merges the
                // defined side in Int32. Why not `fits_int32(expr)` alone: a sparse read's own
                // range is unknown, while the backing still makes the write conversion-free.
                if self.facts.int32_array_operand(read.array.id) || self.fits_int32(expr) {
                    Natural::Int32
                } else if self.uint32_produced(expr) {
                    Natural::UInt32
                } else {
                    Natural::Double
                }
            }
            ExprKind::Get {
                target: FieldTarget::ArrayLength,
                ..
            } => Natural::Int32,
            ExprKind::Conditional { yes, no, .. }
            | ExprKind::Logical {
                operator: LogicalOperator::Coalesce,
                left: yes,
                right: no,
            } => {
                let (yes, no) = (self.natural(yes), self.natural(no));
                if yes == no { yes } else { Natural::Double }
            }
            _ => Natural::Double,
        }
    }

    /// Marks the operands of an operator that computes in Int32 where the other side is one.
    fn classify(&mut self, expr: &Expr) {
        // The stored RHS is an integer consumer when the actual settled array
        // family has an Int32 backing. Silence of the arithmetic reader is
        // not evidence that this observation leaves as Double.
        if let Some(write) = expr.write()
            && let Some(value) = write.stored
            && let Some((array, _)) = write.target.index_operands()
            && self.facts.int32_array_operand(array.id)
        {
            self.wants_int32.insert(value.id);
        }
        use BinaryOperator as Op;
        match &expr.kind {
            ExprKind::Index(typeudon_hir::IndexRead { index, .. }) => {
                self.wants_int32.insert(index.id);
            }
            // A join takes either value, so both arms inherit its consumer's demand.
            ExprKind::Conditional {
                yes: left,
                no: right,
                ..
            }
            | ExprKind::Logical {
                operator: LogicalOperator::Coalesce,
                left,
                right,
            } if self.wants_int32.contains(&expr.id) && self.natural(expr) == Natural::Int32 => {
                self.wants_int32.insert(left.id);
                self.wants_int32.insert(right.id);
                if let Some(&share) = self.shares.get(&expr.id) {
                    self.shares.insert(left.id, share);
                    self.shares.insert(right.id, share);
                }
            }
            ExprKind::Binary {
                operator,
                left,
                right,
            } => match operator {
                Op::BitwiseAnd
                | Op::BitwiseOR
                | Op::BitwiseXor
                | Op::ShiftLeft
                | Op::ShiftRight
                | Op::ShiftRightZeroFill => {
                    self.wants_int32.insert(left.id);
                    self.wants_int32.insert(right.id);
                }
                Op::LessThan
                | Op::LessEqualThan
                | Op::GreaterThan
                | Op::GreaterEqualThan
                | Op::Equality
                | Op::Inequality
                | Op::StrictEquality
                | Op::StrictInequality
                | Op::Addition
                | Op::Subtraction
                | Op::Multiplication => {
                    // An exact bigint entry pays for its conversion at a direct operand here.
                    // This cost condition is independent of the Number carrier decision below.
                    for side in [left, right] {
                        if let ExprKind::Local(id) = &side.kind
                            && self.int64_entries.contains(id)
                        {
                            self.used_int64_entries.insert(*id);
                        }
                    }
                    let arithmetic = matches!(
                        operator,
                        Op::Addition | Op::Subtraction | Op::Multiplication
                    );
                    if arithmetic && !self.fits_int32(expr) {
                        return;
                    }
                    // Why a sum's operand that is not a read is not marked: the sum's own consumer
                    // decides whether it is computed in Int32, and it passes the want on below.
                    let reads =
                        |side: &Expr| !arithmetic || matches!(side.kind, ExprKind::Local(_));
                    let double_result = arithmetic && !self.wants_int32.contains(&expr.id);
                    if self.int32_operand(right, arithmetic)
                        && !self.free_beside(left, right)
                        && reads(left)
                    {
                        if double_result
                            && self.flexible_number(right)
                            && !self.wants_int32.contains(&left.id)
                        {
                            self.double_boundary_reads.insert(left.id);
                        }
                        self.wants_int32.insert(left.id);
                    }
                    if self.int32_operand(left, arithmetic)
                        && !self.free_beside(right, left)
                        && reads(right)
                    {
                        if double_result
                            && self.flexible_number(left)
                            && !self.wants_int32.contains(&right.id)
                        {
                            self.double_boundary_reads.insert(right.id);
                        }
                        self.wants_int32.insert(right.id);
                    }
                    // A sum or difference an Int32 consumer wants is computed in Int32 when both
                    // operands are, so its operands are wanted as Int32 too.
                    if matches!(operator, Op::Addition | Op::Subtraction)
                        && self.wants_int32.contains(&expr.id)
                        && self.natural(left) == Natural::Int32
                        && self.natural(right) == Natural::Int32
                    {
                        let share = self
                            .shares
                            .get(&expr.id)
                            .copied()
                            .unwrap_or(1)
                            .saturating_mul(2);
                        for operand in [left, right] {
                            self.wants_int32.insert(operand.id);
                            self.shares.insert(operand.id, share);
                        }
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }

    /// Whether the operand meets the other side as an Int32: its natural carrier, or the result of
    /// a closed function that is an exact Int32, which a comparison reads from the callee's Int32
    /// view of its return.
    fn int32_operand(&self, expr: &Expr, arithmetic: bool) -> bool {
        self.natural(expr) == Natural::Int32
            || (!arithmetic
                && matches!(
                    expr.kind,
                    ExprKind::Call {
                        target: CallTarget::Project { .. },
                        ..
                    }
                )
                && self.fits_int32(expr))
    }

    /// Whether reading `side` beside `other` is the same in either carrier: a parameter held as
    /// a Double beside its Int32 compares and adds with a literal or with another parameter as it
    /// is, so the operand asks for no conversion.
    fn free_beside(&self, side: &Expr, other: &Expr) -> bool {
        let parameter = |expr: &Expr| {
            matches!(&expr.kind, ExprKind::Local(id)
                if self.tracked.get(id).is_some_and(|tracked| tracked.parameter))
        };
        parameter(side) && (matches!(other.kind, ExprKind::Literal(_)) || parameter(other))
    }

    fn function(&mut self, function: &Function) {
        // The wrapping cell converts the argument once at entry, before any default initializer
        // runs, and a suspending body would keep the Double across the suspension.
        let entry_conversion = !function.is_async
            && function
                .parameters
                .iter()
                .all(|other| matches!(other.initialization, ParameterInit::Required));
        for parameter in &function.parameters {
            if parameter.ty == ValueType::plain(ScalarKind::Number) {
                let blind = self.demands.of(Locus::Local(parameter.binding)) != Demand::Exact;
                let mut tracked = Tracked::new(true, true, blind, None, false);
                tracked.bits = entry_conversion && self.demands.bits_only_reads(parameter.binding);
                self.tracked.insert(parameter.binding, tracked);
            }
        }
        if let Some(fields) = &function.object_fields {
            for field in fields {
                if let Some(value) = &field.initializer {
                    self.expr(value);
                }
            }
        }
        // A default initializer runs after the Int32 cell is installed and may write the
        // parameter as a Number, which the cell would round. The flag is cleared for the walk so
        // that only a write inside an initializer shows.
        let earlier: Vec<(BindingId, bool)> = function
            .parameters
            .iter()
            .filter_map(|parameter| {
                let tracked = self.tracked.get_mut(&parameter.binding)?;
                Some((parameter.binding, std::mem::take(&mut tracked.written)))
            })
            .collect();
        for parameter in &function.parameters {
            if let ParameterInit::Default(value) = &parameter.initialization {
                self.expr(value);
            }
        }
        for (binding, written) in earlier {
            if let Some(tracked) = self.tracked.get_mut(&binding) {
                if tracked.written {
                    tracked.int32 = false;
                }
                tracked.written |= written;
            }
        }
        self.statements(&function.body.statements);
    }

    /// The statements of one list, which is where a binding declared by one is in scope for the
    /// statements after it.
    fn statements(&mut self, statements: &[Stmt]) {
        let program = self.program;
        let suspensions = self.statement_facts;
        let mut last_suspending = None;
        for (index, statement) in statements.iter().enumerate() {
            self.int64_locals.declare(self.facts, statement, || {
                // Later candidates have shorter suffixes of this same statement list.
                // The first viable candidate alone finds the last suspending statement.
                let last = *last_suspending.get_or_insert_with(|| {
                    let start = index + 1;
                    statements[start..]
                        .iter()
                        .rposition(|statement| {
                            suspensions.map_or_else(
                                || typeudon_hir::flow::statement_suspends(statement),
                                |facts| facts.suspends(program, statement),
                            )
                        })
                        .map(|offset| start + offset)
                });
                last.is_some_and(|last| index < last)
            });
            self.stmt(statement);
        }
    }

    /// The start of a cursor an Int32 cell would take is read as an Int32; that of a `const` is
    /// read where its readers want it. A `for` initializer is such a start too: it is what a
    /// `let` in front of a `while` loop becomes.
    fn declared(&mut self, declaration: &Declaration) {
        if declaration.binding.mutable
            && declaration.binding.declared.payload == Some(PayloadKind::Scalar(ScalarKind::Number))
            && self.natural(&declaration.initializer) == Natural::Int32
        {
            self.wants_int32.insert(declaration.initializer.id);
        }
        self.expr(&declaration.initializer);
    }

    fn assign(
        &mut self,
        expr: &Expr,
        binding: BindingId,
        operator: AssignmentOperator,
        value: &Expr,
    ) {
        use AssignmentOperator as Op;
        let Some(local_blind) = self.tracked.get(&binding).map(|t| t.blind) else {
            return;
        };
        let parameter = self.tracked[&binding].parameter;
        let untouched = !assigns_within(binding, value);
        let statement = self.eval.contains(&expr.id) || self.for_statements.contains(&expr.id);
        // Why the relaxation needs a statement: the value of an assignment that is read is the
        // stored expression, whose zero the cell would lose, and the demand of the local does not
        // cover that read.
        let blind = local_blind && statement;
        let bitwise = matches!(
            operator,
            Op::BitwiseAnd | Op::BitwiseOR | Op::BitwiseXor | Op::ShiftLeft | Op::ShiftRight
        );
        let int32 = match operator {
            Op::Assign => self.exact_int32(value, blind),
            // The sum is added in Int32 after the right side is evaluated, so the right side must
            // not write the local it is added to.
            Op::Addition | Op::Subtraction => {
                self.fits_int32(value) && self.fits_int32(expr) && untouched
            }
            // `>>>=` is a Uint32 and only an Int32 when the range proof keeps it below 2^31.
            Op::ShiftRightZeroFill => self.fits_int32(expr) && untouched,
            // Every result of these operators is an Int32 that is never `-0`, whatever the
            // operands, so no range is needed.
            _ if bitwise => untouched,
            _ => false,
        };
        let int32_strict = match operator {
            Op::Assign => self.exact_int32(value, false),
            _ => int32,
        };
        let reason = match operator {
            Op::Assign => "the assigned value is not proven an exact Int32",
            Op::Addition | Op::Subtraction => {
                "the sum is not proven to stay inside Int32, or the right side writes the local"
            }
            Op::ShiftRightZeroFill => {
                "the unsigned shift is not proven to stay inside Int32, or the right side writes the local"
            }
            _ if bitwise => "the right side writes the local",
            _ => "this compound assignment has no Int32 form",
        };
        let uint32 = operator == Op::Assign && self.exact_uint32(value, blind);
        let produced = operator == Op::Assign && self.uint32_produced(value);
        // Only statements are accepted by the wrapping cell, so that no result of a step or an
        // assignment is read.
        let bits = statement
            && !parameter_blocks_arithmetic(parameter, operator)
            && match operator {
                Op::Assign => self.range(value).is_some(),
                // Why the sum's own range: a step is no reader, so only the range keeps the
                // Double the readers would have seen inside the integers it holds exactly.
                Op::Addition | Op::Subtraction => {
                    self.fits_int32(value) && self.range(expr).is_some()
                }
                Op::ShiftRightZeroFill => true,
                _ if bitwise => true,
                _ => false,
            }
            && untouched;
        // Whether the write can leave the wrapping cell with another number than the local's.
        let modular = match operator {
            Op::Assign => !self.fits_int32(value),
            Op::Addition | Op::Subtraction | Op::ShiftRightZeroFill => !self.fits_int32(expr),
            _ => false,
        };
        // The clamped cell: `local = e` and the statement `local += e`, `e` a non-negative Int32.
        let eval = self.eval.contains(&expr.id);
        let mut clamped_write = false;
        let clamped = match operator {
            Op::Assign => self.exact_int32(value, blind) && self.non_negative_int32(value),
            Op::Addition => {
                let exact = self.fits_int32(expr);
                clamped_write = !exact && eval;
                (exact || eval) && self.non_negative_int32(value)
            }
            _ => false,
        } && untouched;
        let origin = expr.origin;
        let why = self.why;
        let weight = self.weight();
        // A compound bitwise write reads the old value as an Int32 and leaves an Int32; the other
        // writes bring the natural carrier of the right side.
        let (write, read) = match operator {
            Op::ShiftRightZeroFill => (Natural::UInt32, true),
            _ if bitwise => (Natural::Int32, true),
            _ => (self.natural(value), false),
        };
        // The value a step or an assignment brings is read as an Int32 where the cell takes it.
        if matches!(operator, Op::Assign | Op::Addition | Op::Subtraction)
            && write == Natural::Int32
        {
            self.wants_int32.insert(value.id);
        }
        let flexible = operator == Op::Assign && self.flexible_number(value);
        let tracked = self.tracked.get_mut(&binding).expect("tracked");
        tracked.sites.write(write, weight);
        if flexible {
            tracked.sites.flexible_writes += weight;
        }
        if operator != Op::Assign {
            tracked.sites.unpriced_steps = true;
        }
        if read {
            tracked.sites.reads_int32 += weight;
        }
        tracked.written = true;
        tracked.keep_blame(int32, why, origin, reason);
        tracked.int32 &= int32;
        tracked.int32_strict &= int32_strict;
        tracked.uint32 &= uint32;
        tracked.produced |= produced;
        tracked.bits_writes += 1;
        tracked.bits &= bits;
        tracked.modular |= modular;
        tracked.clamped &= clamped;
        tracked.clamped_writes += usize::from(clamped_write);
    }

    fn update(&mut self, expr: &Expr, binding: BindingId) {
        let statement = self.eval.contains(&expr.id) || self.for_statements.contains(&expr.id);
        // A postfix result is the old value, so the new one is checked through its successor: the
        // proof must leave room for the step.
        // Why only the end the step moves toward: a decrement of a value that reaches the Int32
        // maximum still leaves room, and the other end is not reached.
        let int32 = match &expr.kind {
            ExprKind::Update {
                operator: UpdateOperator::Decrement,
                ..
            } => self
                .range(expr)
                .is_some_and(|range| range.fits_int32() && range.min != i64::from(i32::MIN)),
            ExprKind::Update {
                operator: UpdateOperator::Increment,
                ..
            } => self
                .range(expr)
                .is_some_and(|range| range.fits_int32() && range.max != i64::from(i32::MAX)),
            _ => self.leaves_room(expr),
        } || self.facts.unreached(expr);
        let summed = self.range(expr).is_some();
        let origin = expr.origin;
        let why = self.why;
        let Some(tracked) = self.tracked.get_mut(&binding) else {
            return;
        };
        tracked.written = true;
        tracked.sites.unpriced_steps = true;
        tracked.keep_blame(
            int32,
            why,
            origin,
            "the step is not proven to leave room below the Int32 limits",
        );
        tracked.int32 &= int32;
        tracked.int32_strict &= int32;
        tracked.uint32 = false;
        // A step of a parameter has no integer start to keep congruent; a step could carry a
        // clamped cell past its maximum.
        tracked.bits_writes += 1;
        tracked.modular |= !int32;
        tracked.bits &= statement && summed && !tracked.parameter;
        tracked.clamped = false;
    }

    fn finish(self) -> (Storage, HashSet<BindingId>) {
        let mut storage = Storage::default();
        // The locals and parameters whose cell, if they get the wrapping one, can differ from
        // their Number.
        let mut modular = HashSet::default();
        for (binding, tracked) in &self.tracked {
            if tracked.parameter {
                if tracked.modular {
                    modular.insert(*binding);
                }
                storage.parameters.insert(
                    *binding,
                    ParameterLegal {
                        int32: tracked.int32,
                        bits: tracked.bits && !self.demands.derived_reads(Locus::Local(*binding)),
                        written: tracked.written,
                        entry: self.entries.contains(binding),
                        sites: tracked.sites,
                    },
                );
                continue;
            }
            let Some(start) = &tracked.start else {
                continue;
            };
            let blind = tracked.blind;
            let start_exact = start.exact_int32(blind);
            // A singleton range is not a materialized literal. In
            // particular, a signed bitwise producer already emits Int32:
            // keeping its carrier avoids adding a Double conversion
            // merely because stronger word facts proved its exact value.
            // Integral singleton operands retain the constant-folding path.
            let const_known = !tracked.mutable
                && !start.computed_word
                && start.range.is_some_and(|range| range.min == range.max);
            // A `const` is planned although nothing writes it: its Int32 cell is what lets a later
            // sum or comparison with another cell stay Int32. A `let` nothing writes gains
            // nothing.
            let int32 = (start_exact || start.unobserved_entry)
                && !const_known
                && tracked.int32
                && tracked.written == tracked.mutable;
            let clamped = start_exact
                && tracked.mutable
                && start.range.is_some_and(|range| range.min >= 0)
                && tracked.clamped
                && tracked.clamped_writes > 0
                && self.demands.clamped_reads_only(*binding);
            // A `const` is planned as for the Int32 cell, from its start alone.
            let uint32 = start.exact_uint32(blind)
                && tracked.uint32
                && tracked.produced
                && tracked.written == tracked.mutable;
            // Why not beside the unsigned cell: that one takes a Uint32 write as it is, which the
            // wrapping cell converts.
            let bits = !uint32
                && start.range.is_some()
                && !const_known
                && tracked.mutable
                && tracked.bits
                && tracked.bits_writes > 0
                && self.demands.bits_only_reads(*binding);
            if tracked.modular || !start_exact {
                modular.insert(*binding);
            }
            storage.locals.insert(
                *binding,
                Legal {
                    int32,
                    unobserved_entry: int32 && start.unobserved_entry,
                    int32_when_defined: start.int32_when_defined,
                    int32_strict: int32
                        && tracked.int32_strict
                        && (start.exact_int32(false) || start.unobserved_entry),
                    uint32,
                    bits,
                    clamped,
                    native_uint32: tracked.produced,
                    sites: tracked.sites,
                },
            );
            if self.why
                && !(int32 || clamped || bits)
                && let Some(blame) = blame_of(tracked, start, start_exact, const_known)
            {
                storage.blame.insert(*binding, blame);
            }
        }
        storage.forward_reads(self.forwarded);
        (storage, modular)
    }
}

fn blame_of(
    tracked: &Tracked,
    start: &Start,
    start_exact: bool,
    const_known: bool,
) -> Option<Blame> {
    if !start_exact {
        let reason = match start.range {
            None => "no integer range is known for its start value".to_owned(),
            Some(range) if !start.fits_int32() => format!(
                "its start value ranges over [{}, {}], outside Int32",
                range.min, range.max
            ),
            Some(_) => "its start value may be -0, which an Int32 cell cannot hold".to_owned(),
        };
        return Some(Blame {
            origin: start.origin,
            because: None,
            reason: format!("number local not held as Int32: {reason}"),
        });
    }
    if const_known || (tracked.int32 && tracked.written != tracked.mutable) {
        return None;
    }
    let (origin, reason) = tracked
        .blame
        .unwrap_or((start.origin, "a write or use of it has no Int32 form"));
    Some(Blame {
        origin,
        because: (origin != start.origin).then_some(start.origin),
        reason: format!("number local not held as Int32: {reason}"),
    })
}

/// A parameter's value at entry may be fractional, infinite or NaN, so `ToInt32(x + 1)` is not
/// `ToInt32(x) + 1` for it: only the writes that apply `ToInt32` first are congruent.
fn parameter_blocks_arithmetic(parameter: bool, operator: AssignmentOperator) -> bool {
    parameter
        && matches!(
            operator,
            AssignmentOperator::Addition | AssignmentOperator::Subtraction
        )
}

impl Tracked {
    fn new(
        mutable: bool,
        parameter: bool,
        blind: bool,
        start: Option<Start>,
        produced: bool,
    ) -> Tracked {
        Tracked {
            mutable,
            parameter,
            blind,
            start,
            written: false,
            int32: true,
            int32_strict: true,
            uint32: true,
            bits: true,
            clamped: true,
            produced,
            modular: false,
            bits_writes: 0,
            clamped_writes: 0,
            sites: Sites::default(),
            blame: None,
        }
    }
    /// Keeps the first write that disqualified the local for `--why`.
    fn keep_blame(&mut self, accepted: bool, why: bool, origin: Origin, reason: &'static str) {
        if !accepted && self.int32 && self.blame.is_none() && why {
            self.blame = Some((origin, reason));
        }
    }
}

impl Visit for Collect<'_> {
    fn expr(&mut self, expr: &Expr) {
        self.classify(expr);
        match &expr.kind {
            ExprKind::Local(id) if self.tracked.contains_key(id) => {
                let weight = self.weight();
                let wanted = self.wants_int32.contains(&expr.id);
                let part = weight / self.shares.get(&expr.id).copied().unwrap_or(1).max(1);
                // An argument outside Int32 is converted at entry, which no write shows.
                let outside = !self.fits_int32(expr);
                if let Some(tracked) = self.tracked.get_mut(id) {
                    tracked.modular |= tracked.parameter && outside;
                    if wanted {
                        tracked.sites.reads_int32 += part;
                        if self.double_boundary_reads.contains(&expr.id) {
                            tracked.sites.double_boundary_reads += part;
                        }
                    } else {
                        tracked.sites.reads_double += weight;
                    }
                }
            }
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                arguments,
                ..
            } => {
                let weight = self.weight();
                let parameters = &self.program.functions[function].parameters;
                for (argument, parameter) in arguments.iter().zip(parameters) {
                    if let ExprKind::Local(from) = argument.kind
                        && self.entries.contains(&parameter.binding)
                        && self.tracked.contains_key(&from)
                    {
                        self.forwarded
                            .entry(parameter.binding)
                            .or_default()
                            .push((from, weight));
                    }
                }
                visit::walk_expr(self, expr);
            }
            ExprKind::Conditional { test, yes, no } => {
                self.expr(test);
                self.arms += 1;
                self.expr(yes);
                self.expr(no);
                self.arms -= 1;
            }
            ExprKind::Logical { left, right, .. } => {
                self.expr(left);
                self.arms += 1;
                self.expr(right);
                self.arms -= 1;
            }
            // A handler's block is a statement list of its own, so a local it declares is open
            // for the statements after it, and its pairs are found there.
            ExprKind::PromiseThen {
                promise,
                fulfilled,
                rejected,
            } => {
                self.expr(promise);
                for handler in [fulfilled, rejected].into_iter().flatten() {
                    match &handler.body {
                        PromiseHandlerBody::Expression(value) => self.expr(value),
                        PromiseHandlerBody::Block(block) => self.statements(&block.statements),
                    }
                }
            }
            ExprKind::Assign {
                target: Place::Local(binding),
                operator,
                value,
            } if self.tracked.contains_key(binding) => {
                self.assign(expr, *binding, *operator, value);
                self.expr(value);
            }
            // Every compound assignment of a bigint is spelled `x = x op v` by now.
            ExprKind::Assign {
                target: Place::Local(binding),
                operator,
                value,
            } => {
                let simple = *operator == AssignmentOperator::Assign;
                self.int64_locals.write(self.facts, *binding, expr, simple);
                self.expr(value);
            }
            ExprKind::Update {
                target: Place::Local(binding),
                ..
            } if self.tracked.contains_key(binding) => self.update(expr, *binding),
            ExprKind::Update {
                target: Place::Local(binding),
                ..
            } => {
                self.int64_locals.write(self.facts, *binding, expr, true);
            }
            ExprKind::Get {
                target: FieldTarget::Object { shape, field },
                ..
            } if self.fields.priced((*shape, *field)) => {
                let weight = self.weight();
                let sites = self.fields.sites((*shape, *field));
                if self.wants_int32.contains(&expr.id) {
                    sites.reads_int32 += weight;
                } else {
                    sites.reads_double += weight;
                }
                visit::walk_expr(self, expr);
            }
            ExprKind::Assign {
                target:
                    Place::Field {
                        target: FieldTarget::Object { shape, field },
                        ..
                    },
                operator,
                value,
            } => {
                self.field_assign(expr, (*shape, *field), *operator, value);
                visit::walk_expr(self, expr);
            }
            ExprKind::Update {
                target:
                    Place::Field {
                        target: FieldTarget::Object { shape, field },
                        ..
                    },
                ..
            } if self.fields.priced((*shape, *field)) => {
                let weight = self.weight();
                let sites = self.fields.sites((*shape, *field));
                sites.writes_int32 += weight;
                sites.reads_int32 += weight;
                visit::walk_expr(self, expr);
            }
            _ => visit::walk_expr(self, expr),
        }
    }

    fn place(&mut self, place: &Place) {
        // Any other write (a destructuring target, a loop variable) has no cell form.
        if let Place::Local(binding) = place {
            self.int64_locals.refuse(*binding);
            if let Some(tracked) = self.tracked.get_mut(binding) {
                tracked.written = true;
                tracked.int32 = false;
                tracked.int32_strict = false;
                tracked.uint32 = false;
                tracked.bits = false;
                tracked.clamped = false;
            }
        }
        visit::walk_place(self, place);
    }

    fn stmt(&mut self, stmt: &Stmt) {
        match &stmt.kind {
            StmtKind::Eval(value) => {
                self.eval.insert(value.id);
            }
            StmtKind::For { init, update, .. } => {
                if let Some(ForInit::Expression(value)) = init {
                    self.for_statements.insert(value.id);
                }
                if let Some(update) = update {
                    self.for_statements.insert(update.id);
                }
            }
            _ => {}
        }
        match &stmt.kind {
            StmtKind::Declare(declarations) => {
                for declaration in declarations {
                    self.declared(declaration);
                }
                if let [declaration] = declarations.as_slice() {
                    self.register(&declaration.binding, &declaration.initializer);
                }
            }
            StmtKind::Block(block) => self.statements(&block.statements),
            StmtKind::Try {
                body,
                catch,
                finalizer,
                ..
            } => {
                for block in std::iter::once(body).chain(catch).chain(finalizer) {
                    self.statements(&block.statements);
                }
            }
            StmtKind::Switch {
                discriminant,
                cases,
            } => {
                self.expr(discriminant);
                self.arms += 1;
                for case in cases {
                    if let Some(test) = &case.test {
                        self.expr(test);
                    }
                    self.statements(&case.body);
                }
                self.arms -= 1;
            }
            StmtKind::If { test, yes, no } => {
                self.expr(test);
                self.arms += 1;
                self.stmt(yes);
                if let Some(no) = no {
                    self.stmt(no);
                }
                self.arms -= 1;
            }
            StmtKind::While { .. } | StmtKind::DoWhile { .. } | StmtKind::ForOf { .. } => {
                self.depth += 1;
                visit::walk_stmt(self, stmt);
                self.depth -= 1;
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
                            self.declared(declaration);
                        }
                        if let [declaration] = declarations.as_slice() {
                            self.register(&declaration.binding, &declaration.initializer);
                        }
                    }
                    Some(ForInit::Expression(value)) => self.expr(value),
                    None => {}
                }
                self.depth += 1;
                if let Some(test) = test {
                    self.expr(test);
                }
                self.stmt(body);
                if let Some(update) = update {
                    self.expr(update);
                }
                self.depth -= 1;
            }
            _ => visit::walk_stmt(self, stmt),
        }
    }
}
