//! What the readers of a Number can observe of it.
//!
//! Every place that keeps a Number (a local, a parameter, a function's return value, an object
//! field) is a locus. The demand of a locus is the join of what its readers observe, found by a
//! backward analysis: a reader tells the producer which part of the value it looks at. A producer
//! may then keep any cell that reproduces that part, which is how a field only bitwise operators
//! read can hold the bits of what is stored in an Int32 cell.
//!
//! The lattice, from least to most observed:
//!
//! ```text
//! Unused < Bits(mask) < Bits(all) < ZeroBlind < Exact        Clamped < ZeroBlind
//! ```
//!
//! Why whole-program passes to a fixpoint and not a worklist of chains: each pass is one linear
//! walk, the chains of dependent loci are short, and a program that does not settle within
//! `MAX_PASSES` falls back to `Exact` everywhere, which keeps every carrier decision legal.
use crate::call_graph;
use crate::effects;
use crate::hir::visit::{self, Visit};
use crate::hir::*;
use crate::integer_ranges::{Analysis as Ranges, expression_payloads};
use crate::numeric_storage::ExactEntries;
use typeudon_hir::{HashMap, HashSet};

/// What a reader can tell about a Number.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Demand {
    /// No reader.
    #[default]
    Unused,
    /// Only `ToInt32(value) & mask`.
    Bits(u32),
    /// Only how the value orders against numbers below `i32::MAX`, so `min(value, i32::MAX)`
    /// serves it.
    Clamped,
    /// The exact number, but not the sign of a zero.
    ZeroBlind,
    /// The Double itself: `-0`, fractions, NaN and infinities included.
    Exact,
}

impl Demand {
    pub const ALL_BITS: Self = Self::Bits(u32::MAX);
    /// The low five bits: what a shift count is read as.
    pub const SHIFT_COUNT: Self = Self::Bits(0x1f);

    fn bits(mask: u32) -> Self {
        if mask == 0 {
            Self::Unused
        } else {
            Self::Bits(mask)
        }
    }

    pub fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Unused, value) | (value, Self::Unused) => value,
            (Self::Exact, _) | (_, Self::Exact) => Self::Exact,
            (Self::Bits(a), Self::Bits(b)) => Self::bits(a | b),
            (Self::Clamped, Self::Clamped) => Self::Clamped,
            _ => Self::ZeroBlind,
        }
    }

    /// A word AND cannot observe a bit that the other word has clear.
    fn and_operand(possible_other_bits: u32) -> Self {
        Self::bits(possible_other_bits)
    }

    /// Does a bit demand ignore every high bit that an arithmetic shift would copy from
    /// the sign instead of filling with zero? Counts are the shared modulo-32 set, not the
    /// authored count. This certificate is for a Number consumed as bits, not its exact value.
    pub fn unsigned_fill_unobserved(self, counts: u32) -> bool {
        if counts == 0 {
            return false;
        }
        let largest = 31 - counts.leading_zeros();
        let kept = u32::MAX >> largest;
        match self {
            Self::Unused => true,
            Self::Bits(mask) => mask & !kept == 0,
            Self::Clamped | Self::ZeroBlind | Self::Exact => false,
        }
    }

    /// The demand on the operands of `+`, `-` and `*` (and negation) whose result is demanded as
    /// `self`. Bits pass only when `exact`: the operands are integers and the result is inside
    /// the safe integers, so the carries of the exact result are the carries of the integers.
    /// Why both premises: `(0.5 + 0.5) | 0` is 1 while the truncated operands sum to 0, and a
    /// Double sum beyond 2^53 has already lost the low bits Node would see.
    fn arithmetic_operand(self, exact: bool) -> Self {
        match self {
            Self::Unused => Self::Unused,
            Self::Bits(mask) if exact => {
                // A carry only moves up, so the bits above the highest demanded one are not read.
                Self::bits(u32::MAX >> mask.leading_zeros())
            }
            Self::Bits(_) | Self::Exact => Self::Exact,
            Self::Clamped | Self::ZeroBlind => Self::ZeroBlind,
        }
    }
}

/// The operands of imul are both converted to Uint32 before multiplication. A
/// Number product *inside* either operand still needs the usual exactness proof.
pub fn reads_argument_bits(target: CallTarget) -> bool {
    matches!(
        target,
        CallTarget::Host(HostCall::Math(MathIntrinsic::Imul))
    )
}

/// A place that keeps a Number.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Locus {
    /// A local or a parameter.
    Local(BindingId),
    /// A field of the instances of a shape.
    Field(ShapeId, FieldId),
    /// The value a function returns, as every call of it reads it.
    Return(FunctionId),
}

impl Locus {
    /// The local or field that `expr` reads, when it is a plain read of one.
    pub fn read_by(expr: &Expr) -> Option<Self> {
        match &expr.kind {
            ExprKind::Local(id) => Some(Self::Local(*id)),
            ExprKind::Get {
                target: FieldTarget::Object { shape, field },
                ..
            } => Some(Self::Field(*shape, *field)),
            _ => None,
        }
    }
}

/// What the readers of one locus observe, by kind of reader.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Observed {
    /// Every read that is not a step of the locus itself.
    reads: Demand,
    /// The reads of the old value by the statements `x++`, `x--`, `x += e` and `x -= e`. Why they
    /// are kept apart: a step keeps a wrapping cell congruent whatever else is read (the cell's legality requires the
    /// sum to have a range), and a clamped
    /// cell's own `x += e` is excused by its legality row, so neither decision may see them.
    steps: Demand,
    /// The reads whose own value is not inside Int32, which a clamped cell cannot serve exactly.
    wide: Demand,
    /// Some read is neither a direct operand of a bitwise operator (or of a wrapping element
    /// store or `Math.imul`) nor a plain copy into another locus. Why it matters: a cell that
    /// holds `ToInt32` of a value outside Int32 gives such a read another number than the range
    /// facts describe, and the conversions after it trust those facts.
    derived: bool,
}

/// The nontrivial bitwise operand demands already decided by the shared backwards walk.
#[derive(Default)]
pub struct BitwiseDemands {
    and: HashMap<(ExprId, ExprId, ExprId), (Demand, Demand)>,
}

impl BitwiseDemands {
    pub fn operands(&self, expression: ExprId, left: ExprId, right: ExprId) -> (Demand, Demand) {
        self.and
            .get(&(expression, left, right))
            .copied()
            .unwrap_or((Demand::ALL_BITS, Demand::ALL_BITS))
    }
}

/// The demand of every locus of a program.
#[derive(Default)]
pub struct Demands {
    bitwise: BitwiseDemands,
    table: HashMap<Locus, Observed>,
    /// `(source, destination)` of each plain copy of one locus into a local or a field.
    copies: HashSet<(Locus, Locus)>,
    /// The shapes whose fields something copies as a whole, so each field is observed exactly.
    pinned: HashSet<ShapeId>,
    /// The passes did not settle: nothing is known.
    unsettled: bool,
}

fn closure(edges: &HashMap<Locus, Vec<Locus>>, mut pending: Vec<Locus>) -> HashSet<Locus> {
    let mut seen = HashSet::default();
    while let Some(locus) = pending.pop() {
        if seen.insert(locus) {
            pending.extend(edges.get(&locus).into_iter().flatten().copied());
        }
    }
    seen
}

impl Demands {
    /// Retain only the already decided operand projections for emission, not the locus table.
    pub fn into_bitwise_demands(self) -> BitwiseDemands {
        if self.unsettled {
            BitwiseDemands::default()
        } else {
            self.bitwise
        }
    }

    fn pinned_locus(&self, locus: Locus) -> bool {
        self.unsettled || matches!(locus, Locus::Field(shape, _) if self.pinned.contains(&shape))
    }

    fn observed(&self, locus: Locus) -> Observed {
        self.table.get(&locus).copied().unwrap_or_default()
    }

    /// Everything the readers observe, steps included.
    pub fn of(&self, locus: Locus) -> Demand {
        if self.pinned_locus(locus) {
            return Demand::Exact;
        }
        let observed = self.observed(locus);
        observed.reads.join(observed.steps)
    }

    /// What the readers other than the steps of the locus observe.
    pub fn reads(&self, locus: Locus) -> Demand {
        if self.pinned_locus(locus) {
            return Demand::Exact;
        }
        self.observed(locus).reads
    }

    /// What the reads observe whose own value is not inside Int32, steps excluded.
    pub fn wide_reads(&self, locus: Locus) -> Demand {
        if self.pinned_locus(locus) {
            return Demand::Exact;
        }
        self.observed(locus).wide
    }

    /// All copies of roots that can keep just their bits. A Number read disqualifies
    /// every source that can reach it, even across cycles. A different root can still
    /// share a safe destination with a disqualified one.
    pub(crate) fn wrapping_copies(&self, roots: &[Locus]) -> HashSet<Locus> {
        if roots.is_empty() {
            return HashSet::default();
        }
        let mut copies: HashMap<Locus, Vec<Locus>> = HashMap::default();
        for &(source, destination) in &self.copies {
            copies.entry(source).or_default().push(destination);
        }
        let reached = closure(&copies, roots.to_vec());
        let derived: Vec<_> = reached
            .iter()
            .copied()
            .filter(|&locus| self.derived_reads(locus))
            .collect();
        if derived.is_empty() {
            return reached;
        }

        // Only a Number read downstream of a candidate needs the reverse index.
        let mut sources: HashMap<Locus, Vec<Locus>> = HashMap::default();
        for source in reached {
            for &destination in copies.get(&source).into_iter().flatten() {
                sources.entry(destination).or_default().push(source);
            }
        }
        let blocked = closure(&sources, derived);
        let accepted = roots
            .iter()
            .copied()
            .filter(|root| !blocked.contains(root))
            .collect();
        closure(&copies, accepted)
    }

    /// Whether some read of the locus gets at its Number; a locus written outside Int32 must
    /// then keep it.
    pub fn derived_reads(&self, locus: Locus) -> bool {
        self.pinned_locus(locus) || self.observed(locus).derived
    }

    /// Whether every read of the parameter or local, a step of itself excepted, looks only at
    /// bits.
    pub fn bits_only_reads(&self, binding: BindingId) -> bool {
        self.bits_only(self.reads(Locus::Local(binding)))
    }

    /// Whether every read of the local that is not inside Int32 compares it with a number below
    /// `i32::MAX`, so that `min(value, i32::MAX)` serves it.
    pub fn clamped_reads_only(&self, binding: BindingId) -> bool {
        matches!(
            self.wide_reads(Locus::Local(binding)),
            Demand::Unused | Demand::Clamped
        )
    }

    fn bits_only(&self, demand: Demand) -> bool {
        matches!(demand, Demand::Unused | Demand::Bits(_))
    }
}

/// More passes than the longest chain of loci that hand a demand on has been seen to need.
const MAX_PASSES: usize = 64;

pub fn analyze(program: &Program, ranges: &Ranges) -> Demands {
    solve(program, ranges, None)
}

pub(crate) fn solve(
    program: &Program,
    ranges: &Ranges,
    entries: Option<&mut ExactEntries<'_>>,
) -> Demands {
    let open = call_graph::open_functions(program);
    let mut solver = Solver {
        program,
        ranges,
        demands: Demands::default(),
        open,
        entries,
        changed: false,
        derived: true,
        current: None,
        payloads: expression_payloads(program),
    };
    // Why an open or async function's result is pinned: something other than a direct call reads
    // it, so no list of call sites says what is observed.
    for function in program.functions.values() {
        if function.is_async || solver.open.contains(&function.id) {
            solver.modify(Locus::Return(function.id), |observed| {
                observed.reads = Demand::Exact;
            });
        } else if let Some(entries) = &mut solver.entries {
            entries.seed(function);
        }
    }
    for _ in 0..MAX_PASSES {
        solver.changed = false;
        solver.pass();
        // Argument ranges are fixed before demand propagation. Even if demands fail to
        // settle, the first complete pass has checked every entry independently.
        solver.entries = None;
        if !solver.changed {
            return solver.demands;
        }
    }
    Demands {
        unsettled: true,
        ..Demands::default()
    }
}

struct Solver<'a, 'facts> {
    entries: Option<&'a mut ExactEntries<'facts>>,
    program: &'a Program,
    ranges: &'a Ranges,
    demands: Demands,
    open: HashSet<FunctionId>,
    changed: bool,
    /// Whether the value being demanded is read as a Number. Every expression resets it, so only
    /// the operand a bitwise operator reads directly is exempt.
    derived: bool,
    /// The function whose body is walked; none inside a promise handler, whose `return` is not
    /// the function's.
    current: Option<FunctionId>,
    /// The payload of every expression, which says what class an indexed array has.
    payloads: HashMap<ExprId, PayloadKind>,
}

impl Solver<'_, '_> {
    /// What a store into an element of `array` observes of the stored Number: the wrap of the
    /// class keeps only the low bits of the classes whose store takes an Int32 cell as it is
    /// (`Uint8`, `Uint16`, `Int32`). Why not `Int8` and `Uint32`: their stores of an Int32 cell
    /// go through a Double (a sign extension, a remainder), so a wrapped cell would add a
    /// conversion where the Double had none.
    fn element_store(&self, array: &Expr) -> Demand {
        match self.payloads.get(&array.id) {
            Some(PayloadKind::TypedArray(kind)) => match kind {
                TypedArrayKind::Uint8 => Demand::Bits(0xff),
                TypedArrayKind::Uint16 | TypedArrayKind::Uint16Wide => Demand::Bits(0xffff),
                TypedArrayKind::Int32 => Demand::ALL_BITS,
                TypedArrayKind::Int8
                | TypedArrayKind::Uint32
                | TypedArrayKind::Uint8Clamped
                | TypedArrayKind::Float32
                | TypedArrayKind::Float64 => Demand::Exact,
            },
            _ => Demand::Exact,
        }
    }

    fn of(&self, locus: Locus) -> Demand {
        self.demands.of(locus)
    }

    fn reads(&self, locus: Locus) -> Demand {
        self.demands.reads(locus)
    }

    fn modify(&mut self, locus: Locus, change: impl FnOnce(&mut Observed)) {
        let old = self.demands.observed(locus);
        let mut new = old;
        change(&mut new);
        if new != old {
            self.demands.table.insert(locus, new);
            self.changed = true;
        }
    }

    /// A read of the locus by something that is not a step of it. `fits` says the read's own
    /// value is inside Int32.
    fn read(&mut self, locus: Locus, demand: Demand, fits: bool) {
        self.modify(locus, |observed| {
            observed.reads = observed.reads.join(demand);
            if !fits {
                observed.wide = observed.wide.join(demand);
            }
        });
    }

    fn step(&mut self, locus: Locus, demand: Demand) {
        self.modify(locus, |observed| {
            observed.steps = observed.steps.join(demand)
        });
    }

    fn derive(&mut self, locus: Locus) {
        self.modify(locus, |observed| observed.derived = true);
    }

    fn demand_as(&mut self, expr: &Expr, demand: Demand, derived: bool) {
        let outer = std::mem::replace(&mut self.derived, derived);
        self.demand(expr, demand);
        self.derived = outer;
    }

    /// `value` is stored into the local or field `destination` as it is. A read of a locus
    /// there is a copy; any other expression is walked as a Number.
    fn copy_into(&mut self, value: &Expr, destination: Locus, demand: Demand) {
        let source = Locus::read_by(value);
        if let Some(source) = source
            && self.demands.copies.insert((source, destination))
        {
            self.changed = true;
        }
        self.demand_as(value, demand, source.is_none());
    }

    fn fits_int32(&self, expr: &Expr) -> bool {
        self.ranges
            .get(expr.id)
            .is_some_and(|range| range.fits_int32())
    }

    fn pin(&mut self, shape: ShapeId) {
        if self.demands.pinned.insert(shape) {
            self.changed = true;
        }
    }

    fn pass(&mut self) {
        let program = self.program;
        for function in program.functions.values() {
            self.current = Some(function.id);
            for field in function.object_fields.iter().flatten() {
                if let Some(value) = &field.initializer {
                    match function.object_shape {
                        Some(shape) => {
                            let locus = Locus::Field(shape, field.identity);
                            self.copy_into(value, locus, self.of(locus));
                        }
                        None => self.demand(value, Demand::Exact),
                    }
                }
            }
            for parameter in &function.parameters {
                if let ParameterInit::Default(value) = &parameter.initialization {
                    let locus = Locus::Local(parameter.binding);
                    self.copy_into(value, locus, self.of(locus));
                }
            }
            for statement in &function.body.statements {
                self.stmt(statement);
            }
        }
        self.current = None;
        // Module bindings and the fields of the behaviour class are read by the host.
        visit::initializers(self, program);
    }

    /// The locus a place stores into, when it is one.
    fn place_locus(place: &Place) -> Option<Locus> {
        match place {
            Place::Local(id) => Some(Locus::Local(*id)),
            Place::Field {
                target: FieldTarget::Object { shape, field },
                ..
            } => Some(Locus::Field(*shape, *field)),
            Place::Field { .. } | Place::Module(_) | Place::Index { .. } => None,
        }
    }

    /// The operands of a place: the receiver of a field, the array and index of an element.
    fn place_operands(&mut self, place: &Place) {
        match place {
            Place::Field {
                receiver: Some(receiver),
                ..
            } => self.demand(receiver, Demand::Exact),
            Place::Index { array, index } => {
                self.demand(array, Demand::Exact);
                self.demand(index, Demand::ZeroBlind);
            }
            Place::Field { .. } | Place::Local(_) | Place::Module(_) => {}
        }
    }

    /// `demand` is what the consumer of `expr`'s value observes of it.
    fn demand(&mut self, expr: &Expr, demand: Demand) {
        let derived = std::mem::replace(&mut self.derived, true);
        match &expr.kind {
            ExprKind::Local(id) => {
                let fits = self.fits_int32(expr);
                if derived {
                    self.derive(Locus::Local(*id));
                }
                self.read(Locus::Local(*id), demand, fits);
            }
            ExprKind::Get {
                target: FieldTarget::Object { shape, field },
                receiver,
            } => {
                let fits = self.fits_int32(expr);
                if derived {
                    self.derive(Locus::Field(*shape, *field));
                }
                self.read(Locus::Field(*shape, *field), demand, fits);
                if let Some(receiver) = receiver {
                    self.demand(receiver, Demand::Exact);
                }
            }
            ExprKind::Binary {
                operator,
                left,
                right,
            } => self.binary(expr, *operator, left, right, demand),
            ExprKind::Unary { operator, argument } => {
                let operand = match operator {
                    UnaryOperator::BitwiseNot => Demand::ALL_BITS,
                    UnaryOperator::UnaryPlus => demand,
                    UnaryOperator::UnaryNegation => self.arithmetic(expr, demand),
                    UnaryOperator::LogicalNot => Demand::ZeroBlind,
                    UnaryOperator::Void => Demand::Unused,
                    UnaryOperator::Typeof => Demand::Exact,
                };
                let derived = *operator != UnaryOperator::BitwiseNot;
                self.demand_as(argument, operand, derived);
            }
            // Why the left operand of `||` and `&&` is also tested: `(4294967296 || 5) | 0` is 0,
            // and the low bits alone would pick 5.
            ExprKind::Logical {
                operator,
                left,
                right,
            } => {
                let left_demand = match operator {
                    LogicalOperator::And | LogicalOperator::Or => demand.join(Demand::ZeroBlind),
                    LogicalOperator::Coalesce => demand,
                };
                self.demand(left, left_demand);
                self.demand(right, demand);
            }
            ExprKind::Conditional { test, yes, no } => {
                self.demand(test, Demand::ZeroBlind);
                self.demand(yes, demand);
                self.demand(no, demand);
            }
            ExprKind::Assign {
                operator,
                target,
                value,
            } => self.assign(expr, *operator, target, value, demand),
            ExprKind::Update { target, prefix, .. } => self.update(expr, target, *prefix, demand),
            ExprKind::Call {
                target,
                receiver,
                arguments,
            } if reads_argument_bits(*target) => {
                if let Some(receiver) = receiver {
                    self.demand(receiver, Demand::Exact);
                }
                for argument in arguments {
                    self.demand_as(argument, Demand::ALL_BITS, false);
                }
            }
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                receiver,
                arguments,
            } => {
                if let Some(receiver) = receiver {
                    self.demand(receiver, Demand::Exact);
                }
                self.call(*function, arguments, demand);
            }
            ExprKind::Index(typeudon_hir::IndexRead { array, index, .. }) => {
                self.demand(array, Demand::Exact);
                self.demand(index, Demand::ZeroBlind);
            }
            ExprKind::Record { shape, fields } => {
                for item in fields {
                    match item {
                        RecordItem::Field(field, value) => {
                            let locus = Locus::Field(*shape, *field);
                            self.copy_into(value, locus, self.of(locus));
                        }
                        RecordItem::Presence(_, value) => self.demand(value, Demand::Exact),
                        RecordItem::Spread {
                            value,
                            shape: source,
                            ..
                        } => {
                            // Why both shapes: the fields are copied by identity pairs, with no
                            // read an operand could be found in.
                            self.pin(*shape);
                            self.pin(*source);
                            self.demand(value, Demand::Exact);
                        }
                    }
                }
            }
            // A text of a Number shows the exact number and no sign of zero.
            ExprKind::Template { expressions, .. } => {
                for value in expressions {
                    self.demand(value, Demand::ZeroBlind);
                }
            }
            ExprKind::PromiseThen { .. } => {
                let outer = self.current.take();
                visit::walk_expr(self, expr);
                self.current = outer;
            }
            _ => visit::walk_expr(self, expr),
        }
    }

    /// The demand on the operands of an arithmetic operator whose result is demanded as `demand`:
    /// a result with a range is an integer inside the safe integers and has integer operands.
    fn arithmetic(&self, expr: &Expr, demand: Demand) -> Demand {
        let exact = self.ranges.get(expr.id).is_some();
        demand.arithmetic_operand(exact)
    }

    /// The demand on the operand of a comparison: `min(value, i32::MAX)` serves it when the other
    /// side is below `i32::MAX`, and the other side contains no write (a write there could change
    /// the cell between the two reads).
    fn comparison_operand(&self, other: &Expr) -> Demand {
        let below_cap = self
            .ranges
            .get(other.id)
            .is_some_and(|range| range.max < i64::from(i32::MAX));
        if below_cap && !effects::writes(other) {
            Demand::Clamped
        } else {
            Demand::ZeroBlind
        }
    }

    /// Select at most one narrowed operand in the shared AND demand. The other word must be
    /// preserved in full: narrowing both independently could introduce a bit neither original
    /// word had. A zero-fill shift benefits when the demanded bits exclude every filled bit.
    /// Keep the existing all-bits demand on other ANDs until their consumers use a narrower proof.
    fn and_operands(&mut self, expr: &Expr, left: &Expr, right: &Expr) -> (Demand, Demand) {
        let useful = |operand: &Expr, other: &Expr| {
            let demand = Demand::and_operand(self.ranges.possible_word_bits(other.id));
            let (_, count) = operand.binary_operands(BinaryOperator::ShiftRightZeroFill)?;
            (demand != Demand::ALL_BITS
                && demand.unsigned_fill_unobserved(self.ranges.possible_shift_counts(count)))
            .then_some(demand)
        };
        let operands = if let Some(demand) = useful(left, right) {
            (demand, Demand::ALL_BITS)
        } else if let Some(demand) = useful(right, left) {
            (Demand::ALL_BITS, demand)
        } else {
            return (Demand::ALL_BITS, Demand::ALL_BITS);
        };
        self.demands
            .bitwise
            .and
            .insert((expr.id, left.id, right.id), operands);
        operands
    }

    fn binary(
        &mut self,
        expr: &Expr,
        operator: BinaryOperator,
        left: &Expr,
        right: &Expr,
        demand: Demand,
    ) {
        use BinaryOperator as Op;
        let (left_demand, right_demand) = match operator {
            Op::BitwiseAnd => self.and_operands(expr, left, right),
            Op::BitwiseOR | Op::BitwiseXor => (Demand::ALL_BITS, Demand::ALL_BITS),
            Op::ShiftLeft | Op::ShiftRight | Op::ShiftRightZeroFill => {
                (Demand::ALL_BITS, Demand::SHIFT_COUNT)
            }
            Op::Addition | Op::Subtraction | Op::Multiplication => {
                let operand = self.arithmetic(expr, demand);
                (operand, operand)
            }
            Op::LessThan
            | Op::LessEqualThan
            | Op::GreaterThan
            | Op::GreaterEqualThan
            | Op::Equality
            | Op::Inequality
            | Op::StrictEquality
            | Op::StrictInequality => (
                self.comparison_operand(right),
                self.comparison_operand(left),
            ),
            Op::Division | Op::Remainder | Op::Exponential => (Demand::Exact, Demand::Exact),
        };
        let derived = !matches!(
            operator,
            Op::BitwiseAnd
                | Op::BitwiseOR
                | Op::BitwiseXor
                | Op::ShiftLeft
                | Op::ShiftRight
                | Op::ShiftRightZeroFill
        );
        self.demand_as(left, left_demand, derived);
        self.demand_as(right, right_demand, derived);
    }

    fn assign(
        &mut self,
        expr: &Expr,
        operator: AssignmentOperator,
        target: &Place,
        value: &Expr,
        demand: Demand,
    ) {
        self.place_operands(target);
        let Some(locus) = Self::place_locus(target) else {
            self.element_assign(operator, target, value, demand);
            return;
        };
        // Why the consumer's demand is joined: the value of an assignment is the stored
        // expression's value before the place converts it, so `(x = e) / 2` observes `e`.
        let stored = self.of(locus).join(demand);
        use AssignmentOperator as Op;
        match operator {
            // The value of a used assignment also goes to the consumer, as a Number.
            Op::Assign if demand == Demand::Unused => self.copy_into(value, locus, stored),
            Op::Assign => self.demand(value, stored),
            Op::Addition | Op::Subtraction | Op::Multiplication => {
                // A sum without a range may leave the integers a Double holds exactly, so its
                // operands are observed exactly.
                let step = demand == Demand::Unused && operator != Op::Multiplication;
                let exact = self.ranges.get(expr.id).is_some();
                let basis = if step {
                    self.reads(locus).join(demand)
                } else {
                    stored
                };
                let operand = basis.arithmetic_operand(exact);
                if step {
                    self.step(locus, operand);
                } else {
                    let fits = self.fits_int32(expr);
                    self.read(locus, operand, fits);
                }
                // A statement step is not a reader; a used result carries the value away.
                if demand != Demand::Unused {
                    self.derive(locus);
                }
                self.demand(value, operand);
            }
            Op::BitwiseAnd | Op::BitwiseOR | Op::BitwiseXor => {
                self.read(locus, Demand::ALL_BITS, true);
                self.demand_as(value, Demand::ALL_BITS, false);
            }
            Op::ShiftLeft | Op::ShiftRight | Op::ShiftRightZeroFill => {
                self.read(locus, Demand::ALL_BITS, true);
                self.demand_as(value, Demand::SHIFT_COUNT, false);
            }
            Op::Division | Op::Remainder | Op::Exponential => {
                self.derive(locus);
                self.read(locus, Demand::Exact, false);
                self.demand(value, Demand::Exact);
            }
            Op::LogicalAnd | Op::LogicalOr | Op::LogicalNullish => {
                let test = if operator == Op::LogicalNullish {
                    Demand::Unused
                } else {
                    Demand::ZeroBlind
                };
                self.derive(locus);
                self.read(locus, test.join(demand), false);
                self.demand(value, stored);
            }
        }
    }

    /// An assignment into an element of an array. The element is not a locus yet (array families
    /// arrive with the `number[]` carrier decision), so a read of it is `Exact`; the stored value
    /// is observed as the class wraps it.
    fn element_assign(
        &mut self,
        operator: AssignmentOperator,
        target: &Place,
        value: &Expr,
        demand: Demand,
    ) {
        use AssignmentOperator as Op;
        let stored = match (operator, target) {
            // Why the consumer's demand is joined: the value of an assignment is the stored
            // expression's value before the element converts it.
            (Op::Assign, Place::Index { array, .. }) => self.element_store(array).join(demand),
            (Op::BitwiseAnd | Op::BitwiseOR | Op::BitwiseXor, _) => Demand::ALL_BITS,
            (Op::ShiftLeft | Op::ShiftRight | Op::ShiftRightZeroFill, _) => Demand::SHIFT_COUNT,
            _ => Demand::Exact,
        };
        // A wrapping class takes the low bits of the value as they are; a used assignment also
        // hands the value on.
        let derived = stored == Demand::Exact || demand != Demand::Unused;
        self.demand_as(value, stored, derived);
    }

    fn update(&mut self, expr: &Expr, target: &Place, prefix: bool, demand: Demand) {
        self.place_operands(target);
        let Some(locus) = Self::place_locus(target) else {
            return;
        };
        let step = demand == Demand::Unused;
        let exact = prefix && self.ranges.get(expr.id).is_some();
        let basis = if step {
            self.reads(locus)
        } else {
            self.of(locus)
                .join(if prefix { demand } else { Demand::Unused })
        };
        let old = basis.arithmetic_operand(exact);
        if demand != Demand::Unused {
            self.derive(locus);
        }
        if step {
            self.step(locus, old);
        } else {
            let fits = self.fits_int32(expr);
            self.read(locus, if prefix { old } else { old.join(demand) }, fits);
        }
    }

    fn call(&mut self, function: FunctionId, arguments: &[Expr], demand: Demand) {
        let callee = self.program.functions.get(&function);
        match callee {
            Some(callee) if !self.open.contains(&function) && !callee.is_async => {
                if let Some(entries) = &mut self.entries {
                    entries.constrain(callee, arguments);
                }
                self.read(Locus::Return(function), demand, false);
                for (index, argument) in arguments.iter().enumerate() {
                    match callee.parameters.get(index) {
                        Some(parameter) => {
                            let locus = Locus::Local(parameter.binding);
                            self.copy_into(argument, locus, self.of(locus));
                        }
                        None => self.demand(argument, Demand::Exact),
                    }
                }
            }
            _ => {
                for argument in arguments {
                    self.demand(argument, Demand::Exact);
                }
            }
        }
    }
}

impl Visit for Solver<'_, '_> {
    /// An expression whose position says nothing about what is read of it: everything.
    fn expr(&mut self, expr: &Expr) {
        self.demand(expr, Demand::Exact);
    }

    fn stmt(&mut self, stmt: &Stmt) {
        match &stmt.kind {
            StmtKind::Eval(value) => self.demand(value, Demand::Unused),
            StmtKind::Declare(declarations) => {
                for declaration in declarations {
                    let locus = Locus::Local(declaration.binding.id);
                    let wanted = self.of(locus);
                    self.copy_into(&declaration.initializer, locus, wanted);
                }
            }
            StmtKind::If { test, yes, no } => {
                self.demand(test, Demand::ZeroBlind);
                self.stmt(yes);
                if let Some(no) = no {
                    self.stmt(no);
                }
            }
            StmtKind::While { test, body } | StmtKind::DoWhile { body, test } => {
                self.demand(test, Demand::ZeroBlind);
                self.stmt(body);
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
                            let locus = Locus::Local(declaration.binding.id);
                            let wanted = self.of(locus);
                            self.copy_into(&declaration.initializer, locus, wanted);
                        }
                    }
                    Some(ForInit::Expression(value)) => self.demand(value, Demand::Unused),
                    None => {}
                }
                if let Some(test) = test {
                    self.demand(test, Demand::ZeroBlind);
                }
                if let Some(update) = update {
                    self.demand(update, Demand::Unused);
                }
                self.stmt(body);
            }
            StmtKind::Switch {
                discriminant,
                cases,
            } => {
                self.demand(discriminant, Demand::ZeroBlind);
                for case in cases {
                    if let Some(test) = &case.test {
                        self.demand(test, Demand::ZeroBlind);
                    }
                    for statement in &case.body {
                        self.stmt(statement);
                    }
                }
            }
            StmtKind::Return(Some(value)) => {
                let wanted = self
                    .current
                    .map_or(Demand::Exact, |function| self.of(Locus::Return(function)));
                self.demand(value, wanted);
            }
            _ => visit::walk_stmt(self, stmt),
        }
    }
}
