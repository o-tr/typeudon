//! Concrete construction transfers of the same repeated-answer relation.
//! This mode has no permission to evaluate or discard arbitrary project code.
use super::*;
use crate::loop_summary::{self, CounterWrites};
use typeudon_hir::constant::{self, Constant};
use typeudon_hir_passes::unroll_loops::{Trips, declared};
mod construction;
mod projection;

/// Bound the whole finite construction as well as the shared work meter.
pub(super) const BUILDER_STEPS: usize = 8192;
const MAX_ELEMENTS: usize = 512;

pub(super) struct Builder<'a> {
    index: &'a flow::Index<'a>,
    pub(super) binding: BindingId,
    providers: &'a HashMap<FunctionId, CacheProof>,
    pub(super) depth: usize,
    locals: HashMap<BindingId, i64>,
    bindings: HashMap<BindingId, Binding>,
}

impl<'a> Builder<'a> {
    pub(super) fn new(
        index: &'a flow::Index<'a>,
        binding: BindingId,
        providers: &'a HashMap<FunctionId, CacheProof>,
    ) -> Self {
        Self {
            index,
            providers,
            depth: 0,
            binding,
            locals: loop_summary::immutable_integer_locals(index.program()),
            bindings: declared(index.program()),
        }
    }

    fn trips(&self, preceding: &[Stmt], stmt: &Stmt) -> Option<Trips> {
        let trips = loop_summary::trips(
            preceding,
            stmt,
            &self.locals,
            &HashMap::default(),
            &self.bindings,
        )?;
        let Trips::Counted {
            counter,
            step,
            assigned,
            ..
        } = &trips
        else {
            return None;
        };
        if self.index.stmt_span(stmt.id) == flow::Span::UNKNOWN
            || self
                .index
                .events()
                .counter_writes_after(stmt.id, counter.id, *assigned, Some(*step))
                != CounterWrites::StepOnly
        {
            return None;
        }
        Some(trips)
    }
}

impl Symbol {
    pub(super) fn allocation(self) -> Option<ExprId> {
        match self {
            Self::Allocation(_, expr, _) => Some(expr),
            _ => None,
        }
    }
}

impl State {
    pub(super) fn fresh(&mut self, turn: u8, id: ExprId) -> Symbol {
        let generation = self.next_allocation;
        // A construction is bounded to far fewer than u32::MAX transfers.
        self.next_allocation += 1;
        Symbol::Allocation(turn, id, generation)
    }

    pub(super) fn seal(&mut self, value: &Value) -> Option<()> {
        let mut pending = vec![value.clone()];
        while let Some(value) = pending.pop() {
            if let Value::Symbol(symbol @ Symbol::Allocation(..)) = value
                && self.sealed.insert(symbol)
            {
                if let Some((_, values)) = self.arrays.get(&symbol) {
                    pending.extend(values.iter().cloned());
                } else {
                    pending.extend(
                        self.objects
                            .get(&symbol)?
                            .fields
                            .iter()
                            .map(|(_, value)| value.clone()),
                    );
                }
            }
        }
        Some(())
    }
}

impl Value {
    fn constant(&self) -> Option<Constant> {
        Some(match self {
            Self::Undefined => Constant::Undefined,
            Self::Null => Constant::Null,
            Self::Boolean(value) => Constant::Boolean(*value),
            Self::Number(bits) => Constant::Number(f64::from_bits(*bits)),
            Self::String(value) => Constant::string(value),
            _ => return None,
        })
    }

    fn from_constant(value: Constant) -> Option<Self> {
        Proof::literal(&value.into_literal())
    }

    fn integer(value: i64) -> Self {
        Self::Number((value as f64).to_bits())
    }
}

#[derive(Default)]
struct DeadAppends(HashSet<ExprId>);

impl crate::hir::visit::Visit for DeadAppends {
    fn expr(&mut self, expr: &Expr) {
        match &expr.kind {
            ExprKind::Call {
                target, receiver, ..
            } => {
                if target == &CallTarget::Host(HostCall::ArrayPush)
                    && let Some(receiver) = receiver
                {
                    self.0.insert(receiver.id);
                }
            }
            ExprKind::Await(_)
            | ExprKind::PromiseThen { .. }
            | ExprKind::Caught(_)
            | ExprKind::CaughtIsError(_)
            | ExprKind::SetCaughtScalar { .. }
            | ExprKind::ViewUpcast { .. }
            | ExprKind::ViewDowncast { .. }
            | ExprKind::ViewIs { .. }
            | ExprKind::MixedNarrow { .. }
            | ExprKind::NumberText { .. }
            | ExprKind::Literal(_)
            | ExprKind::Local(_)
            | ExprKind::Module(_)
            | ExprKind::This
            | ExprKind::Unary { .. }
            | ExprKind::Binary { .. }
            | ExprKind::Logical { .. }
            | ExprKind::Conditional { .. }
            | ExprKind::Assign { .. }
            | ExprKind::Update { .. }
            | ExprKind::New { .. }
            | ExprKind::Get { .. }
            | ExprKind::Index(_)
            | ExprKind::Record { .. }
            | ExprKind::Array { .. }
            | ExprKind::Template { .. } => {}
        }
        crate::hir::visit::walk_expr(self, expr);
    }
}

impl DeadAppends {
    fn of(body: &[Stmt]) -> HashSet<ExprId> {
        use crate::hir::visit::Visit;
        let mut dead = Self::default();
        for stmt in body {
            dead.stmt(stmt);
        }
        dead.0
    }
}

impl Proof<'_> {
    pub(super) fn concrete_binary(
        &mut self,
        state: State,
        operator: BinaryOperator,
        left: &Expr,
        right: &Expr,
    ) -> Option<Values> {
        let mut results = Vec::new();
        for (state, left) in self.expr(state, left)? {
            for (state, right) in self.expr(state, right)? {
                let result = constant::binary(operator, &left.constant()?, &right.constant()?)?;
                results.push((state, Value::from_constant(result)?));
            }
        }
        self.bound(results)
    }

    pub(super) fn counted_loop(
        &mut self,
        mut state: State,
        stmt: &Stmt,
        preceding: &[Stmt],
    ) -> Option<Paths> {
        let builder = self.builder.as_ref()?;
        let Trips::Counted {
            counter,
            values,
            end,
            outer,
            assigned,
            ..
        } = builder.trips(preceding, stmt)?
        else {
            return None;
        };
        let entered = loop_summary::entered(preceding, stmt)?;
        let slot = Slot::Local(counter.id);
        let start = values.first().copied().unwrap_or(end);
        if outer && assigned.is_none() && state.read(slot)? != Value::integer(start) {
            return None;
        }
        state.values.insert(slot, Value::integer(start));
        if values.is_empty() {
            state.dead_pushes.extend(DeadAppends::of(entered.body));
        }
        let mut paths = vec![(state, None)];
        for (ordinal, value) in values.iter().enumerate() {
            let mut next = Vec::new();
            for (state, returned) in paths {
                self.step(&state)?;
                if returned.is_some() || state.read(slot)? != Value::integer(*value) {
                    return None;
                }
                for (mut state, returned) in self.sequence(vec![(state, None)], entered.body)? {
                    if returned.is_some() || state.read(slot)? != Value::integer(*value) {
                        return None;
                    }
                    let after = values.get(ordinal + 1).copied().unwrap_or(end);
                    state.values.insert(slot, Value::integer(after));
                    next.push((state, None));
                }
            }
            paths = self.bound(next)?;
        }
        if !outer {
            for (state, _) in &mut paths {
                state.values.remove(&slot);
            }
        }
        Some(paths)
    }

    pub(super) fn builder_host(
        &mut self,
        state: State,
        call: &HostCall,
        receiver: Option<&Expr>,
        arguments: &[Expr],
    ) -> Option<Values> {
        self.builder.as_ref()?;
        if *call == HostCall::UdonConvert(UdonConverter::ToUdonInt)
            || *call == HostCall::UdonConvert(UdonConverter::TruncToUdonInt)
        {
            let [argument] = arguments else { return None };
            if receiver.is_some() {
                return None;
            }
            return self
                .expr(state, argument)?
                .into_iter()
                .map(|(state, value)| {
                    let Value::Number(bits) = value else {
                        return None;
                    };
                    // The checked converter's exact Int32 subset needs neither
                    // clamping nor truncation. Its typed result is not a Number.
                    let value = typeudon_hir::literals::int32_value(
                        f64::from_bits(bits),
                        typeudon_hir::literals::NegativeZero::Zero,
                    )?;
                    Some((state, Value::Int32(value)))
                })
                .collect();
        }
        if *call == HostCall::Number && receiver.is_none() {
            let [arg] = arguments else {
                return None;
            };
            return self
                .expr(state, arg)?
                .into_iter()
                .map(|(state, value)| {
                    let Value::Int32(value) = value else {
                        return None;
                    };
                    Some((state, Value::integer(value.into())))
                })
                .collect();
        }
        if *call != HostCall::ArrayPush || self.builder.as_ref()?.depth != 0 {
            return None;
        }
        let receiver = receiver?;
        let mut paths = Vec::new();
        for (state, receiver_value) in self.expr(state, receiver)? {
            let Value::Symbol(symbol @ Symbol::Allocation(..)) = receiver_value else {
                return None;
            };
            let mut states = vec![(state, Vec::new())];
            for argument in arguments {
                let mut next = Vec::new();
                for (state, values) in states {
                    for (state, value) in self.expr(state, argument)? {
                        let mut values = values.clone();
                        values.push(value);
                        next.push((state, values));
                    }
                }
                states = self.bound(next)?;
            }
            for (mut state, arguments) in states {
                if state.sealed.contains(&symbol) {
                    return None;
                }
                let (kind, values) = state.arrays.get(&symbol)?;
                if values.len().checked_add(arguments.len())? > MAX_ELEMENTS
                    || !arguments
                        .iter()
                        .all(|value| state.matches_element(value, *kind))
                {
                    return None;
                }
                let (_, values) = state.arrays.get_mut(&symbol)?;
                values.extend(arguments);
                let len = values.len();
                state.pushes.insert((symbol.allocation()?, receiver.id));
                paths.push((state, Value::integer(i64::try_from(len).ok()?)));
            }
        }
        self.bound(paths)
    }
}
