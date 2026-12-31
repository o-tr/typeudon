//! Relational proof of two consecutive answers of a closed invocation. Unlike
//! the may-write footprint, this retains the value a store hands on. An entry
//! symbol is shared by both invocations; a fresh evaluation is not. An
//! unmodelled transfer, path, or storage identity loses the proof, not effects.
use super::{Effects, Fixed, Reference, literal_index};
use crate::hir::*;
use typeudon_hir::budget::Meter;
use typeudon_hir::write::{Change, Write};
mod builder;
use builder::Builder;

// A disjunctive proof, not an execution. Bound both retained alternatives and
// transfers; exhaustion always leaves the ordinary may-write decision in place.
const PATHS: usize = 16;
const STEPS: usize = 256;
const UNDEFINED: u8 = 1;
const NULL: u8 = 2;
const PRESENT: u8 = 4;
const ALL: u8 = UNDEFINED | NULL | PRESENT;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Slot {
    Local(BindingId),
    Module(BindingId),
    Field(FieldId),
    Element(FieldId, u64),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Symbol {
    Entry(Slot),
    Evaluation(u8, ExprId),
    Predicate(u8, ExprId),
    Allocation(u8, ExprId, u32),
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Value {
    Symbol(Symbol),
    Undefined,
    Null,
    Boolean(bool),
    Number(u64),
    Int32(i32),
    String(std::sync::Arc<str>),
    Test(Symbol, u8, bool),
}

/// A concrete rooted allocation graph, numbered by deterministic first visits.
/// Local allocation and shape identifiers never compare across programs.
/// Record origins are resolved to original-source positions by the batch owner.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CacheValue<A = Origin> {
    Undefined,
    Null,
    Boolean(bool),
    Number(u64),
    Int32(i32),
    String(std::sync::Arc<str>),
    Array(ArrayElementKind, Vec<CacheValue<A>>),
    ObjectArray(Vec<CacheValue<A>>),
    Record {
        construction: A,
        fields: Vec<(A, CacheValue<A>)>,
    },
    Reference(u32),
    /// A node in a separately certified module graph. Traversal numbers
    /// alone cannot distinguish two independently published copies.
    Published(A, u32),
}

impl<A> CacheValue<A> {
    pub fn map_origins<B>(self, locate: &mut impl FnMut(A) -> Option<B>) -> Option<CacheValue<B>> {
        let mapped = match self {
            Self::Undefined => CacheValue::Undefined,
            Self::Null => CacheValue::Null,
            Self::Boolean(value) => CacheValue::Boolean(value),
            Self::Number(value) => CacheValue::Number(value),
            Self::Int32(value) => CacheValue::Int32(value),
            Self::String(value) => CacheValue::String(value),
            Self::Published(owner, id) => CacheValue::Published(locate(owner)?, id),
            Self::Reference(id) => CacheValue::Reference(id),
            Self::Array(kind, values) => CacheValue::Array(
                kind,
                values
                    .into_iter()
                    .map(|value| value.map_origins(locate))
                    .collect::<Option<_>>()?,
            ),
            Self::ObjectArray(values) => CacheValue::ObjectArray(
                values
                    .into_iter()
                    .map(|value| value.map_origins(locate))
                    .collect::<Option<_>>()?,
            ),
            Self::Record {
                construction,
                fields,
            } => CacheValue::Record {
                construction: locate(construction)?,
                fields: fields
                    .into_iter()
                    .map(|(origin, value)| Some((locate(origin)?, value.map_origins(locate)?)))
                    .collect::<Option<_>>()?,
            },
        };
        Some(mapped)
    }
}

impl CacheValue {
    /// Array descriptors whose types can be compared independently of local
    /// shape IDs. Object arrays instead carry their actual record graph.
    fn concrete_array_kind(mut kind: ArrayElementKind) -> bool {
        for _ in 0..STEPS {
            match kind {
                ArrayElementKind::Scalar(
                    ScalarKind::Number | ScalarKind::String | ScalarKind::Boolean,
                )
                | ArrayElementKind::Int32Number => return true,
                ArrayElementKind::Array(nested) => kind = nested.element(),
                _ => return false,
            }
        }
        false
    }
}

#[derive(Default)]
struct Graph {
    seen: HashMap<Symbol, u32>,
    active: HashSet<Symbol>,
}

#[derive(Clone)]
struct Constructed {
    shape: ShapeId,
    origin: Origin,
    fields: Vec<(Origin, Value)>,
}

#[derive(Clone, Default)]
struct State {
    values: HashMap<Slot, Value>,
    allowed: HashMap<Symbol, u8>,
    /// Retained only in the cache proof, which needs structural equality
    /// rather than just equality of the identity carried by one invocation.
    arrays: HashMap<Symbol, (ArrayElementKind, Vec<Value>)>,
    objects: HashMap<Symbol, Constructed>,
    next_allocation: u32,
    sealed: HashSet<Symbol>,
    published: HashMap<Symbol, (Origin, u32)>,
    pushes: HashSet<(ExprId, ExprId)>,
    dead_pushes: HashSet<ExprId>,
}

impl State {
    fn read(&self, slot: Slot) -> Option<Value> {
        self.values.get(&slot).cloned().or_else(|| {
            (!matches!(slot, Slot::Local(_))).then_some(Value::Symbol(Symbol::Entry(slot)))
        })
    }

    fn presence(&self, value: &Value) -> u8 {
        match value {
            Value::Undefined => UNDEFINED,
            Value::Null => NULL,
            Value::Symbol(symbol) => self.allowed.get(symbol).copied().unwrap_or({
                if matches!(symbol, Symbol::Allocation(..) | Symbol::Predicate(..)) {
                    PRESENT
                } else {
                    ALL
                }
            }),
            _ => PRESENT,
        }
    }

    fn test(&self, value: Value, mask: u8) -> Value {
        let possible = self.presence(&value);
        if possible & mask == 0 {
            Value::Boolean(false)
        } else if possible & !mask == 0 {
            Value::Boolean(true)
        } else if let Value::Symbol(symbol) = value {
            Value::Test(symbol, mask, false)
        } else {
            Value::Boolean(false)
        }
    }

    fn cache_value(&self, value: &Value, graph: &mut Graph) -> Option<CacheValue> {
        match value {
            Value::Undefined => Some(CacheValue::Undefined),
            Value::Null => Some(CacheValue::Null),
            Value::Boolean(value) => Some(CacheValue::Boolean(*value)),
            Value::Number(value) => Some(CacheValue::Number(*value)),
            Value::Int32(value) => Some(CacheValue::Int32(*value)),
            Value::String(value) => Some(CacheValue::String(value.clone())),
            Value::Symbol(symbol @ Symbol::Allocation(..)) => self.cache_object(*symbol, graph),
            Value::Symbol(_) | Value::Test(..) => None,
        }
    }

    fn cache_object(&self, symbol: Symbol, graph: &mut Graph) -> Option<CacheValue> {
        // Cyclic graph support needs a stronger storage proof; ordered repeated
        // references to a finished node are exact and need no copy.
        if graph.active.contains(&symbol) || graph.active.len() >= STEPS {
            return None;
        }
        if let Some(id) = graph.seen.get(&symbol) {
            return Some(CacheValue::Reference(*id));
        }
        graph
            .seen
            .insert(symbol, u32::try_from(graph.seen.len()).ok()?);
        if let Some(&(owner, id)) = self.published.get(&symbol) {
            return Some(CacheValue::Published(owner, id));
        }
        graph.active.insert(symbol);
        let value = if let Some((kind, values)) = self.arrays.get(&symbol) {
            if !values
                .iter()
                .all(|value| self.matches_element(value, *kind))
            {
                return None;
            }
            let values = values
                .iter()
                .map(|value| self.cache_value(value, graph))
                .collect::<Option<Vec<_>>>()?;
            match kind {
                ArrayElementKind::Object(_) if !values.is_empty() => {
                    CacheValue::ObjectArray(values)
                }
                _ if CacheValue::concrete_array_kind(*kind) => CacheValue::Array(*kind, values),
                _ => return None,
            }
        } else {
            let object = self.objects.get(&symbol)?;
            CacheValue::Record {
                construction: object.origin,
                fields: object
                    .fields
                    .iter()
                    .map(|(origin, value)| Some((*origin, self.cache_value(value, graph)?)))
                    .collect::<Option<_>>()?,
            }
        };
        graph.active.remove(&symbol);
        Some(value)
    }

    fn matches_element(&self, value: &Value, kind: ArrayElementKind) -> bool {
        match (value, kind) {
            (Value::Number(_), ArrayElementKind::Scalar(ScalarKind::Number))
            | (Value::Int32(_), ArrayElementKind::Scalar(ScalarKind::UdonInt))
            | (Value::String(_), ArrayElementKind::Scalar(ScalarKind::String))
            | (Value::Boolean(_), ArrayElementKind::Scalar(ScalarKind::Boolean)) => true,
            (Value::Number(bits), ArrayElementKind::Int32Number) => {
                typeudon_hir::literals::int32_value(
                    f64::from_bits(*bits),
                    typeudon_hir::literals::NegativeZero::Refused,
                )
                .is_some()
            }
            (Value::Symbol(symbol), ArrayElementKind::Array(nested)) => self
                .arrays
                .get(symbol)
                .is_some_and(|(inner, _)| *inner == nested.element()),
            (Value::Symbol(symbol), ArrayElementKind::Object(shape)) => self
                .objects
                .get(symbol)
                .is_some_and(|object| object.shape == shape),
            _ => false,
        }
    }

    fn only_cache_written(&self, binding: BindingId) -> bool {
        self.values.keys().all(|slot| match slot {
            Slot::Local(_) => true,
            Slot::Module(id) => *id == binding,
            Slot::Field(_) | Slot::Element(..) => false,
        })
    }

    fn branch(self, value: Value) -> Option<Vec<(Self, bool)>> {
        match value {
            Value::Boolean(value) => Some(vec![(self, value)]),
            Value::Undefined | Value::Null => Some(vec![(self, false)]),
            Value::Symbol(Symbol::Allocation(..)) => Some(vec![(self, true)]),
            // An unproved strict comparison has no storage effects, but no
            // branch is ruled out. In particular a second evaluation does
            // not inherit the first evaluation's branch decision.
            Value::Symbol(Symbol::Predicate(..)) => Some(vec![(self.clone(), false), (self, true)]),
            Value::Test(symbol, mask, negate) => {
                let allowed = self.presence(&Value::Symbol(symbol));
                let mut paths = Vec::new();
                for (bits, holds) in [(allowed & mask, true), (allowed & !mask, false)] {
                    if bits != 0 {
                        let mut next = self.clone();
                        next.allowed.insert(symbol, bits);
                        paths.push((next, holds != negate));
                    }
                }
                Some(paths)
            }
            _ => None,
        }
    }
}

type Values = Vec<(State, Value)>;
type Paths = Vec<(State, Option<Value>)>;

struct Proof<'a> {
    fixed: &'a Fixed,
    meter: &'a mut Meter,
    remaining: usize,
    turn: u8,
    capture_arrays: bool,
    builder: Option<Builder<'a>>,
}

impl Proof<'_> {
    fn step(&mut self, state: &State) -> Option<()> {
        self.remaining = self.remaining.checked_sub(1)?;
        self.meter
            .spend(
                (1 + state.values.len()
                    + state.allowed.len()
                    + state.arrays.len()
                    + state.objects.len()) as u64,
            )
            .then_some(())
    }

    fn bound<T>(&self, paths: Vec<T>) -> Option<Vec<T>> {
        (paths.len() <= PATHS).then_some(paths)
    }

    fn field(target: FieldTarget, receiver: &Option<Box<Expr>>) -> Option<FieldId> {
        if !crate::constructor_effects::direct_receiver(receiver) {
            return None;
        }
        match target {
            FieldTarget::Behavior(field) | FieldTarget::Object { field, .. } => Some(field),
            FieldTarget::Builtin(_)
            | FieldTarget::MapSize(_)
            | FieldTarget::ObjectPresence { .. }
            | FieldTarget::Native(_)
            | FieldTarget::ArrayLength
            | FieldTarget::StringLength => None,
        }
    }

    fn element(&self, state: &State, array: &Expr, index: &Expr) -> Option<Slot> {
        let Reference::Field(root, shape, field) = crate::private_arrays::reference(array)? else {
            return None;
        };
        // The existing allocation inventory says that no second name reaches
        // this field's array. A replacement of the field changes that identity.
        if *root != Reference::This
            || !self.fixed.declared.private_object_fields.contains(&field)
            || state.values.contains_key(&Slot::Field(field))
            || !self
                .fixed
                .declared
                .field_elements
                .contains_key(&(shape, field))
        {
            return None;
        }
        let index = literal_index(index)?;
        let number = f64::from_bits(index);
        (number >= 0.0 && number < f64::from(u32::MAX) && number.fract() == 0.0)
            .then_some(Slot::Element(field, index))
    }

    fn place(&self, state: &State, place: &Place) -> Option<Slot> {
        match place {
            Place::Local(id) => Some(Slot::Local(*id)),
            Place::Module(id) => Some(Slot::Module(*id)),
            Place::Field { target, receiver } => Self::field(*target, receiver).map(Slot::Field),
            Place::Index { array, index } => self.element(state, array, index),
        }
    }

    fn literal(literal: &Literal) -> Option<Value> {
        match literal {
            Literal::Undefined => Some(Value::Undefined),
            Literal::Null => Some(Value::Null),
            Literal::Boolean(v) => Some(Value::Boolean(*v)),
            Literal::Number(v) => Some(Value::Number(v.to_bits())),
            Literal::String(v) => Some(Value::String(v.as_str().into())),
            Literal::LoneSurrogateString(_)
            | Literal::Int32(_)
            | Literal::Int64(_)
            | Literal::UInt32(_)
            | Literal::Byte(_)
            | Literal::UInt64(_)
            | Literal::BigInt(_)
            | Literal::Unset(_) => None,
        }
    }

    fn negate(value: Value) -> Option<Value> {
        match value {
            Value::Boolean(value) => Some(Value::Boolean(!value)),
            Value::Test(symbol, mask, negate) => Some(Value::Test(symbol, mask, !negate)),
            _ => None,
        }
    }

    fn compare(
        state: &State,
        operator: BinaryOperator,
        left: Value,
        right: Value,
    ) -> Option<Value> {
        let negate = operator == BinaryOperator::StrictInequality;
        let (value, mask) = match (&left, &right) {
            (Value::Undefined, _) => (right, UNDEFINED),
            (_, Value::Undefined) => (left, UNDEFINED),
            (Value::Null, _) => (right, NULL),
            (_, Value::Null) => (left, NULL),
            _ => return None,
        };
        let result = state.test(value, mask);
        if negate {
            Self::negate(result)
        } else {
            Some(result)
        }
    }

    fn assign(&mut self, state: State, slot: Slot, expr: &Expr) -> Option<Values> {
        let mut results = self.expr(state, expr)?;
        for (state, value) in &mut results {
            // The array key was evaluated before the RHS. Replacing that field
            // during evaluation must not turn a write through the old receiver
            // into a write through the new one.
            if let Slot::Element(field, _) = slot
                && state.values.contains_key(&Slot::Field(field))
            {
                return None;
            }
            if self
                .builder
                .as_ref()
                .is_some_and(|builder| slot == Slot::Module(builder.binding))
            {
                state.seal(value)?;
            }
            state.values.insert(slot, value.clone());
        }
        Some(results)
    }

    fn operands<'e>(
        &mut self,
        state: State,
        expressions: impl IntoIterator<Item = &'e Expr>,
    ) -> Option<Vec<State>> {
        let mut states = vec![state];
        for expr in expressions {
            let mut next = Vec::new();
            for state in states {
                next.extend(self.expr(state, expr)?.into_iter().map(|(state, _)| state));
            }
            states = self.bound(next)?;
        }
        Some(states)
    }

    fn allocate<'e>(
        &mut self,
        state: State,
        operands: impl IntoIterator<Item = &'e Expr>,
        id: ExprId,
        array_kind: Option<ArrayElementKind>,
    ) -> Option<Values> {
        let symbol = Symbol::Allocation(self.turn, id, 0);
        if !self.capture_arrays {
            return Some(
                self.operands(state, operands)?
                    .into_iter()
                    .map(|state| (state, Value::Symbol(symbol)))
                    .collect(),
            );
        }
        let kind = array_kind.filter(|kind| {
            CacheValue::concrete_array_kind(*kind)
                || self.builder.is_some() && matches!(kind, ArrayElementKind::Object(_))
        })?;
        let mut paths = vec![(state, Vec::new())];
        for operand in operands {
            let mut next = Vec::new();
            for (state, values) in paths {
                for (state, value) in self.expr(state, operand)? {
                    let mut values = values.clone();
                    values.push(value);
                    next.push((state, values));
                }
            }
            paths = self.bound(next)?;
        }
        paths
            .into_iter()
            .map(|(mut state, values)| {
                if !values
                    .iter()
                    .all(|value| state.matches_element(value, kind))
                {
                    return None;
                }
                let symbol = state.fresh(self.turn, id);
                state.arrays.insert(symbol, (kind, values));
                Some((state, Value::Symbol(symbol)))
            })
            .collect()
    }

    fn write(&mut self, state: State, write: Write<'_>) -> Option<Values> {
        let slot = self.place(&state, write.target)?;
        if self
            .builder
            .as_ref()
            .is_some_and(|builder| builder.depth != 0)
            && !matches!(slot, Slot::Local(_))
        {
            return None;
        }
        if let Some(value) = write.stored {
            return self.assign(state, slot, value);
        }
        match write.change {
            Change::Logical(LogicalOperator::Coalesce, value) => {
                let old = state.read(slot)?;
                let absent = state.test(old.clone(), NULL | UNDEFINED);
                let mut results = Vec::new();
                for (state, absent) in state.branch(absent)? {
                    if absent {
                        results.extend(self.assign(state, slot, value)?);
                    } else {
                        results.push((state, old.clone()));
                    }
                }
                self.bound(results)
            }
            Change::Replace(_)
            | Change::Combine(..)
            | Change::Logical(LogicalOperator::And | LogicalOperator::Or, _) => None,
        }
    }

    fn expr(&mut self, state: State, expr: &Expr) -> Option<Values> {
        self.step(&state)?;
        if let Some(write) = expr.write() {
            return self.write(state, write);
        }
        match &expr.kind {
            ExprKind::Literal(Literal::Int32(value)) if self.builder.is_some() => {
                Some(vec![(state, Value::Int32(*value))])
            }
            ExprKind::Literal(literal) => Some(vec![(state, Self::literal(literal)?)]),
            ExprKind::Local(id) => {
                let value = state.read(Slot::Local(*id))?;
                Some(vec![(state, value)])
            }
            ExprKind::Module(id) => {
                if self
                    .builder
                    .as_ref()
                    .is_some_and(|builder| builder.depth != 0)
                {
                    return None;
                }
                let value = state.read(Slot::Module(*id))?;
                Some(vec![(state, value)])
            }
            ExprKind::Get {
                target: FieldTarget::ArrayLength,
                receiver: Some(array),
            } if self.builder.is_some() => self.array_read(state, array, None),
            ExprKind::Index(read) if self.builder.is_some() => {
                self.array_read(state, &read.array, Some(&read.index))
            }
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                receiver: None,
                arguments,
            } if self.builder.is_some() => self.project(state, expr.id, *function, arguments.len()),
            ExprKind::Logical {
                operator: LogicalOperator::Or,
                left,
                right,
            } if self.builder.is_some() => {
                let mut paths = Vec::new();
                for (state, value) in self.expr(state, left)? {
                    let Value::Boolean(holds) = value else {
                        return None;
                    };
                    if holds {
                        paths.push((state, value));
                    } else {
                        paths.extend(self.expr(state, right)?);
                    }
                }
                self.bound(paths)
            }
            ExprKind::Get { target, receiver } => {
                let field = Self::field(*target, receiver)?;
                let value = state.read(Slot::Field(field))?;
                Some(vec![(state, value)])
            }
            ExprKind::Index(read) => {
                let slot = self.element(&state, &read.array, &read.index)?;
                let value = state.read(slot)?;
                Some(vec![(state, value)])
            }
            ExprKind::MixedNarrow { value, .. } => self.expr(state, value),
            ExprKind::New { target, arguments }
                if self
                    .builder
                    .as_ref()
                    .is_some_and(|builder| builder.depth == 0) =>
            {
                self.construct(state, expr, *target, arguments)
            }
            ExprKind::Unary {
                operator: UnaryOperator::LogicalNot,
                argument,
            } => self
                .expr(state, argument)?
                .into_iter()
                .map(|(s, v)| Some((s, Self::negate(v)?)))
                .collect(),
            ExprKind::Binary {
                operator:
                    operator @ (BinaryOperator::StrictEquality | BinaryOperator::StrictInequality),
                left,
                right,
            } => {
                let mut results = Vec::new();
                for (state, left) in self.expr(state, left)? {
                    for (state, right) in self.expr(state, right)? {
                        let value = Self::compare(&state, *operator, left.clone(), right)
                            .unwrap_or(Value::Symbol(Symbol::Predicate(self.turn, expr.id)));
                        results.push((state, value));
                    }
                }
                self.bound(results)
            }
            ExprKind::Binary {
                operator,
                left,
                right,
            } if self.builder.is_some() => self.concrete_binary(state, *operator, left, right),
            ExprKind::Conditional { test, yes, no } => {
                let mut results = Vec::new();
                for (state, test) in self.expr(state, test)? {
                    for (state, holds) in state.branch(test)? {
                        results.extend(self.expr(state, if holds { yes } else { no })?);
                    }
                }
                self.bound(results)
            }
            ExprKind::Logical {
                operator: LogicalOperator::Coalesce,
                left,
                right,
            } => {
                let mut results = Vec::new();
                for (state, left) in self.expr(state, left)? {
                    let absent = state.test(left.clone(), NULL | UNDEFINED);
                    for (state, absent) in state.branch(absent)? {
                        if absent {
                            results.extend(self.expr(state, right)?);
                        } else {
                            results.push((state, left.clone()));
                        }
                    }
                }
                self.bound(results)
            }
            ExprKind::Array { items, element } => {
                let operands = items
                    .iter()
                    .map(|item| match item {
                        ArrayItem::Element(value) => Some(value),
                        ArrayItem::Spread(_) | ArrayItem::Guarded { .. } => None,
                    })
                    .collect::<Option<Vec<_>>>()?;
                self.allocate(state, operands, expr.id, Some(*element))
            }
            ExprKind::Record { fields, .. } => {
                if self.capture_arrays {
                    return None;
                }
                let operands = fields
                    .iter()
                    .map(|item| match item {
                        RecordItem::Field(_, value) | RecordItem::Presence(_, value) => Some(value),
                        RecordItem::Spread { .. } => None,
                    })
                    .collect::<Option<Vec<_>>>()?;
                self.allocate(state, operands, expr.id, None)
            }
            ExprKind::Call {
                target: CallTarget::Host(call),
                receiver,
                arguments,
            } => {
                // A query or observable emission may happen once per copy
                // rather than once globally. The cross-program receipt is
                // deliberately limited to concrete, effect-free data.
                if self.capture_arrays {
                    return self.builder_host(state, call, receiver.as_deref(), arguments);
                }
                let mut effects = Effects::default();
                effects.host(call, receiver.as_deref(), self.fixed);
                if effects.writes_storage() {
                    return None;
                }
                Some(
                    self.operands(state, receiver.as_deref().into_iter().chain(arguments))?
                        .into_iter()
                        .map(|state| (state, Value::Symbol(Symbol::Evaluation(self.turn, expr.id))))
                        .collect(),
                )
            }
            ExprKind::Await(_)
            | ExprKind::PromiseThen { .. }
            | ExprKind::Caught(_)
            | ExprKind::CaughtIsError(_)
            | ExprKind::SetCaughtScalar { .. }
            | ExprKind::ViewUpcast { .. }
            | ExprKind::ViewDowncast { .. }
            | ExprKind::ViewIs { .. }
            | ExprKind::NumberText { .. }
            | ExprKind::This
            | ExprKind::Unary { .. }
            | ExprKind::Binary { .. }
            | ExprKind::Logical { .. }
            | ExprKind::Assign { .. }
            | ExprKind::Update { .. }
            | ExprKind::Call { .. }
            | ExprKind::New { .. }
            | ExprKind::Template { .. } => None,
        }
    }

    fn sequence(&mut self, mut paths: Paths, statements: &[Stmt]) -> Option<Paths> {
        for (position, stmt) in statements.iter().enumerate() {
            let mut next = Vec::new();
            for (state, returned) in paths {
                if returned.is_some() {
                    next.push((state, returned));
                } else {
                    next.extend(self.stmt(state, stmt, &statements[..position])?);
                }
            }
            paths = self.bound(next)?;
        }
        Some(paths)
    }

    fn stmt(&mut self, state: State, stmt: &Stmt, preceding: &[Stmt]) -> Option<Paths> {
        self.step(&state)?;
        match &stmt.kind {
            StmtKind::Empty => Some(vec![(state, None)]),
            StmtKind::Block(block) => self.sequence(vec![(state, None)], &block.statements),
            StmtKind::Eval(expr) => Some(
                self.expr(state, expr)?
                    .into_iter()
                    .map(|(s, _)| (s, None))
                    .collect(),
            ),
            StmtKind::Declare(declarations) => {
                let mut states = vec![state];
                for declaration in declarations {
                    let mut next = Vec::new();
                    for state in states {
                        next.extend(
                            self.assign(
                                state,
                                Slot::Local(declaration.binding.id),
                                &declaration.initializer,
                            )?
                            .into_iter()
                            .map(|(state, _)| state),
                        );
                    }
                    states = self.bound(next)?;
                }
                Some(states.into_iter().map(|s| (s, None)).collect())
            }
            StmtKind::If { test, yes, no } => {
                let mut results = Vec::new();
                for (state, test) in self.expr(state, test)? {
                    for (state, holds) in state.branch(test)? {
                        if holds {
                            results.extend(self.stmt(state, yes, &[])?);
                        } else if let Some(no) = no {
                            results.extend(self.stmt(state, no, &[])?);
                        } else {
                            results.push((state, None));
                        }
                    }
                }
                self.bound(results)
            }
            StmtKind::Return(Some(expr)) => Some(
                self.expr(state, expr)?
                    .into_iter()
                    .map(|(s, v)| (s, Some(v)))
                    .collect(),
            ),
            StmtKind::While { .. } | StmtKind::For { .. } if self.builder.is_some() => {
                self.counted_loop(state, stmt, preceding)
            }
            StmtKind::While { .. }
            | StmtKind::DoWhile { .. }
            | StmtKind::For { .. }
            | StmtKind::ForOf { .. }
            | StmtKind::Switch { .. }
            | StmtKind::Break
            | StmtKind::Continue
            | StmtKind::Return(None)
            | StmtKind::Try { .. }
            | StmtKind::Throw(_) => None,
        }
    }

    fn run(&mut self, state: State, function: &Function) -> Option<Values> {
        self.sequence(vec![(state, None)], &function.body.statements)?
            .into_iter()
            .map(|(state, returned)| Some((state, returned?)))
            .collect()
    }
}

fn eligible(function: &Function) -> bool {
    !function.is_async
        && !function.never
        && function.parameters.is_empty()
        && function.kind != CallableKind::Constructor
        && function
            .object_fields
            .as_ref()
            .is_none_or(|fields| fields.is_empty())
        && function.default_locals.is_empty()
        && matches!(function.return_kind, ReturnKind::Value(_))
}

pub(super) fn proves(function: &Function, fixed: &Fixed, meter: &mut Meter) -> bool {
    if !eligible(function) {
        return false;
    }
    let mut proof = Proof {
        fixed,
        meter,
        remaining: STEPS,
        turn: 0,
        capture_arrays: false,
        builder: None,
    };
    let Some(first) = proof.run(State::default(), function) else {
        return false;
    };
    !first.is_empty()
        && first.into_iter().all(|(mut state, answer)| {
            // A local is fresh on the next invocation; persistent storage and
            // predicates on its entry symbols are not.
            state
                .values
                .retain(|slot, _| !matches!(slot, Slot::Local(_)));
            proof.turn = 1;
            proof.run(state, function).is_some_and(|second| {
                !second.is_empty() && second.into_iter().all(|(_, value)| value == answer)
            })
        })
}

/// The provider's unfilled and filled states give the same concrete graph
/// and persistent value, with no other observable writes. This is one part
/// of cross-program equivalence: callers must prove all accesses go through
/// this provider and that the returned graph never escapes or is mutated.
pub(crate) struct CacheProof {
    pub binding: BindingId,
    pub value: CacheValue,
    publication: Option<Publication>,
    pub allocations: HashSet<ExprId>,
    /// An index-insensitive tree can include other records of the same
    /// sealed producer. Their writes and escapes are checked independently.
    pub source_records: HashSet<ExprId>,
    pub pushes: HashSet<(ExprId, ExprId)>,
    pub dead_pushes: HashSet<ExprId>,
}

struct Publication {
    answer: Value,
    arrays: HashMap<Symbol, (ArrayElementKind, Vec<Value>)>,
    objects: HashMap<Symbol, Constructed>,
    nodes: HashMap<Symbol, u32>,
    owner: Origin,
}

pub(crate) fn cache_receipt(
    function: &Function,
    module: &Declaration,
    index: Option<&flow::Index<'_>>,
    providers: &HashMap<FunctionId, CacheProof>,
    meter: &mut Meter,
) -> Option<CacheProof> {
    if !eligible(function) {
        return None;
    }
    let initial = match typeudon_hir::constant::closed(&module.initializer)? {
        typeudon_hir::constant::Constant::Null => Value::Null,
        typeudon_hir::constant::Constant::Undefined => Value::Undefined,
        _ => return None,
    };
    let binding = module.binding.id;
    let slot = Slot::Module(binding);
    let mut state = State::default();
    state.values.insert(slot, initial);
    // A projection can borrow nodes only from a separately certified
    // publication. Unknown entry values never supply a concrete graph.
    let fixed = Fixed::default();
    let mut proof = Proof {
        fixed: &fixed,
        meter,
        remaining: if index.is_some() {
            builder::BUILDER_STEPS
        } else {
            STEPS
        },
        turn: 0,
        capture_arrays: true,
        builder: index.map(|index| Builder::new(index, binding, providers)),
    };
    let first = proof.run(state, function)?;
    let unique = first.len() == 1 && providers.is_empty();
    let mut receipt: Option<CacheProof> = None;
    for (mut state, answer) in first {
        if !state.only_cache_written(binding)
            || state.read(slot)? != answer
            || state.presence(&answer) != PRESENT
        {
            return None;
        }
        if !providers.is_empty() && state.published.is_empty() {
            return None;
        }
        let mut graph = Graph::default();
        let value = state.cache_value(&answer, &mut graph)?;
        let allocations: HashSet<_> = graph
            .seen
            .keys()
            .copied()
            .filter_map(Symbol::allocation)
            .collect();
        let receipt = receipt.get_or_insert_with(|| CacheProof {
            binding,
            value: value.clone(),
            publication: (unique && matches!(value, CacheValue::ObjectArray(_))).then(|| {
                Publication {
                    answer: answer.clone(),
                    arrays: state.arrays.clone(),
                    objects: state.objects.clone(),
                    nodes: graph.seen,
                    owner: module.initializer.origin,
                }
            }),
            allocations: HashSet::default(),
            source_records: HashSet::default(),
            pushes: HashSet::default(),
            dead_pushes: HashSet::default(),
        });
        if receipt.value != value {
            return None;
        }
        receipt.allocations.extend(allocations);
        receipt.source_records.extend(
            state
                .published
                .keys()
                .filter(|symbol| state.objects.contains_key(symbol))
                .filter_map(|symbol| symbol.allocation()),
        );
        receipt.pushes.extend(state.pushes.iter().copied());
        receipt
            .dead_pushes
            .extend(state.dead_pushes.iter().copied());
        state
            .values
            .retain(|slot, _| !matches!(slot, Slot::Local(_)));
        proof.turn = 1;
        let second = proof.run(state, function)?;
        if second.is_empty() {
            return None;
        }
        for (state, returned) in second {
            if !state.only_cache_written(binding)
                || state.values.get(&slot) != Some(&answer)
                || returned != answer
            {
                return None;
            }
            receipt.pushes.extend(state.pushes);
            receipt.dead_pushes.extend(state.dead_pushes);
        }
        proof.turn = 0;
    }
    let mut receipt = receipt?;
    let executed: HashSet<_> = receipt
        .pushes
        .iter()
        .map(|(_, receiver)| *receiver)
        .collect();
    receipt
        .dead_pushes
        .retain(|receiver| !executed.contains(receiver));
    Some(receipt)
}
