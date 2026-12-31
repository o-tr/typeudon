//! Closed-world numeric domains and array bounds for exact fields and globals. Include all
//! instances, functions, aliases and dead writes, never a selected caller/value.
use super::*;
use crate::hir::literals::{NegativeZero, int32_value};
use crate::hir::visit::{self, Visit};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Key {
    Field(ShapeId, FieldId),
    Behavior(FieldId),
    Global(BindingId),
}
#[derive(Clone, Copy)]
enum ArrayWrite {
    AbsentOnly,
    Present(u32),
}
impl ArrayWrite {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::AbsentOnly, value) | (value, Self::AbsentOnly) => value,
            (Self::Present(a), Self::Present(b)) => Self::Present(a.min(b)),
        }
    }
}
#[derive(Default)]
pub struct FieldFacts {
    numeric_domains: HashMap<ExprId, Vec<u64>>,
    array_minima: HashMap<ExprId, u32>,
}
impl FieldFacts {
    pub fn array_minimum(&self, id: ExprId) -> Option<u32> {
        self.array_minima.get(&id).copied()
    }
    pub fn number_domain(&self, id: ExprId) -> Option<&[u64]> {
        self.numeric_domains.get(&id).map(Vec::as_slice)
    }

    // This overlay cannot feed constructor writes or caller/reachability facts:
    // doing so would make the global invariant depend on its own conclusions.
    fn extend_numbers(&mut self, program: &Program, proofs: &HashMap<FunctionId, Analysis>) {
        struct Lift<'a> {
            fields: &'a mut FieldFacts,
            proof: &'a Analysis,
        }
        impl Lift<'_> {
            fn numbers(&self, expr: &Expr) -> Option<Vec<u64>> {
                self.fields
                    .numeric_domains
                    .get(&expr.id)
                    .or_else(|| self.proof.finite_numbers.get(&expr.id))
                    .cloned()
                    .or_else(|| constant_number(expr).map(|bits| vec![bits]))
            }
        }
        impl Visit for Lift<'_> {
            fn expr(&mut self, expr: &Expr) {
                visit::walk_expr(self, expr);
                let ExprKind::Binary {
                    operator,
                    left,
                    right,
                } = &expr.kind
                else {
                    return;
                };
                let Some((left, right)) = self.numbers(left).zip(self.numbers(right)) else {
                    return;
                };
                if left.is_empty()
                    || right.is_empty()
                    || left.len() > MAX_FINITE_NUMBERS
                    || right.len() > MAX_FINITE_NUMBERS
                {
                    return;
                }
                let mut output = Vec::new();
                for a in &left {
                    for b in &right {
                        let Fact::Number(bits) =
                            binary_fact(*operator, Fact::Number(*a), Fact::Number(*b))
                        else {
                            return;
                        };
                        if !output.contains(&bits) {
                            output.push(bits);
                        }
                        if output.len() > MAX_FINITE_NUMBERS {
                            return;
                        }
                    }
                }
                self.fields.numeric_domains.insert(expr.id, output);
            }
        }
        for function in program.functions.values() {
            let Some(proof) = proofs.get(&function.id) else {
                continue;
            };
            let mut lift = Lift {
                fields: self,
                proof,
            };
            if let Some(fields) = &function.object_fields {
                for field in fields {
                    if let Some(value) = &field.initializer {
                        lift.expr(value);
                    }
                }
            }
            for parameter in &function.parameters {
                if let ParameterInit::Default(value) = &parameter.initialization {
                    lift.expr(value);
                }
            }
            for statement in &function.body.statements {
                lift.stmt(statement);
            }
        }
    }
}
enum Domain {
    Known(Vec<u64>),
    Unknown,
}
struct ArrayTransfer {
    parameter: BindingId,
    length: (u32, u32),
}
struct Collect<'a> {
    intervals: Option<&'a crate::integer_ranges::Analysis>,
    interval_writes: HashMap<Key, Option<crate::integer_range::Range>>,
    extents: &'a crate::array_extents::Analysis,
    mutations: Option<&'a crate::array_mutation::Analysis>,
    numbers: HashMap<ExprId, &'a Vec<u64>>,
    covered_calls: HashSet<ExprId>,
    constructors: &'a HashMap<ShapeId, FunctionId>,
    invalid_numeric_origins: HashSet<ShapeId>,
    /// The shapes some `new` builds without a constructor call.
    ready_origins: HashSet<ShapeId>,
    records: HashSet<ShapeId>,
    constructed: HashSet<ShapeId>,
    parameters: HashMap<BindingId, u32>,
    parameter_lengths: HashMap<BindingId, (u32, u32)>,
    parameter_shapes: HashMap<BindingId, ShapeId>,
    /// The mentions of each parameter that a constructor stores into a field.
    parameter_reads: HashMap<BindingId, usize>,
    bounded_array_writes: HashMap<Key, Option<ArrayTransfer>>,
    /// The fields some read of which is not an index, a length or an iteration.
    unpermitted_reads: HashSet<Key>,
    other_origins: HashSet<ShapeId>,
    writes: HashMap<Key, Domain>,
    array_writes: HashMap<Key, ArrayWrite>,
    array_prefix_writes: HashMap<Key, ArrayWrite>,
    reads: Vec<(ExprId, Key)>,
    isolated_behavior_fields: HashSet<FieldId>,
    builds: field_builds::Builds,
}
impl Collect<'_> {
    /// Minimum at the actual RHS evaluation. Both globals and object fields can
    /// consume the settled extent solve; only object-field construction has the
    /// additional parameter and in-place build receipts. The field read still
    /// requires every writer's minimum and the shared no-shrink proof.
    fn written_parameter(&self, global: bool) -> impl Fn(BindingId) -> Option<u32> + '_ {
        move |binding| {
            if global {
                None
            } else {
                self.parameters.get(&binding).copied()
            }
        }
    }

    fn written_array_minimum(&self, global: bool, value: &Expr) -> Option<u32> {
        array_bounds_with(value, &self.written_parameter(global), &|value| {
            self.extents.value_present(value)
        })
        .length
        .into_iter()
        .chain(self.extents.minimum(value.id, |_| 0))
        .chain(
            (!global)
                .then(|| self.builds.lengths.get(&value.id).copied())
                .flatten(),
        )
        .max()
    }

    /// The initialized prefix of the array a write stores, from the same
    /// shared extent and presence facts as its minimum length.
    fn written_array_prefix(&self, value: &Expr) -> Option<u32> {
        array_bounds_with(value, &self.written_parameter(false), &|value| {
            self.extents.value_present(value)
        })
        .prefix
        .or_else(|| self.extents.initialized_prefix(value.id))
        .or_else(|| {
            self.extents.gated_prefix(value.id).filter(|_| {
                self.mutations
                    .is_some_and(|mutations| mutations.presence_preserved(value.id))
            })
        })
    }

    fn write(&mut self, key: Key, value: Option<&Expr>) {
        let length = value.and_then(|value| {
            let (Key::Field(shape, _), ExprKind::Local(binding)) = (key, &value.kind) else {
                return None;
            };
            (self.parameter_shapes.get(binding) == Some(&shape))
                .then(|| {
                    self.parameter_lengths
                        .get(binding)
                        .map(|bounds| ArrayTransfer {
                            parameter: *binding,
                            length: *bounds,
                        })
                })
                .flatten()
        });
        // A single transfer of the fresh parameter into one field is the only
        // accepted ownership route. Multiple writes are deliberately unknown.
        self.bounded_array_writes
            .entry(key)
            .and_modify(|old| *old = None)
            .or_insert(length);
        if let Some(intervals) = self.intervals {
            let value = value.and_then(|value| intervals.raw(value.id));
            self.interval_writes
                .entry(key)
                .and_modify(|old| {
                    *old = old.zip(value).and_then(|(a, b)| a.typed_join(b));
                })
                .or_insert(value);
        }
        let global = matches!(key, Key::Global(_));
        let absent_cache = global
            && value.is_some_and(|value| {
                matches!(
                    value.kind,
                    ExprKind::Literal(Literal::Null | Literal::Undefined)
                )
            });
        let bound = if absent_cache || value.is_some_and(|value| copies_field(key, value)) {
            // A null global cache or a length-preserving copy of the same field adds
            // no bound; every other write, including unknown writes, contributes one.
            ArrayWrite::AbsentOnly
        } else {
            ArrayWrite::Present(
                value
                    .and_then(|value| self.written_array_minimum(global, value))
                    .unwrap_or(0),
            )
        };
        self.array_writes
            .entry(key)
            .and_modify(|old| *old = old.join(bound))
            .or_insert(bound);
        let prefix = if absent_cache || value.is_some_and(|value| copies_field(key, value)) {
            ArrayWrite::AbsentOnly
        } else {
            ArrayWrite::Present(
                value
                    .and_then(|value| self.written_array_prefix(value))
                    .unwrap_or(0),
            )
        };
        self.array_prefix_writes
            .entry(key)
            .and_modify(|old| *old = old.join(prefix))
            .or_insert(prefix);
        let numbers = value.and_then(|value| {
            self.numbers
                .get(&value.id)
                .map(|numbers| (*numbers).clone())
                .or_else(|| constant_number(value).map(|bits| vec![bits]))
        });
        self.write_numbers(key, numbers);
    }
    /// Adds the Numbers one write can store, or `None` when they are not known.
    fn write_numbers(&mut self, key: Key, numbers: Option<Vec<u64>>) {
        let domain = self
            .writes
            .entry(key)
            .or_insert_with(|| Domain::Known(Vec::new()));
        let Some(numbers) = numbers.filter(|numbers| !numbers.is_empty()) else {
            *domain = Domain::Unknown;
            return;
        };
        if let Domain::Known(values) = domain {
            for bits in numbers {
                if !values.contains(&bits) {
                    values.push(bits);
                }
            }
            if values.len() > MAX_FINITE_NUMBERS {
                *domain = Domain::Unknown;
            }
        }
    }
}
impl Collect<'_> {
    /// The reads and stores of module variables, Behaviour fields and object fields.
    fn take_sites<'a, 'p: 'a>(
        &mut self,
        fields: impl IntoIterator<Item = (flow::FieldKey, &'a flow::FieldSites<'p>)>,
    ) {
        for (field, sites) in fields {
            let key = match field {
                flow::FieldKey::Module(binding) => Key::Global(binding),
                flow::FieldKey::Behavior(field) => Key::Behavior(field),
                flow::FieldKey::Object(shape, field) => Key::Field(shape, field),
            };
            for read in &sites.reads {
                // Why a read through another object is not one: only the enclosing behaviour's
                // own field holds the values written to it here.
                if matches!(key, Key::Behavior(_)) && read.receiver == flow::Receiver::Other {
                    continue;
                }
                self.reads.push((read.expr, key));
                if !matches!(
                    read.role,
                    flow::Role::Indexed { .. } | flow::Role::Length | flow::Role::Iterated
                ) {
                    self.unpermitted_reads.insert(key);
                }
            }
            // Why a behaviour field has no store here: its writes are the isolated initialisers
            // alone.
            if !matches!(key, Key::Behavior(_)) {
                for write in &sites.writes {
                    self.write(key, write.value);
                }
            }
        }
    }

    fn take_initializers<'p>(
        &mut self,
        initializers: impl IntoIterator<Item = (FieldId, &'p Expr)>,
    ) {
        for (field, value) in initializers {
            self.isolated_behavior_fields.insert(field);
            self.write(Key::Behavior(field), Some(value));
        }
    }
}
impl Visit for Collect<'_> {
    fn expr(&mut self, expr: &Expr) {
        // Merged constructor facts omit dead sites. Those unrepresented origins
        // must not borrow the values of another analyzed constructor call.
        match &expr.kind {
            ExprKind::New {
                target: NewTarget::Ready(shape),
                ..
            } => {
                self.ready_origins.insert(*shape);
                self.invalid_numeric_origins.insert(*shape);
            }
            ExprKind::New {
                target:
                    NewTarget::Constructor {
                        function,
                        shape: Some(shape),
                    },
                ..
            } if !self.covered_calls.contains(&expr.id)
                || self.constructors.get(shape) != Some(function) =>
            {
                self.invalid_numeric_origins.insert(*shape);
            }
            _ => {}
        }
        match &expr.kind {
            ExprKind::Record { shape, fields } => {
                self.records.insert(*shape);
                for field in fields {
                    match field {
                        RecordItem::Presence(..) => {}
                        RecordItem::Field(field, value) => {
                            self.write(Key::Field(*shape, *field), Some(value))
                        }
                        RecordItem::Spread { fields, .. } => {
                            self.invalid_numeric_origins.insert(*shape);
                            for (_, target) in fields {
                                self.write(Key::Field(*shape, *target), None);
                            }
                        }
                    }
                }
            }
            ExprKind::New {
                target:
                    NewTarget::Ready(shape)
                    | NewTarget::Constructor {
                        shape: Some(shape), ..
                    },
                ..
            } => {
                self.other_origins.insert(*shape);
            }
            _ => {}
        }
        visit::walk_expr(self, expr);
    }
}
/// A whole copy of the same field of some instance, which is as long as that instance's array.
fn copies_field(key: Key, value: &Expr) -> bool {
    let Key::Field(shape, field) = key else {
        return false;
    };
    matches!(
        &value.kind,
        ExprKind::Call {
            target: CallTarget::Host(host),
            receiver: Some(receiver),
            arguments,
        } if crate::array_kinds::copies_whole(host, arguments)
            && matches!(
                receiver.kind,
                ExprKind::Get {
                    target: FieldTarget::Object { shape: s, field: f },
                    ..
                } if s == shape && f == field
            )
    )
}
// Caller collection stays literal-only: parameter facts must not recursively
// depend on the same call graph they are intended to certify.
#[derive(Default)]
struct ArrayBounds {
    length: Option<u32>,
    prefix: Option<u32>,
}

fn array_minimum(expr: &Expr) -> Option<u32> {
    array_minimum_with(expr, &|_| None)
}

fn array_minimum_with(expr: &Expr, parameter: &impl Fn(BindingId) -> Option<u32>) -> Option<u32> {
    array_bounds_with(expr, parameter, &|_| false).length
}

// Unknown spreads contribute zero, while explicit elements still count. Only
// field writes supply the closed-world required-parameter certificates here.
fn array_bounds_with(
    expr: &Expr,
    parameter: &impl Fn(BindingId) -> Option<u32>,
    present: &impl Fn(&Expr) -> bool,
) -> ArrayBounds {
    if let ExprKind::Local(binding) = expr.kind {
        return ArrayBounds {
            length: parameter(binding),
            prefix: None,
        };
    }
    // `new Array(n)` has `n` elements, and `fill` keeps the length of its receiver.
    match &expr.kind {
        ExprKind::New {
            target: NewTarget::Array(_),
            arguments,
        } => {
            let length = arguments
                .first()
                .and_then(constant_number)
                .map(f64::from_bits)
                .and_then(|length| {
                    int32_value(length, NegativeZero::Zero)
                        .filter(|_| arguments.len() == 1)
                        .and_then(|length| u32::try_from(length).ok())
                });
            return ArrayBounds {
                length,
                prefix: None,
            };
        }
        ExprKind::Call {
            target: CallTarget::Host(HostCall::ArrayFill),
            receiver: Some(receiver),
            arguments,
            ..
        } => {
            let bounds = array_bounds_with(receiver, parameter, present);
            let prefix = if arguments.len() == 1 && present(&arguments[0]) {
                bounds.length
            } else {
                None
            };
            return ArrayBounds {
                length: bounds.length,
                prefix,
            };
        }
        _ => {}
    }
    let ExprKind::Array { items, .. } = &expr.kind else {
        return ArrayBounds::default();
    };
    let mut length = Some(0u32);
    let mut prefix = 0u32;
    let mut prefix_open = true;
    for item in items {
        let count = match item {
            ArrayItem::Element(value) => {
                if prefix_open && present(value) {
                    prefix = prefix.saturating_add(1);
                } else {
                    prefix_open = false;
                }
                1
            }
            ArrayItem::Spread(value) => {
                prefix_open = false;
                array_bounds_with(value, parameter, present)
                    .length
                    .unwrap_or(0)
            }
            ArrayItem::Guarded { .. } => {
                prefix_open = false;
                0
            }
        };
        length = length.and_then(|length| length.checked_add(count));
    }
    ArrayBounds {
        length,
        prefix: (prefix > 0).then_some(prefix),
    }
}
/// The bits of the Number a closed expression of literals evaluates to.
pub fn constant_number(expr: &Expr) -> Option<u64> {
    typeudon_hir::constant::closed(expr)?
        .number()
        .map(f64::to_bits)
}
fn read_origin(collect: &Collect, key: Key) -> (bool, bool) {
    match key {
        Key::Field(shape, _) => {
            let record =
                collect.records.contains(&shape) && !collect.other_origins.contains(&shape);
            (record, record || collect.constructed.contains(&shape))
        }
        Key::Global(_) => (false, true),
        Key::Behavior(field) => (false, collect.isolated_behavior_fields.contains(&field)),
    }
}
fn array_bounds(
    collect: &Collect,
    mutations: &crate::array_mutation::Analysis,
) -> (HashMap<ExprId, u32>, HashMap<ExprId, u32>) {
    let mut minima = HashMap::default();
    let mut prefixes = HashMap::default();
    for &(read, key) in &collect.reads {
        if !read_origin(collect, key).1 || !mutations.stable_expr(read) {
            continue;
        }
        if let Some(&ArrayWrite::Present(minimum)) = collect.array_writes.get(&key)
            && minimum > 0
        {
            minima.insert(read, minimum);
        }
        if let Some(&ArrayWrite::Present(prefix)) = collect.array_prefix_writes.get(&key)
            && prefix > 0
        {
            prefixes.insert(read, prefix);
        }
    }
    (minima, prefixes)
}
/// The minimum length of the array behind every field read that is certain to hold one, from the
/// allocations written to that field alone, so a consumer that runs before the proof engine can
/// use it.
pub fn array_field_minima(
    program: &Program,
    extents: &crate::array_extents::Analysis,
    mutations: &crate::array_mutation::Analysis,
) -> HashMap<ExprId, u32> {
    array_field_minima_from(FieldIndex::Build(program), extents, mutations)
}

/// The same allocation-only minima using an index of the supplied HIR generation.
pub fn array_field_minima_with_index(
    index: &flow::Index<'_>,
    extents: &crate::array_extents::Analysis,
    mutations: &crate::array_mutation::Analysis,
) -> HashMap<ExprId, u32> {
    array_field_minima_from(FieldIndex::Reuse(index), extents, mutations)
}

/// The inputs of the field proofs that the program alone decides, for one immutable HIR
/// generation: the extent solve and the range solve ask it again in every round.
/// Why not keep the index: a round needs neither its call graph nor the local, statement and
/// expression tables, so they are read once and dropped.
pub struct PreparedFieldProof<'p> {
    answers: flow::Answers<'p>,
    sites: Vec<(flow::FieldKey, flow::FieldSites<'p>)>,
    initializers: Vec<(FieldId, &'p Expr)>,
    /// How many reads mention each function parameter.
    parameter_reads: HashMap<BindingId, usize>,
}

impl<'p> PreparedFieldProof<'p> {
    pub fn new(program: &'p Program) -> Self {
        Self::from_index(flow::Index::build(program))
    }

    pub fn from_index(index: flow::Index<'p>) -> Self {
        let program = index.program();
        let initializers = isolated_runtime_initializers(&index).collect();
        let parameter_reads = program
            .functions
            .values()
            .flat_map(|function| &function.parameters)
            .map(|parameter| {
                let reads = index.mentions(parameter.binding).reads.len();
                (parameter.binding, reads)
            })
            .collect();
        let (sites, answers) = index.into_fields();
        Self {
            answers,
            sites,
            initializers,
            parameter_reads,
        }
    }

    pub(crate) fn program(&self) -> &'p Program {
        self.answers.program()
    }

    /// What whole-program analyses answered about the prepared program.
    pub fn answers(&self) -> &flow::Answers<'p> {
        &self.answers
    }

    pub(crate) fn array_bounds(
        &self,
        extents: &crate::array_extents::Analysis,
        mutations: &crate::array_mutation::Analysis,
    ) -> (HashMap<ExprId, u32>, HashMap<ExprId, u32>) {
        array_field_bounds_from(FieldIndex::Prepared(self), extents, mutations)
    }

    /// [`integer_field_ranges`] of the prepared program.
    pub fn integer_field_ranges(
        &self,
        extents: &crate::array_extents::Analysis,
        intervals: &crate::integer_ranges::Analysis,
        covered: &HashSet<ExprId>,
    ) -> crate::integer_ranges::IntegerFieldFacts {
        integer_field_ranges_from(FieldIndex::Prepared(self), extents, intervals, covered)
    }
}

fn array_field_minima_from(
    index: FieldIndex<'_, '_>,
    extents: &crate::array_extents::Analysis,
    mutations: &crate::array_mutation::Analysis,
) -> HashMap<ExprId, u32> {
    array_field_bounds_from(index, extents, mutations).0
}

fn array_field_bounds_from(
    index: FieldIndex<'_, '_>,
    extents: &crate::array_extents::Analysis,
    mutations: &crate::array_mutation::Analysis,
) -> (HashMap<ExprId, u32>, HashMap<ExprId, u32>) {
    let proofs = HashMap::default();
    let collect = collect(
        index,
        extents,
        &proofs,
        HashSet::default(),
        None,
        Some(mutations),
    );
    array_bounds(&collect, mutations)
}

pub fn analyze_fields(
    index: &flow::Index<'_>,
    extents: &crate::array_extents::Analysis,
    proofs: &HashMap<FunctionId, Analysis>,
    calls: &[CallContext],
    mutations: &crate::array_mutation::Analysis,
) -> FieldFacts {
    let collect = collect(
        FieldIndex::Reuse(index),
        extents,
        proofs,
        calls.iter().map(|call| call.site).collect(),
        None,
        Some(mutations),
    );
    let (array_minima, _) = array_bounds(&collect, mutations);
    let mut result = FieldFacts {
        array_minima,
        ..FieldFacts::default()
    };
    let constructed = constructed_numbers(index.program());
    let ready: HashSet<Key> = ready_numbers(index.program()).map(|(key, _)| key).collect();
    for &(read, key) in &collect.reads {
        let (record, _) = read_origin(&collect, key);
        // A constructor's object holds only what was written to it, when every way of making
        // one runs that constructor.
        let constructed = constructed.contains(&key)
            && matches!(key, Key::Field(shape, _) if !collect.invalid_numeric_origins.contains(&shape));
        if (record || constructed || ready.contains(&key))
            && let Some(Domain::Known(values)) = collect.writes.get(&key)
        {
            let mut values = values.clone();
            values.sort_unstable();
            if !values.is_empty() {
                result.numeric_domains.insert(read, values);
            }
        }
    }
    result.extend_numbers(index.program(), proofs);
    result
}

/// An independent proof owns its short-lived index; emission borrows its existing one.
/// A solve that asks every round keeps only the inputs that outlive a round.
enum FieldIndex<'a, 'i> {
    Build(&'a Program),
    Reuse(&'i flow::Index<'a>),
    Prepared(&'i PreparedFieldProof<'a>),
}

impl<'a> FieldIndex<'a, '_> {
    fn program(&self) -> &'a Program {
        match *self {
            FieldIndex::Build(program) => program,
            FieldIndex::Reuse(index) => index.program(),
            FieldIndex::Prepared(prepared) => prepared.program(),
        }
    }
}

/// Where one collection reads the program's structure from.
#[derive(Clone, Copy)]
enum Structure<'i, 'a> {
    Index(&'i flow::Index<'a>),
    Prepared(&'i PreparedFieldProof<'a>),
}

/// The plain Number fields of the shapes a constructor builds.
fn constructed_numbers(program: &Program) -> HashSet<Key> {
    program
        .objects
        .shapes
        .iter()
        .filter(|(shape, _)| program.objects.constructors.contains_key(shape))
        .flat_map(|(shape, fields)| {
            fields.iter().filter_map(move |field| match field {
                ReadyField::ConstructedValue { identity, ty, .. }
                    if *ty == ValueType::plain(ScalarKind::Number) =>
                {
                    Some(Key::Field(*shape, *identity))
                }
                _ => None,
            })
        })
        .collect()
}

/// The Number fields of the shapes built without a constructor, with the literal every instance
/// of the shape starts at.
fn ready_numbers(program: &Program) -> impl Iterator<Item = (Key, Option<u64>)> + '_ {
    program
        .objects
        .shapes
        .iter()
        .filter(|(shape, _)| !program.objects.constructors.contains_key(shape))
        .flat_map(|(shape, fields)| {
            fields.iter().filter_map(move |field| match field {
                ReadyField::Scalar(scalar) if scalar.ty == ValueType::plain(ScalarKind::Number) => {
                    Some((
                        Key::Field(*shape, scalar.identity),
                        u64::from_str_radix(&scalar.literal, 16).ok(),
                    ))
                }
                _ => None,
            })
        })
}

fn collect<'a>(
    input: FieldIndex<'a, '_>,
    extents: &'a crate::array_extents::Analysis,
    proofs: &'a HashMap<FunctionId, Analysis>,
    covered_calls: HashSet<ExprId>,
    intervals: Option<&'a crate::integer_ranges::Analysis>,
    mutations: Option<&'a crate::array_mutation::Analysis>,
) -> Collect<'a> {
    let program = input.program();
    let (parameters, parameter_lengths) = argument_bounds(program, extents);
    let parameter_shapes = program
        .objects
        .constructors
        .iter()
        .flat_map(|(shape, function)| {
            program.functions[function]
                .parameters
                .iter()
                .map(move |p| (p.binding, *shape))
        })
        .collect();
    let owned;
    let structure = match input {
        FieldIndex::Build(_) => {
            owned = flow::Index::build(program);
            Structure::Index(&owned)
        }
        FieldIndex::Reuse(index) => Structure::Index(index),
        FieldIndex::Prepared(prepared) => Structure::Prepared(prepared),
    };
    // Only integer_field_ranges reads these.
    let parameter_reads = parameter_lengths
        .keys()
        .map(|parameter| {
            let reads = match structure {
                Structure::Index(index) => index.mentions(*parameter).reads.len(),
                Structure::Prepared(prepared) => prepared
                    .parameter_reads
                    .get(parameter)
                    .copied()
                    .unwrap_or(0),
            };
            (*parameter, reads)
        })
        .collect();
    let mut collect = Collect {
        extents,
        mutations,
        intervals,
        interval_writes: HashMap::default(),
        numbers: proofs
            .values()
            .flat_map(|proof| {
                proof
                    .finite_numbers
                    .iter()
                    .map(|(id, values)| (*id, values))
            })
            .collect(),
        covered_calls,
        constructors: &program.objects.constructors,
        invalid_numeric_origins: HashSet::default(),
        ready_origins: HashSet::default(),
        parameters,
        parameter_lengths,
        parameter_shapes,
        parameter_reads,
        bounded_array_writes: HashMap::default(),
        unpermitted_reads: HashSet::default(),
        constructed: program.objects.constructors.keys().copied().collect(),
        records: HashSet::default(),
        other_origins: HashSet::default(),
        writes: HashMap::default(),
        array_writes: HashMap::default(),
        array_prefix_writes: HashMap::default(),
        reads: Vec::new(),
        isolated_behavior_fields: HashSet::default(),
        builds: field_builds::find(program),
    };
    match structure {
        Structure::Prepared(prepared) => {
            collect.take_initializers(prepared.initializers.iter().copied());
        }
        Structure::Index(index) => {
            collect.take_initializers(isolated_runtime_initializers(index));
        }
    }
    for declaration in &program.modules {
        collect.write(
            Key::Global(declaration.binding.id),
            Some(&declaration.initializer),
        );
    }
    for (key, bits) in ready_numbers(program) {
        collect.write_numbers(key, bits.map(|bits| vec![bits]));
    }
    for function in program.functions.values() {
        if let (Some(shape), Some(fields)) = (function.object_shape, &function.object_fields) {
            for field in fields {
                // Missing initializers are temporary undefined states; constructor
                // readiness independently requires assignment before publication.
                if let Some(value) = &field.initializer
                    && !collect
                        .builds
                        .dead_initializers
                        .contains(&(shape, field.identity))
                {
                    collect.write(Key::Field(shape, field.identity), Some(value));
                }
            }
        }
    }
    collect
        .other_origins
        .extend(program.objects.constructors.keys().copied());
    collect
        .other_origins
        .extend(program.objects.persistent.iter().map(|p| p.shape));
    for object in &program.objects.persistent {
        if object.initializer.is_none() {
            collect.invalid_numeric_origins.insert(object.shape);
        }
    }
    for fields in program.objects.shapes.values() {
        for field in fields {
            if let ReadyField::Object(child) = field {
                collect.other_origins.insert(child.shape);
                if child.initializer.is_none() {
                    collect.invalid_numeric_origins.insert(child.shape);
                }
            }
        }
    }
    visit::program(&mut collect, program);
    match structure {
        Structure::Prepared(prepared) => {
            collect.take_sites(prepared.sites.iter().map(|(field, sites)| (*field, sites)));
        }
        Structure::Index(index) => collect.take_sites(index.fields()),
    }
    collect
}

/// Why not every call: `new Array(n).fill(0)` is a call that runs nothing of the program, and
/// refusing it would leave every field of the behaviour without the length of its array.
fn calls_project_code(expression: &Expr) -> bool {
    struct Calls(bool);
    impl Visit for Calls {
        fn expr(&mut self, expr: &Expr) {
            if let ExprKind::Call { target, .. } = &expr.kind {
                self.0 |= match target {
                    CallTarget::Project { .. } => true,
                    CallTarget::Host(host) => !crate::effects::runs_no_project_code(host),
                };
            }
            visit::walk_expr(self, expr);
        }
    }
    let mut calls = Calls(false);
    calls.expr(expression);
    calls.0
}

fn isolated_runtime_initializers<'p, 'i>(
    index: &'i flow::Index<'p>,
) -> impl Iterator<Item = (FieldId, &'p Expr)> + 'i {
    let program = index.program();
    // An initializer can call a method before a later field has received its value.
    // Why only these kinds: they are what lets an initializer see a field that a later one has not
    // yet written, or run a method before every field has its value.
    let mut runs_calls = false;
    let isolated = {
        const UNISOLATED: [flow::Kind; 4] = [
            flow::Kind::This,
            flow::Kind::BehaviorGet,
            flow::Kind::BehaviorStore,
            flow::Kind::ObjectNew,
        ];
        let initializers = program
            .modules
            .iter()
            .map(|module| &module.initializer)
            .chain(
                program
                    .objects
                    .persistent
                    .iter()
                    .filter_map(|object| object.initializer.as_ref()),
            )
            .chain(
                program
                    .fields
                    .iter()
                    .filter_map(|field| match &field.initializer {
                        FieldInitializer::Runtime(value) => Some(&**value),
                        _ => None,
                    }),
            );
        initializers.into_iter().all(|initializer| {
            let span = index.expr_span(initializer.id);
            if UNISOLATED.iter().any(|kind| index.contains(*kind, span)) {
                return false;
            }
            if !index.contains(flow::Kind::Call, span) {
                return true;
            }
            runs_calls = true;
            !calls_project_code(initializer)
        })
    };
    // Why not every field once an initializer calls anything: a known length lets a later pass
    // drop presence cells, which is only sound for an array nothing else can name and that is
    // never stored a possibly `undefined` value.
    let trusted = runs_calls.then(|| {
        let unaliased = crate::array_layout::unaliased_fields(program);
        let present = crate::refine::stored_values(index.answers()).present_values();
        crate::array_layout::defined_store_fields(program, &unaliased, |value| {
            present.contains(&value.id)
        })
    });
    program.fields.iter().filter_map(move |field| {
        if isolated
            && trusted
                .as_ref()
                .is_none_or(|trusted| trusted.contains(&field.identity))
            && !field.host_writable()
            && index
                .field(flow::FieldKey::Behavior(field.identity))
                .writes
                .is_empty()
            && let FieldInitializer::Runtime(value) = &field.initializer
        {
            Some((field.identity, &**value))
        } else {
            None
        }
    })
}

pub fn integer_field_ranges(
    program: &Program,
    extents: &crate::array_extents::Analysis,
    intervals: &crate::integer_ranges::Analysis,
    covered: &HashSet<ExprId>,
) -> crate::integer_ranges::IntegerFieldFacts {
    integer_field_ranges_from(FieldIndex::Build(program), extents, intervals, covered)
}

fn integer_field_ranges_from(
    input: FieldIndex<'_, '_>,
    extents: &crate::array_extents::Analysis,
    intervals: &crate::integer_ranges::Analysis,
    covered: &HashSet<ExprId>,
) -> crate::integer_ranges::IntegerFieldFacts {
    let program = input.program();
    let proofs = HashMap::default();
    let collect = collect(
        input,
        extents,
        &proofs,
        covered.clone(),
        Some(intervals),
        None,
    );
    let mut result = crate::integer_ranges::IntegerFieldFacts::default();
    for (shape, fields) in &program.objects.shapes {
        // Why records need no constructor: the record expressions are every origin of the shape
        // once nothing else constructs it (`other_origins`), and each writes all its fields.
        let record = collect.records.contains(shape) && !collect.other_origins.contains(shape);
        // Why a `Ready` shape without a constructor starts every instance at its declared
        // literals: `new` writes them and nothing else builds the shape.
        if (collect.ready_origins.contains(shape) || *shape == crate::behaviour_object::SHAPE)
            && !program.objects.constructors.contains_key(shape)
            && !collect.records.contains(shape)
        {
            for field in fields {
                if let ReadyField::Scalar(scalar) = field
                    && (scalar.mutable || *shape == crate::behaviour_object::SHAPE)
                    && scalar.kind == ScalarKind::Number
                    && let Ok(bits) = u64::from_str_radix(&scalar.literal, 16)
                    && let value = f64::from_bits(bits)
                    && !(value == 0.0 && value.is_sign_negative())
                    && let Some(range) = crate::integer_range::Range::number(value)
                {
                    let key = (*shape, scalar.identity);
                    if scalar.mutable {
                        result.mutable_numbers.insert(key);
                        result.ready_starts.insert(key, range);
                    } else if *shape == crate::behaviour_object::SHAPE {
                        // The behaviour view has already excluded every source or host store.
                        result.numbers.insert(key, range);
                    }
                }
            }
            continue;
        }
        if !(program.objects.constructors.contains_key(shape) || record)
            || collect.invalid_numeric_origins.contains(shape)
        {
            continue;
        }
        for field in fields {
            if let ReadyField::ConstructedValue {
                identity,
                ty,
                mutable: true,
            } = field
                && *ty == ValueType::plain(ScalarKind::Number)
                && (record || !collect.records.contains(shape))
            {
                result.mutable_numbers.insert((*shape, *identity));
            }
            if let ReadyField::ConstructedValue {
                identity,
                ty,
                mutable: true,
            } = field
                && *ty == ValueType::plain(ScalarKind::BigInt)
                && (record || !collect.records.contains(shape))
            {
                result.mutable_bigints.insert((*shape, *identity));
            }
            let ReadyField::ConstructedValue {
                identity,
                ty,
                mutable: false,
            } = field
            else {
                continue;
            };
            if let Some(Some(range)) = collect.interval_writes.get(&Key::Field(*shape, *identity))
                && range.matches_type(*ty)
            {
                result.numbers.insert((*shape, *identity), *range);
                // Why the field is also a candidate: its stores are the constructor's alone, and a
                // range inside the non-negative Int32s lets an Int32 cell hold it, so a comparison
                // with an Int32 cursor stays Int32.
                if *ty == ValueType::plain(ScalarKind::Number)
                    && range.min >= 0
                    && range.max <= i64::from(i32::MAX)
                    && (record || !collect.records.contains(shape))
                {
                    result.mutable_numbers.insert((*shape, *identity));
                }
            }
            let key = Key::Field(*shape, *identity);
            if matches!(ty.payload, Some(PayloadKind::Array(_)))
                && !ty.null
                && !ty.undefined
                && !collect.records.contains(shape)
                && let Some(Some(transfer)) = collect.bounded_array_writes.get(&key)
                && collect.parameter_reads.get(&transfer.parameter) == Some(&1)
                && !collect.unpermitted_reads.contains(&key)
            {
                result
                    .array_lengths
                    .insert((*shape, *identity), transfer.length);
            }
        }
    }
    result
}

// Parameter certificates use every syntactic caller, including dead and unused
// calls. Only literal array arguments establish bounds; no recursive propagation
// or call-site-specific cloning is involved. Any parameter write invalidates it.
fn argument_bounds(
    program: &Program,
    extents: &crate::array_extents::Analysis,
) -> (HashMap<BindingId, u32>, HashMap<BindingId, (u32, u32)>) {
    struct Arguments<'a> {
        program: &'a Program,
        extents: &'a crate::array_extents::Analysis,
        minima: HashMap<BindingId, u32>,
        /// The parameters of other functions each parameter receives unchanged at a call, where
        /// nothing shortens the array the local holds: it arrives with the length it had at the
        /// entry of the caller.
        passed: HashMap<BindingId, Vec<BindingId>>,
        lengths: HashMap<BindingId, Option<(u32, u32)>>,
        written: HashSet<BindingId>,
    }
    impl Visit for Arguments<'_> {
        fn expr(&mut self, expr: &Expr) {
            let call = match &expr.kind {
                ExprKind::New {
                    target: NewTarget::Constructor { function, .. },
                    arguments,
                }
                | ExprKind::Call {
                    target: CallTarget::Project { function, .. },
                    arguments,
                    ..
                } => Some((*function, arguments)),
                _ => None,
            };
            if let Some((function, arguments)) = call {
                for (index, parameter) in self.program.functions[&function]
                    .parameters
                    .iter()
                    .enumerate()
                {
                    let required = matches!(parameter.initialization, ParameterInit::Required);
                    let forwarded = match arguments.get(index).map(|argument| &argument.kind) {
                        Some(ExprKind::Local(binding))
                            if required
                                && (!self.program.arrays_may_shrink
                                    || self.extents.stable_array(*binding)) =>
                        {
                            Some(*binding)
                        }
                        _ => None,
                    };
                    let minimum = if let Some(binding) = forwarded {
                        self.passed
                            .entry(parameter.binding)
                            .or_default()
                            .push(binding);
                        u32::MAX
                    } else if required {
                        arguments.get(index).and_then(array_minimum).unwrap_or(0)
                    } else {
                        0
                    };
                    let length = if matches!(parameter.initialization, ParameterInit::Required) {
                        arguments.get(index).and_then(|argument| {
                            let ExprKind::Array { items, .. } = &argument.kind else {
                                return None;
                            };
                            items
                                .iter()
                                .all(|item| matches!(item, ArrayItem::Element(_)))
                                .then(|| u32::try_from(items.len()).ok())
                                .flatten()
                                .filter(|length| *length <= i32::MAX as u32)
                        })
                    } else {
                        None
                    };
                    let bounds = length.map(|length| (length, length));
                    self.lengths
                        .entry(parameter.binding)
                        .and_modify(|old| {
                            *old = old.zip(bounds).map(|((a, b), (c, d))| (a.min(c), b.max(d)));
                        })
                        .or_insert(bounds);
                    self.minima
                        .entry(parameter.binding)
                        .and_modify(|old| *old = (*old).min(minimum))
                        .or_insert(minimum);
                }
            }
            visit::walk_expr(self, expr);
        }
        fn place(&mut self, place: &Place) {
            if let Place::Local(binding) = place {
                self.written.insert(*binding);
            }
            visit::walk_place(self, place);
        }
    }
    let mut arguments = Arguments {
        program,
        extents,
        minima: HashMap::default(),
        passed: HashMap::default(),
        lengths: HashMap::default(),
        written: HashSet::default(),
    };
    visit::program(&mut arguments, program);
    // A parameter forwarded from another parameter takes the least of the forwarding sites. The
    // minima only fall, so the settled value holds at every call by induction on the calls: the
    // sites that name an array of their own bound the chain, and a forwarding cycle adds none.
    // A forwarded local that is no parameter, or that the function assigns, counts zero.
    for round in 0..2 {
        loop {
            let mut changed = false;
            for (parameter, sources) in &arguments.passed {
                let least = sources
                    .iter()
                    .map(|source| {
                        if arguments.written.contains(source) {
                            0
                        } else {
                            arguments.minima.get(source).copied().unwrap_or(0)
                        }
                    })
                    .min()
                    .unwrap_or(u32::MAX);
                let minimum = arguments
                    .minima
                    .get_mut(parameter)
                    .expect("recorded at the call");
                if least < *minimum {
                    *minimum = least;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        // A parameter no site gives an array, only forwarding cycles, is reached by nothing the
        // program shows: it counts zero, as a parameter with no call does, and the zero is passed on.
        if round == 0 {
            for minimum in arguments.minima.values_mut().filter(|m| **m == u32::MAX) {
                *minimum = 0;
            }
        }
    }
    arguments.minima.retain(|binding, minimum| {
        *minimum > 0 && *minimum != u32::MAX && !arguments.written.contains(binding)
    });
    let lengths = arguments
        .lengths
        .into_iter()
        .filter_map(|(binding, bounds)| {
            (!arguments.written.contains(&binding)).then_some((binding, bounds?))
        })
        .collect();
    (arguments.minima, lengths)
}
