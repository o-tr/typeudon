//! The finite sets of values that locals, parameters and function results can hold, read from the
//! runtime flow of the whole program and independent of any source type. With [`ValueSources`],
//! also those of object and behaviour fields, module bindings and array elements.
use super::*;
use crate::actions::{Action, action};
use crate::constant::literal_equals_nothing;

pub(super) mod ascii;

/// The array facts this crate does not own: which values the arrays a program reads can hold.
pub trait ValueSources<'p> {
    /// Every expression whose value an element of an array that `array` names can be, in
    /// `function`; `None` when an element may come from anywhere else.
    fn elements(&self, function: FunctionId, array: &Expr) -> Option<Elements<'p>>;
    /// The expressions that no path leaves `undefined`, and those that none leaves `null`.
    fn never_absent(&self) -> (&HashSet<ExprId>, &HashSet<ExprId>);
}

#[derive(Default)]
pub struct Elements<'p> {
    pub values: Vec<&'p Expr>,
    /// A position of such an array may hold no element.
    pub holes: bool,
    /// A position may also hold no element where one of these can be `undefined`.
    pub lacking: Vec<&'p Expr>,
    /// Something removes positions of such an array.
    pub shrinks: bool,
}

/// The smallest size past which a set is left unknown, which bounds the work of the fixpoint.
const SMALL_SET: usize = 64;

#[derive(Default)]
pub(super) struct Domains {
    pub(super) bindings: HashMap<BindingId, Vec<Literal>>,
    pub(super) returns: HashMap<FunctionId, Vec<Literal>>,
    pub(super) fields: HashMap<FieldId, Vec<Literal>>,
    pub(super) modules: HashMap<BindingId, Vec<Literal>>,
    /// By the array operand of an element read or a `for...of`.
    pub(super) elements: HashMap<ExprId, Vec<Literal>>,
    /// `ValueSources::never_absent`.
    pub(super) not_undefined: HashSet<ExprId>,
    pub(super) not_null: HashSet<ExprId>,
}
impl Domains {
    fn get(&self, node: Node) -> Option<&Vec<Literal>> {
        match node {
            Node::Binding(id) => self.bindings.get(&id),
            Node::Return(id) => self.returns.get(&id),
            Node::Field(id) => self.fields.get(&id),
            Node::Module(id) => self.modules.get(&id),
            Node::Elements(id) => self.elements.get(&id),
        }
    }

    fn set(&mut self, node: Node, values: Option<Vec<Literal>>) {
        fn put<K: std::hash::Hash + Eq>(
            map: &mut HashMap<K, Vec<Literal>>,
            key: K,
            values: Option<Vec<Literal>>,
        ) {
            match values {
                Some(values) => map.insert(key, values),
                None => map.remove(&key),
            };
        }
        match node {
            Node::Binding(id) => put(&mut self.bindings, id, values),
            Node::Return(id) => put(&mut self.returns, id, values),
            Node::Field(id) => put(&mut self.fields, id, values),
            Node::Module(id) => put(&mut self.modules, id, values),
            Node::Elements(id) => put(&mut self.elements, id, values),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Node {
    Binding(BindingId),
    Return(FunctionId),
    Field(FieldId),
    Module(BindingId),
    Elements(ExprId),
}

/// The expressions whose values are all a node can hold.
#[derive(Default)]
struct Origins<'p> {
    values: Vec<&'p Expr>,
    /// Only entry operands select a default. Later stores (even of undefined)
    /// and the initializer result itself pass through unchanged.
    default: Option<DefaultInputs<'p>>,
    /// Literals written without an expression.
    literals: Vec<Literal>,
    /// Nodes all of whose values this one also holds.
    from: Vec<Node>,
    /// A function may also answer `undefined` without an expression.
    undefined: bool,
    /// The node also holds `undefined` if one of these can.
    lacking: Vec<&'p Expr>,
}

impl<'p> Origins<'p> {
    /// Include every possible entry input for consumers that do not distinguish
    /// a skipped default, and for invalidation when any of those inputs grows.
    fn expressions(&self) -> impl Iterator<Item = &'p Expr> + '_ {
        self.values
            .iter()
            .copied()
            .chain(self.default.iter().flat_map(|inputs| {
                inputs
                    .supplied
                    .iter()
                    .copied()
                    .chain(std::iter::once(inputs.initializer))
            }))
    }
}

struct DefaultInputs<'p> {
    supplied: Vec<&'p Expr>,
    omitted: bool,
    initializer: &'p Expr,
}

impl DefaultInputs<'_> {
    fn values(&self, domains: &Domains, found: &mut Vec<Literal>) -> Option<()> {
        let mut inputs = Vec::new();
        for operand in &self.supplied {
            finite_values(operand, &mut inputs, domains)?;
        }
        let mut initialize = self.omitted;
        for input in inputs {
            if matches!(input, Literal::Undefined) {
                initialize = true;
            } else {
                found.push(input);
            }
        }
        if initialize {
            finite_values(self.initializer, found, domains)?;
        }
        Some(())
    }
}

/// Every write of a local, and the arguments of every call of a project function.
#[derive(Default)]
struct Writes<'p> {
    /// The locals a statement declares. Why only these have a domain: the others, such as a
    /// promise handler's parameter, take a value that no write shows.
    declared: HashSet<BindingId>,
    locals: HashMap<BindingId, Vec<&'p Expr>>,
    /// Locals with a write whose value is no expression.
    unknown: HashSet<BindingId>,
    /// A handler captures these. General flow domains invalidate the whole
    /// binding, independently from whether any actual write is present.
    captured: HashSet<BindingId>,
    arguments: HashMap<ExprId, &'p [Expr]>,
    /// The most cases one `switch` of the program has.
    widest_switch: usize,
    fields: HashMap<FieldId, Vec<&'p Expr>>,
    /// The fields a record spread copies into each field.
    copied_fields: HashMap<FieldId, Vec<FieldId>>,
    unknown_fields: HashSet<FieldId>,
    /// The fields an object starts without.
    absent_fields: HashSet<FieldId>,
    modules: HashMap<BindingId, Vec<&'p Expr>>,
    unknown_modules: HashSet<BindingId>,
    /// The array operands of element reads and `for...of`, with the function that holds each.
    arrays: Vec<(FunctionId, &'p Expr)>,
    loops: Vec<(BindingId, ExprId)>,
    /// The layouts some `new` takes ready: their scalar literals are stores no expression says.
    ready: HashSet<ShapeId>,
    function: Option<FunctionId>,
    /// Whether `+=` counts as a store of its operand, for a question the old value answers itself.
    appends: bool,
}

impl<'p> Writes<'p> {
    fn local_domain_unknown(&self, binding: BindingId) -> bool {
        self.unknown.contains(&binding) || self.captured.contains(&binding)
    }

    /// A required input remains its actual entry value when the handler only
    /// reads it. Any later capture write remains outside this projection, even
    /// if its operand is known; unmodelled writes always invalidate it.
    fn parameter_writes(&self, binding: BindingId) -> Option<&[&'p Expr]> {
        let writes = self.locals.get(&binding).map_or(&[][..], Vec::as_slice);
        (!self.unknown.contains(&binding)
            && (!self.captured.contains(&binding) || writes.is_empty()))
        .then_some(writes)
    }

    fn declare(&mut self, declaration: &'p Declaration) {
        self.declared.insert(declaration.binding.id);
        self.locals
            .entry(declaration.binding.id)
            .or_default()
            .push(&declaration.initializer);
    }

    /// Why `for_each_*_child` and not the statements alone: a promise handler's block sits inside
    /// an expression.
    fn walk(&mut self, child: visit::Child<'p>) {
        match child {
            visit::Child::Stmt(statement) => {
                match &statement.kind {
                    StmtKind::Declare(declarations)
                    | StmtKind::For {
                        init: Some(ForInit::Declarations(declarations)),
                        ..
                    } => declarations.iter().for_each(|d| self.declare(d)),
                    StmtKind::ForOf {
                        binding, iterable, ..
                    } => {
                        if let Some(function) = self.function {
                            self.arrays.push((function, iterable));
                            self.loops.push((binding.id, iterable.id));
                        }
                    }
                    StmtKind::Switch { cases, .. } => {
                        self.widest_switch = self.widest_switch.max(cases.len());
                    }
                    StmtKind::For { .. }
                    | StmtKind::Block(_)
                    | StmtKind::Eval(_)
                    | StmtKind::Empty
                    | StmtKind::If { .. }
                    | StmtKind::While { .. }
                    | StmtKind::DoWhile { .. }
                    | StmtKind::Break
                    | StmtKind::Continue
                    | StmtKind::Return(_)
                    | StmtKind::Throw(_)
                    | StmtKind::Try { .. } => {}
                }
                visit::for_each_stmt_child(statement, |child| self.walk(child));
            }
            visit::Child::Expr(expression) => {
                self.expression(expression);
                visit::for_each_expr_child(expression, |child| self.walk(child));
            }
            visit::Child::Place(place) => {
                visit::for_each_place_child(place, |child| self.walk(child));
            }
        }
    }

    fn expression(&mut self, expression: &'p Expr) {
        if let Action::Write(place) = action(expression) {
            let added = self
                .appends
                .then(|| expression.write().and_then(|write| write.added()))
                .flatten();
            self.write(place, expression.stored_value().or(added));
        }
        match &expression.kind {
            ExprKind::New {
                target: NewTarget::Ready(shape),
                arguments,
            } => {
                self.ready.insert(*shape);
                self.arguments.insert(expression.id, arguments);
            }
            ExprKind::Call {
                target: CallTarget::Project { .. },
                arguments,
                ..
            }
            | ExprKind::New {
                target: NewTarget::Constructor { .. },
                arguments,
            } => {
                self.arguments.insert(expression.id, arguments);
            }
            ExprKind::Index(crate::IndexRead { array, .. }) => {
                if let Some(function) = self.function {
                    self.arrays.push((function, array));
                }
            }
            ExprKind::Record { fields, .. } => {
                for item in fields {
                    match item {
                        RecordItem::Field(field, value) => {
                            self.fields.entry(*field).or_default().push(value);
                        }
                        RecordItem::Spread { fields, .. } => {
                            for (from, to) in fields {
                                self.copied_fields.entry(*to).or_default().push(*from);
                            }
                        }
                        RecordItem::Presence(..) => {}
                    }
                }
            }
            ExprKind::PromiseThen {
                fulfilled,
                rejected,
                ..
            } => {
                for handler in fulfilled.iter().chain(rejected) {
                    self.captured.extend(handler.captures.iter().copied());
                }
            }
            ExprKind::Get { .. }
            | ExprKind::Await(_)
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
            | ExprKind::Array { .. }
            | ExprKind::Template { .. }
            | ExprKind::Call {
                target: CallTarget::Host(_),
                ..
            }
            | ExprKind::New {
                target:
                    NewTarget::TypedArray(..)
                    | NewTarget::TypedArrayLiteral(..)
                    | NewTarget::NativeArray(..)
                    | NewTarget::JoinTexts
                    | NewTarget::List(..)
                    | NewTarget::ListOf(..)
                    | NewTarget::ListFromNative(..)
                    | NewTarget::ArrayFromNative(..)
                    | NewTarget::ArrayFromNativeNulls
                    | NewTarget::NativeArrayOfNulls
                    | NewTarget::NativeArrayOfElements(..)
                    | NewTarget::NativeArrayOfPositions(..)
                    | NewTarget::NativeArrayOfPresence
                    | NewTarget::Array(..)
                    | NewTarget::Native(..)
                    | NewTarget::ArrayFromNativeElements(..)
                    | NewTarget::BoxedArrayOfElements
                    | NewTarget::ArrayFromBoxedElements(..)
                    | NewTarget::JaggedPositions
                    | NewTarget::JaggedPresence
                    | NewTarget::ArrayFromJagged(..)
                    | NewTarget::Builtin(..)
                    | NewTarget::Map(..),
                ..
            } => {}
        }
    }

    /// A store of `value`, or of something no expression says.
    fn write(&mut self, place: &'p Place, value: Option<&'p Expr>) {
        match place {
            Place::Local(id) => match value {
                Some(value) => self.locals.entry(*id).or_default().push(value),
                None => {
                    self.unknown.insert(*id);
                }
            },
            Place::Module(id) => match value {
                Some(value) => self.modules.entry(*id).or_default().push(value),
                None => {
                    self.unknown_modules.insert(*id);
                }
            },
            Place::Field { target, .. } => {
                if let Some(field) = written_field(target) {
                    match value {
                        Some(value) => self.fields.entry(field).or_default().push(value),
                        None => {
                            self.unknown_fields.insert(field);
                        }
                    }
                }
            }
            // Element values come from `ValueSources`.
            Place::Index { .. } => {}
        }
    }
}

fn written_field(target: &FieldTarget) -> Option<FieldId> {
    match target {
        FieldTarget::Behavior(field) | FieldTarget::Object { field, .. } => Some(*field),
        FieldTarget::Builtin(_)
        | FieldTarget::MapSize(_)
        | FieldTarget::ObjectPresence { .. }
        | FieldTarget::Native(_)
        | FieldTarget::ArrayLength
        | FieldTarget::StringLength => None,
    }
}

/// The nodes an expression reads through `finite_values`.
fn reads(expression: &Expr, nodes: &mut Vec<Node>) {
    match &expression.kind {
        ExprKind::Local(binding) => nodes.push(Node::Binding(*binding)),
        ExprKind::Call {
            target: CallTarget::Project { function, .. },
            ..
        } => nodes.push(Node::Return(*function)),
        ExprKind::Module(binding) => nodes.push(Node::Module(*binding)),
        ExprKind::Get { target, .. } => {
            nodes.extend(written_field(target).map(Node::Field));
        }
        ExprKind::Index(crate::IndexRead { array, .. }) => nodes.push(Node::Elements(array.id)),
        ExprKind::Conditional { yes, no, .. } => {
            reads(yes, nodes);
            reads(no, nodes);
        }
        ExprKind::Logical { left, right, .. } => {
            reads(left, nodes);
            reads(right, nodes);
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
        | ExprKind::This
        | ExprKind::Unary { .. }
        | ExprKind::Binary { .. }
        | ExprKind::Assign { .. }
        | ExprKind::Update { .. }
        | ExprKind::New { .. }
        | ExprKind::Call {
            target: CallTarget::Host(_),
            ..
        }
        | ExprKind::Record { .. }
        | ExprKind::Array { .. }
        | ExprKind::Template { .. } => {}
    }
}

/// Own normal return sources of a synchronous callable. A nested deferred
/// job has its own returns; an absent normal completion contributes undefined.
#[derive(Default)]
pub struct ReturnSources<'p> {
    pub values: Vec<&'p Expr>,
    pub undefined: bool,
}

fn returned<'p>(statement: &'p Stmt, origins: &mut ReturnSources<'p>) {
    match &statement.kind {
        StmtKind::Return(Some(value)) => origins.values.push(value),
        StmtKind::Return(None) => origins.undefined = true,
        StmtKind::Declare(_)
        | StmtKind::For { .. }
        | StmtKind::ForOf { .. }
        | StmtKind::Block(_)
        | StmtKind::Eval(_)
        | StmtKind::Empty
        | StmtKind::If { .. }
        | StmtKind::While { .. }
        | StmtKind::DoWhile { .. }
        | StmtKind::Switch { .. }
        | StmtKind::Break
        | StmtKind::Continue
        | StmtKind::Throw(_)
        | StmtKind::Try { .. } => {}
    }
    for child in visit::child_statements(statement) {
        returned(child, origins);
    }
}

fn synchronous_returns(function: &Function) -> Option<ReturnSources<'_>> {
    if function.is_async || function.kind == CallableKind::Constructor {
        return None;
    }
    let mut result = ReturnSources::default();
    for statement in &function.body.statements {
        returned(statement, &mut result);
    }
    result.undefined |= sequence(&function.body.statements) & NORMAL != 0;
    Some(result)
}

/// The actual direct synchronous callable return sources. View dispatch may
/// select another body, and an async call returns a Promise rather than the
/// value of its own return statement.
pub fn direct_return_sources(program: &Program) -> HashMap<FunctionId, ReturnSources<'_>> {
    direct_return_sources_matching(program, |_| true)
}

/// The same actual normal-return census restricted to carriers a consumer can
/// use. A filter selects work, not a source or a dispatch proof.
pub fn direct_return_sources_matching(
    program: &Program,
    include: impl Fn(&Function) -> bool,
) -> HashMap<FunctionId, ReturnSources<'_>> {
    let dispatched = dispatched_functions(program);
    program
        .functions
        .iter()
        .filter_map(|(id, function)| {
            (include(function) && !dispatched.contains(id)).then_some(())?;
            Some((*id, synchronous_returns(function)?))
        })
        .collect()
}

/// The fields the program's own stores are not every writer of: those the Inspector or the
/// network can replace, and those of ready objects.
fn foreign_fields(program: &Program) -> HashSet<FieldId> {
    let mut foreign: HashSet<FieldId> = program
        .fields
        .iter()
        .filter(|field| field.host_writable())
        .map(|field| field.identity)
        .collect();
    let shapes = program.objects.persistent.iter().map(|object| object.shape);
    for shape in ready_shapes(program, shapes) {
        for field in program.objects.shapes.get(&shape).into_iter().flatten() {
            foreign.insert(field.identity());
        }
    }
    foreign
}

/// `roots` and the layouts of the child objects built with a ready object of one of them.
fn ready_shapes(program: &Program, roots: impl IntoIterator<Item = ShapeId>) -> HashSet<ShapeId> {
    let mut pending: Vec<ShapeId> = roots.into_iter().collect();
    let mut seen = HashSet::default();
    while let Some(shape) = pending.pop() {
        if !seen.insert(shape) {
            continue;
        }
        for field in program.objects.shapes.get(&shape).into_iter().flatten() {
            if let ReadyField::Object(child) = field {
                pending.push(child.shape);
            }
        }
    }
    seen
}

fn ready_literal(kind: ScalarKind, text: &str) -> Option<Literal> {
    match kind {
        ScalarKind::String => Some(Literal::String(text.to_owned())),
        ScalarKind::Number => text.parse().ok().map(Literal::Number),
        ScalarKind::Boolean => text.to_ascii_lowercase().parse().ok().map(Literal::Boolean),
        _ => None,
    }
}

fn initial_literal(initializer: &FieldInitializer) -> Option<Literal> {
    Some(match initializer {
        FieldInitializer::Runtime(_) => return None,
        FieldInitializer::ScalarLiteral(kind, text) => return ready_literal(*kind, text),
        FieldInitializer::LoneSurrogateString(text) => Literal::LoneSurrogateString(text.clone()),
        FieldInitializer::Null => Literal::Null,
        FieldInitializer::Undefined => Literal::Undefined,
    })
}

/// The nodes of fields, module bindings and arrays.
fn stored_origins<'p>(
    program: &'p Program,
    writes: &Writes<'p>,
    sources: &dyn ValueSources<'p>,
    nodes: &mut HashMap<Node, Origins<'p>>,
) {
    let foreign = foreign_fields(program);
    for (field, values) in &writes.fields {
        nodes
            .entry(Node::Field(*field))
            .or_default()
            .values
            .extend(values);
    }
    for field in &writes.absent_fields {
        let origins = nodes.entry(Node::Field(*field)).or_default();
        origins.literals.push(Literal::Undefined);
    }
    for (to, from) in &writes.copied_fields {
        let origins = nodes.entry(Node::Field(*to)).or_default();
        origins.from.extend(from.iter().copied().map(Node::Field));
    }
    for field in &program.fields {
        let origins = nodes.entry(Node::Field(field.identity)).or_default();
        match &field.initializer {
            FieldInitializer::Runtime(value) => origins.values.push(value),
            initializer => match initial_literal(initializer) {
                Some(literal) => origins.literals.push(literal),
                None => {
                    nodes.remove(&Node::Field(field.identity));
                }
            },
        }
    }
    let mut unread = Vec::new();
    for shape in ready_shapes(program, writes.ready.iter().copied()) {
        for field in program.objects.shapes.get(&shape).into_iter().flatten() {
            if let ReadyField::Scalar(scalar) = field {
                match ready_literal(scalar.kind, &scalar.literal) {
                    Some(literal) => nodes
                        .entry(Node::Field(scalar.identity))
                        .or_default()
                        .literals
                        .push(literal),
                    None => unread.push(scalar.identity),
                }
            }
        }
    }
    for field in foreign.iter().chain(&writes.unknown_fields).chain(&unread) {
        nodes.remove(&Node::Field(*field));
    }
    // Why the cell's type and not the stores: the host that replaces a Boolean cell can put
    // only `true` or `false` in it.
    for field in &program.fields {
        let boolean = field.ty.payload == Some(PayloadKind::Scalar(ScalarKind::Boolean));
        if field.host_writable() && boolean && !field.ty.nullable() {
            let origins = Origins {
                literals: vec![Literal::Boolean(true), Literal::Boolean(false)],
                ..Origins::default()
            };
            nodes.insert(Node::Field(field.identity), origins);
        }
    }
    for module in &program.modules {
        let id = module.binding.id;
        if writes.unknown_modules.contains(&id) {
            continue;
        }
        let origins = nodes.entry(Node::Module(id)).or_default();
        origins.values.push(&module.initializer);
        origins
            .values
            .extend(writes.modules.get(&id).into_iter().flatten());
    }
    for &(function, array) in &writes.arrays {
        let Some(elements) = sources.elements(function, array) else {
            continue;
        };
        nodes.insert(
            Node::Elements(array.id),
            Origins {
                values: elements.values,
                undefined: elements.holes,
                lacking: elements.lacking,
                ..Origins::default()
            },
        );
    }
    for &(binding, array) in &writes.loops {
        nodes.insert(
            Node::Binding(binding),
            Origins {
                values: writes.locals.get(&binding).cloned().unwrap_or_default(),
                from: vec![Node::Elements(array)],
                ..Origins::default()
            },
        );
        if writes.local_domain_unknown(binding) {
            nodes.remove(&Node::Binding(binding));
        }
    }
}

fn dispatched_functions(program: &Program) -> HashSet<FunctionId> {
    // A call of a view member runs the implementation of the receiver's class, not this body.
    program
        .objects
        .views
        .values()
        .flat_map(|view| view.members.values())
        .flat_map(|member| match member {
            ViewMember::Method {
                function, present, ..
            } => [Some(*function), *present],
            ViewMember::Field { get, set, .. } => [Some(*get), *set],
        })
        .flatten()
        .collect()
}

fn origins<'p>(
    program: &'p Program,
    writes: &Writes<'p>,
    constructors: bool,
) -> HashMap<Node, Origins<'p>> {
    let index = flow::Index::build(program);
    // Why constructors only with stored values: their arguments matter where they reach a field.
    let open = if constructors {
        crate::call_graph::open_functions_following_new(program)
    } else {
        crate::call_graph::open_functions(program)
    };
    let dispatched = dispatched_functions(program);
    let mut sites: HashMap<FunctionId, Vec<ExprId>> = HashMap::default();
    for site in program
        .functions
        .keys()
        .flat_map(|id| index.calls(*id))
        .chain(index.module_calls())
        .chain(index.initialiser_calls())
        .chain(index.ready_calls())
    {
        sites.entry(site.callee).or_default().push(site.expr);
    }
    let mut nodes = HashMap::default();
    let mut parameters = HashSet::default();
    for (id, function) in &program.functions {
        parameters.extend(function.parameters.iter().map(|p| p.binding));
        if function.is_async || dispatched.contains(id) {
            continue;
        }
        if let Some(result) = synchronous_returns(function) {
            nodes.insert(
                Node::Return(*id),
                Origins {
                    values: result.values,
                    undefined: result.undefined,
                    ..Origins::default()
                },
            );
        }
        // All syntactic call origins count, including dead callers. A missing origin, an open
        // entry or a captured parameter leaves its domain unknown.
        if open.contains(id) {
            continue;
        }
        let Some(calls) = sites.get(id) else {
            continue;
        };
        let called_directly = function.kind == CallableKind::FreeFunction
            || (constructors && function.kind == CallableKind::Constructor);
        // Methods may use the same finite actual arguments only when every indexed
        // entrance is the checked, ordinary fixed-argument call of this exact declaration.
        let methods = matches!(
            function.kind,
            CallableKind::StaticMethod | CallableKind::ObjectMethod
        );
        let required_static = function.kind == CallableKind::StaticMethod
            && function
                .parameters
                .iter()
                .all(|p| matches!(p.initialization, ParameterInit::Required));
        let checked_methods: Option<Vec<&[Expr]>> = if methods
            && function.object_fields.is_none()
            && !calls.is_empty()
            && (required_static || program.checked_direct_calls.covers(function, calls))
        {
            calls
                .iter()
                .map(|site| index.checked_method_arguments(*site, function))
                .collect()
        } else {
            None
        };
        if !called_directly && checked_methods.is_none() {
            continue;
        }
        for (position, parameter) in function.parameters.iter().enumerate() {
            if let ParameterInit::Default(initializer) = &parameter.initialization
                && let Some(checked) = &checked_methods
            {
                let supplied: Vec<_> = checked
                    .iter()
                    .filter_map(|args| args.get(position))
                    .collect();
                nodes.insert(
                    Node::Binding(parameter.binding),
                    Origins {
                        values: writes
                            .locals
                            .get(&parameter.binding)
                            .cloned()
                            .unwrap_or_default(),
                        default: Some(DefaultInputs {
                            omitted: supplied.len() != checked.len(),
                            supplied,
                            initializer,
                        }),
                        ..Origins::default()
                    },
                );
                continue;
            }
            if !matches!(parameter.initialization, ParameterInit::Required) {
                continue;
            }
            let arguments: Option<Vec<&Expr>> = if let Some(checked) = &checked_methods {
                checked
                    .iter()
                    .map(|arguments| arguments.get(position))
                    .collect()
            } else {
                calls
                    .iter()
                    .map(|site| writes.arguments.get(site)?.get(position))
                    .collect()
            };
            if let Some(mut values) = arguments {
                values.extend(writes.locals.get(&parameter.binding).into_iter().flatten());
                nodes.insert(
                    Node::Binding(parameter.binding),
                    Origins {
                        values,
                        ..Origins::default()
                    },
                );
            }
        }
    }
    for (binding, values) in &writes.locals {
        if writes.declared.contains(binding) && !parameters.contains(binding) {
            nodes.insert(
                Node::Binding(*binding),
                Origins {
                    values: values.clone(),
                    ..Origins::default()
                },
            );
        }
    }
    for binding in writes.unknown.iter().chain(&writes.captured) {
        nodes.remove(&Node::Binding(*binding));
    }
    nodes
}

/// Every actual supplied value and ordinary write of a required parameter
/// whose entry has no other origin. The fixed-call authority authenticates
/// the unique actual call nodes; the existing write census accounts for
/// later writes. Defaults, optional and unproved writes have no projection.
pub fn direct_parameter_sources(program: &Program) -> HashMap<BindingId, Vec<&Expr>> {
    let index = flow::Index::build(program);
    let entries = crate::call_graph::fixed_parameter_body_entries(&index);
    let writes = collect(program, false);
    let mut bindings = HashMap::default();
    for (function, calls) in entries {
        let Some(function) = program.functions.get(&function) else {
            continue;
        };
        for (position, parameter) in function.parameters.iter().enumerate() {
            let Some(stores) = writes.parameter_writes(parameter.binding) else {
                continue;
            };
            let Some(mut values) = calls
                .iter()
                .map(|(_, arguments)| arguments.get(position))
                .collect::<Option<Vec<_>>>()
            else {
                continue;
            };
            values.extend_from_slice(stores);
            bindings
                .entry(parameter.binding)
                .and_modify(|previous| *previous = None)
                .or_insert(Some(values));
        }
    }
    bindings
        .into_iter()
        .filter_map(|(binding, values)| Some((binding, values?)))
        .collect()
}

/// Every write of `program`.
fn collect(program: &Program, appends: bool) -> Writes<'_> {
    let mut writes = Writes {
        appends,
        ..Writes::default()
    };
    for value in visit::entry_initializers(program).filter_map(visit::EntryInitializer::expression)
    {
        writes.walk(visit::Child::Expr(value));
    }
    for function in program.functions.values() {
        writes.function = Some(function.id);
        for field in function.object_fields.iter().flatten() {
            match &field.initializer {
                Some(value) => writes.fields.entry(field.identity).or_default().push(value),
                // A field that may hold `undefined` does so until something assigns it.
                None if field.ty.nullable() => {
                    writes.absent_fields.insert(field.identity);
                }
                None => {}
            }
        }
        for value in visit::function_initializers(function) {
            writes.walk(visit::Child::Expr(value));
        }
        for statement in &function.body.statements {
            writes.walk(visit::Child::Stmt(statement));
        }
    }
    writes.function = None;
    writes
}

/// The least sets closed under the writes: every node starts empty and grows, or is dropped as
/// unknown, until nothing changes.
pub(super) fn solve<'p>(program: &'p Program, sources: Option<&dyn ValueSources<'p>>) -> Domains {
    let writes = collect(program, false);
    let mut nodes = origins(program, &writes, sources.is_some());
    let mut domains = Domains::default();
    if let Some(sources) = sources {
        stored_origins(program, &writes, sources, &mut nodes);
        let (not_undefined, not_null) = sources.never_absent();
        domains.not_undefined.clone_from(not_undefined);
        domains.not_null.clone_from(not_null);
    }
    let mut dependents: HashMap<Node, Vec<Node>> = HashMap::default();
    for (&node, origins) in &nodes {
        let mut read = Vec::new();
        origins
            .expressions()
            .chain(origins.lacking.iter().copied())
            .for_each(|value| reads(value, &mut read));
        read.extend(origins.from.iter().copied());
        for source in read {
            dependents.entry(source).or_default().push(node);
        }
        let mut start = origins.literals.clone();
        if origins.undefined {
            start.push(Literal::Undefined);
        }
        domains.set(node, Some(start));
    }
    // Why the widest switch: a set that a `switch` covers holds no more values than it has
    // cases, so a lower bound would refuse an exhaustive switch over a large union.
    let limit = SMALL_SET.max(writes.widest_switch);
    let mut pending: Vec<Node> = nodes.keys().copied().collect();
    while let Some(node) = pending.pop() {
        let Some(mut set) = domains.get(node).cloned() else {
            continue;
        };
        let before = set.len();
        let mut found = Vec::new();
        let mut known = nodes[&node]
            .values
            .iter()
            .all(|value| finite_values(value, &mut found, &domains).is_some());
        if let Some(inputs) = &nodes[&node].default {
            known &= inputs.values(&domains, &mut found).is_some();
        }
        let mut lacking = Vec::new();
        known &= nodes[&node]
            .lacking
            .iter()
            .all(|value| finite_values(value, &mut lacking, &domains).is_some());
        if lacking
            .iter()
            .any(|value| matches!(value, Literal::Undefined))
        {
            found.push(Literal::Undefined);
        }
        for source in &nodes[&node].from {
            match domains.get(*source) {
                Some(values) => found.extend(values.iter().cloned()),
                None => known = false,
            }
        }
        let known = known && add(&mut set, found, limit);
        let changed = !known || set.len() != before;
        domains.set(node, known.then_some(set));
        if changed {
            pending.extend(dependents.get(&node).into_iter().flatten().copied());
        }
    }
    domains.bindings.retain(|_, values| !values.is_empty());
    domains.returns.retain(|_, values| !values.is_empty());
    domains.fields.retain(|_, values| !values.is_empty());
    domains.modules.retain(|_, values| !values.is_empty());
    domains.elements.retain(|_, values| !values.is_empty());
    domains
}

/// Adds the values a `switch` can compare, or answers that the set is no longer known.
fn add(set: &mut Vec<Literal>, found: Vec<Literal>, limit: usize) -> bool {
    let mut held: HashSet<LiteralKey<'_>> = set.iter().filter_map(LiteralKey::of).collect();
    let mut fresh = Vec::new();
    for value in &found {
        let Some(key) = LiteralKey::of(value).filter(|_| !literal_equals_nothing(value)) else {
            return false;
        };
        if held.insert(key) {
            fresh.push(value.clone());
        }
    }
    set.extend(fresh);
    set.len() <= limit
}
