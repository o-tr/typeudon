//! The places an array of Numbers may be held, grouped so that one decision serves them all.
//!
//! An array object sits in many places at once, and a store through one is seen by a read through
//! another, so the places that may hold the same object form a family (a union-find over the
//! locations of `array_layout::flow`, with the parameters of the functions every call of which is
//! a direct call added). A use the model has no name for poisons the family: anything the array
//! could be handed to while the model is blind to it may keep or change it. The model is closed
//! because every expression is visited with the use it makes of its value, and the default use is
//! the poisoning one; the uses that do not poison are the ones listed in `value` and `other`.
use crate::call_graph;
use crate::escape::components::LayoutComponents;
use crate::hir::{
    visit::{self, Visit},
    *,
};
use crate::host_effects::host_effect;
use crate::integer_range::Range;
use crate::integer_ranges::element_cells::{CELLS, Slot};
use crate::integer_ranges::elements::typed_limits;
use typeudon_hir::definitions::Definitions;
use typeudon_hir::{HashMap, HashSet, diagnostics::Diagnostics};

/// The length an array allocation writes, where it is a literal.
fn literal_length(length: &Expr) -> Option<u32> {
    let range = crate::integer_ranges::literal_range(length)?;
    u32::try_from(range.min)
        .ok()
        .filter(|_| range.min == range.max)
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Node {
    Binding(BindingId),
    /// An ordinary array field of the behaviour, reached as `this.field`.
    Field(FieldId),
    Return(FunctionId),
    /// An allocation, or an expression that may evaluate to one of several arrays.
    Expr(ExprId),
    /// Every array that is an element of an array of arrays. Why one node for all of them and not
    /// one per container: the rows a container holds are found by reading it, wherever the
    /// container was passed, and one family for every row is sound where the containers are
    /// many, at the price of a range wide enough for all of them.
    Rows,
}

/// What an expression does with its value: the places it is stored in, and whether the use is one
/// the model has no name for.
#[derive(Clone, Copy)]
struct Sinks<'a> {
    flows: &'a [Node],
    poison: bool,
}
/// A use that neither keeps nor changes the array: a read, a length, a comparison, a discarded
/// value.
const USE: Sinks<'static> = Sinks {
    flows: &[],
    poison: false,
};
const OTHER: Sinks<'static> = Sinks {
    flows: &[],
    poison: true,
};

/// The qualifying shape of the model: families nothing poisoned, each with an allocation.
#[derive(Default)]
pub(crate) struct Families {
    /// By family: the least escape component of any of its locations, which names it independent
    /// of the order the walk met them in. A family is the join of components and the copies and
    /// comparisons recorded between them, so no two families share a component.
    pub(crate) keys: Vec<u32>,
    /// The value expression of every element store of each family.
    pub(crate) stores: Vec<Vec<ExprId>>,
    /// The branches of an `if` that enclose a stored value, by the value.
    pub(crate) guards: HashMap<ExprId, Vec<StmtId>>,
    pub(crate) operands: HashMap<ExprId, usize>,
    pub(crate) bindings: HashMap<BindingId, usize>,
    pub(crate) fields: HashMap<FieldId, usize>,
    pub(crate) returns: HashMap<FunctionId, usize>,
    pub(crate) allocations: HashMap<ExprId, usize>,
    /// By family: the element type's range where it holds the elements of an integer typed
    /// array, which every element is in whatever is stored.
    pub(crate) typed: Vec<Option<Range>>,
    /// By family: whether it holds typed arrays of unlike element types, which no one range
    /// describes.
    pub(crate) mixed: Vec<bool>,
    /// By family: whether it holds bigints, whose elements are bounded by the safe integers and
    /// never by Int32, and which no hole may be in.
    pub(crate) bigints: Vec<bool>,
    /// By family: whether an allocation of it is a `new Array(length)` with no `fill`, whose
    /// elements are holes until they are stored.
    pub(crate) holey: Vec<bool>,
    /// By family: the number of elements every array of it has at least at any time, which its
    /// allocations (array literals) give it and nothing shrinks; `0` when one of them is no
    /// literal or a `pop`, `shift` or `splice` reaches the family.
    pub(crate) prefix: Vec<u32>,
    /// By family: what `prefix` is for the allocations that are array literals alone, and the
    /// length arguments of the allocations `new Array(length).fill(value)`, whose least values
    /// the solve gives (`resolve_prefixes`). A filled array holds an element at every position
    /// below its length, which nothing but the shrinking calls (they set the literal prefix to 0)
    /// takes away; a store by position past the length only adds elements.
    pub(crate) literal_prefix: Vec<u32>,
    /// By family: whether a call that shortens, reorders or copies a part reaches it. Why a family
    /// without such a call never gets shorter: setting the length refuses the family.
    pub(crate) shrinks: Vec<bool>,
    /// By family: the families of the source arrays `map` appends holes for. Why not a store: a
    /// hole carries no value, but the result has one wherever the source has one.
    pub(crate) hole_sources: Vec<Vec<usize>>,
    pub(crate) fill_lengths: Vec<Vec<ExprId>>,
    /// By family: the array operand of every store of an element by position, which can leave a
    /// hole below the length (setting the length is no model use: it refuses the family). A
    /// family with no such store and no `new Array(length)` is only ever appended to, so it holds
    /// an element at every position below its length.
    pub(crate) positional: Vec<Vec<ExprId>>,
    /// By the value expression of a store: the family of the array it reads an element of.
    pub(crate) sources: HashMap<ExprId, usize>,
    /// The value expressions of stores that read an element of an array parameter.
    pub(crate) parameter_reads: HashSet<ExprId>,
    /// The value expressions of stores that are a local no single element read initialised (a
    /// reassigned local, or one with another initializer), whose absence nothing here traces.
    pub(crate) untraced: HashSet<ExprId>,
    /// By stored value that is a local no single element read initialised: the local.
    pub(crate) stored_locals: HashMap<ExprId, BindingId>,
    /// By local a `let` or `const` statement declares: the expression of every value written to
    /// it, its initializer and each assignment or update.
    pub(crate) local_writes: HashMap<BindingId, Vec<ExprId>>,
    /// By element read: the family of the array it reads, and whether that array is a parameter.
    pub(crate) reads: HashMap<ExprId, (Option<usize>, bool)>,
    /// By family: whether it holds the rows of arrays of arrays. The containers have no family
    /// of their own: they take the backing of their rows with them (`containers`).
    pub(crate) rows: Vec<bool>,
    /// The places and allocations that hold arrays of arrays of Numbers. They have no family: the
    /// rows they hold do, and the container takes the Int32 backing of its rows with them.
    pub(crate) containers: Containers,
    /// The most elements each read-only array parameter holds, which bounds a `for...of` count.
    pub(crate) caps: HashMap<BindingId, u32>,
    /// For `--why`, filled only while the collector is on: the span of each allocation and of
    /// each stored value, so that a range failure found later can name them.
    pub(crate) allocation_origins: HashMap<ExprId, Origin>,
    pub(crate) store_origins: HashMap<ExprId, Origin>,
    /// The writes that combine the old element (`a[i]++`, `a[i] |= 1`) and are stores, by the
    /// write expression.
    /// Why they are kept apart: the value of the expression is not what the store leaves in the
    /// element: a postfix update's range is the old element's, see `postfix`.
    pub(crate) updates: HashSet<ExprId>,
    /// The updates among them whose own value is the old element (`a[i]++`, `a[i]--`), with the
    /// operator that makes the stored one of it: the others evaluate to the element they store.
    pub(crate) postfix: HashMap<ExprId, BinaryOperator>,
    /// The values that are more than one store: an update used as another store's value.
    pub(crate) shared_stores: HashSet<ExprId>,
    /// By family: how many cells it is split into (`element_cells`), `0` for one that is not.
    pub(crate) cells: Vec<u32>,
    /// Whether every later write is tracked and no operation moves an initial
    /// value to a different index. This does not require a constant length.
    pub(crate) stationary: Vec<bool>,
    /// By stored value: where the store writes. A store without one keeps its family whole.
    pub(crate) slots: HashMap<ExprId, Slot>,
}

#[derive(Default)]
pub(crate) struct Containers {
    pub(crate) bindings: HashSet<BindingId>,
    pub(crate) fields: HashSet<FieldId>,
    pub(crate) returns: HashSet<FunctionId>,
    pub(crate) allocations: HashSet<ExprId>,
}

impl Families {
    /// Sets the prefix of each family to what every allocation of it has: the elements of an array
    /// literal, and at least the least length of a `new Array(length).fill(value)`, which the
    /// solve (made without assumptions) ranges, so a constant expression counts like a literal.
    pub(crate) fn resolve_prefixes(&mut self, solved: &crate::integer_ranges::Analysis) {
        for (prefix, (literal, fills)) in self
            .prefix
            .iter_mut()
            .zip(self.literal_prefix.iter().zip(&self.fill_lengths))
        {
            *prefix = fills
                .iter()
                .map(|length| {
                    solved
                        .get(*length)
                        .filter(|range| range.min >= 0)
                        .map_or(0, |range| u32::try_from(range.min).unwrap_or(u32::MAX))
                })
                .fold(*literal, u32::min);
        }
    }
    /// Whether the hole appends of a `map` can leave a hole in `family`: a source with a hole, or one
    /// that may shrink before its visit, is the only way one is made.
    fn holes_from_sources(
        &self,
        family: usize,
        sparse: &dyn Fn(usize) -> bool,
        seen: &mut Vec<usize>,
    ) -> bool {
        if seen.contains(&family) {
            return false;
        }
        seen.push(family);
        self.hole_sources
            .get(family)
            .into_iter()
            .flatten()
            .any(|source| {
                sparse(*source)
                    || self.shrinks.get(*source).copied().unwrap_or(false)
                    || self.holes_from_sources(*source, sparse, seen)
            })
    }
    /// The range a stored element read has when it is defined, where that is no hole's value: a
    /// store into, or from, an array with holes may be `undefined`, which stays a store the model
    /// cannot range.
    pub(crate) fn defined(
        &self,
        family: usize,
        store: ExprId,
        ranges: &crate::integer_ranges::Analysis,
    ) -> Option<crate::integer_range::Range> {
        self.defined_from(family, store, ranges, Some(family))
    }
    /// `defined` for one cell of a split family. Why a read of the family itself counts here: the
    /// copy takes a value from one position to another.
    pub(in crate::integer_ranges) fn defined_in_cell(
        &self,
        family: usize,
        store: ExprId,
        ranges: &crate::integer_ranges::Analysis,
    ) -> Option<crate::integer_range::Range> {
        self.defined_from(family, store, ranges, None)
    }
    /// `held` is the family whose elements a copy adds nothing to.
    fn defined_from(
        &self,
        family: usize,
        store: ExprId,
        ranges: &crate::integer_ranges::Analysis,
        held: Option<usize>,
    ) -> Option<crate::integer_range::Range> {
        // Why a positional store counts unless the solve shows it inside the length: a store past
        // the end leaves a hole below it, which reads `undefined` (`a = [0]; a[2] = 1; a[1]`).
        let own_sparse = |family: usize| {
            self.holey.get(family).copied().unwrap_or(false)
                || self.positional.get(family).is_some_and(|stores| {
                    stores
                        .iter()
                        .any(|array| !ranges.stored_inside_prefix(*array))
                })
        };
        let sparse = |family: usize| {
            own_sparse(family) || self.holes_from_sources(family, &own_sparse, &mut Vec::new())
        };
        let holey_target = self.holey.get(family).copied().unwrap_or(false)
            || self.holes_from_sources(family, &own_sparse, &mut Vec::new());
        let big = self.bigints.get(family).copied().unwrap_or(false);
        if self.untraced.contains(&store) && !holey_target {
            return match big {
                true => ranges.bigint(store),
                false => ranges.get(store),
            }
            .or_else(|| self.written_range(family, held, store, ranges, sparse));
        }
        if holey_target
            || self.parameter_reads.contains(&store)
            || self
                .sources
                .get(&store)
                .is_some_and(|source| sparse(*source))
        {
            return None;
        }
        match big {
            true => ranges.bigint_when_defined(store),
            false => ranges.value_when_defined(store),
        }
    }
}

impl Families {
    /// The range a stored local has wherever it is defined, from the values written to it: each
    /// has a range of its own, or is an element read of an array that has no hole, which holds
    /// what that array's family holds. Why a read of the family `held` adds nothing: the element
    /// is one the family already holds, so a copy cannot widen it, and counting the assumption
    /// itself would keep a range at the width it was assumed to have.
    fn written_range(
        &self,
        family: usize,
        held: Option<usize>,
        store: ExprId,
        ranges: &crate::integer_ranges::Analysis,
        sparse: impl Fn(usize) -> bool,
    ) -> Option<crate::integer_range::Range> {
        let big = self.bigints.get(family).copied().unwrap_or(false);
        let get = |id: ExprId| match big {
            true => ranges.bigint(id),
            false => ranges.get(id),
        };
        let when_defined = |id: ExprId| match big {
            true => ranges.bigint_when_defined(id),
            false => ranges.value_when_defined(id),
        };
        let writes = self
            .stored_locals
            .get(&store)
            .and_then(|local| self.local_writes.get(local))?;
        let mut joined: Option<crate::integer_range::Range> = None;
        for write in writes {
            let range = if let Some(range) = get(*write) {
                range
            } else {
                let (read, parameter) = self.reads.get(write)?;
                let read = read.filter(|read| !parameter && !sparse(*read))?;
                if Some(read) == held {
                    continue;
                }
                when_defined(*write)?
            };
            joined = Some(match joined {
                Some(joined) => joined.typed_join(range)?,
                None => range,
            });
        }
        joined
    }
}

pub(crate) fn number_array(ty: ValueType) -> bool {
    ty == ValueType::array(ArrayElementKind::Scalar(ScalarKind::Number))
}

/// An array of bigints, whose elements a family that qualifies holds as Int64.
pub(crate) fn bigint_array(ty: ValueType) -> bool {
    ty == ValueType::array(ArrayElementKind::Scalar(ScalarKind::BigInt))
}

/// The element type's range of an integer typed array.
fn typed_range(kind: TypedArrayKind) -> Option<Range> {
    let (min, max) = typed_limits(kind)?;
    Range::new(min.into(), max.into())
}

/// An array whose elements the model follows: Numbers, bigints, or those of an integer typed
/// array, which stay in the element type's range whatever is stored.
pub(super) fn tracked_array(ty: ValueType) -> bool {
    number_array(ty)
        || bigint_array(ty)
        || matches!(
            ty.payload,
            Some(PayloadKind::TypedArray(kind)) if typed_limits(kind).is_some()
        )
}

/// An array of arrays of Numbers, whose rows the model follows through every place that holds
/// the container.
fn row_container(ty: ValueType) -> bool {
    matches!(
        ty.payload,
        Some(PayloadKind::Array(ArrayElementKind::Array(rows)))
            if rows.element() == ArrayElementKind::Scalar(ScalarKind::Number)
    )
}

/// What an array expression the model names holds.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Held {
    Numbers,
    Rows,
}

/// The bindings declared as an array of Numbers, or of arrays of Numbers, wherever the program
/// binds one.
#[derive(Default)]
struct Declared(HashSet<BindingId>, HashSet<BindingId>);
impl Declared {
    fn binding(&mut self, binding: &Binding) {
        if tracked_array(binding.declared) {
            self.0.insert(binding.id);
        } else if row_container(binding.declared) {
            self.0.insert(binding.id);
            self.1.insert(binding.id);
        }
    }
    fn block(&mut self, block: &Block) {
        block
            .bindings
            .iter()
            .for_each(|binding| self.binding(binding));
    }
}
impl Visit for Declared {
    fn stmt(&mut self, stmt: &Stmt) {
        match &stmt.kind {
            StmtKind::Block(block) => self.block(block),
            StmtKind::Try {
                body,
                catch,
                finalizer,
                ..
            } => std::iter::once(body)
                .chain(catch)
                .chain(finalizer)
                .for_each(|block| self.block(block)),
            StmtKind::Declare(declarations)
            | StmtKind::For {
                init: Some(ForInit::Declarations(declarations)),
                ..
            } => declarations
                .iter()
                .for_each(|declaration| self.binding(&declaration.binding)),
            StmtKind::ForOf { binding, .. } => self.binding(binding),
            _ => {}
        }
        visit::walk_stmt(self, stmt);
    }
    fn expr(&mut self, expr: &Expr) {
        if let ExprKind::PromiseThen {
            fulfilled,
            rejected,
            ..
        } = &expr.kind
        {
            for handler in [fulfilled, rejected].into_iter().flatten() {
                handler
                    .parameters
                    .iter()
                    .for_each(|binding| self.binding(binding));
                if let PromiseHandlerBody::Block(block) = &handler.body {
                    self.block(block);
                }
            }
        }
        visit::walk_expr(self, expr);
    }
}

/// A use that poisoned a family: where, and what the expression there is.
#[derive(Clone, Default)]
struct Cause {
    origin: Origin,
    what: String,
}

/// The union-find over the locations, built once the walk is over: the components and the
/// recorded pairs joined, and what poisoned each root.
#[derive(Default)]
struct Roots {
    closed: bool,
    parent: Vec<usize>,
    poisoned: Vec<bool>,
    /// For `--why`: what poisoned each root first.
    causes: Vec<Option<Cause>>,
}

impl Roots {
    fn new(nodes: usize) -> Self {
        Self {
            closed: true,
            parent: (0..nodes).collect(),
            poisoned: vec![false; nodes],
            causes: vec![None; nodes],
        }
    }
    /// Adds the locations created after the roots were built.
    fn grow(&mut self, nodes: usize) {
        for node in self.parent.len()..nodes {
            self.parent.push(node);
            self.poisoned.push(false);
            self.causes.push(None);
        }
    }
    fn find(&mut self, mut node: usize) -> usize {
        while self.parent[node] != node {
            self.parent[node] = self.parent[self.parent[node]];
            node = self.parent[node];
        }
        node
    }
    fn join(&mut self, left: usize, right: usize) {
        let (left, right) = (self.find(left), self.find(right));
        if left != right {
            self.parent[right] = left;
        }
    }
    fn poison(&mut self, node: usize, cause: Option<Cause>) {
        let root = self.find(node);
        if !self.poisoned[root] {
            self.causes[root] = cause;
        }
        self.poisoned[root] = true;
    }
}

struct Collect<'p> {
    program: &'p Program,
    components: LayoutComponents,
    nodes: Vec<Node>,
    diagnostics: &'p Diagnostics,
    arrays: HashSet<BindingId>,
    /// Of the places in `arrays`, `fields` and `returning`, those that hold arrays of arrays.
    containers: HashSet<BindingId>,
    container_fields: HashSet<FieldId>,
    container_returns: HashSet<FunctionId>,
    /// The nodes of the arrays of arrays, which are no family: their rows are.
    container_nodes: HashSet<usize>,
    /// The roots of the unions that hold arrays of arrays, known once the walk is over.
    container_roots: HashSet<usize>,
    /// The array fields the model names: ordinary ones, which no Inspector, sync or other
    /// behaviour reaches by name.
    fields: HashSet<FieldId>,
    /// Of the places in `fields`, the array fields of objects. Why their families are no backing
    /// decision: the field keeps the type its shape declares, so the family only has a range.
    object_fields: HashSet<FieldId>,
    returning: HashSet<FunctionId>,
    index: HashMap<Node, usize>,
    /// The locations the walk joins that no escape component carries: a copy of elements into
    /// another array (a slice, a spread, a destructuring), a reference comparison. Why pairs and
    /// not a union-find kept up to date: a family is only read once the walk is over, and
    /// `Roots` closes the pairs and the components together then.
    joins: Vec<(usize, usize)>,
    /// The poisonings of the walk in order, with for `--why` what blamed each; the cause is
    /// filled only while the collector is on.
    poison_log: Vec<(usize, Option<Cause>)>,
    roots: Roots,
    at: Cause,
    /// The expressions entered whose span still encloses the one being visited.
    enclosing: Vec<Cause>,
    allocation_origins: HashMap<usize, Origin>,
    store_origins: HashMap<ExprId, Origin>,
    updates: HashSet<ExprId>,
    postfix: HashMap<ExprId, BinaryOperator>,
    allocations: HashSet<usize>,
    /// The allocations of integer typed arrays, which fix the element type of their family.
    typed_allocations: HashMap<usize, Range>,
    /// The allocations of arrays of bigints, which fix the element kind of their family.
    bigint_allocations: HashSet<usize>,
    /// The allocations that have holes: `new Array(length)` where no `fill` follows at once.
    holey_allocations: HashSet<usize>,
    slots: HashMap<ExprId, Slot>,
    stored: HashSet<ExprId>,
    /// The values more than one store is recorded under, whose one slot names neither.
    shared_stores: HashSet<ExprId>,
    /// By allocation node: the length it writes, where that is a literal.
    sizes: HashMap<usize, u32>,
    /// The call nodes that move elements to other positions.
    rearranged: HashSet<usize>,
    /// The occurrences of an array that is stored into by position.
    positional_nodes: Vec<(usize, ExprId)>,
    /// The number of elements of each array literal allocation, by node.
    literal_lengths: HashMap<usize, usize>,
    /// The length argument of each `new Array(length).fill(value)` allocation, by node.
    fill_lengths: HashMap<usize, ExprId>,
    /// The arrays that a call shortens or copies by a part: the result of `pop`, `shift`, `splice`,
    /// `slice`, `copy` and `concat` is joined with the family of its receiver.
    shrunk_nodes: HashSet<usize>,
    /// The `(result, source)` nodes of the hole appends a `map` loop makes.
    hole_pushes: Vec<(usize, usize)>,
    /// The `new` expressions that are the receiver of a `fill`.
    filled: HashSet<ExprId>,
    occurrences: HashMap<ExprId, usize>,
    stores: Vec<(usize, ExprId)>,
    /// The branches of an `if` the walk is inside, and those that enclose each stored value.
    guards: Vec<StmtId>,
    store_guards: HashMap<ExprId, Vec<StmtId>>,
    /// The function whose `return` hands an array to its callers, while a body that returns one is
    /// walked.
    returns: Option<FunctionId>,
    asynchronous: bool,
}

/// The field an expression reads or writes through the behaviour itself.
fn own_field(target: &FieldTarget, receiver: Option<&Expr>) -> Option<FieldId> {
    match (target, receiver) {
        (FieldTarget::Behavior(field), None) => Some(*field),
        (FieldTarget::Behavior(field), Some(receiver))
            if matches!(receiver.kind, ExprKind::This) =>
        {
            Some(*field)
        }
        // A field of a constructed object belongs to every object of its class, so one family
        // serves all of them whichever object the receiver names.
        (FieldTarget::Object { field, .. }, _) => Some(*field),
        _ => None,
    }
}

impl Collect<'_> {
    fn poison_field(&mut self, id: FieldId) {
        if self.fields.contains(&id) {
            let node = self.node(Node::Field(id));
            self.poison(node);
        }
    }
    fn node(&mut self, node: Node) -> usize {
        let next = self.nodes.len();
        let index = *self.index.entry(node).or_insert(next);
        if index == next {
            self.nodes.push(node);
        }
        index
    }
    fn find(&mut self, node: usize) -> usize {
        self.roots.grow(self.nodes.len());
        self.roots.find(node)
    }
    /// The escape component a location belongs to, open ones included: a family is a set of
    /// locations that may name one array, which is what a component is. The pool of the rows of
    /// Number arrays stands for the `Rows` node. What the components do not carry is a copy of
    /// elements into another array (a slice, a spread, a destructuring), which `union` still joins.
    fn component(&self, node: usize) -> Option<u32> {
        let component = match self.nodes[node] {
            Node::Binding(id) => self.components.bindings.get(&id),
            Node::Field(id) => self.components.fields.get(&id),
            Node::Return(id) => self.components.returns.get(&id),
            Node::Expr(id) => self.components.expressions.get(&id),
            Node::Rows => self
                .components
                .elements
                .get(&ArrayElementKind::Scalar(ScalarKind::Number)),
        }?;
        Some(*component)
    }
    fn union(&mut self, left: usize, right: usize) {
        if let Some(component) = self.component(left)
            && self.component(right) == Some(component)
        {
            return;
        }
        self.joins.push((left, right));
    }
    /// Closes the components and the recorded pairs into the roots, and applies the poisonings of
    /// the walk to them. What follows poisons the roots directly.
    fn close(&mut self) {
        let mut roots = Roots::new(self.nodes.len());
        let mut anchors: HashMap<u32, usize> = HashMap::default();
        for node in 0..self.nodes.len() {
            if let Some(component) = self.component(node) {
                let anchor = *anchors.entry(component).or_insert(node);
                roots.join(anchor, node);
            }
        }
        for (left, right) in std::mem::take(&mut self.joins) {
            roots.join(left, right);
        }
        for (node, cause) in std::mem::take(&mut self.poison_log) {
            roots.poison(node, cause);
        }
        self.roots = roots;
    }
    fn sized(&mut self, node: usize, length: Option<u32>) {
        if let Some(length) = length {
            self.sizes.insert(node, length);
        }
    }
    /// The cells of each family: the longest array of one whose every allocation writes a length
    /// of at most `CELLS`, whose every store names where it writes and whose elements stay put.
    /// Rows, bigint arrays and typed arrays are never split.
    fn split(
        &mut self,
        families: &Families,
        allocated: &HashSet<usize>,
        of_root: &mut HashMap<usize, usize>,
    ) -> (Vec<u32>, Vec<bool>) {
        let count = of_root.len();
        let mut cells = vec![0; count];
        let mut whole: Vec<bool> = (0..count)
            // Why not typed arrays: telling their cells apart loses the range that bounds a
            // cursor or a counter, which then steps in Double.
            .map(|id| families.rows[id] || families.typed[id].is_some() || families.bigints[id])
            .collect();
        let mut large = vec![false; count];
        for node in self.allocations.clone() {
            if let Some(id) = self.family(allocated, of_root, node) {
                match self.sizes.get(&node) {
                    Some(length) if *length <= CELLS => cells[id] = cells[id].max(*length),
                    _ => large[id] = true,
                }
            }
        }
        for node in std::mem::take(&mut self.rearranged) {
            if let Some(id) = self.family(allocated, of_root, node) {
                whole[id] = true;
            }
        }
        for (stores, whole) in families.stores.iter().zip(&mut whole) {
            *whole |= stores.iter().any(|store| {
                !self.slots.contains_key(store) || families.shared_stores.contains(store)
            });
        }
        for (id, count) in cells.iter_mut().enumerate() {
            if whole[id] || large[id] {
                *count = 0;
            }
        }
        (cells, whole.into_iter().map(|blocked| !blocked).collect())
    }
    /// A fill at allocation cannot overwrite an already counted position.
    /// Filling an existing receiver, including an alias, can.
    fn fill_slot(&self, receiver: &Expr) -> Slot {
        if self
            .index
            .get(&Node::Expr(receiver.id))
            .is_some_and(|id| self.allocations.contains(id))
        {
            Slot::Initial
        } else {
            Slot::All
        }
    }

    fn store(&mut self, node: usize, value: &Expr) {
        let value_id = value.id;
        if self.diagnostics.missed.enabled() {
            self.store_origins.insert(value_id, value.origin);
        }
        let value = value_id;
        // An update used as a stored value (`b[1] = ++a[0]`) is two stores under one id.
        if !self.stored.insert(value) {
            self.shared_stores.insert(value);
        }
        self.stores.push((node, value));
        if !self.guards.is_empty() {
            self.store_guards.insert(value, self.guards.clone());
        }
    }
    /// A write to an element of `array`. A plain `=` stores its value. A write that combines the
    /// old element stores what the expression computes, so the expression stands for the store and
    /// `updates` marks it: its own value may be the old element (`postfix`).
    fn element_write(&mut self, expr: &Expr, array: &Expr, index: &Expr) {
        let write = expr.write();
        let rows = self.held(array) == Some(Held::Rows);
        let plain = write.as_ref().and_then(|write| write.stored);
        let combined = write.as_ref().and_then(|write| {
            let (operator, _) = write.combined()?;
            Some((operator, write.yields_old))
        });
        // Why not a row by a combining write: the model follows a row only through its value.
        if plain.is_some() || (combined.is_some() && !rows) {
            self.value(array, USE);
            if let Some(node) = self.occurrences.get(&array.id).copied() {
                self.positional_nodes.push((node, array.id));
                if !rows {
                    let stored = plain.unwrap_or(expr);
                    if let Some((operator, yields_old)) = combined
                        && plain.is_none()
                    {
                        self.updates.insert(expr.id);
                        if yields_old {
                            self.postfix.insert(expr.id, operator);
                        }
                    }
                    self.slots.insert(stored.id, Slot::Index(index.id));
                    self.store(node, stored);
                }
            }
        } else {
            self.value(array, OTHER);
        }
        self.value(index, OTHER);
        if let ExprKind::Assign { value, .. } = &expr.kind {
            if rows && plain.is_some() {
                self.value(value, Self::row_sinks());
            } else {
                self.value(value, OTHER);
            }
        }
    }
    fn poison(&mut self, node: usize) {
        let cause = self.diagnostics.missed.enabled().then(|| self.at.clone());
        if self.roots.closed {
            self.roots.grow(self.nodes.len());
            self.roots.poison(node, cause);
        } else {
            self.poison_log.push((node, cause));
        }
    }
    /// Names a cause with no position of its own for the poisoning that follows.
    fn explain(&mut self, what: &str) {
        if self.diagnostics.missed.enabled() {
            self.at = Cause {
                origin: Origin::default(),
                what: what.to_owned(),
            };
        }
    }
    /// Poisons because the array is held in an async frame, which survives a suspension.
    fn poison_async(&mut self, node: usize) {
        self.at = Cause {
            origin: Origin::default(),
            what: "it is held in an async function, whose frame survives a suspension".to_owned(),
        };
        self.poison(node);
    }
    /// Blames `expr`'s walk, and returns the blame to restore when it ends: a poisoning after a
    /// child was walked is still the use of the expression that walked it, not of the child.
    fn enter(&mut self, expr: &Expr) -> Option<Cause> {
        if !self.diagnostics.missed.enabled() {
            return None;
        }
        let before = self.at.clone();
        self.blame(expr);
        Some(before)
    }
    fn leave(&mut self, at: Option<Cause>) {
        if let Some(at) = at {
            self.at = at;
        }
    }
    /// Notes the expression whose use the next poisoning is blamed on: the expression that
    /// encloses the array's own expression, which is the one that does something with it.
    fn blame(&mut self, expr: &Expr) {
        if !self.diagnostics.missed.enabled() {
            return;
        }
        let o = expr.origin;
        while self
            .enclosing
            .last()
            .is_some_and(|top| !(top.origin.start <= o.start && o.end <= top.origin.end))
        {
            self.enclosing.pop();
        }
        let this = Cause {
            origin: o,
            what: crate::hir::missed::variant_name(&expr.kind),
        };
        self.at = self
            .enclosing
            .last()
            .cloned()
            .unwrap_or_else(|| this.clone());
        self.enclosing.push(this);
    }
    fn poison_binding(&mut self, id: BindingId) {
        if self.arrays.contains(&id) {
            let node = self.node(Node::Binding(id));
            self.poison(node);
        }
    }
    fn flow(&mut self, node: usize, sinks: Sinks<'_>) {
        for flow in sinks.flows {
            let flow = self.node(*flow);
            self.union(node, flow);
        }
        if sinks.poison {
            self.poison(node);
        }
    }
    /// The value is not an array the model names, so a place it is stored in could hold an array
    /// the model never sees allocated.
    fn refuse(&mut self, sinks: Sinks<'_>) {
        for flow in sinks.flows {
            let flow = self.node(*flow);
            self.poison(flow);
        }
    }
    fn occur(&mut self, expr: &Expr, node: usize) {
        self.occurrences.insert(expr.id, node);
    }
    /// Whether the expression evaluates to an array of Numbers, or an array of such arrays, that
    /// the model names, and which.
    fn held(&self, expr: &Expr) -> Option<Held> {
        let kind = |rows: bool| if rows { Held::Rows } else { Held::Numbers };
        match &expr.kind {
            ExprKind::Local(id) | ExprKind::Module(id) => self
                .arrays
                .contains(id)
                .then(|| kind(self.containers.contains(id))),
            ExprKind::Index(typeudon_hir::IndexRead { array, .. }) => {
                (self.held(array) == Some(Held::Rows)).then_some(Held::Numbers)
            }
            ExprKind::Get { target, receiver } => own_field(target, receiver.as_deref())
                .filter(|id| self.fields.contains(id))
                .map(|id| kind(self.container_fields.contains(&id))),
            ExprKind::Array {
                element: ArrayElementKind::Scalar(ScalarKind::Number | ScalarKind::BigInt),
                ..
            }
            | ExprKind::New {
                target:
                    NewTarget::Array(ArrayElementKind::Scalar(ScalarKind::Number | ScalarKind::BigInt)),
                ..
            } => Some(Held::Numbers),
            ExprKind::New {
                target: NewTarget::TypedArray(kind) | NewTarget::TypedArrayLiteral(kind),
                ..
            } if typed_limits(*kind).is_some() => Some(Held::Numbers),
            ExprKind::Array {
                element: ArrayElementKind::Array(rows),
                ..
            }
            | ExprKind::New {
                target: NewTarget::Array(ArrayElementKind::Array(rows)),
                ..
            } if rows.element() == ArrayElementKind::Scalar(ScalarKind::Number) => Some(Held::Rows),
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                ..
            } => self
                .returning
                .contains(function)
                .then(|| kind(self.container_returns.contains(function))),
            // `fill` returns its receiver, `slice` an array of the same elements, and `subarray` a view of
            // them.
            ExprKind::Call {
                target:
                    CallTarget::Host(
                        HostCall::ArrayFill | HostCall::ArraySlice | HostCall::TypedArraySubarray,
                    ),
                receiver: Some(receiver),
                ..
            } => self.held(receiver),
            ExprKind::Conditional { yes, no, .. } => self.held(yes).or_else(|| self.held(no)),
            ExprKind::Logical { left, right, .. } => self.held(left).or_else(|| self.held(right)),
            ExprKind::Assign {
                operator: AssignmentOperator::Assign,
                target: Place::Local(id) | Place::Module(id),
                ..
            } => self
                .arrays
                .contains(id)
                .then(|| kind(self.containers.contains(id))),
            ExprKind::Assign {
                operator: AssignmentOperator::Assign,
                target: Place::Field { target, receiver },
                ..
            } => own_field(target, receiver.as_deref())
                .filter(|id| self.fields.contains(id))
                .map(|id| kind(self.container_fields.contains(&id))),
            _ => None,
        }
    }
    fn named(&self, expr: &Expr) -> bool {
        self.held(expr).is_some()
    }
    /// The sinks of an element stored into an array of arrays: the one family of rows.
    const ROWS: [Node; 1] = [Node::Rows];
    fn row_sinks() -> Sinks<'static> {
        Sinks {
            flows: &Self::ROWS,
            poison: false,
        }
    }
    fn allocation(&mut self, expr: &Expr, sinks: Sinks<'_>) -> usize {
        let node = self.node(Node::Expr(expr.id));
        self.allocations.insert(node);
        if self.diagnostics.missed.enabled() {
            self.allocation_origins.insert(node, expr.origin);
        }
        self.occur(expr, node);
        self.flow(node, sinks);
        node
    }
    /// An expression that yields one of the arrays of its parts.
    fn pass_through(&mut self, expr: &Expr, sinks: Sinks<'_>) -> usize {
        let node = self.node(Node::Expr(expr.id));
        self.occur(expr, node);
        self.flow(node, sinks);
        node
    }
    fn value(&mut self, expr: &Expr, sinks: Sinks<'_>) {
        let at = self.enter(expr);
        self.value_walk(expr, sinks);
        self.leave(at);
    }
    fn value_walk(&mut self, expr: &Expr, sinks: Sinks<'_>) {
        if !self.named(expr) {
            self.refuse(sinks);
            return self.other(expr);
        }
        let this = [Node::Expr(expr.id)];
        let parts = Sinks {
            flows: &this,
            poison: false,
        };
        match &expr.kind {
            ExprKind::Local(id) | ExprKind::Module(id) => {
                let node = self.node(Node::Binding(*id));
                if self.containers.contains(id) {
                    self.container_nodes.insert(node);
                }
                self.occur(expr, node);
                self.flow(node, sinks);
                if self.asynchronous {
                    self.poison_async(node);
                }
            }
            ExprKind::Index(typeudon_hir::IndexRead { array, index, .. }) => {
                let node = self.pass_through(expr, sinks);
                let rows = self.node(Node::Rows);
                self.union(node, rows);
                self.value(array, USE);
                self.value(index, OTHER);
            }
            ExprKind::Get { target, receiver } => {
                let id = own_field(target, receiver.as_deref()).expect("`named` checked the field");
                if let Some(receiver) = receiver {
                    self.value(receiver, OTHER);
                }
                let node = self.node(Node::Field(id));
                if self.container_fields.contains(&id) {
                    self.container_nodes.insert(node);
                }
                self.occur(expr, node);
                self.flow(node, sinks);
                if self.asynchronous {
                    self.poison_async(node);
                }
                if let (FieldTarget::Object { .. }, Some(receiver)) = (target, receiver) {
                    self.value(receiver, USE);
                }
            }
            ExprKind::Array { items, .. } if self.held(expr) == Some(Held::Rows) => {
                let node = self.allocation(expr, sinks);
                self.container_nodes.insert(node);
                for item in items {
                    match item {
                        ArrayItem::Element(row) => self.value(row, Self::row_sinks()),
                        ArrayItem::Spread(row) => {
                            self.explain("a spread element, whose rows the model does not list");
                            self.poison(node);
                            self.value(row, Self::row_sinks());
                        }
                        ArrayItem::Guarded { test, value, .. } => {
                            self.explain("a guarded element, whose rows the model does not list");
                            self.poison(node);
                            self.value(test, OTHER);
                            self.value(value, Self::row_sinks());
                        }
                    }
                }
            }
            ExprKind::Array { items, element } => {
                let node = self.allocation(expr, sinks);
                if *element == ArrayElementKind::Scalar(ScalarKind::BigInt) {
                    self.bigint_allocations.insert(node);
                }
                let mut guarded = false;
                for item in items {
                    match item {
                        ArrayItem::Element(_) | ArrayItem::Spread(_) => {}
                        ArrayItem::Guarded { .. } => guarded = true,
                    }
                }
                if !guarded {
                    self.literal_lengths.insert(node, items.len());
                    self.sized(node, u32::try_from(items.len()).ok());
                }
                for (at, item) in (0..).zip(items) {
                    match item {
                        ArrayItem::Element(element) => {
                            self.slots.insert(element.id, Slot::At(at));
                            self.store(node, element);
                            self.value(element, OTHER);
                        }
                        // The elements of the spread array are stores the model does not list.
                        ArrayItem::Spread(source) => {
                            self.explain("a spread element, whose items the model does not list");
                            self.poison(node);
                            self.value(source, OTHER);
                        }
                        ArrayItem::Guarded { test, value, .. } => {
                            self.explain(
                                "a guarded element, whose items and length the model does not list",
                            );
                            self.poison(node);
                            self.value(test, OTHER);
                            self.value(value, OTHER);
                        }
                    }
                }
            }
            ExprKind::New {
                target, arguments, ..
            } => {
                let node = self.allocation(expr, sinks);
                if self.held(expr) == Some(Held::Rows) {
                    self.container_nodes.insert(node);
                }
                if let NewTarget::TypedArrayLiteral(kind) = target
                    && let Some(range) = typed_range(*kind)
                {
                    // The arguments are the elements, converted as any store's value is.
                    self.typed_allocations.insert(node, range);
                    for argument in arguments {
                        self.store(node, argument);
                        self.value(argument, OTHER);
                    }
                } else if let NewTarget::TypedArray(kind) = target {
                    if let Some(range) = typed_range(*kind) {
                        self.typed_allocations.insert(node, range);
                    }
                } else if matches!(
                    target,
                    NewTarget::Array(ArrayElementKind::Scalar(ScalarKind::BigInt))
                ) {
                    self.bigint_allocations.insert(node);
                    if arguments.len() == 1 && !self.filled.contains(&expr.id) {
                        self.holey_allocations.insert(node);
                    }
                } else if arguments.len() == 1 && !self.filled.contains(&expr.id) {
                    self.holey_allocations.insert(node);
                } else if arguments.len() == 1 {
                    self.fill_lengths.insert(node, arguments[0].id);
                }
                if let [length] = arguments.as_slice()
                    && matches!(target, NewTarget::Array(_))
                {
                    let length = literal_length(length);
                    self.sized(node, length);
                }
                // `new Array(a, b)` holds the arguments as elements, which no store records.
                let listed = matches!(target, NewTarget::TypedArrayLiteral(_));
                if arguments.len() > 1 && !listed {
                    self.explain(
                        "`new Array(a, b)`, whose arguments are elements the model does not list",
                    );
                    self.poison(node);
                }
                for argument in arguments.iter().filter(|_| !listed) {
                    self.value(argument, OTHER);
                }
            }
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                receiver,
                arguments,
            } => {
                let node = self.node(Node::Return(*function));
                if self.container_returns.contains(function) {
                    self.container_nodes.insert(node);
                }
                self.occur(expr, node);
                self.flow(node, sinks);
                if self.asynchronous {
                    self.poison_async(node);
                }
                if let Some(receiver) = receiver {
                    self.value(receiver, OTHER);
                }
                self.arguments(*function, arguments);
            }
            ExprKind::Call {
                target,
                receiver: Some(receiver),
                arguments,
            } => {
                // Why only `fill(value)`: a start or end leaves the positions outside it holes.
                if matches!(target, CallTarget::Host(HostCall::ArrayFill)) && arguments.len() == 1 {
                    self.filled.insert(receiver.id);
                }
                let node = self.pass_through(expr, sinks);
                self.value(receiver, parts);
                // Why the call's own node too: its result is joined with the receiver's family,
                // and a `slice`, `concat` or `splice` result is an array of another length, while `unshift`,
                // `reverse` and `copyWithin` move the positions a store past the end left as holes.
                if matches!(
                    target,
                    CallTarget::Host(
                        HostCall::ArrayPop
                            | HostCall::ArrayShift
                            | HostCall::ArraySplice
                            | HostCall::ArraySlice
                            | HostCall::TypedArraySubarray
                            | HostCall::ArrayCopy
                            | HostCall::ArrayConcat { .. }
                            | HostCall::ArrayUnshift
                            | HostCall::ArrayReverse
                            | HostCall::ArrayCopyWithin
                    )
                ) {
                    self.shrunk_nodes.insert(node);
                }
                // Why every call but `fill`: the others reorder or copy elements to positions
                // no store names.
                if !matches!(target, CallTarget::Host(HostCall::ArrayFill)) {
                    self.rearranged.insert(node);
                }
                // Why the row sinks: the rows a container is filled with are rows of its family,
                // and the container is retyped to hold them with the Int32 backing.
                let rows = matches!(target, CallTarget::Host(HostCall::ArrayFill))
                    && self.held(receiver) == Some(Held::Rows);
                // Why not `slice` or `subarray`: their arguments are positions, not elements.
                if !rows
                    && !matches!(
                        target,
                        CallTarget::Host(HostCall::ArraySlice | HostCall::TypedArraySubarray)
                    )
                    && let Some(stored) = arguments.first()
                {
                    if matches!(target, CallTarget::Host(HostCall::ArrayFill)) {
                        self.slots.insert(stored.id, self.fill_slot(receiver));
                    }
                    self.store(node, stored);
                }
                for (position, argument) in arguments.iter().enumerate() {
                    if rows && position == 0 {
                        self.value(argument, Self::row_sinks());
                    } else {
                        self.value(argument, OTHER);
                    }
                }
            }
            ExprKind::Conditional { test, yes, no } => {
                self.pass_through(expr, sinks);
                self.value(test, OTHER);
                self.value(yes, parts);
                self.value(no, parts);
            }
            ExprKind::Logical {
                operator,
                left,
                right,
            } => {
                self.pass_through(expr, sinks);
                // An array is truthy, so the left side of `&&` is never the array it yields.
                let left_sinks = if *operator == LogicalOperator::And {
                    OTHER
                } else {
                    parts
                };
                self.value(left, left_sinks);
                self.value(right, parts);
            }
            ExprKind::Assign {
                target: Place::Local(id) | Place::Module(id),
                value,
                ..
            } => {
                self.pass_through(expr, sinks);
                let both = [Node::Binding(*id), Node::Expr(expr.id)];
                self.value(
                    value,
                    Sinks {
                        flows: &both,
                        poison: false,
                    },
                );
            }
            ExprKind::Assign {
                target: Place::Field { target, receiver },
                value,
                ..
            } => {
                let id = own_field(target, receiver.as_deref()).expect("`named` checked the field");
                if let Some(receiver) = receiver {
                    self.value(receiver, OTHER);
                }
                self.pass_through(expr, sinks);
                if let (FieldTarget::Object { .. }, Some(receiver)) = (target, receiver) {
                    self.value(receiver, USE);
                }
                let both = [Node::Field(id), Node::Expr(expr.id)];
                self.value(
                    value,
                    Sinks {
                        flows: &both,
                        poison: false,
                    },
                );
            }
            _ => unreachable!("`named` lists the expressions this handles"),
        }
    }
    fn arguments(&mut self, function: FunctionId, arguments: &[Expr]) {
        let parameters = self
            .program
            .functions
            .get(&function)
            .map_or(&[][..], |callee| &callee.parameters);
        for (position, argument) in arguments.iter().enumerate() {
            match parameters.get(position) {
                Some(parameter) if self.arrays.contains(&parameter.binding) => {
                    let flows = [Node::Binding(parameter.binding)];
                    self.value(
                        argument,
                        Sinks {
                            flows: &flows,
                            poison: false,
                        },
                    );
                }
                _ => self.value(argument, OTHER),
            }
        }
    }
    /// An expression the model does not name as an array, with the uses of its operands that do
    /// not poison them.
    fn other(&mut self, expr: &Expr) {
        let at = self.enter(expr);
        self.other_walk(expr);
        self.leave(at);
    }
    fn other_walk(&mut self, expr: &Expr) {
        match &expr.kind {
            ExprKind::Index(typeudon_hir::IndexRead { array, index, .. }) => {
                self.value(array, USE);
                self.value(index, OTHER);
            }
            ExprKind::Get {
                target: FieldTarget::ArrayLength,
                receiver: Some(receiver),
            } => self.value(receiver, USE),
            ExprKind::Binary {
                operator: BinaryOperator::StrictEquality | BinaryOperator::StrictInequality,
                left,
                right,
            } => {
                self.value(left, USE);
                self.value(right, USE);
                // The comparison names both arrays in one extern, so they share a backing type.
                // Why an untracked operand poisons the other: the model has no type to tell an
                // untracked array apart from a value that is none. A `null` or `undefined`
                // literal is known to be none, so it compares with any backing.
                let none = |expr: &Expr| {
                    matches!(
                        expr.kind,
                        ExprKind::Literal(Literal::Null | Literal::Undefined)
                    )
                };
                if none(left) || none(right) {
                    return;
                }
                match (
                    self.occurrences.get(&left.id).copied(),
                    self.occurrences.get(&right.id).copied(),
                ) {
                    (Some(left), Some(right)) => self.union(left, right),
                    (Some(node), None) | (None, Some(node)) => self.poison(node),
                    (None, None) => {}
                }
            }
            ExprKind::Assign {
                target: Place::Index { array, index },
                ..
            }
            | ExprKind::Update {
                target: Place::Index { array, index },
                ..
            } => self.element_write(expr, array, index),
            ExprKind::Assign {
                target: Place::Local(id) | Place::Module(id),
                value,
                ..
            } => {
                // Only the plain `=` of an array binding is named, and `named` has taken it.
                self.poison_binding(*id);
                self.value(value, OTHER);
            }
            // The field of another behaviour, or a compound write: the model does not see what
            // the array becomes or who holds it.
            ExprKind::Get {
                target: FieldTarget::Behavior(id) | FieldTarget::Object { field: id, .. },
                receiver,
            } => {
                self.poison_field(*id);
                if let Some(receiver) = receiver {
                    self.value(receiver, OTHER);
                }
            }
            ExprKind::Assign {
                target:
                    Place::Field {
                        target: FieldTarget::Behavior(id) | FieldTarget::Object { field: id, .. },
                        receiver,
                    },
                value,
                ..
            } => {
                self.poison_field(*id);
                if let Some(receiver) = receiver {
                    self.value(receiver, OTHER);
                }
                self.value(value, OTHER);
            }
            // A layout proof observes this array but emits no operation requiring a
            // particular backing and cannot retain or mutate it. Its receiver expression
            // still runs, so follow it as a use rather than dropping its traversal.
            ExprKind::Call {
                target: CallTarget::Host(host),
                receiver: Some(receiver),
                arguments,
            } if arguments.is_empty() && host_effect(host).array_layout_requirement => {
                self.value(receiver, USE);
            }
            ExprKind::Call {
                target: CallTarget::Host(HostCall::ArrayPush),
                receiver: Some(receiver),
                arguments,
            } => {
                self.value(receiver, USE);
                let rows = self.held(receiver) == Some(Held::Rows);
                if let Some(node) = self.occurrences.get(&receiver.id).copied()
                    && !rows
                {
                    for argument in arguments {
                        self.store(node, argument);
                    }
                }
                for argument in arguments {
                    if rows {
                        self.value(argument, Self::row_sinks());
                    } else {
                        self.value(argument, OTHER);
                    }
                }
            }
            // The hole a `map` loop appends where its source has none: the source's elements are
            // not stored, so both arrays are only used.
            ExprKind::Call {
                target: CallTarget::Host(HostCall::ArrayPushHole),
                receiver: Some(receiver),
                arguments,
            } => {
                self.value(receiver, USE);
                for argument in arguments {
                    self.value(argument, USE);
                }
                if let (Some(result), [source]) = (
                    self.occurrences.get(&receiver.id).copied(),
                    arguments.as_slice(),
                ) && let Some(source) = self.occurrences.get(&source.id).copied()
                {
                    self.hole_pushes.push((result, source));
                } else {
                    self.explain("a hole append the model cannot pair with its source");
                    self.value(receiver, OTHER);
                }
            }
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                receiver,
                arguments,
            } => {
                if let Some(receiver) = receiver {
                    self.value(receiver, OTHER);
                }
                self.arguments(*function, arguments);
            }
            // A constructor is entered by `new` alone, so its arguments are the whole of what its
            // parameters hold (`call_graph::open_functions_following_new`).
            ExprKind::New {
                target: NewTarget::Constructor { function, .. },
                arguments,
                ..
            } => self.arguments(*function, arguments),
            ExprKind::New {
                target: NewTarget::Ready(shape),
                arguments,
                ..
            } => match self.program.objects.constructors.get(shape) {
                Some(function) => self.arguments(*function, arguments),
                None => arguments
                    .iter()
                    .for_each(|argument| self.value(argument, OTHER)),
            },
            // A record literal stores its values in fields without an assignment the model sees.
            ExprKind::Record { fields, .. } => {
                self.explain(
                    "a record literal, which stores into fields the model does not follow",
                );
                for item in fields {
                    match item {
                        RecordItem::Presence(..) => {}
                        RecordItem::Field(id, _) => self.poison_field(*id),
                        RecordItem::Spread { fields, .. } => {
                            fields.iter().for_each(|(from, to)| {
                                self.poison_field(*from);
                                self.poison_field(*to);
                            })
                        }
                    }
                    self.value(item.value(), OTHER);
                }
            }
            ExprKind::PromiseThen {
                promise,
                fulfilled,
                rejected,
            } => {
                self.value(promise, OTHER);
                for handler in [fulfilled, rejected].into_iter().flatten() {
                    // A reaction runs after the code that registered it, with a value the model
                    // does not see, and keeps what it captured alive past the function.
                    self.at = Cause {
                        origin: Origin::default(),
                        what: "it is captured by a promise handler, which runs after the code that registered it".to_owned(),
                    };
                    handler
                        .captures
                        .iter()
                        .copied()
                        .chain(handler.parameters.iter().map(|binding| binding.id))
                        .for_each(|id| self.poison_binding(id));
                    let returns = self.returns.take();
                    match &handler.body {
                        PromiseHandlerBody::Expression(value) => self.value(value, OTHER),
                        PromiseHandlerBody::Block(block) => {
                            block.statements.iter().for_each(|stmt| self.stmt(stmt))
                        }
                    }
                    self.returns = returns;
                }
            }
            _ => visit::walk_expr(self, expr),
        }
    }
    fn declaration(&mut self, declaration: &Declaration) {
        let id = declaration.binding.id;
        if self.arrays.contains(&id) {
            let node = self.node(Node::Binding(id));
            if self.asynchronous {
                self.poison_async(node);
            }
            self.value(
                &declaration.initializer,
                Sinks {
                    flows: &[Node::Binding(id)],
                    poison: false,
                },
            );
        } else {
            self.value(&declaration.initializer, OTHER);
        }
    }
    fn function(&mut self, function: &Function) {
        self.asynchronous = function.is_async;
        self.returns = self.returning.contains(&function.id).then_some(function.id);
        for field in function.object_fields.iter().flatten() {
            if let Some(value) = &field.initializer {
                if self.object_fields.contains(&field.identity) {
                    let flows = [Node::Field(field.identity)];
                    self.value(
                        value,
                        Sinks {
                            flows: &flows,
                            poison: false,
                        },
                    );
                } else {
                    self.value(value, OTHER);
                }
            }
        }
        for parameter in &function.parameters {
            if let ParameterInit::Default(value) = &parameter.initialization {
                if self.arrays.contains(&parameter.binding) {
                    let flows = [Node::Binding(parameter.binding)];
                    self.value(
                        value,
                        Sinks {
                            flows: &flows,
                            poison: false,
                        },
                    );
                } else {
                    self.value(value, OTHER);
                }
            }
        }
        function
            .body
            .statements
            .iter()
            .for_each(|stmt| self.stmt(stmt));
        self.asynchronous = false;
        self.returns = None;
    }
}

impl Visit for Collect<'_> {
    fn expr(&mut self, expr: &Expr) {
        self.value(expr, OTHER);
    }
    fn stmt(&mut self, stmt: &Stmt) {
        match &stmt.kind {
            StmtKind::Declare(declarations) => {
                declarations.iter().for_each(|d| self.declaration(d));
            }
            StmtKind::For {
                init,
                test,
                update,
                body,
            } => {
                match init {
                    Some(ForInit::Declarations(declarations)) => {
                        declarations.iter().for_each(|d| self.declaration(d));
                    }
                    Some(ForInit::Expression(value)) => self.value(value, USE),
                    None => {}
                }
                if let Some(test) = test {
                    self.value(test, OTHER);
                }
                if let Some(update) = update {
                    self.value(update, USE);
                }
                // Why the body is guarded: a test that fails where the loop is entered leaves the
                // stores in it as dead as those of a branch that is never taken.
                self.guards.push(body.id);
                self.stmt(body);
                self.guards.pop();
            }
            StmtKind::ForOf {
                binding,
                iterable,
                body,
            } => {
                if self.held(iterable) == Some(Held::Rows) && self.arrays.contains(&binding.id) {
                    let rows = self.node(Node::Rows);
                    let node = self.node(Node::Binding(binding.id));
                    self.union(node, rows);
                } else {
                    // The binding takes an element, so it holds an array only when this one nests.
                    self.explain("it is the binding of a for-of loop, which takes elements the model does not see");
                    self.poison_binding(binding.id);
                }
                self.value(iterable, USE);
                self.guards.push(body.id);
                self.stmt(body);
                self.guards.pop();
            }
            StmtKind::If { test, yes, no } => {
                self.value(test, OTHER);
                for branch in std::iter::once(yes.as_ref()).chain(no.as_deref()) {
                    self.guards.push(branch.id);
                    self.stmt(branch);
                    self.guards.pop();
                }
            }
            StmtKind::Block(_) => visit::walk_stmt(self, stmt),
            // Why only a discarded `splice(0)`, which is what `xs.length = 0` lowers to: its result
            // is an array of the removed elements the model has no name for, and a start past 0
            // moves the elements behind it.
            StmtKind::Eval(value)
                if matches!(
                    &value.kind,
                    ExprKind::Call {
                        target: CallTarget::Host(HostCall::ArraySplice),
                        receiver: Some(_),
                        arguments,
                    } if arguments.len() == 1 && is_literal(&arguments[0], 0)
                ) =>
            {
                let ExprKind::Call {
                    receiver: Some(receiver),
                    ..
                } = &value.kind
                else {
                    unreachable!()
                };
                let at = self.enter(value);
                self.value(receiver, USE);
                if let Some(node) = self.occurrences.get(&receiver.id).copied() {
                    self.shrunk_nodes.insert(node);
                }
                self.leave(at);
            }
            StmtKind::Eval(value) => self.value(value, USE),
            StmtKind::Return(Some(value)) => match self.returns {
                Some(function) => self.value(
                    value,
                    Sinks {
                        flows: &[Node::Return(function)],
                        poison: false,
                    },
                ),
                None => self.value(value, OTHER),
            },
            _ => visit::walk_stmt(self, stmt),
        }
    }
}

/// Whether some record spreads another object.
fn spreads_records(program: &Program) -> bool {
    struct Spreads(bool);
    impl Visit for Spreads {
        fn expr(&mut self, expr: &Expr) {
            if let ExprKind::Record { fields, .. } = &expr.kind
                && fields
                    .iter()
                    .any(|item| matches!(item, RecordItem::Spread { .. }))
            {
                self.0 = true;
            }
            visit::walk_expr(self, expr);
        }
    }
    let mut spreads = Spreads(false);
    visit::program(&mut spreads, program);
    spreads.0
}

pub(crate) fn collect(program: &Program, diagnostics: &Diagnostics) -> Families {
    let mut declared = Declared::default();
    visit::program(&mut declared, program);
    for function in program.functions.values() {
        function.parameters.iter().for_each(|parameter| {
            if tracked_array(parameter.ty) {
                declared.0.insert(parameter.binding);
            } else if row_container(parameter.ty) {
                declared.0.insert(parameter.binding);
                declared.1.insert(parameter.binding);
            }
        });
        declared.block(&function.body);
    }
    for declaration in &program.modules {
        declared.binding(&declaration.binding);
    }
    let returning: HashSet<FunctionId> = program
        .functions
        .values()
        .filter(|function| {
            matches!(function.return_kind, ReturnKind::Value(ty) if tracked_array(ty) || row_container(ty))
        })
        .map(|function| function.id)
        .collect();
    let container_returns: HashSet<FunctionId> = program
        .functions
        .values()
        .filter(
            |function| matches!(function.return_kind, ReturnKind::Value(ty) if row_container(ty)),
        )
        .map(|function| function.id)
        .collect();
    let ordinary = |field: &&Field| !field.host_writable();
    let fields: HashSet<FieldId> = program
        .fields
        .iter()
        .filter(ordinary)
        .filter(|field| tracked_array(field.ty) || row_container(field.ty))
        .map(|field| field.identity)
        .collect();
    let mut container_fields: HashSet<FieldId> = program
        .fields
        .iter()
        .filter(ordinary)
        .filter(|field| row_container(field.ty))
        .map(|field| field.identity)
        .collect();
    let mut fields = fields;
    // The array fields of objects. A record that spreads an object copies its fields into one the
    // model does not name, so a program with one holds none of them.
    let mut object_fields: HashSet<FieldId> = HashSet::default();
    if !spreads_records(program) {
        let mut object_array = |identity: FieldId, ty: ValueType| {
            if tracked_array(ty) || row_container(ty) {
                object_fields.insert(identity);
                if row_container(ty) {
                    container_fields.insert(identity);
                }
            }
        };
        for shape_fields in program.objects.shapes.values() {
            for field in shape_fields {
                if let ReadyField::ConstructedValue { identity, ty, .. } = field {
                    object_array(*identity, *ty);
                }
            }
        }
        for function in program.functions.values() {
            for field in function.object_fields.iter().flatten() {
                object_array(field.identity, field.ty);
            }
        }
    }
    fields.extend(object_fields.iter().copied());
    let mut collect = Collect {
        diagnostics,
        program,
        arrays: declared.0,
        containers: declared.1,
        container_fields,
        container_returns,
        container_nodes: HashSet::default(),
        container_roots: HashSet::default(),
        fields,
        object_fields,
        returning,
        index: HashMap::default(),
        components: crate::array_layout::layout_components(program).0,
        nodes: Vec::new(),
        joins: Vec::new(),
        poison_log: Vec::new(),
        roots: Roots::default(),
        at: Cause::default(),
        enclosing: Vec::new(),
        allocation_origins: HashMap::default(),
        store_origins: HashMap::default(),
        updates: HashSet::default(),
        postfix: HashMap::default(),
        allocations: HashSet::default(),
        typed_allocations: HashMap::default(),
        bigint_allocations: HashSet::default(),
        holey_allocations: HashSet::default(),
        slots: HashMap::default(),
        stored: HashSet::default(),
        shared_stores: HashSet::default(),
        sizes: HashMap::default(),
        rearranged: HashSet::default(),
        positional_nodes: Vec::new(),
        literal_lengths: HashMap::default(),
        fill_lengths: HashMap::default(),
        shrunk_nodes: HashSet::default(),
        hole_pushes: Vec::new(),
        filled: HashSet::default(),
        occurrences: HashMap::default(),
        stores: Vec::new(),
        guards: Vec::new(),
        store_guards: HashMap::default(),
        returns: None,
        asynchronous: false,
    };
    // An independently compiled peer may install an arbitrary Number array.
    // Its backing and every alias in the same family must stay Double.
    for place in program.peer_arrays() {
        collect.poison_field(place.field());
    }
    if collect.arrays.is_empty() && collect.fields.is_empty() && collect.returning.is_empty() {
        return Families::default();
    }
    // Arrays enter an open function from outside the model, and an `async` function keeps its
    // frame across a suspension.
    let open = call_graph::open_functions_following_new(program);
    // These poisonings happen before any expression is visited, so the blame is named here.
    for function in program.functions.values() {
        if open.contains(&function.id) || function.is_async {
            collect.at = Cause {
                origin: Origin::default(),
                what: if open.contains(&function.id) {
                    "it is a parameter or result of a function whose callers the model cannot all see"
                } else {
                    "it is a parameter or result of an async function, whose frame survives a suspension"
                }
                .to_owned(),
            };
            for parameter in &function.parameters {
                collect.poison_binding(parameter.binding);
            }
            if collect.returning.contains(&function.id) {
                let node = collect.node(Node::Return(function.id));
                collect.poison(node);
            }
        }
    }
    for declaration in &program.modules {
        collect.declaration(declaration);
    }
    for field in &program.fields {
        if let FieldInitializer::Runtime(value) = &field.initializer {
            if collect.fields.contains(&field.identity) {
                let flows = [Node::Field(field.identity)];
                collect.value(
                    value,
                    Sinks {
                        flows: &flows,
                        poison: false,
                    },
                );
            } else {
                collect.value(value, OTHER);
            }
        }
    }
    for field in &program.objects.persistent {
        if let Some(value) = &field.initializer {
            collect.value(value, OTHER);
        }
    }
    for function in program.functions.values() {
        collect.function(function);
    }
    collect.finish()
}

impl Collect<'_> {
    /// The family of a node, when nothing poisoned it and an allocation reaches it.
    fn family(
        &mut self,
        allocated: &HashSet<usize>,
        families: &mut HashMap<usize, usize>,
        node: usize,
    ) -> Option<usize> {
        let root = self.find(node);
        if self.roots.poisoned[root]
            || !allocated.contains(&root)
            || self.container_roots.contains(&root)
        {
            return None;
        }
        let next = families.len();
        Some(*families.entry(root).or_insert(next))
    }
    fn finish(mut self) -> Families {
        self.close();
        // A value the checker lets be `undefined` has the range of its defined part only, and an
        // Int32 element cannot be `undefined`.
        self.at = Cause {
            origin: Origin::default(),
            what: "a stored element may be `undefined`".to_owned(),
        };
        for (node, value) in std::mem::take(&mut self.stores) {
            if self.program.absent_exprs.contains(&value) {
                self.poison(node);
            }
            self.stores.push((node, value));
        }
        // Why every declared container with a node counts, not only those a walked expression
        // named: a parameter nothing reads is poisoned by its caller outside the model (an exported
        // method's wrapper builds the rows itself), and no expression marks it as a container.
        let declared: Vec<Node> = self
            .containers
            .iter()
            .map(|id| Node::Binding(*id))
            .chain(self.container_fields.iter().map(|id| Node::Field(*id)))
            .chain(self.container_returns.iter().map(|id| Node::Return(*id)))
            .collect();
        for node in declared {
            if let Some(&index) = self.index.get(&node) {
                self.container_nodes.insert(index);
            }
        }
        // An array of arrays that escapes lets unseen code change its rows.
        let containers: Vec<usize> = self.container_nodes.iter().copied().collect();
        for node in containers {
            let root = self.find(node);
            self.container_roots.insert(root);
        }
        let roots: Vec<usize> = self.container_roots.iter().copied().collect();
        if roots.iter().any(|root| self.roots.poisoned[*root]) {
            self.at = Cause {
                origin: Origin::default(),
                what: "an array of arrays it was an element of escapes the model".to_owned(),
            };
            let rows = self.node(Node::Rows);
            self.poison(rows);
        }
        let mut result = Families {
            guards: std::mem::take(&mut self.store_guards),
            ..Families::default()
        };
        let mut of_root: HashMap<usize, usize> = HashMap::default();
        let allocations: Vec<usize> = self.allocations.iter().copied().collect();
        let allocated: HashSet<usize> = allocations
            .into_iter()
            .map(|node| self.find(node))
            .collect();
        if self.diagnostics.missed.enabled() {
            let mut sites: Vec<(usize, Origin)> = self
                .allocation_origins
                .iter()
                .map(|(node, origin)| (*node, *origin))
                .collect();
            sites.sort_unstable_by_key(|(_, origin)| origin.start);
            for (node, origin) in sites {
                // An Int32 backing was never a decision to make for a typed array.
                if self.typed_allocations.contains_key(&node) {
                    continue;
                }
                let root = self.find(node);
                if !self.roots.poisoned[root] {
                    continue;
                }
                let Some(cause) = self.roots.causes[root].clone() else {
                    continue;
                };
                // A cause with no position is a whole reason, set where the poisoning happens
                // outside the walk of expressions.
                let held = if self.bigint_allocations.contains(&node) {
                    "bigint array not held as Int64"
                } else {
                    "number array not held as Int32"
                };
                let reason = if cause.origin.end > cause.origin.start {
                    format!(
                        "{held}: it reaches a `{}` the model cannot follow",
                        cause.what
                    )
                } else {
                    format!("{held}: {}", cause.what)
                };
                self.diagnostics.missed.record(
                    "int32-array",
                    origin,
                    reason,
                    (cause.origin.end > cause.origin.start).then_some(cause.origin),
                );
            }
        }
        result.containers = Containers {
            bindings: self.containers.clone(),
            fields: self.container_fields.clone(),
            returns: self.container_returns.clone(),
            allocations: self
                .index
                .iter()
                .filter_map(|(node, index)| match node {
                    Node::Expr(expr)
                        if self.allocations.contains(index)
                            && self.container_nodes.contains(index) =>
                    {
                        Some(*expr)
                    }
                    _ => None,
                })
                .collect(),
        };
        let mut nodes: Vec<(Node, usize)> = self
            .index
            .iter()
            .map(|(node, index)| (*node, *index))
            .collect();
        nodes.sort_unstable_by_key(|(_, index)| *index);
        for (node, index) in nodes {
            let Some(id) = self.family(&allocated, &mut of_root, index) else {
                continue;
            };
            match node {
                Node::Binding(binding) => {
                    result.bindings.insert(binding, id);
                }
                Node::Field(field) => {
                    result.fields.insert(field, id);
                }
                Node::Return(function) => {
                    result.returns.insert(function, id);
                }
                Node::Expr(expr) if self.allocations.contains(&index) => {
                    result.allocations.insert(expr, id);
                    if let Some(origin) = self.allocation_origins.get(&index) {
                        result.allocation_origins.insert(expr, *origin);
                    }
                }
                Node::Expr(_) | Node::Rows => {}
            }
        }
        for (expr, index) in std::mem::take(&mut self.occurrences) {
            if let Some(id) = self.family(&allocated, &mut of_root, index) {
                result.operands.insert(expr, id);
            }
        }
        result.typed = vec![None; of_root.len()];
        result.mixed = vec![false; of_root.len()];
        for (node, range) in std::mem::take(&mut self.typed_allocations) {
            if let Some(id) = self.family(&allocated, &mut of_root, node) {
                result.mixed[id] |= result.typed[id].is_some_and(|held| held != range);
                result.typed[id] = Some(range);
            }
        }
        result.bigints = vec![false; of_root.len()];
        for node in std::mem::take(&mut self.bigint_allocations) {
            if let Some(id) = self.family(&allocated, &mut of_root, node) {
                result.bigints[id] = true;
            }
        }
        result.holey = vec![false; of_root.len()];
        for node in std::mem::take(&mut self.holey_allocations) {
            if let Some(id) = self.family(&allocated, &mut of_root, node) {
                result.holey[id] = true;
            }
        }
        result.positional = vec![Vec::new(); of_root.len()];
        for (node, array) in std::mem::take(&mut self.positional_nodes) {
            if let Some(id) = self.family(&allocated, &mut of_root, node) {
                result.positional[id].push(array);
            }
        }
        result.literal_prefix = vec![u32::MAX; of_root.len()];
        result.shrinks = vec![false; of_root.len()];
        result.fill_lengths = vec![Vec::new(); of_root.len()];
        let literal_lengths = std::mem::take(&mut self.literal_lengths);
        let fill_lengths = std::mem::take(&mut self.fill_lengths);
        for node in self.allocations.clone() {
            if let Some(id) = self.family(&allocated, &mut of_root, node) {
                if let Some(length) = fill_lengths.get(&node) {
                    result.fill_lengths[id].push(*length);
                    continue;
                }
                let length = literal_lengths.get(&node).copied().unwrap_or(0);
                let length = u32::try_from(length).unwrap_or(u32::MAX);
                result.literal_prefix[id] = result.literal_prefix[id].min(length);
            }
        }
        result.hole_sources = vec![Vec::new(); of_root.len()];
        for (result_node, source_node) in std::mem::take(&mut self.hole_pushes) {
            let Some(target) = self.family(&allocated, &mut of_root, result_node) else {
                continue;
            };
            match self.family(&allocated, &mut of_root, source_node) {
                Some(source) => result.hole_sources[target].push(source),
                // Why holey: a source the model does not follow may have holes, or lose elements
                // during the walk, and the result has one wherever it does.
                None => result.holey[target] = true,
            }
        }
        for node in std::mem::take(&mut self.shrunk_nodes) {
            if let Some(id) = self.family(&allocated, &mut of_root, node) {
                result.literal_prefix[id] = 0;
                result.shrinks[id] = true;
            }
        }
        // Until the solve gives the lengths a filled allocation has, it counts for none.
        result.prefix = result
            .literal_prefix
            .iter()
            .zip(&result.fill_lengths)
            .map(|(prefix, fills)| if fills.is_empty() { *prefix } else { 0 })
            .collect();
        result.rows = vec![false; of_root.len()];
        if let Some(&rows) = self.index.get(&Node::Rows)
            && let Some(id) = self.family(&allocated, &mut of_root, rows)
        {
            result.rows[id] = true;
        }
        let object_fields: Vec<FieldId> = self
            .object_fields
            .intersection(&self.container_fields)
            .copied()
            .collect();
        for field in object_fields {
            if let Some(&node) = self.index.get(&Node::Field(field))
                && let Some(id) = self.family(&allocated, &mut of_root, node)
            {
                result.rows[id] = true;
            }
        }
        result.store_origins = std::mem::take(&mut self.store_origins);
        result.updates = std::mem::take(&mut self.updates);
        result.postfix = std::mem::take(&mut self.postfix);
        result.shared_stores = std::mem::take(&mut self.shared_stores);
        result.stores = vec![Vec::new(); of_root.len()];
        for (node, value) in std::mem::take(&mut self.stores) {
            if let Some(id) = self.family(&allocated, &mut of_root, node) {
                result.stores[id].push(value);
            }
        }
        (result.cells, result.stationary) = self.split(&result, &allocated, &mut of_root);
        result.slots = std::mem::take(&mut self.slots);
        // A family none of whose locations is in a component is named after its place in the list
        // from the other end, where no component id is.
        result.keys = (0..of_root.len()).map(|id| u32::MAX - id as u32).collect();
        let mut named = vec![false; of_root.len()];
        for node in 0..self.nodes.len() {
            let (Some(component), root) = (self.component(node), self.find(node)) else {
                continue;
            };
            if let Some(&id) = of_root.get(&root) {
                if !std::mem::replace(&mut named[id], true) {
                    result.keys[id] = component;
                }
                result.keys[id] = result.keys[id].min(component);
            }
        }
        trace_reads(self.program, &mut result);
        result
    }
}

/// What the stored values read: the family of the array each element read comes from, the
/// locals stored without a traced read, and the writes of every declared local.
fn trace_reads(program: &Program, result: &mut Families) {
    struct Reads<'a> {
        parameters: HashSet<BindingId>,
        stored: HashSet<ExprId>,
        operands: &'a HashMap<ExprId, usize>,
        /// By element read: the family of the array it reads, and whether that array is a
        /// parameter.
        reads: HashMap<ExprId, (Option<usize>, bool)>,
        /// The element read that initialises each unchanged local.
        aliases: HashMap<BindingId, ExprId>,
        /// The stored values that are locals.
        stored_locals: Vec<(ExprId, BindingId)>,
        /// The locals a statement declares.
        declared: HashSet<BindingId>,
        /// The values written to each local.
        writes: HashMap<BindingId, Vec<ExprId>>,
    }
    impl Reads<'_> {
        fn declare(&mut self, declaration: &Declaration) {
            self.declared.insert(declaration.binding.id);
            self.writes
                .entry(declaration.binding.id)
                .or_default()
                .push(declaration.initializer.id);
        }
    }
    impl Visit for Reads<'_> {
        fn stmt(&mut self, stmt: &Stmt) {
            match &stmt.kind {
                StmtKind::Declare(declarations)
                | StmtKind::For {
                    init: Some(ForInit::Declarations(declarations)),
                    ..
                } => {
                    for declaration in declarations {
                        self.declare(declaration);
                    }
                }
                _ => {}
            }
            visit::walk_stmt(self, stmt);
        }
        fn expr(&mut self, expr: &Expr) {
            if let ExprKind::Index(typeudon_hir::IndexRead { array, .. }) = &expr.kind {
                // Why the elements of a parameter are not taken as present: the density of
                // the array a caller passes is decided where the caller builds it, which the
                // family does not see, and a parameter whose arrays may have holes reads
                // `undefined` there.
                let parameter = matches!(
                    array.kind,
                    ExprKind::Local(id) if self.parameters.contains(&id)
                );
                self.reads
                    .insert(expr.id, (self.operands.get(&array.id).copied(), parameter));
            } else if let ExprKind::Local(id) = &expr.kind
                && self.stored.contains(&expr.id)
            {
                self.stored_locals.push((expr.id, *id));
            } else if let ExprKind::Assign {
                operator,
                target: Place::Local(id),
                value,
            } = &expr.kind
            {
                let written = if *operator == AssignmentOperator::Assign {
                    value.id
                } else {
                    expr.id
                };
                self.writes.entry(*id).or_default().push(written);
            } else if let ExprKind::Update {
                target: Place::Local(id),
                ..
            } = &expr.kind
            {
                self.writes.entry(*id).or_default().push(expr.id);
            }
            visit::walk_expr(self, expr);
        }
    }
    let mut reads = Reads {
        parameters: program
            .functions
            .values()
            .flat_map(|function| {
                function
                    .parameters
                    .iter()
                    .map(|parameter| parameter.binding)
            })
            .collect(),
        stored: result.stores.iter().flatten().copied().collect(),
        operands: &result.operands,
        reads: HashMap::default(),
        aliases: Definitions::of(program)
            .iter()
            .filter(|declaration| matches!(declaration.initializer.kind, ExprKind::Index(_)))
            .map(|declaration| (declaration.binding.id, declaration.initializer.id))
            .collect(),
        stored_locals: Vec::new(),
        declared: HashSet::default(),
        writes: HashMap::default(),
    };
    visit::program(&mut reads, program);
    // A stored value is the element read itself, or an immutable local the read initialised
    // (`const piece = board[from]!; other[to] = piece`), which is as absent as the read.
    let direct = reads
        .stored
        .iter()
        .filter_map(|stored| reads.reads.get(stored).map(|origin| (*stored, *origin)));
    let through_locals = reads.stored_locals.iter().filter_map(|(stored, local)| {
        let read = reads.aliases.get(local)?;
        reads.reads.get(read).map(|origin| (*stored, *origin))
    });
    result.untraced = reads
        .stored_locals
        .iter()
        .filter(|(_, local)| !reads.aliases.contains_key(local))
        .map(|(stored, _)| *stored)
        .collect();
    result.stored_locals = reads
        .stored_locals
        .iter()
        .filter(|(stored, _)| result.untraced.contains(stored))
        .map(|(stored, local)| (*stored, *local))
        .collect();
    let origins: Vec<_> = direct.chain(through_locals).collect();
    for (stored, (family, parameter)) in origins {
        if let Some(family) = family {
            result.sources.insert(stored, family);
        }
        if parameter {
            result.parameter_reads.insert(stored);
        }
    }
    result.local_writes = reads
        .writes
        .into_iter()
        .filter(|(local, _)| reads.declared.contains(local))
        .collect();
    result.reads = reads.reads;
}

/// Whether an expression is the literal 0 or 1, as a Number, an Int64 or a bigint.
fn is_literal(expr: &Expr, expected: i64) -> bool {
    match &expr.kind {
        ExprKind::Literal(Literal::BigInt(text)) => text.as_str().parse::<i64>() == Ok(expected),
        ExprKind::Literal(Literal::Int64(number)) => *number == expected,
        _ => typeudon_hir::literals::integer_literal(expr) == Some(expected),
    }
}
