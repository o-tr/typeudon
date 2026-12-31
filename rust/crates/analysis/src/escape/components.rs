//! May-alias components over the sites of an `Escape` run: the locations that can name a common
//! site are one component, and the pools a read of an unknown value draws from (`pooled_in`, map
//! values, elements of an untraced array, promises, exceptions) join the sites handed to them.
//! The wire query (`wire`) and the array layout (`array_layout`) read their components from here,
//! each with its own relevance filter on the locations and sites.
use super::{
    Escape, NO_FUNCTION, ORIGIN_ELEMENTS, ORIGIN_EXCEPTION, ORIGIN_FIELD, ORIGIN_MAP,
    ORIGIN_PARAMETER, ORIGIN_PROMISE, ORIGIN_STATIC, Points, Site, Slot, Static, origin,
};
use crate::array_kinds::{Kind, Kinds};
use crate::hir::{
    visit::{self, Visit},
    *,
};
use typeudon_hir::{HashMap, HashSet};

/// Arrays that one location can hold are one array as far as the boundary goes: whatever is
/// agreed for one of them must hold for all, so locations join the sites they can hold.
pub(crate) struct Components {
    index: HashMap<Site, usize>,
    parent: Vec<usize>,
    /// The array allocations of an element kind the consumer does not carry. Why a set of
    /// these and not of the others: a copy of an array has no allocation of its own to look up.
    irrelevant: HashSet<ExprId>,
    /// The elements pools by the element kind of the arrays they hold, and the pool of those
    /// whose kind nothing declared (`None`). Why per kind: a hole in a row of one kind says
    /// nothing about the rows of another, and joining them would flag every row for one
    /// holey array of any kind.
    pools: HashMap<Option<ArrayElementKind>, usize>,
}
/// The component of the unknown value.
pub(crate) const TOP: usize = 0;
impl Components {
    pub(crate) fn new(irrelevant: HashSet<ExprId>) -> Self {
        Self {
            index: HashMap::default(),
            parent: vec![TOP],
            irrelevant,
            pools: HashMap::default(),
        }
    }
    pub(super) fn pool_node(&mut self, key: Option<ArrayElementKind>) -> usize {
        if let Some(node) = self.pools.get(&key) {
            return *node;
        }
        let node = self.parent.len();
        self.parent.push(node);
        self.pools.insert(key, node);
        node
    }
    pub(super) fn pool_sites(&self) -> Vec<(Option<ArrayElementKind>, usize)> {
        self.pools.iter().map(|(k, n)| (*k, *n)).collect()
    }
    pub(crate) fn find(&mut self, mut node: usize) -> usize {
        while self.parent[node] != node {
            self.parent[node] = self.parent[self.parent[node]];
            node = self.parent[node];
        }
        node
    }
    pub(super) fn node(&mut self, site: Site) -> usize {
        *self.index.entry(site).or_insert_with(|| {
            self.parent.push(self.parent.len());
            self.parent.len() - 1
        })
    }
    pub(crate) fn join(&mut self, first: usize, second: usize) {
        let (first, second) = (self.find(first), self.find(second));
        self.parent[second] = first;
    }
    /// Why not the objects: a record holds its arrays in fields, which are joined by field.
    pub(super) fn tracked(&self, site: &Site) -> bool {
        site.array_like() && (site.part != 0 || !self.irrelevant.contains(&site.expr))
    }
    pub(super) fn points(&mut self, points: &Points) {
        let mut first = points.storage_top().then_some(TOP);
        let tracked: Vec<Site> = points
            .sites
            .iter()
            .filter(|site| self.tracked(site))
            .copied()
            .collect();
        for site in tracked {
            let node = self.node(site);
            match first {
                Some(first) => self.join(first, node),
                None => first = Some(node),
            }
        }
    }
}

/// Whether a location of this kind may hold an array the layout partitions: an array of
/// scalars, or a value of a kind nothing declared.
fn relevant(kind: Kind) -> bool {
    match kind {
        Kind::Unknown => true,
        Kind::Array(kind) => !kind.is_reference(),
        Kind::Typed | Kind::Other => false,
    }
}

/// The components of the arrays of scalars an `Escape` run (in its origins mode, so what code
/// outside the program supplies is a site of its own) names, for `array_layout`.
pub(crate) struct LayoutComponents {
    pub expressions: HashMap<ExprId, u32>,
    pub bindings: HashMap<BindingId, u32>,
    pub fields: HashMap<FieldId, u32>,
    pub returns: HashMap<FunctionId, u32>,
    /// The components joined with the unknown value, a promise or an exception, whose holders
    /// the compiler cannot enumerate.
    pub opaque: HashSet<u32>,
    /// The opaque components and the one joined with everything a map can hand back.
    pub pooled: HashSet<u32>,
    /// The component joined with everything an untraced array's elements can hand back.
    pub nested: HashSet<u32>,
    /// The component of each element kind's pool, for the rows of an array rebuilt from a
    /// host array.
    pub elements: HashMap<ArrayElementKind, u32>,
    /// The locations in each component, by component id.
    pub counts: Vec<usize>,
    /// The arrays, or values that may be one, that a host call answers, each with its component.
    /// No allocation expression stands for them, so nothing here says how the backend stores one.
    pub host_built: Vec<(ExprId, u32)>,
}

#[derive(Clone, Copy)]
enum Location {
    Expression(ExprId),
    Binding(BindingId),
    Field(FieldId),
    Return(FunctionId),
}

/// Whether the site stands for arrays this run cannot name one by one. Why not the result of a
/// host call, though it is no allocation either: it is one array of the program's own, and a
/// container that holds it hands it out like any row.
fn stands_for_pool(site: &Site) -> bool {
    super::is_origin(site) && site.part != super::ORIGIN_CALL
}

/// The allocations whose element kind is a reference, which no scalar-array component carries,
/// and every allocation's element kind.
fn allocation_kinds(program: &Program) -> (HashSet<ExprId>, HashMap<ExprId, ArrayElementKind>) {
    struct Allocations(HashMap<ExprId, ArrayElementKind>);
    impl Visit for Allocations {
        fn expr(&mut self, expr: &Expr) {
            let kind = match &expr.kind {
                ExprKind::Array { element, .. } => Some(*element),
                ExprKind::New { target, .. } => match target {
                    NewTarget::Array(kind)
                    | NewTarget::ArrayFromBoxedElements(kind)
                    | NewTarget::ArrayFromJagged(kind) => Some(*kind),
                    NewTarget::ArrayFromNative(kind) | NewTarget::ArrayFromNativeElements(kind) => {
                        Some(ArrayElementKind::Scalar(kind.element()))
                    }
                    NewTarget::ArrayFromNativeNulls => {
                        Some(ArrayElementKind::NullHoles(ScalarKind::String))
                    }
                    _ => None,
                },
                _ => None,
            };
            if let Some(kind) = kind {
                self.0.insert(expr.id, kind);
            }
            visit::walk_expr(self, expr);
        }
    }
    let mut allocations = Allocations(HashMap::default());
    visit::program(&mut allocations, program);
    let kinds = allocations.0.clone();
    (
        kinds
            .iter()
            .filter(|(_, kind)| kind.is_reference())
            .map(|(id, _)| *id)
            .collect(),
        kinds,
    )
}

/// An array that stores what a pool handed out (`rows.push(await f())`) is read back through
/// the pool of its elements' kind, which `stored` gives, so that pool is the source's pool too.
/// Why needed beside the stored sites joined directly: the site that stands for a pool carries no
/// array of its own.
fn join_stored_pools(
    components: &mut Components,
    escape: &Escape,
    stored: impl Fn(&Site) -> Option<ArrayElementKind>,
    pools: [(u32, usize); 3],
) {
    for ((container, slot), held) in &escape.fields {
        if *slot != Slot::Element {
            continue;
        }
        for (part, source) in pools {
            if held.sites.contains(&origin(0, part)) {
                let elements = components.pool_node(stored(container));
                components.join(elements, source);
            }
        }
    }
}

/// The element kinds of the arrays a map projection of this program hands out as values.
#[derive(Default)]
struct ArrayProjections(HashSet<ArrayElementKind>);
impl Visit for ArrayProjections {
    fn expr(&mut self, expr: &Expr) {
        if let ExprKind::Call {
            target:
                CallTarget::Host(
                    HostCall::MapToArray(kind, projection) | HostCall::MapLoop(kind, projection, _),
                ),
            ..
        } = &expr.kind
        {
            let projected = match projection {
                MapProjection::Keys => kind.key,
                MapProjection::Values => kind.value,
            };
            if let MapValueKind::Array(element) = projected {
                self.0.insert(element);
            }
        }
        visit::walk_expr(self, expr);
    }
}

/// Why an array-valued projection joins its pool to the map pool: the entry arrays it builds hold
/// the stored values, so a value read through an entry is a stored value however it was reached,
/// and the pool of its kind cannot close without the map pool.
fn join_projection_pools(components: &mut Components, program: &Program) {
    let mut projections = ArrayProjections::default();
    visit::program(&mut projections, program);
    for kind in &projections.0 {
        let pool = components.pool_node(Some(*kind));
        let map = components.node(origin(0, ORIGIN_MAP));
        components.join(pool, map);
    }
}

/// What every expression can name and its kind.
struct Expressions<'e> {
    escape: &'e Escape,
    kinds: &'e Kinds,
    function: FunctionId,
    points: HashMap<ExprId, Points>,
    expr_kinds: HashMap<ExprId, Kind>,
    /// The element kind of the arrays each used `Promise.all` collects.
    collected: HashMap<ExprId, ArrayElementKind>,
    /// The kind of each value an array this run does not follow takes.
    stored_kinds: HashMap<ExprId, Kind>,
}
impl Expressions<'_> {
    /// The kind of `expr` as a stored value. Why not its own kind alone: that of an `await`
    /// says nothing about the elements of the array it gives.
    fn stored_kind(&self, expr: &Expr) -> Kind {
        match &expr.kind {
            ExprKind::Await(inner) => self.stored_kind(inner),
            ExprKind::Conditional { yes, no, .. } => {
                self.stored_kind(yes).join(self.stored_kind(no))
            }
            ExprKind::Logical { left, right, .. } => {
                self.stored_kind(left).join(self.stored_kind(right))
            }
            _ => self.kinds.expr(expr),
        }
    }
}
impl Visit for Expressions<'_> {
    fn expr(&mut self, expr: &Expr) {
        let kind = self.kinds.expr(expr);
        self.expr_kinds.insert(expr.id, kind);
        if self.escape.stored_values.contains(&expr.id) {
            self.stored_kinds.insert(expr.id, self.stored_kind(expr));
        }
        // The array a used `Promise.all` collects has no allocation of its own to give the
        // kind of the arrays in it, which its arguments do.
        if let Some((_, held)) = super::results_call(expr).filter(|(call, _)| call.id == expr.id)
            && let ExprKind::Call { arguments, .. } = &expr.kind
        {
            let element = |kind| match kind {
                Kind::Array(element) => Some(element),
                Kind::Unknown | Kind::Typed | Kind::Other => None,
            };
            let row = match held {
                Some(results) => element(Kind::of(results))
                    .and_then(|results| element(Kind::of(results.value_type()))),
                None => arguments
                    .iter()
                    .filter_map(|argument| element(self.kinds.expr(argument)))
                    .next_back(),
            };
            if let Some(row) = row {
                self.collected.insert(expr.id, row);
            }
        }
        let points = self.escape.points(self.function, expr);
        if (points.storage_top() || !points.sites.is_empty()) && relevant(kind) {
            self.points.entry(expr.id).or_default().add(&points);
        }
        visit::walk_expr(self, expr);
    }
}

/// The points of every location, gathered from where the run keeps them: a binding's from
/// its locals and, for a module, its static; a field's from every slot, the foreign stores
/// and the union over owners an origins run keeps.
fn location_points(
    escape: &Escape,
    kinds: &Kinds,
) -> (HashMap<BindingId, Points>, HashMap<FieldId, Points>) {
    let mut binding_points: HashMap<BindingId, Points> = HashMap::default();
    for (id, held) in &escape.locals {
        if relevant(kinds.binding(*id)) {
            binding_points.entry(*id).or_default().add(held);
        }
    }
    let mut field_points: HashMap<FieldId, Points> = HashMap::default();
    for ((_, slot), held) in &escape.fields {
        if let Slot::Field(field) = slot {
            field_points.entry(*field).or_default().add(held);
        }
    }
    for (field, held) in &escape.foreign_fields {
        field_points.entry(*field).or_default().add(held);
    }
    for (field, held) in &escape.field_union {
        field_points.entry(*field).or_default().add(held);
    }
    for (place, held) in &escape.statics {
        match place {
            Static::Module(id) if relevant(kinds.binding(*id)) => {
                binding_points.entry(*id).or_default().add(held);
            }
            Static::Field(field) => {
                field_points.entry(*field).or_default().add(held);
            }
            _ => {}
        }
    }
    (binding_points, field_points)
}

/// The sites a host call's answer has, with their nodes, where the answer may be an array of
/// scalars. Why by the site and not by the call: a call a later change adds is one of these unless
/// the origins run is taught to name its result otherwise.
fn host_built(
    components: &Components,
    allocations: &HashMap<ExprId, ArrayElementKind>,
    kinds: &HashMap<ExprId, Kind>,
) -> Vec<(ExprId, usize)> {
    components
        .index
        .iter()
        .filter(|(site, _)| {
            let built = match site.kind {
                super::SiteKind::Origin => site.part == super::ORIGIN_CALL,
                super::SiteKind::Array => site.part == 0 && !allocations.contains_key(&site.expr),
                super::SiteKind::Object | super::SiteKind::Map => false,
            };
            built && kinds.get(&site.expr).copied().is_none_or(relevant)
        })
        .map(|(site, node)| (site.expr, *node))
        .collect()
}

pub(crate) fn layout(escape: &Escape, program: &Program) -> LayoutComponents {
    let kinds = Kinds::new(program);
    let (mut binding_points, mut field_points) = location_points(escape, &kinds);
    let mut expressions = Expressions {
        escape,
        kinds: &kinds,
        function: NO_FUNCTION,
        points: HashMap::default(),
        expr_kinds: HashMap::default(),
        collected: HashMap::default(),
        stored_kinds: HashMap::default(),
    };
    visit::initializers(&mut expressions, program);
    for function in program.functions.values() {
        expressions.function = function.id;
        visit::function(&mut expressions, function);
    }
    let mut expression_points = expressions.points;
    // Join the locations, in a sorted order so the component numbers do not depend on hashing.
    let (irrelevant, alloc_kinds) = allocation_kinds(program);
    let expr_kinds = expressions.expr_kinds;
    let collected = expressions.collected;
    let stored_kinds = expressions.stored_kinds;
    let mut components = Components::new(irrelevant);
    let mut locations: Vec<(Location, Points)> = Vec::new();
    let mut sorted: Vec<ExprId> = expression_points.keys().copied().collect();
    sorted.sort_by_key(|id| id.0);
    locations.extend(sorted.into_iter().map(|id| {
        (
            Location::Expression(id),
            expression_points.remove(&id).unwrap(),
        )
    }));
    let mut sorted: Vec<BindingId> = binding_points.keys().copied().collect();
    sorted.sort_by_key(|id| id.0);
    locations.extend(
        sorted
            .into_iter()
            .map(|id| (Location::Binding(id), binding_points.remove(&id).unwrap())),
    );
    let mut sorted: Vec<FieldId> = field_points
        .keys()
        .filter(|id| relevant(kinds.field(**id)))
        .copied()
        .collect();
    sorted.sort_by_key(|id| id.0);
    locations.extend(
        sorted
            .into_iter()
            .map(|id| (Location::Field(id), field_points.remove(&id).unwrap())),
    );
    let mut sorted: Vec<FunctionId> = escape
        .returns
        .keys()
        .filter(|id| relevant(kinds.ret(**id)))
        .copied()
        .collect();
    sorted.sort_by_key(|id| id.0);
    for id in sorted {
        locations.push((Location::Return(id), escape.returns[&id].clone()));
    }
    // The pool a location joins for the elements origin site in its points (what a read of
    // an untraced array's elements answers), and for the map origin site (where the entry
    // arrays a projection builds belong): the pool of the location's own element kind, or the
    // unknown pool.
    let location_key = |location: &Location| -> Option<ArrayElementKind> {
        let kind = match location {
            Location::Expression(id) => expr_kinds.get(id).copied().unwrap_or(Kind::Unknown),
            Location::Binding(binding) => kinds.binding(*binding),
            Location::Field(field) => kinds.field(*field),
            Location::Return(function) => kinds.ret(*function),
        };
        match kind {
            Kind::Array(kind) => Some(kind),
            _ => None,
        }
    };
    let mut pool_keys: Vec<Option<Option<ArrayElementKind>>> = Vec::with_capacity(locations.len());
    for (location, points) in &mut locations {
        let mut key: Option<Option<ArrayElementKind>> = None;
        if points.sites.remove(&origin(0, ORIGIN_ELEMENTS)) {
            key = Some(location_key(location));
        }
        // Why both pools: the map origin site answers a stored value, which is any array the
        // program or outside code put in a map, and an entry array a projection builds, which
        // belongs to the pool of its elements' kind. Which one a location holds is not told
        // apart, since a value reaches it through calls, `new`, elements and loops.
        if points.sites.contains(&origin(0, ORIGIN_MAP)) {
            key = Some(location_key(location));
        }
        // An array a pool handed out, stored where this run does not follow (`splice`), is read
        // back through the pool of its elements' kind.
        if let Location::Expression(expr) = location
            && stored_kinds.contains_key(expr)
            && [ORIGIN_MAP, ORIGIN_EXCEPTION, ORIGIN_PROMISE]
                .iter()
                .any(|part| points.sites.contains(&origin(0, *part)))
        {
            key = Some(match location {
                Location::Expression(expr) => match stored_kinds.get(expr) {
                    Some(Kind::Array(kind)) => Some(*kind),
                    _ => None,
                },
                _ => None,
            });
        }
        pool_keys.push(key);
    }
    // The pool a stored value belongs to, by the kind of the site that stands for it.
    let site_key = |site: &Site| -> Option<ArrayElementKind> {
        if site.part == 0
            && let Some(kind) = alloc_kinds.get(&site.expr)
        {
            return Some(*kind);
        }
        let kind = if site.part == ORIGIN_PARAMETER {
            kinds.binding(BindingId(site.expr.0))
        } else if site.part == ORIGIN_FIELD || site.part == ORIGIN_STATIC {
            kinds.field(FieldId(site.expr.0))
        } else {
            expr_kinds.get(&site.expr).copied().unwrap_or(Kind::Unknown)
        };
        match kind {
            Kind::Array(kind) => Some(kind),
            _ => None,
        }
    };
    for (_, points) in &locations {
        components.points(points);
    }
    // The pools: what a read of an unknown value, a map, an untraced array's elements, a
    // promise or an exception can hand back. Why the tracked element stores join the elements
    // pool and not only the untraced ones: a read through a container this run does not follow
    // (a spread's copy, a host array's rows) answers that pool and can name any of them.
    let pool = |components: &mut Components, sites: &HashSet<Site>, part: u32| {
        let pool = components.node(origin(0, part));
        for site in sites {
            if site.array_like() && components.tracked(site) {
                let node = components.node(*site);
                components.join(pool, node);
            }
        }
        pool
    };
    for site in &escape.pooled_in {
        if site.array_like() && components.tracked(site) {
            let node = components.node(*site);
            components.join(TOP, node);
        }
    }
    let map = pool(&mut components, &escape.map_in, ORIGIN_MAP);
    for site in &escape.elements_in {
        if site.array_like() && !stands_for_pool(site) && components.tracked(site) {
            let pool = components.pool_node(site_key(site));
            let node = components.node(*site);
            components.join(pool, node);
        }
    }
    for ((_, slot), held) in &escape.fields {
        if *slot == Slot::Element {
            for site in &held.sites {
                // Why not the pool sites themselves: a projection's result holds the map
                // pool as its elements, and joining it would merge that pool into this one.
                if !stands_for_pool(site) && components.tracked(site) {
                    let pool = components.pool_node(site_key(site));
                    let node = components.node(*site);
                    components.join(pool, node);
                }
            }
        }
    }
    join_projection_pools(&mut components, program);
    let exception = pool(&mut components, &escape.exception_in, ORIGIN_EXCEPTION);
    let promise = pool(&mut components, &escape.promise_in, ORIGIN_PROMISE);
    join_stored_pools(
        &mut components,
        escape,
        // Why `None` for a pool's own site: it names no expression whose kind could be asked.
        |container| match site_key(container).filter(|_| !super::is_origin(container)) {
            Some(ArrayElementKind::Array(nested)) => Some(nested.element()),
            _ if super::is_origin(container) => None,
            _ => collected.get(&container.expr).copied(),
        },
        [
            (ORIGIN_MAP, map),
            (ORIGIN_EXCEPTION, exception),
            (ORIGIN_PROMISE, promise),
        ],
    );
    // Why every join before the first number: a join moves the root of a whole component, so a
    // location numbered earlier would be left in a component of its own.
    let roots: Vec<Option<usize>> = locations
        .iter()
        .zip(&pool_keys)
        .map(|((_, points), pool_key)| {
            // One node of this location: the tracked sites it can name were joined by `points`
            // above, and the unknown value when it can name one this run did not build.
            let mut root: Option<usize> = points.storage_top().then_some(TOP);
            if root.is_none() {
                for site in &points.sites {
                    if components.tracked(site) {
                        root = Some(components.node(*site));
                        break;
                    }
                }
            }
            if let Some(key) = pool_key {
                let pool = components.pool_node(*key);
                match root {
                    Some(node) => components.join(pool, node),
                    None => root = Some(pool),
                }
            }
            root
        })
        .collect();
    let mut ids: HashMap<usize, u32> = HashMap::default();
    let mut out = LayoutComponents {
        expressions: HashMap::default(),
        bindings: HashMap::default(),
        fields: HashMap::default(),
        returns: HashMap::default(),
        opaque: HashSet::default(),
        pooled: HashSet::default(),
        nested: HashSet::default(),
        elements: HashMap::default(),
        counts: Vec::new(),
        host_built: Vec::new(),
    };
    for ((location, _), root) in locations.iter().zip(roots) {
        let Some(root) = root else {
            continue;
        };
        let root = components.find(root);
        let id = *ids.entry(root).or_insert_with(|| {
            out.counts.push(0);
            (out.counts.len() - 1) as u32
        });
        out.counts[id as usize] += 1;
        match location {
            Location::Expression(expr) => {
                out.expressions.insert(*expr, id);
            }
            Location::Binding(binding) => {
                out.bindings.insert(*binding, id);
            }
            Location::Field(field) => {
                out.fields.insert(*field, id);
            }
            Location::Return(function) => {
                out.returns.insert(*function, id);
            }
        }
    }
    let classify = |node: usize, components: &mut Components| {
        let root = components.find(node);
        ids.get(&root).copied()
    };
    let top = classify(TOP, &mut components);
    let exception_id = classify(exception, &mut components);
    let promise_id = classify(promise, &mut components);
    out.opaque
        .extend([top, exception_id, promise_id].into_iter().flatten());
    // An alias (including a return or a stored alternative) cannot use
    // a narrower representation than the storage visible to the peer.
    for site in &escape.foreign_writable {
        if let Some(&node) = components.index.get(site) {
            out.opaque.extend(classify(node, &mut components));
        }
    }
    for (expr, node) in host_built(&components, &alloc_kinds, &expr_kinds) {
        if let Some(id) = classify(node, &mut components) {
            out.host_built.push((expr, id));
        }
    }
    out.pooled.extend(out.opaque.iter().copied());
    out.pooled.extend(classify(map, &mut components));
    for (key, node) in components.pool_sites() {
        match (key, classify(node, &mut components)) {
            (Some(kind), Some(id)) => {
                out.nested.insert(id);
                out.elements.insert(kind, id);
            }
            // Why the unknown pool is pooled and opaque: a read of an element of a kind
            // nothing declared can name any array, as the unknown value can.
            (None, Some(id)) => {
                out.pooled.insert(id);
                out.opaque.insert(id);
            }
            _ => {}
        }
    }
    out
}
