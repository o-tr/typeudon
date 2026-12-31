//! The classes whose instance can live in one fixed set of heap cells instead of an object cell array.
//!
//! An instance needs a cell array of its own only when the program can hold it as a value, or hold two
//! instances of its class at once. A class qualifies when:
//!
//! - every `new` of it initializes a local declaration (`const run = new C(...)`, which is also what
//!   normalization makes of `new C(...).run()`; a conditional's arms are alternatives, each of
//!   which constructs or calls a function that does), and each use of that local, or of a `const` copy of
//!   it (`const again = run;`, a name for the same instance), is the receiver of a field access or a
//!   method call in the same function;
//! - `this` in its constructor and methods is only such a receiver too;
//! - a view the class implements that has other implementers is dispatched on the header in the
//!   class's handle (the backend writes the header into it once), and the class answers none of the
//!   view's members through a field of the handle; a view of one class only has nothing to dispatch
//!   on, so its cast is the instance (a closure class is such a case, and `return new C(...)` in a
//!   function whose callers bind the result is a construction like a declaration);
//! - no two instances of the class can be alive at once, and no code that can run while one is
//!   alive suspends or calls an external member, which could raise an event of this behaviour that
//!   the call graph does not show.
//!
//! The instance is then never a value outside a receiver. Each construction is a declaration, and
//! `lifetime` bounds its life from the declaration to the last statement that mentions the local,
//! with the functions the calls in that stretch reach. Code that runs in that time cannot construct
//! another instance, so at most one instance is alive at a time and a single set of cells holds it.
//! A declaration that runs again in a loop makes a new local, and the previous one is out of scope
//! by then. Each construction writes every field before anything reads it, as it does for a fresh
//! cell array, so nothing a previous instance left behind can be observed.
//!
//! Why a class and not one declaration: the methods run in frames of their own and reach the instance
//! only through the receiver, so every construction of the class must use the cells the methods use.
use crate::call_graph;
use crate::hir::{
    visit::{self, Visit},
    *,
};
use crate::host_effects::host_effect;
use crate::lifetime::{self, Interval, Lifetimes};
use typeudon_hir::{HashMap, HashSet, diagnostics::Diagnostics};

/// Why a class was refused fixed cells, and the construct that did it when there is one. The first
/// reason found stays: it is the one the checks reach first, not the only one that applies.
type Declines = HashMap<ShapeId, (&'static str, Option<Origin>)>;

fn decline(declines: &mut Declines, shape: ShapeId, reason: &'static str, at: Option<Origin>) {
    declines.entry(shape).or_insert((reason, at));
}

/// The shapes that can keep their instance in fixed cells before any use is scanned, and which
/// of them have no constructor of their own.
fn candidate_shapes(
    program: &Program,
    declines: &mut Declines,
) -> (HashSet<ShapeId>, HashSet<ShapeId>) {
    let objects = &program.objects;
    let mut candidates: HashSet<ShapeId> = HashSet::default();
    for (shape, constructor) in &objects.constructors {
        if fixed_layout(program, *shape, *constructor) {
            candidates.insert(*shape);
        } else {
            decline(
                declines,
                *shape,
                "its constructor's fields differ from the class's fields",
                None,
            );
        }
    }
    // A class with no constructor of its own is built by its field defaults. The same one cell per
    // field serves it when every field is a plain value cell.
    let mut implicit: HashSet<ShapeId> = HashSet::default();
    for (shape, fields) in &objects.shapes {
        if objects.constructors.contains_key(shape) || objects.valued.contains_key(shape) {
            continue;
        }
        if fields
            .iter()
            .all(|field| matches!(field, ReadyField::Scalar(_)) && field.writable_value().is_ok())
        {
            candidates.insert(*shape);
            implicit.insert(*shape);
        }
    }
    let remote: Vec<_> = candidates
        .iter()
        .copied()
        .filter(|&shape| objects.owner_reference(shape) || objects.remote_reference_shape(shape))
        .collect();
    for shape in remote {
        candidates.remove(&shape);
        decline(
            declines,
            shape,
            "a published owner-bound reference needs its actual allocation",
            None,
        );
    }
    // A view with several classes dispatches on the shape header of the handle. A fixed class gives
    // the view a handle that holds nothing else (the backend writes the header once), so the
    // dispatch reads the header and calls the class's method, which reaches its fields in the
    // fixed cells. A member that reads a field through the handle at the field's offset has no such
    // cell to read, so a class that answers one is refused.
    for view in objects.views.values() {
        if view.implementations.len() < 2 {
            continue;
        }
        for (shape, targets) in &view.implementations {
            if targets
                .values()
                .any(|target| matches!(target, ViewTarget::Field(_) | ViewTarget::FieldCall(_)))
                && candidates.remove(shape)
            {
                decline(
                    declines,
                    *shape,
                    "a view of several classes reads one of its fields through the handle",
                    None,
                );
            }
        }
    }
    for object in &objects.persistent {
        if candidates.remove(&object.shape) {
            decline(
                declines,
                object.shape,
                "it is a persistent object that other code holds",
                None,
            );
        }
    }
    for fields in objects.shapes.values() {
        for field in fields {
            if let ReadyField::Object(child) = field
                && candidates.remove(&child.shape)
            {
                decline(
                    declines,
                    child.shape,
                    "it is a field of another object",
                    None,
                );
            }
        }
    }
    (candidates, implicit)
}

/// Reports each class whose instance is not held in fixed cells, at every place it is built.
fn record_declines(
    diagnostics: &Diagnostics,
    news: HashMap<ShapeId, Vec<Origin>>,
    declines: &Declines,
) {
    if diagnostics.missed.enabled() {
        for (shape, origins) in news {
            if let Some((reason, at)) = declines.get(&shape) {
                for origin in origins {
                    diagnostics.missed.record(
                        "fixed-object",
                        origin,
                        format!("class instance not held in fixed cells: {reason}"),
                        *at,
                    );
                }
            }
        }
    }
}

/// A class and the places that build it, which `split_instances` can give classes of their own.
pub struct ClassSites {
    pub shape: ShapeId,
    pub sites: Vec<BoundSite>,
}

/// A local that holds one instance of a `ClassSites` class.
pub struct BoundSite {
    pub binding: BindingId,
    pub function: FunctionId,
    /// The function the local is bound from, when its initializer is a call and not `new`.
    pub factory: Option<FunctionId>,
    /// The integer each constructor argument is, where it is one constant; empty for a factory.
    pub constants: Vec<Option<i64>>,
}

/// The fixed classes and the classes whose sites are worth telling apart.
pub struct Sites {
    pub fixed: HashSet<ShapeId>,
    /// The classes that would be fixed but for instances alive together.
    pub overlapping: Vec<ClassSites>,
    /// The fixed classes built at more than one site.
    pub apart: Vec<ClassSites>,
}

pub fn analyze(
    program: &Program,
    call_graph: &call_graph::Analysis,
    index: &flow::Index<'_>,
    suspending: &HashSet<FunctionId>,
    diagnostics: &Diagnostics,
) -> HashSet<ShapeId> {
    analyze_sites(program, call_graph, index, suspending, diagnostics).fixed
}

/// Constructor-scoped receiver facts from the same scan that decides fixed object layouts.
pub struct ConstructionReceivers<'p> {
    program: &'p Program,
    isolated: HashSet<FunctionId>,
}

/// Starting with the fresh receiver supplied by construction, this callable cannot publish it
/// in its field initializers, defaults, or body, including paths that throw. This says nothing
/// about its fields at an exit or whether this is the only way to build that shape.
pub struct UnpublishedReceiver<'p> {
    program: &'p Program,
    constructor: &'p Function,
}

impl<'p> ConstructionReceivers<'p> {
    /// A rewrite can reuse both the shape and callable IDs. The old scan cannot speak for the
    /// rewritten body or for a detached copy of the function.
    pub fn unpublished(
        &self,
        program: &Program,
        constructor: &Function,
    ) -> Option<UnpublishedReceiver<'p>> {
        if !self.isolated.contains(&constructor.id) {
            return None;
        }
        let proof = UnpublishedReceiver {
            program: self.program,
            constructor: self.program.functions.get(&constructor.id)?,
        };
        proof.applies_to(program, constructor).then_some(proof)
    }
}

impl UnpublishedReceiver<'_> {
    fn applies_to(&self, program: &Program, constructor: &Function) -> bool {
        std::ptr::eq(self.program, program) && std::ptr::eq(self.constructor, constructor)
    }
}

/// Issue the same proof for nominated constructors only, without building a second index
/// or walking the rest of the program. Nomination does not grant a receiver fact.
pub fn construction_receivers_for<'p>(
    index: &flow::Index<'p>,
    nominated: impl IntoIterator<Item = FunctionId>,
) -> ConstructionReceivers<'p> {
    let program = index.program();
    let mut isolated = HashSet::default();
    let mut nominated: Vec<_> = nominated.into_iter().collect();
    if !nominated.is_empty() {
        nominated.sort_unstable();
        nominated.dedup();
        let owners = constructor_owners(program);
        let mut scan = Scan::new(&owners, false);
        for id in nominated {
            if let Some(function) = program.functions.get(&id)
                && direct_constructor(index, id, function)
                && scan.scan_function(id, function, true)
            {
                isolated.insert(id);
            }
        }
    }
    ConstructionReceivers { program, isolated }
}

fn constructor_owners(program: &Program) -> HashMap<FunctionId, ShapeId> {
    program
        .objects
        .constructors
        .iter()
        .map(|(shape, constructor)| (*constructor, *shape))
        .collect()
}

fn direct_constructor(index: &flow::Index<'_>, id: FunctionId, function: &Function) -> bool {
    // Defaults and field initializers are indexed too. No indexed call, async body, or
    // opaque effect (checked by Scan) qualifies, even without later suspension summaries.
    function.kind == CallableKind::Constructor
        && !function.is_async
        && function
            .object_shape
            .is_some_and(|shape| index.program().objects.constructors.get(&shape) == Some(&id))
        && index.function_unit(id).is_some()
        && index.calls(id).is_empty()
}

/// The fixed classes, with the sites of those and of the ones that overlap.
pub fn analyze_sites(
    program: &Program,
    call_graph: &call_graph::Analysis,
    index: &flow::Index<'_>,
    suspending: &HashSet<FunctionId>,
    diagnostics: &Diagnostics,
) -> Sites {
    let objects = &program.objects;
    let mut declines = Declines::default();
    let (mut candidates, implicit) = candidate_shapes(program, &mut declines);
    let owners = constructor_owners(program);
    let mut scan = Scan::new(&owners, diagnostics.missed.enabled());
    scan.locals = crate::loop_summary::immutable_integer_locals(program);
    for declaration in &program.modules {
        scan.expr(&declaration.initializer);
    }
    for field in &program.fields {
        if let FieldInitializer::Runtime(value) = &field.initializer {
            scan.expr(value);
        }
    }
    for object in &objects.persistent {
        if let Some(value) = &object.initializer {
            scan.expr(value);
        }
    }
    let mut members: HashMap<ShapeId, Vec<FunctionId>> = HashMap::default();
    for (id, function) in &program.functions {
        if let Some(shape) = function.object_shape {
            members.entry(shape).or_default().push(*id);
        }
        scan.scan_function(*id, function, false);
    }
    let Scan {
        rejected,
        news,
        sites,
        aliases,
        mut receivers,
        mut receiver_uses,
        mut values,
        mut value_uses,
        mut passes,
        returns,
        call_sites,
        discards,
        value_calls,
        mut constants,
        ..
    } = scan;
    let mut sites = sites;
    let copies = merge_copies(
        &aliases,
        &mut values,
        &mut value_uses,
        &mut receivers,
        &mut receiver_uses,
        &mut passes,
    );
    // A function that returns only locals constructed in it, which every caller binds to a local or
    // drops, hands out the instance without ever making it a value: the handle that is returned is
    // the one every receiver of the class already shares.
    let view_targets: HashSet<FunctionId> = objects
        .views
        .values()
        .flat_map(|view| {
            view.implementations
                .values()
                .flat_map(|members| members.values())
        })
        .flat_map(|target| match *target {
            ViewTarget::Method(function)
            | ViewTarget::Getter(function)
            | ViewTarget::Setter(function) => vec![function],
            ViewTarget::Accessors { getter, setter } => vec![getter, setter],
            _ => Vec::new(),
        })
        .collect();
    let mut factories: HashMap<FunctionId, ShapeId> = HashMap::default();
    for (function, returned) in &returns {
        if returned.locals.is_empty() && returned.constructed.is_empty() {
            continue;
        }
        let shapes: HashSet<ShapeId> = returned
            .locals
            .iter()
            .map(|b| sites[b][0].shape)
            .chain(returned.constructed.iter().copied())
            .collect();
        // A second construction in the factory, returned or not, could be alive beside the first.
        let constructed = returned.constructed.len()
            + sites
                .values()
                .flatten()
                .filter(|site| site.function == *function)
                .count();
        let reason = if returned.other || shapes.len() != 1 || constructed != 1 {
            Some("its constructing function returns something other than that instance")
        } else if value_calls.contains_key(function)
            || view_targets.contains(function)
            || program.is_entry(*function)
        {
            Some("its constructing function is called where the result is a value")
        } else {
            None
        };
        match reason {
            None => {
                factories.insert(*function, *shapes.iter().next().unwrap());
            }
            Some(reason) => {
                for shape in shapes {
                    decline(
                        &mut declines,
                        shape,
                        reason,
                        value_calls.get(function).copied(),
                    );
                }
            }
        }
    }
    // The caller of such a function owns the instance from then on, and each call is where it is
    // declared. The function's own declaration is then not a second one: it runs as part of the call.
    let mut factory_sites: HashSet<BindingId> = HashSet::default();
    for function in factories.keys() {
        for binding in &returns[function].locals {
            factory_sites.insert(*binding);
        }
    }
    let mut call_declaring: Vec<(ShapeId, StmtId)> = Vec::new();
    let mut factory_of: HashMap<BindingId, FunctionId> = HashMap::default();
    for (binding, callee, function, origin) in call_sites {
        if let Some(shape) = factories.get(&callee) {
            factory_of.insert(binding, callee);
            sites.entry(binding).or_default().push(Site {
                shape: *shape,
                function,
                origin,
            });
        }
    }
    for (callee, stmt) in discards {
        if let Some(shape) = factories.get(&callee) {
            call_declaring.push((*shape, stmt));
        }
    }
    for (shape, (reason, at)) in rejected {
        decline(&mut declines, shape, reason, at);
    }
    hand_on_values(program, &passes, &mut values, &mut value_uses);
    let lifetimes = Lifetimes::new(program, index, call_graph);
    let mut declaring: HashMap<ShapeId, Vec<Interval>> = HashMap::default();
    let mut bound: HashMap<ShapeId, Vec<BoundSite>> = HashMap::default();
    let mut discarded: HashSet<ShapeId> = HashSet::default();
    let mut unbounded: HashSet<ShapeId> = HashSet::default();
    for (binding, built) in &sites {
        decline_non_local(
            &mut declines,
            binding,
            built,
            &Uses {
                values: &values,
                value_uses: &value_uses,
                receivers: &receivers,
                receiver_uses: &receiver_uses,
            },
        );
        if !factory_sites.contains(binding) {
            let held = copies.get(binding).map_or(&[][..], Vec::as_slice);
            // The arms of one declaration are alternatives: a class built in several of them is
            // built once per run of the declaration, so it has one interval.
            let shapes: HashSet<ShapeId> = built.iter().map(|site| site.shape).collect();
            for shape in shapes {
                match lifetimes.declared_through(*binding, held) {
                    Some(interval) => {
                        declaring.entry(shape).or_default().push(interval);
                        // Why only a declaration with one arm: a copy of the class is for one
                        // construction.
                        if let [site] = built.as_slice() {
                            bound.entry(shape).or_default().push(BoundSite {
                                binding: *binding,
                                function: site.function,
                                factory: factory_of.get(binding).copied(),
                                constants: constants.remove(binding).unwrap_or_default(),
                            });
                        } else {
                            discarded.insert(shape);
                        }
                    }
                    None => {
                        unbounded.insert(shape);
                    }
                }
            }
        }
    }
    for (shape, stmt) in call_declaring {
        discarded.insert(shape);
        match lifetimes.dropped(stmt) {
            Some(interval) => declaring.entry(shape).or_default().push(interval),
            None => {
                unbounded.insert(shape);
            }
        }
    }
    for shape in unbounded {
        decline(
            &mut declines,
            shape,
            "an instance is built where its lifetime cannot be bounded (a reassigned local, or a declaration outside a statement list)",
            None,
        );
    }
    let lifetime_ok = |function: &FunctionId| {
        let function = &program.functions[function];
        !function.is_async && !suspending.contains(&function.id) && !leaves_call_graph(function)
    };
    // Why only a class that is constructed: an unconstructed shape (an options literal, say) would
    // cost heap cells that nothing reads.
    candidates.retain(|shape| !implicit.contains(shape) || declaring.contains_key(shape));
    let mut overlaps: Vec<ClassSites> = Vec::new();
    candidates.retain(|shape| {
        if declines.contains_key(shape) {
            return false;
        }
        match lifetime_decline(call_graph, &members, &declaring, &lifetime_ok, shape) {
            None => true,
            Some(LifetimeDecline::Overlap) => {
                // Why only when no instance can be alive beside itself: a cell set per site
                // separates different sites, and an instance built again while one lives is the
                // same site.
                if !discarded.contains(shape)
                    && declaring[shape].iter().all(|site| !site.overlaps_itself())
                    && let Some(sites) = bound.remove(shape)
                {
                    overlaps.push(class_sites(*shape, sites));
                }
                decline(
                    &mut declines,
                    *shape,
                    "another instance of the class can be alive while one is",
                    None,
                );
                false
            }
            Some(LifetimeDecline::Other(reason)) => {
                decline(&mut declines, *shape, reason, None);
                false
            }
        }
    });
    overlaps.sort_by_key(|overlap| overlap.shape);
    let mut apart: Vec<ClassSites> = candidates
        .iter()
        .filter(|shape| !discarded.contains(shape))
        .filter_map(|shape| Some(class_sites(*shape, bound.remove(shape)?)))
        .filter(|class| class.sites.len() > 1)
        .collect();
    apart.sort_by_key(|class| class.shape);
    record_declines(diagnostics, news, &declines);
    Sites {
        fixed: candidates,
        overlapping: overlaps,
        apart,
    }
}

fn class_sites(shape: ShapeId, mut sites: Vec<BoundSite>) -> ClassSites {
    sites.sort_by_key(|site| (site.function, site.binding));
    ClassSites { shape, sites }
}

/// A local handed to a project function is a value unless the callee's parameter is itself used
/// only as a receiver or handed on the same way.
fn hand_on_values(
    program: &Program,
    passes: &[(BindingId, FunctionId, usize, Origin)],
    values: &mut HashSet<BindingId>,
    value_uses: &mut HashMap<BindingId, (&'static str, Origin)>,
) {
    let parameter = |function: FunctionId, index: usize| {
        program.functions[&function]
            .parameters
            .get(index)
            .map(|parameter| parameter.binding)
    };
    loop {
        let before = values.len();
        for (binding, function, index, at) in passes {
            if parameter(*function, *index).is_none_or(|parameter| values.contains(&parameter))
                && values.insert(*binding)
            {
                value_uses.entry(*binding).or_insert((
                    "it is passed to a function that uses the parameter as a value",
                    *at,
                ));
            }
        }
        if values.len() == before {
            break;
        }
    }
}

/// What the scan found about how each local is used.
struct Uses<'a> {
    values: &'a HashSet<BindingId>,
    value_uses: &'a HashMap<BindingId, (&'static str, Origin)>,
    receivers: &'a HashMap<BindingId, Vec<FunctionId>>,
    receiver_uses: &'a HashMap<BindingId, Vec<(FunctionId, Origin)>>,
}

/// Declines the classes built into a local that is a value, or the receiver of a call or access in
/// another function.
fn decline_non_local(
    declines: &mut Declines,
    binding: &BindingId,
    built: &[Site],
    uses: &Uses<'_>,
) {
    let functions: HashSet<FunctionId> = built.iter().map(|site| site.function).collect();
    let local = !uses.values.contains(binding)
        && uses
            .receivers
            .get(binding)
            .into_iter()
            .flatten()
            .all(|function| functions.contains(function));
    if local {
        return;
    }
    for site in built {
        if uses.values.contains(binding) {
            let (reason, at) = uses
                .value_uses
                .get(binding)
                .copied()
                .unwrap_or(("it is used as a value", site.origin));
            decline(declines, site.shape, reason, Some(at));
        } else {
            let at = uses
                .receiver_uses
                .get(binding)
                .into_iter()
                .flatten()
                .find(|(function, _)| !functions.contains(function))
                .map_or(site.origin, |(_, origin)| *origin);
            decline(
                declines,
                site.shape,
                "it is the receiver of a call or access in another function",
                Some(at),
            );
        }
    }
}

/// A copy is another name for the instance: whatever it is used for, the local it copies is used
/// for, and the copy's mentions end the instance's life. Returns each local's copies.
fn merge_copies(
    aliases: &HashMap<BindingId, BindingId>,
    values: &mut HashSet<BindingId>,
    value_uses: &mut HashMap<BindingId, (&'static str, Origin)>,
    receivers: &mut HashMap<BindingId, Vec<FunctionId>>,
    receiver_uses: &mut HashMap<BindingId, Vec<(FunctionId, Origin)>>,
    passes: &mut [(BindingId, FunctionId, usize, Origin)],
) -> HashMap<BindingId, Vec<BindingId>> {
    let mut copies: HashMap<BindingId, Vec<BindingId>> = HashMap::default();
    for (copy, original) in aliases {
        copies.entry(*original).or_default().push(*copy);
        if values.contains(copy) {
            values.insert(*original);
            if let Some(used) = value_uses.get(copy).copied() {
                value_uses.entry(*original).or_insert(used);
            }
        }
        if let Some(functions) = receivers.remove(copy) {
            receivers.entry(*original).or_default().extend(functions);
        }
        if let Some(uses) = receiver_uses.remove(copy) {
            receiver_uses.entry(*original).or_default().extend(uses);
        }
    }
    for pass in passes {
        if let Some(original) = aliases.get(&pass.0) {
            pass.0 = *original;
        }
    }
    copies
}

/// Why the lifetime checks refuse a class that nothing else refused.
enum LifetimeDecline {
    /// Another instance of the class can be alive while one is.
    Overlap,
    Other(&'static str),
}

/// Why the lifetime checks refuse a class that nothing else refused, when they do.
fn lifetime_decline(
    call_graph: &call_graph::Analysis,
    members: &HashMap<ShapeId, Vec<FunctionId>>,
    declaring: &HashMap<ShapeId, Vec<Interval>>,
    lifetime_ok: &impl Fn(&FunctionId) -> bool,
    shape: &ShapeId,
) -> Option<LifetimeDecline> {
    let sites = declaring.get(shape).map(Vec::as_slice).unwrap_or_default();
    let methods = call_graph.reachable_from(members.get(shape).into_iter().flatten().copied());
    if !methods.iter().all(lifetime_ok) {
        return Some(LifetimeDecline::Other(
            "its methods can suspend, or call code outside the call graph",
        ));
    }
    for site in sites {
        if !lifetime_ok(&site.function) || !site.during().iter().all(lifetime_ok) {
            return Some(LifetimeDecline::Other(
                "code that runs while the instance is alive can suspend, or call code outside the call graph",
            ));
        }
    }
    if !lifetime::alone(sites) {
        return Some(LifetimeDecline::Overlap);
    }
    None
}

/// Whether the constructor's fields and the class's Ready fields name the same fields in the same
/// order with the same payload kind, so one cell per field serves both while and after constructing.
fn fixed_layout(program: &Program, shape: ShapeId, constructor: FunctionId) -> bool {
    let Some(fields) = &program.functions[&constructor].object_fields else {
        return false;
    };
    let ready = &program.objects.shapes[&shape];
    fields.len() == ready.len()
        && fields.iter().zip(ready).all(|(field, ready)| {
            field.identity == ready.identity()
                && ready
                    .writable_value()
                    .is_ok_and(|(ty, _)| ty.payload == field.ty.payload)
        })
}

pub(crate) use crate::hir::visit::leaves_call_graph;

/// The expression under the casts to and from a view. Why peeling is sound where it is used: a cast
/// of a candidate's value between the class and a view keeps the handle, which the view's dispatch
/// reads the header of, so it changes nothing about the value.
/// A use not named by the caller walks the whole expression, where the local is a value.
fn peel(mut expr: &Expr) -> &Expr {
    while let ExprKind::ViewUpcast {
        value,
        narrowing: false,
        ..
    }
    | ExprKind::ViewDowncast { value, .. } = &expr.kind
    {
        expr = value;
    }
    expr
}

/// A local declaration whose initializer constructs the class.
struct Site {
    shape: ShapeId,
    function: FunctionId,
    origin: Origin,
}

struct Scan<'a> {
    owners: &'a HashMap<FunctionId, ShapeId>,
    function: Option<FunctionId>,
    /// The class whose constructor or method is being scanned.
    shape: Option<ShapeId>,
    /// The current canonical constructor still qualifies for a receiver isolation certificate.
    isolated_constructor: bool,
    /// Whether `--why` wants the sites and uses that decided, which cost allocations to keep.
    report: bool,
    rejected: Declines,
    /// Every construction of each class, for the report.
    news: HashMap<ShapeId, Vec<Origin>>,
    sites: HashMap<BindingId, Vec<Site>>,
    /// The locals that are one integer wherever they are read.
    locals: HashMap<BindingId, i64>,
    /// The constant constructor arguments of each local declared from a `new`.
    constants: HashMap<BindingId, Vec<Option<i64>>>,
    /// Each local declared as a copy of a local that holds a construction, with that local.
    aliases: HashMap<BindingId, BindingId>,
    /// The functions in which each local is the receiver of a field access or a method call.
    receivers: HashMap<BindingId, Vec<FunctionId>>,
    /// The locals read or written as a value.
    values: HashSet<BindingId>,
    /// The first use of each local as a value, for the report.
    value_uses: HashMap<BindingId, (&'static str, Origin)>,
    /// The expression being visited, which a place with no origin of its own is blamed on.
    at: Origin,
    /// Where each local is a receiver, with the function it is used in, for the report.
    receiver_uses: HashMap<BindingId, Vec<(FunctionId, Origin)>>,
    /// Each local passed whole as an argument to a project function, with the callee and the
    /// parameter position.
    passes: Vec<(BindingId, FunctionId, usize, Origin)>,
    /// The returns of each function: the locals it returns whole, and whether any return
    /// has another operand.
    returns: HashMap<FunctionId, Returns>,
    /// Each local declared from a project call, with the callee and the function that declares it.
    call_sites: Vec<(BindingId, FunctionId, FunctionId, Origin)>,
    /// The function that declares each local from a project call.
    call_declared: HashMap<BindingId, FunctionId>,
    /// The function each parameter belongs to. A copy of a parameter is the parameter, so a callee
    /// that reads it only through copies still uses it as a receiver.
    parameters: HashMap<BindingId, FunctionId>,
    /// Each project call whose result is dropped, with the callee and the calling function.
    discards: Vec<(FunctionId, StmtId)>,
    /// The project functions called anywhere else, where the result is a value.
    value_calls: HashMap<FunctionId, Origin>,
}

#[derive(Default)]
struct Returns {
    locals: Vec<BindingId>,
    /// The classes constructed by a `return new C(...)`.
    constructed: Vec<ShapeId>,
    other: bool,
}

impl<'a> Scan<'a> {
    fn new(owners: &'a HashMap<FunctionId, ShapeId>, report: bool) -> Self {
        Self {
            owners,
            function: None,
            shape: None,
            isolated_constructor: false,
            report,
            at: Origin::default(),
            receiver_uses: HashMap::default(),
            rejected: Declines::default(),
            news: HashMap::default(),
            sites: HashMap::default(),
            locals: HashMap::default(),
            constants: HashMap::default(),
            aliases: HashMap::default(),
            receivers: HashMap::default(),
            values: HashSet::default(),
            value_uses: HashMap::default(),
            passes: Vec::new(),
            returns: HashMap::default(),
            call_sites: Vec::new(),
            call_declared: HashMap::default(),
            parameters: HashMap::default(),
            discards: Vec::new(),
            value_calls: HashMap::default(),
        }
    }

    fn scan_function(&mut self, id: FunctionId, function: &Function, eligible: bool) -> bool {
        self.function = Some(id);
        self.shape = function.object_shape;
        self.isolated_constructor = eligible;
        for parameter in &function.parameters {
            self.parameters.insert(parameter.binding, id);
        }
        for field in function.object_fields.iter().flatten() {
            if let Some(value) = &field.initializer {
                self.expr(value);
            }
        }
        for parameter in &function.parameters {
            if let ParameterInit::Default(value) = &parameter.initialization {
                self.expr(value);
            }
        }
        for statement in &function.body.statements {
            self.stmt(statement);
        }
        self.isolated_constructor
    }

    fn constructed(&self, target: NewTarget) -> Option<ShapeId> {
        match target {
            NewTarget::Constructor { function, shape } => {
                shape.or_else(|| self.owners.get(&function).copied())
            }
            NewTarget::Ready(shape) => Some(shape),
            _ => None,
        }
    }
    /// A nested ready allocation can run layout initializers not represented as calls of the
    /// current function. None of their effects are part of this direct-constructor proof.
    fn nested_construction(&mut self, target: NewTarget) -> Option<ShapeId> {
        let shape = self.constructed(target);
        if shape.is_some() {
            self.isolated_constructor = false;
        }
        shape
    }
    /// The local that holds the construction `local` names, when `local` is that local or a copy of
    /// it, declared in `function` as the construction is.
    fn original(&self, local: BindingId, function: FunctionId) -> Option<BindingId> {
        let original = self.aliases.get(&local).copied().unwrap_or(local);
        let constructed_here = self
            .sites
            .get(&original)
            .is_some_and(|sites| sites.iter().all(|site| site.function == function));
        // Whether a call's result is an instance is decided after the scan, by the factories; a
        // copy of it is recorded now and costs nothing when the callee turns out to be no factory.
        (constructed_here
            || self.call_declared.get(&original) == Some(&function)
            || self.parameters.get(&original) == Some(&function))
        .then_some(original)
    }
    /// The expressions a declaration's value can be, when each is a construction or a call of a
    /// project function (the arms of conditionals under the casts), with the conditionals' tests.
    /// Why only constructions and calls: any other arm is a value of unknown origin, which the
    /// local's uses would have to be checked against.
    fn arms<'e>(
        &self,
        expr: &'e Expr,
        arms: &mut Vec<&'e Expr>,
        tests: &mut Vec<&'e Expr>,
    ) -> bool {
        match &peel(expr).kind {
            ExprKind::Conditional { test, yes, no } => {
                tests.push(test);
                self.arms(yes, arms, tests) && self.arms(no, arms, tests)
            }
            ExprKind::New { target, .. } if self.constructed(*target).is_some() => {
                arms.push(peel(expr));
                true
            }
            ExprKind::Call {
                target: CallTarget::Project { .. },
                ..
            } => {
                arms.push(peel(expr));
                true
            }
            _ => false,
        }
    }
    /// One construction or project call that a local declaration's value can be.
    fn arm(&mut self, binding: BindingId, function: FunctionId, initializer: &Expr) {
        match &initializer.kind {
            ExprKind::New { target, arguments } => {
                let shape = self
                    .nested_construction(*target)
                    .expect("an arm is a known construction");
                self.sites.entry(binding).or_default().push(Site {
                    shape,
                    function,
                    origin: initializer.origin,
                });
                if self.report {
                    self.news.entry(shape).or_default().push(initializer.origin);
                }
                let constants = arguments
                    .iter()
                    .map(|argument| crate::loop_summary::constant_integer(argument, &self.locals))
                    .collect();
                self.constants.insert(binding, constants);
                for argument in arguments {
                    self.expr(argument);
                }
            }
            ExprKind::Call {
                target:
                    CallTarget::Project {
                        function: callee,
                        kind,
                        ..
                    },
                receiver,
                arguments,
            } => {
                self.at = initializer.origin;
                self.call_declared.insert(binding, function);
                self.call_sites
                    .push((binding, *callee, function, initializer.origin));
                self.project_call(*callee, *kind, receiver, arguments);
            }
            _ => unreachable!("an arm is a construction or a project call"),
        }
    }
    fn reject(&mut self, shape: ShapeId, reason: &'static str, at: Origin) {
        decline(&mut self.rejected, shape, reason, Some(at));
    }
    fn use_as_value(&mut self, binding: BindingId, reason: &'static str, at: Origin) {
        self.values.insert(binding);
        if self.report {
            self.value_uses.entry(binding).or_insert((reason, at));
        }
    }
    /// Scans the receiver and arguments of a call to a project function.
    fn project_call(
        &mut self,
        function: FunctionId,
        kind: CallableKind,
        receiver: &Option<Box<Expr>>,
        arguments: &[Expr],
    ) {
        self.isolated_constructor = false;
        if !(kind == CallableKind::ObjectMethod && self.receiver(receiver))
            && let Some(receiver) = receiver
        {
            self.expr(receiver);
        }
        for (index, argument) in arguments.iter().enumerate() {
            match peel(argument).kind {
                ExprKind::Local(binding) => {
                    self.passes
                        .push((binding, function, index, argument.origin))
                }
                _ => self.expr(argument),
            }
        }
    }
    /// Records a receiver that is `this` or a local, and returns whether it was one.
    fn receiver(&mut self, receiver: &Option<Box<Expr>>) -> bool {
        match receiver.as_deref() {
            Some(receiver) => self.receiver_of(peel(receiver)),
            None => false,
        }
    }
    /// `receiver` under its casts, recorded when it is `this` or a local.
    fn receiver_of(&mut self, receiver: &Expr) -> bool {
        match &receiver.kind {
            ExprKind::This => true,
            ExprKind::Local(binding) => {
                if let Some(function) = self.function {
                    self.receivers.entry(*binding).or_default().push(function);
                    if self.report {
                        self.receiver_uses
                            .entry(*binding)
                            .or_default()
                            .push((function, receiver.origin));
                    }
                } else {
                    self.values.insert(*binding);
                }
                true
            }
            _ => false,
        }
    }
}

impl Visit for Scan<'_> {
    fn stmt(&mut self, stmt: &Stmt) {
        if let (StmtKind::Declare(declarations), Some(function)) = (&stmt.kind, self.function) {
            for declaration in declarations {
                let initializer = peel(&declaration.initializer);
                let mut arms = Vec::new();
                let mut tests = Vec::new();
                if self.arms(initializer, &mut arms, &mut tests) {
                    for test in tests {
                        self.expr(test);
                    }
                    for arm in arms {
                        self.arm(declaration.binding.id, function, arm);
                    }
                } else if let ExprKind::Local(original) = initializer.kind
                    && !declaration.binding.mutable
                    && let Some(original) = self.original(original, function)
                {
                    self.aliases.insert(declaration.binding.id, original);
                } else {
                    self.expr(&declaration.initializer);
                }
            }
            return;
        }
        if let StmtKind::Eval(Expr {
            kind:
                ExprKind::Call {
                    target:
                        CallTarget::Project {
                            function: callee,
                            kind,
                            ..
                        },
                    receiver,
                    arguments,
                },
            origin,
            ..
        }) = &stmt.kind
            && self.function.is_some()
        {
            self.at = *origin;
            self.discards.push((*callee, stmt.id));
            self.project_call(*callee, *kind, receiver, arguments);
            return;
        }
        if let (StmtKind::Return(returned), Some(function)) = (&stmt.kind, self.function) {
            let operand = returned.as_ref().map(peel);
            if let Some(Expr {
                kind: ExprKind::New { target, arguments },
                origin,
                ..
            }) = operand
                && let Some(shape) = self.nested_construction(*target)
            {
                self.returns
                    .entry(function)
                    .or_default()
                    .constructed
                    .push(shape);
                if self.report {
                    self.news.entry(shape).or_default().push(*origin);
                }
                for argument in arguments {
                    self.expr(argument);
                }
                return;
            }
            let local = match operand {
                Some(Expr {
                    kind: ExprKind::Local(binding),
                    ..
                }) if self
                    .sites
                    .get(binding)
                    .is_some_and(|sites| sites.len() == 1 && sites[0].function == function)
                    && !self.call_declared.contains_key(binding) =>
                {
                    Some(*binding)
                }
                _ => None,
            };
            let entry = self.returns.entry(function).or_default();
            match local {
                Some(binding) => {
                    entry.locals.push(binding);
                    return;
                }
                None => entry.other = true,
            }
        }
        visit::walk_stmt(self, stmt);
    }
    fn expr(&mut self, expr: &Expr) {
        self.at = expr.origin;
        if self.isolated_constructor
            && (visit::expr_leaves_call_graph(expr)
                || matches!(expr.kind, ExprKind::Call { target: CallTarget::Host(host), .. }
                    if host_effect(&host).runs_project_code))
        {
            self.isolated_constructor = false;
        }
        match &expr.kind {
            ExprKind::Call {
                target: CallTarget::Project { function, kind, .. },
                receiver,
                arguments,
            } => {
                self.value_calls.entry(*function).or_insert(expr.origin);
                self.project_call(*function, *kind, receiver, arguments);
                return;
            }
            ExprKind::Get {
                target: FieldTarget::Object { .. },
                receiver,
            } if self.receiver(receiver) => return,
            // Reading the header of a fixed class's handle, which the backend writes, is no use
            // of the instance as a value.
            ExprKind::ViewIs { value, .. } if matches!(peel(value).kind, ExprKind::Local(_)) => {
                self.receiver_of(peel(value));
                return;
            }
            ExprKind::Local(binding) => {
                self.use_as_value(*binding, "it is read or written as a value", expr.origin);
            }
            ExprKind::New { target, .. } => {
                if let Some(shape) = self.nested_construction(*target) {
                    self.reject(
                        shape,
                        "it is not the initializer of a plain local declaration statement",
                        expr.origin,
                    );
                    if self.report {
                        self.news.entry(shape).or_default().push(expr.origin);
                    }
                }
            }
            ExprKind::Record { shape, .. } => {
                self.reject(*shape, "it is built as an object literal", expr.origin);
            }
            // Any other `this` is the instance as a value, which can outlive the call even
            // when construction ends abruptly. This is the same refusal used for fixed cells.
            ExprKind::This => {
                self.isolated_constructor = false;
                if let Some(shape) = self.shape {
                    self.reject(shape, "`this` is used as a value", expr.origin);
                }
            }
            _ => {}
        }
        visit::walk_expr(self, expr);
    }
    fn place(&mut self, place: &Place) {
        if self.isolated_constructor && visit::place_leaves_call_graph(place) {
            self.isolated_constructor = false;
        }
        match place {
            Place::Field {
                target: FieldTarget::Object { .. },
                receiver,
            } if self.receiver(receiver) => {}
            Place::Local(binding) => {
                self.use_as_value(*binding, "it is assigned to", self.at);
            }
            _ => visit::walk_place(self, place),
        }
    }
}
