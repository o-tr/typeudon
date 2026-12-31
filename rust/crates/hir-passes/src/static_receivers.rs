//! Give a static member that depends on its receiver class a body for each class it is reached
//! through.
//!
//! `Sub.m()` runs `m` with `Sub` as `this`, so the `this.n` it reads and the `this.k()` it calls
//! are the ones `Sub` finds along its `extends` chain, not the declaring class's when a class in
//! between declares them again. The frontend lowers each static method, accessor and function that
//! reads a static `this` or `super` once, lists each lexical site (`Objects::static_this` and
//! `Objects::static_super`) and each site's receiver class (`Objects::static_receivers` and
//! `Objects::static_accessor_receivers`). This pass copies the body for each receiver class,
//! retargets calls to the copies, and resolves each field and method in a copy by name from the
//! receiver class. `this.m()` dispatches through the receiver class; `super.m()` keeps the
//! declaration the checker found, with the receiver class as `this`. `x instanceof this` in a
//! copy tests for the receiver class (`Objects::static_this_tests`). A name a class between
//! declares again in another form (a method as a field, a getter without its setter) is refused.
//!
//! Why a copy and not a second lowering of the body: identities of functions, bindings and the
//! facts about them are source offsets, so two lowerings of one body would collide. Why by name
//! along the chain and not the checker's answer for the site: the checker answers once per site,
//! for the class the member was declared in, before a copy gives it another receiver class.
use super::method_forwarding::{CallLayouts, Forwarders, Selection};
use super::rest_packing::RestPacking;
use super::split_entries::{Copies, Next, copy_sliced_function_as_recorded};
use anyhow::{Result, anyhow};
use std::collections::BTreeSet;
use typeudon_hir::visit::{self, Visit};
use typeudon_hir::visit_mut::{self, VisitMut};
use typeudon_hir::{HashMap, HashSet, *};

/// The class and name each static member goes by.
struct Members {
    methods: HashMap<FunctionId, (ShapeId, MemberName)>,
    fields: HashMap<BindingId, (ShapeId, String)>,
    /// The getters and setters among `methods`.
    accessors: HashSet<FunctionId>,
}

/// The copies, made when a call reaches a body that reads the receiver class through another one.
struct Demand<'a> {
    next: &'a mut Next,
    copies: HashMap<(ShapeId, FunctionId), FunctionId>,
    /// The copies whose bodies are still to be made: the class, the original, the copy.
    pending: Vec<(ShapeId, FunctionId, FunctionId)>,
    forwarders: Forwarders,
    failed: Option<anyhow::Error>,
}

impl Demand<'_> {
    fn copy(&mut self, class: ShapeId, origin: FunctionId) -> FunctionId {
        if let Some(&copy) = self.copies.get(&(class, origin)) {
            return copy;
        }
        match self.next.reserve_function() {
            Ok(copy) => {
                self.copies.insert((class, origin), copy);
                self.pending.push((class, origin, copy));
                copy
            }
            Err(error) => {
                self.failed.get_or_insert(error);
                origin
            }
        }
    }
}

fn span(expr: &Expr) -> (u32, u32) {
    (expr.origin.start, expr.origin.end)
}

/// The class whose static member the code of a function reads, found by the first `this` or
/// `super` site of a static member in it.
struct LexicalClass<'a> {
    this: &'a HashMap<u32, ShapeId>,
    super_sites: &'a HashMap<u32, ShapeId>,
    tests: &'a HashMap<(u32, u32), StaticThisTest>,
    class: Option<ShapeId>,
}

impl Visit for LexicalClass<'_> {
    fn expr(&mut self, expr: &Expr) {
        if self.class.is_none() {
            self.class = self
                .this
                .get(&expr.origin.start)
                .or_else(|| self.super_sites.get(&expr.origin.start))
                .copied()
                .or_else(|| self.tests.get(&span(expr)).map(|test| test.declaring));
        }
        visit::walk_expr(self, expr);
    }
}

fn lexical_class(
    function: &Function,
    this: &HashMap<u32, ShapeId>,
    super_sites: &HashMap<u32, ShapeId>,
    tests: &HashMap<(u32, u32), StaticThisTest>,
) -> Option<ShapeId> {
    let mut scan = LexicalClass {
        this,
        super_sites,
        tests,
        class: None,
    };
    visit::function(&mut scan, function);
    scan.class
}

/// What one function does with the receiver class it was lowered for.
#[derive(Default)]
struct Uses {
    /// The calls the program writes to functions that are no static member: a call-only local
    /// function, made where the receiver class is the caller's.
    written_calls: Vec<FunctionId>,
    /// The static members read or called through `this`.
    this_names: Vec<MemberName>,
    /// The static members called through `super`, which keep this receiver class as `this`.
    super_calls: Vec<FunctionId>,
    /// Whether a `this` or `super` here runs with whichever class its member is called on.
    receiver_varies: bool,
    /// The `instanceof this` tests here, by span.
    tests: Vec<(u32, u32)>,
    /// The static members called here, each with the class it is reached through.
    reaches: Vec<(FunctionId, ShapeId)>,
}

struct Scan<'a> {
    members: &'a Members,
    this: &'a HashMap<u32, ShapeId>,
    super_sites: &'a HashMap<u32, ShapeId>,
    initializer_this: &'a HashSet<u32>,
    tests: &'a HashMap<(u32, u32), StaticThisTest>,
    receivers: &'a HashMap<u32, ShapeId>,
    accessor_receivers: &'a HashMap<u32, ShapeId>,
    uses: Uses,
}

impl Scan<'_> {
    fn field(&mut self, binding: &BindingId, at: u32) {
        if self.this.contains_key(&at)
            && let Some((_, name)) = self.members.fields.get(binding)
        {
            self.uses
                .this_names
                .push(MemberName::Property(name.clone()));
        }
    }
}

impl Visit for Scan<'_> {
    fn expr(&mut self, expr: &Expr) {
        let at = expr.origin.start;
        self.uses.receiver_varies |= self.super_sites.contains_key(&at)
            || self.this.contains_key(&at) && !self.initializer_this.contains(&at);
        if self.tests.contains_key(&span(expr)) {
            self.uses.tests.push(span(expr));
        }
        match &expr.kind {
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                ..
            } => {
                if let Some((_, name)) = self.members.methods.get(function) {
                    let named = if self.members.accessors.contains(function) {
                        self.accessor_receivers
                    } else {
                        self.receivers
                    };
                    if let Some(class) = named.get(&at) {
                        self.uses.reaches.push((*function, *class));
                    }
                    if self.this.contains_key(&at) {
                        self.uses.this_names.push(name.clone());
                    } else if self.super_sites.contains_key(&at) {
                        self.uses.super_calls.push(*function);
                    }
                } else if expr.origin.end != 0 {
                    // The dispatch of a function held as a value is written by the compiler
                    // and has no source span.
                    self.uses.written_calls.push(*function);
                }
            }
            ExprKind::Module(binding)
            | ExprKind::Assign {
                target: Place::Module(binding),
                ..
            }
            | ExprKind::Update {
                target: Place::Module(binding),
                ..
            } => self.field(binding, at),
            _ => {}
        }
        visit::walk_expr(self, expr);
    }
}

/// Give a body that calls a local function reading the receiver class that class too, so that it
/// is copied along with the function it calls.
fn spread_to_callers(
    uses: &HashMap<FunctionId, Uses>,
    receiver_classes: &mut HashMap<FunctionId, ShapeId>,
) {
    let mut callers: HashMap<FunctionId, Vec<FunctionId>> = HashMap::default();
    for (caller, used) in uses {
        for callee in &used.written_calls {
            callers.entry(*callee).or_default().push(*caller);
        }
    }
    let mut pending: Vec<FunctionId> = receiver_classes.keys().copied().collect();
    pending.sort_unstable();
    while let Some(callee) = pending.pop() {
        let class = receiver_classes[&callee];
        for caller in callers.get(&callee).into_iter().flatten() {
            if !receiver_classes.contains_key(caller) {
                receiver_classes.insert(*caller, class);
                pending.push(*caller);
            }
        }
    }
}

/// Refuse a function held as a value that reads through `this` a member some subclass declares
/// again. Why not copied: a function value is a number that names one body, so it cannot name one
/// body for each class the member that makes it is called on.
fn refuse_overridden_function_values(
    statics: &HashMap<ShapeId, StaticClass>,
    members: &Members,
    uses: &HashMap<FunctionId, Uses>,
    receiver_classes: &HashMap<FunctionId, ShapeId>,
    tests: &HashMap<(u32, u32), StaticThisTest>,
    reached: &HashSet<ShapeId>,
) -> Result<()> {
    let written: HashSet<FunctionId> = uses
        .values()
        .flat_map(|used| used.written_calls.iter().copied())
        .collect();
    let mut values: Vec<(FunctionId, ShapeId)> = receiver_classes
        .iter()
        .filter(|(id, _)| !members.methods.contains_key(id) && !written.contains(id))
        .map(|(id, class)| (*id, *class))
        .collect();
    values.sort_unstable_by_key(|(id, _)| *id);
    // The class and the classes it extends, nearest first.
    let chain = |class: ShapeId| {
        std::iter::successors(Some(class), |at| statics.get(at)?.base).take(statics.len())
    };
    let declaring = |class: ShapeId, name: &MemberName| {
        chain(class).find(|at| {
            statics.get(at).is_some_and(|own| {
                own.methods.iter().any(|(each, _)| each == name)
                    || own.fields.iter().any(|(each, _)| name.is_property(each))
            })
        })
    };
    for (value, class) in values {
        // A function made by a static initializer has the declaring class as `this` for good.
        let mut own = vec![value];
        let mut visited = HashSet::default();
        let mut varies = false;
        let mut tested = false;
        while let Some(id) = own.pop() {
            if let Some(used) = uses.get(&id)
                && visited.insert(id)
            {
                varies |= used.receiver_varies;
                // Whether a class that reaches such code extends the one the test names.
                tested |= used
                    .tests
                    .iter()
                    .filter_map(|at| tests.get(at))
                    .any(|test| {
                        reached.iter().any(|class| {
                            *class != test.declaring && test.headers.contains_key(class)
                        })
                    });
                own.extend(&used.written_calls);
            }
        }
        if tested {
            return Err(Unsupported::reject(
                "a function held as a value tests `instanceof this` in a static member, and a subclass reaches static members: call the function where it is written, or name the class",
            ));
        }
        if !varies {
            continue;
        }
        // What the function reads, through the functions and static members it calls.
        let mut names = HashSet::default();
        let mut seen = HashSet::default();
        let mut pending = vec![value];
        while let Some(id) = pending.pop() {
            if !seen.insert(id) {
                continue;
            }
            let Some(used) = uses.get(&id) else { continue };
            pending.extend(&used.written_calls);
            pending.extend(&used.super_calls);
            for name in &used.this_names {
                names.insert(name);
                if let Some(own) = declaring(class, name).and_then(|at| statics.get(&at)) {
                    pending.extend(
                        own.methods
                            .iter()
                            .filter(|(each, _)| each == name)
                            .map(|(_, function)| *function),
                    );
                }
            }
        }
        let mut names: Vec<&MemberName> = names.into_iter().collect();
        names.sort_unstable();
        for name in names {
            if statics.keys().any(|sub| {
                chain(*sub).any(|at| at == class) && declaring(*sub, name) != declaring(class, name)
            }) {
                let name = name.property().unwrap_or_default();
                return Err(Unsupported::reject(format!(
                    "a function held as a value reads `this.{name}` in a static member, and a subclass declares `{name}` again: call the function where it is written, or name the class"
                )));
            }
        }
    }
    Ok(())
}

pub fn resolve(
    program: &mut Program,
    copies: &mut Copies,
    rest_parameters: &HashSet<FunctionId>,
) -> Result<()> {
    if program.objects.statics.is_empty()
        && program.objects.static_receivers.is_empty()
        && program.objects.static_accessor_receivers.is_empty()
    {
        return Ok(());
    }
    let statics = program.objects.statics.clone();
    let members = Members {
        accessors: statics
            .values()
            .flat_map(|own| own.accessors.iter().copied())
            .collect(),
        methods: statics
            .iter()
            .flat_map(|(class, own)| {
                own.methods
                    .iter()
                    .map(|(name, function)| (*function, (*class, name.clone())))
            })
            .collect(),
        fields: statics
            .iter()
            .flat_map(|(class, own)| {
                own.fields
                    .iter()
                    .map(|(name, binding)| (*binding, (*class, name.clone())))
            })
            .collect(),
    };
    let this = std::mem::take(&mut program.objects.static_this);
    let super_sites = std::mem::take(&mut program.objects.static_super);
    let tests = std::mem::take(&mut program.objects.static_this_tests);
    // The class each body belongs to: a static member's declaring class, or the class of the
    // lexical `this`/`super` of a lifted closure when the body is no static member itself.
    let mut receiver_classes: HashMap<FunctionId, ShapeId> = HashMap::default();
    for id in program.functions.keys().copied() {
        let Some(function) = program.functions.get(&id) else {
            continue;
        };
        if let Some(class) = lexical_class(function, &this, &super_sites, &tests) {
            receiver_classes.insert(id, class);
        }
    }
    let sites: BTreeSet<u32> = this
        .keys()
        .chain(super_sites.keys())
        .copied()
        .chain(tests.keys().map(|(start, _)| *start))
        .collect();
    let scan = || Scan {
        members: &members,
        this: &this,
        super_sites: &super_sites,
        initializer_this: &program.objects.static_initializer_this,
        tests: &tests,
        receivers: &program.objects.static_receivers,
        accessor_receivers: &program.objects.static_accessor_receivers,
        uses: Uses::default(),
    };
    let uses: HashMap<FunctionId, Uses> = program
        .functions
        .iter()
        .map(|(id, function)| {
            let mut scan = scan();
            visit::function(&mut scan, function);
            (*id, scan.uses)
        })
        .collect();
    let mut initializers = scan();
    for declaration in &program.modules {
        initializers.expr(&declaration.initializer);
    }
    // The static members whose text has a `this`, `super` or `instanceof this` of a static
    // member, in them or in a function they make. Why by text and not by body: a function made
    // there is lifted out and its value is a number. A member's identity is where its name
    // starts, so its text ends before the next member's; a site of a static field or block in
    // between counts for the member before it, which only refuses more.
    let starts: BTreeSet<u32> = members.methods.keys().map(|member| member.0).collect();
    let holds_receiver = |member: FunctionId| {
        let end = starts
            .range(member.0 + 1..)
            .next()
            .copied()
            .unwrap_or(u32::MAX);
        sites.range(member.0..end).next().is_some()
    };
    // The classes a member that can tell its receiver apart is reached through.
    let reached: HashSet<ShapeId> = uses
        .values()
        .chain([&initializers.uses])
        .flat_map(|used| &used.reaches)
        .filter(|(member, _)| holds_receiver(*member))
        .map(|(_, class)| *class)
        .collect();
    spread_to_callers(&uses, &mut receiver_classes);
    refuse_overridden_function_values(
        &statics,
        &members,
        &uses,
        &receiver_classes,
        &tests,
        &reached,
    )?;
    let declared: HashMap<BindingId, ValueType> = program
        .modules
        .iter()
        .map(|declaration| (declaration.binding.id, declaration.binding.declared))
        .collect();
    let receivers = std::mem::take(&mut program.objects.static_receivers);
    let accessor_receivers = std::mem::take(&mut program.objects.static_accessor_receivers);
    let packing = RestPacking::of(program, rest_parameters);
    let layouts = CallLayouts::of(program, members.methods.keys().copied(), rest_parameters);
    let mut next = Next::after(program);
    let mut demand = Demand {
        next: &mut next,
        copies: HashMap::default(),
        pending: Vec::new(),
        forwarders: Forwarders::default(),
        failed: None,
    };
    let mut queue: Vec<FunctionId> = program.functions.keys().copied().collect();
    queue.sort_unstable();
    for declaration in &mut program.modules {
        Retarget {
            statics: &statics,
            members: &members,
            receiver_classes: &receiver_classes,
            declared: &declared,
            this: &this,
            super_sites: &super_sites,
            tests: &tests,
            receivers: &receivers,
            accessor_receivers: &accessor_receivers,
            packing: &packing,
            layouts: &layouts,
            demand: &mut demand,
            class: None,
            failed: None,
        }
        .run(|retarget| retarget.expr(&mut declaration.initializer))?;
    }
    // A copy is made when a retargeted body names it, and is retargeted in turn.
    let mut classes: HashMap<FunctionId, ShapeId> = HashMap::default();
    loop {
        while let Some((class, origin, id)) = demand.pending.pop() {
            let copy = copy_sliced_function_as_recorded(program, demand.next, origin, id, copies)?;
            program.functions.insert(id, copy);
            classes.insert(id, class);
            queue.push(id);
        }
        let Some(id) = queue.pop() else { break };
        if let Some(function) = program.functions.get_mut(&id) {
            Retarget {
                statics: &statics,
                members: &members,
                receiver_classes: &receiver_classes,
                declared: &declared,
                this: &this,
                super_sites: &super_sites,
                tests: &tests,
                receivers: &receivers,
                accessor_receivers: &accessor_receivers,
                packing: &packing,
                layouts: &layouts,
                demand: &mut demand,
                // A body that is not a copy belongs to the class it was lowered for.
                class: classes
                    .get(&id)
                    .copied()
                    .or_else(|| receiver_classes.get(&id).copied())
                    .or_else(|| members.methods.get(&id).map(|(own, _)| *own)),
                failed: None,
            }
            .run(|retarget| retarget.function(function))?;
        }
        if let Some(error) = demand.failed.take() {
            return Err(error);
        }
    }
    demand.forwarders.materialize(program, demand.next)?;
    let copies = std::mem::take(&mut demand.copies);
    program.objects.static_copies = copies
        .into_iter()
        .map(|((class, _), copy)| (copy, class))
        .collect();
    program.objects.static_this = this;
    program.objects.static_super = super_sites;
    program.objects.static_this_tests = tests;
    program.objects.static_receivers = receivers;
    program.objects.static_accessor_receivers = accessor_receivers;
    Ok(())
}

struct Retarget<'a, 'b> {
    statics: &'a HashMap<ShapeId, StaticClass>,
    members: &'a Members,
    receiver_classes: &'a HashMap<FunctionId, ShapeId>,
    declared: &'a HashMap<BindingId, ValueType>,
    this: &'a HashMap<u32, ShapeId>,
    super_sites: &'a HashMap<u32, ShapeId>,
    tests: &'a HashMap<(u32, u32), StaticThisTest>,
    receivers: &'a HashMap<u32, ShapeId>,
    accessor_receivers: &'a HashMap<u32, ShapeId>,
    packing: &'a RestPacking,
    layouts: &'a CallLayouts,
    demand: &'a mut Demand<'b>,
    /// The receiver class the body is a copy for, when it is one.
    class: Option<ShapeId>,
    failed: Option<anyhow::Error>,
}

impl Retarget<'_, '_> {
    fn run(mut self, walk: impl FnOnce(&mut Self)) -> Result<()> {
        walk(&mut self);
        self.failed.map_or(Ok(()), Err)
    }
    fn function(&mut self, function: &mut Function) {
        for parameter in &mut function.parameters {
            if let ParameterInit::Default(value) = &mut parameter.initialization {
                self.expr(value);
            }
        }
        for statement in &mut function.body.statements {
            self.stmt(statement);
        }
    }
    /// What `x instanceof this` of this copy tests for, when `expr` has the span of such a test
    /// and the copy is for another class than the declaring one. The span is that of the class
    /// test and of the presence test around it. An empty set is a known false class test; only
    /// a missing test representation must still be refused.
    fn tested(&mut self, expr: &Expr) -> Option<Vec<HeaderId>> {
        let test = self.tests.get(&span(expr))?;
        let class = self.class.filter(|class| *class != test.declaring)?;
        let own = test.headers.get(&class).cloned().flatten();
        if own.is_none() {
            self.failed.get_or_insert_with(|| {
                Unsupported::reject(
                    "`instanceof this` in a static member reached through a subclass takes a value of the base class and a subclass that is constructed: name the class instead",
                )
            });
        }
        own
    }

    /// Retarget a static field binding to the declaration the receiver class finds when it
    /// declares the field itself.
    fn retarget_field(&mut self, binding: &mut BindingId, class: ShapeId) {
        let Some((_, name)) = self.members.fields.get(binding).cloned() else {
            return;
        };
        let found = self.find(class, |own| {
            own.fields
                .iter()
                .find(|(each, _)| each == &name)
                .map(|(_, binding)| *binding)
        });
        self.same_form(class, &name, found.map(|(at, _)| at));
        let Some((_, resolved)) = found else {
            return;
        };
        if resolved == *binding {
            return;
        }
        if self.declared.get(&resolved) != self.declared.get(binding) {
            self.failed.get_or_insert_with(|| {
                anyhow!("a static member read through `this` is declared with another type in a subclass")
            });
        } else {
            *binding = resolved;
        }
    }

    /// Refuse a `this.name` of `class` that was resolved in the class `found` when a class
    /// nearer to `class` declares the name in another form: ECMAScript reads the nearest.
    fn same_form(&mut self, class: ShapeId, name: &str, found: Option<ShapeId>) {
        let nearest = self.find(class, |own| {
            (own.fields.iter().any(|(each, _)| each == name)
                || own
                    .methods
                    .iter()
                    .any(|(each, _)| each.property() == Some(name)))
            .then_some(())
        });
        if nearest.map(|(at, ())| at) != found {
            self.failed.get_or_insert_with(|| {
                Unsupported::reject(format!(
                    "`this.{name}` in a static member is declared again in a subclass in another form (a field, a method, or a getter and setter pair): declare it the same way in both"
                ))
            });
        }
    }

    /// The nearest class from `class` up that declares a static member `name`.
    fn find<T: Copy>(
        &self,
        class: ShapeId,
        pick: impl Fn(&StaticClass) -> Option<T>,
    ) -> Option<(ShapeId, T)> {
        let mut at = Some(class);
        let mut steps = 0;
        while let Some(shape) = at {
            let own = self.statics.get(&shape)?;
            if let Some(found) = pick(own) {
                return Some((shape, found));
            }
            at = own.base;
            steps += 1;
            if steps > self.statics.len() {
                return None;
            }
        }
        None
    }
}

impl VisitMut for Retarget<'_, '_> {
    fn expr(&mut self, expr: &mut Expr) {
        let at = expr.origin.start;
        let lexical_this = self.this.contains_key(&at);
        let lexical_super = self.super_sites.contains_key(&at);
        // The headers `x instanceof this` of a copy tests for, in place of the declaring class's.
        let own_test = self.tested(expr);
        match &mut expr.kind {
            ExprKind::ViewIs { headers, .. } => {
                if let Some(own) = own_test {
                    *headers = own;
                }
            }
            ExprKind::Call {
                target:
                    CallTarget::Project {
                        function,
                        kind,
                        shape: _,
                    },
                arguments,
                ..
            } => {
                if *kind == CallableKind::StaticMethod
                    && let Some((_, name)) = self.members.methods.get(function).cloned()
                {
                    let named = if self.members.accessors.contains(function) {
                        self.accessor_receivers.get(&at)
                    } else {
                        self.receivers.get(&at)
                    };
                    // Inside a copy, a `this` call is made on the copy's receiver class and a
                    // `super` call keeps the declaration the checker found with that class as
                    // `this`. A call by the name of a class is made on that class.
                    let receiver = if lexical_this || lexical_super {
                        self.class.or_else(|| named.copied())
                    } else {
                        named.copied()
                    };
                    let Some(class) = receiver else {
                        visit_mut::walk_expr(self, expr);
                        return;
                    };
                    let resolved = if lexical_this {
                        let found = self.find(class, |own| {
                            own.methods
                                .iter()
                                .find(|(each, _)| each == &name)
                                .map(|(_, function)| *function)
                        });
                        // A method declared again as a getter, or the other way round, is
                        // not called the way the call was lowered.
                        let accessor = self.members.accessors.contains(function);
                        let same = found
                            .filter(|(_, own)| self.members.accessors.contains(own) == accessor);
                        if let Some(property) = name.property() {
                            self.same_form(class, property, same.map(|(at, _)| at));
                        }
                        let resolved = found.map_or(*function, |(_, function)| function);
                        if let Err(error) = self.packing.check(&name, *function, resolved) {
                            self.failed.get_or_insert(error);
                        }
                        resolved
                    } else {
                        *function
                    };
                    let declaring = self.members.methods.get(&resolved).map(|(own, _)| *own);
                    let target = if self.receiver_classes.contains_key(&resolved)
                        && declaring != Some(class)
                    {
                        self.demand.copy(class, resolved)
                    } else {
                        resolved
                    };
                    *function = match self.demand.forwarders.select(
                        self.demand.next,
                        Selection {
                            class,
                            declared: *function,
                            resolved,
                            target,
                            count: arguments.len(),
                        },
                        self.layouts,
                    ) {
                        Ok(id) => id,
                        Err(error) => {
                            self.failed.get_or_insert(error);
                            target
                        }
                    };
                } else if self.receiver_classes.contains_key(function) {
                    // A lifted or closure function that reads a static `this` belongs to the
                    // receiver class of the body that calls it.
                    let original = self.receiver_classes[function];
                    if let Some(class) = self.class
                        && class != original
                    {
                        *function = self.demand.copy(class, *function);
                    }
                }
            }
            ExprKind::Module(binding) => {
                if let Some(class) = self.class
                    && lexical_this
                {
                    self.retarget_field(binding, class);
                }
            }
            ExprKind::Assign {
                target: Place::Module(binding),
                ..
            }
            | ExprKind::Update {
                target: Place::Module(binding),
                ..
            } => {
                if let Some(class) = self.class
                    && (lexical_this || lexical_super)
                {
                    self.retarget_field(binding, class);
                }
            }
            _ => {}
        }
        visit_mut::walk_expr(self, expr);
    }
}
