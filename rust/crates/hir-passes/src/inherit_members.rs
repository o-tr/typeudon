//! Give each class that extends another its own copy of the members it inherits.
//!
//! A member of a base class is lowered once, with the layout of the base. The class that extends
//! it is a layout of its own that begins with the base's fields (the frontend writes it so), and
//! its calls and field reads name the member of the base. This pass copies every inherited member
//! that the class does not override, retargets the copy to the class, and sends the calls that
//! name the base's member to the copy: a call of `this.m()` in a copied body therefore reaches
//! the class's own `m`, and the dispatch is decided here, where the class is known, not at run
//! time.
//!
//! Why a copy and not a second lowering of the base's syntax: identities of functions, bindings
//! and the facts about them are source offsets, so two lowerings of one body would collide.
//! Why only the classes that are built are given copies: a base no `new` builds has no instance,
//! so its own functions are dropped once every class below it has taken its members. A base that
//! is built (`Class::built`) is a leaf like the classes below it and keeps its members.
use super::lower_views::result_view;
use super::method_forwarding::{CallLayouts, Forwarders, Selection};
use super::rest_packing::RestPacking;
use super::split_entries::{Copies, Next, copy_sliced_function_as_recorded};
use anyhow::{Result, anyhow, bail};
use typeudon_hir::actions::{assigned_local, declared_values};
use typeudon_hir::visit::{self, Visit};
use typeudon_hir::visit_mut::{self, VisitMut};
use typeudon_hir::{HashMap, HashSet, *};

/// A key of the member declarations already checked by the frontend.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct MemberKey(usize);

struct Owner {
    class: ShapeId,
    member: MemberKey,
    name: MemberName,
}

/// The class each declared method belongs to, by function.
type Owners = HashMap<FunctionId, Owner>;

#[derive(Default)]
struct MemberDeclarations {
    method: Option<FunctionId>,
    field_accessor: Option<FieldId>,
}

#[derive(Debug, PartialEq, Eq)]
enum AccessorOrMethod {
    Field(FieldId),
    Method(FunctionId),
}

#[derive(Default)]
struct MemberIndex {
    parents: HashMap<ShapeId, Option<ShapeId>>,
    /// The half of an accessor property that a class hides by declaring only the other one:
    /// ECMAScript finds a property by the nearest prototype that defines it, so the inherited half
    /// is not there to run.
    hidden: HashSet<(ShapeId, MemberKey)>,
    declarations: HashMap<(ShapeId, MemberKey), MemberDeclarations>,
}

impl MemberIndex {
    fn collect(classes: &HashMap<ShapeId, Class>) -> (Self, Owners) {
        fn intern<'n>(
            names: &mut HashMap<&'n MemberName, MemberKey>,
            name: &'n MemberName,
        ) -> MemberKey {
            let next = MemberKey(names.len());
            *names.entry(name).or_insert(next)
        }

        // Why borrow these names: the keys only need to share an identity while building this
        // index. Only the original method's name is kept, for naming a demanded copy later.
        let mut names = HashMap::default();
        let mut members = Self::default();
        let mut owners = Owners::default();
        for (&shape, class) in classes {
            members.parents.insert(shape, class.base);
            for (name, function) in &class.methods {
                let function = *function;
                let member = intern(&mut names, name);
                members
                    .declarations
                    .entry((shape, member))
                    .or_default()
                    .method = Some(function);
                owners.insert(
                    function,
                    Owner {
                        class: shape,
                        member,
                        name: name.clone(),
                    },
                );
            }
            for (name, field) in &class.field_accessors {
                let member = intern(&mut names, name);
                members
                    .declarations
                    .entry((shape, member))
                    .or_default()
                    .field_accessor = Some(*field);
            }
        }
        let pairs: Vec<(MemberKey, MemberKey)> = classes
            .values()
            .flat_map(|class| &class.methods)
            .filter_map(|(name, function)| {
                let MemberName::Setter(property) = name else {
                    return None;
                };
                let &getter = names.get(&MemberName::Property(property.clone()))?;
                Some((getter, owners.get(function)?.member))
            })
            .collect::<HashSet<_>>()
            .into_iter()
            .collect();
        for &shape in classes.keys() {
            for &(getter, setter) in &pairs {
                let declares = |name| members.declarations.contains_key(&(shape, name));
                let missing = match (declares(getter), declares(setter)) {
                    (true, false) => setter,
                    (false, true) => getter,
                    _ => continue,
                };
                members.hidden.insert((shape, missing));
            }
        }
        (members, owners)
    }

    /// Whether a use of `name` on an instance of `class` would have to run a half of an accessor
    /// that a class in between hides.
    fn hides(&self, class: ShapeId, name: MemberKey) -> bool {
        let mut at = Some(class);
        while let Some(shape) = at {
            if self.declarations.contains_key(&(shape, name)) {
                return false;
            }
            at = self.parents.get(&shape).copied().flatten();
            if self.hidden.contains(&(shape, name))
                && std::iter::successors(at, |above| self.parents.get(above).copied().flatten())
                    .any(|above| self.declarations.contains_key(&(above, name)))
            {
                return true;
            }
        }
        false
    }

    /// The nearest accessor field or method, with the field winning within one owner.
    fn accessor_or_method(
        &self,
        class: ShapeId,
        name: MemberKey,
    ) -> Option<(ShapeId, AccessorOrMethod)> {
        self.find_member(class, name, |member| {
            member
                .field_accessor
                .map(AccessorOrMethod::Field)
                .or_else(|| member.method.map(AccessorOrMethod::Method))
        })
    }

    /// The nearest method. An accessor field is not a method and does not stop this walk.
    fn method(&self, class: ShapeId, name: MemberKey) -> Option<(ShapeId, FunctionId)> {
        self.find_member(class, name, |member| member.method)
    }

    fn find_member<T>(
        &self,
        class: ShapeId,
        name: MemberKey,
        project: impl Fn(&MemberDeclarations) -> Option<T>,
    ) -> Option<(ShapeId, T)> {
        let mut at = Some(class);
        while let Some(shape) = at {
            if let Some(member) = self.declarations.get(&(shape, name)).and_then(&project) {
                return Some((shape, member));
            }
            // Do not look up the parent on a hit: an accessor implemented by a field at this
            // owner used to cost just one probe.
            at = *self.parents.get(&shape)?;
        }
        None
    }
}

struct Classes {
    members: MemberIndex,
    leaves: HashSet<ShapeId>,
    /// The constructors of the classes of the table.
    constructors: HashSet<FunctionId>,
    /// The methods declared with the result type this.
    this_results: HashSet<FunctionId>,
}

/// The copies of inherited methods, made when a call or a `super` call reaches one: a class gets
/// a copy of the members something names on it, not of every member it could answer to.
struct Demand<'a> {
    next: &'a mut Next,
    /// The methods declared with the result type `this`.
    this_results: &'a HashSet<FunctionId>,
    /// The copy of a method for a class, by the class and the method it is a copy of.
    copies: HashMap<(ShapeId, FunctionId), FunctionId>,
    /// The copies whose bodies are still to be made: the class, the original, the copy.
    pending: Vec<(ShapeId, FunctionId, FunctionId)>,
    /// The copies a class answers its inherited method names with.
    named: HashMap<ShapeId, HashMap<MemberName, FunctionId>>,
    /// The copies a `super(...)` call runs: a base constructor as a method of the class below.
    constructor_copies: HashSet<FunctionId>,
    /// The copies of methods declared with the result type `this`.
    this_copies: HashSet<FunctionId>,
    /// Direct retargets that need to keep the declaration's argument evaluation contract.
    forwarders: Forwarders,
    failed: Option<anyhow::Error>,
}

impl Demand<'_> {
    fn forward(&mut self, selection: Selection, layouts: &CallLayouts) -> FunctionId {
        match self.forwarders.select(self.next, selection, layouts) {
            Ok(id) => {
                if id != selection.target && self.this_results.contains(&selection.resolved) {
                    self.this_copies.insert(id);
                }
                id
            }
            Err(error) => {
                self.failed.get_or_insert(error);
                selection.target
            }
        }
    }

    fn copy(&mut self, class: ShapeId, origin: FunctionId) -> FunctionId {
        if let Some(&copy) = self.copies.get(&(class, origin)) {
            return copy;
        }
        match self.next.reserve_function() {
            Ok(copy) => {
                self.copies.insert((class, origin), copy);
                if self.this_results.contains(&origin) {
                    self.this_copies.insert(copy);
                }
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

fn mixed_local() -> anyhow::Error {
    typeudon_hir::Unsupported::reject(
        "a local in an inherited method holds `this` on one write and another value of the base class on another: use a separate local for the other value",
    )
}

fn hidden_accessor() -> anyhow::Error {
    typeudon_hir::Unsupported::reject(
        "a subclass declares only the getter or only the setter of an accessor property that is read or written through its base class, which hides the other one: declare both in the subclass",
    )
}

pub fn inherit(
    program: &mut Program,
    copies: &mut Copies,
    rest_parameters: &HashSet<FunctionId>,
) -> Result<()> {
    if program.objects.classes.is_empty() {
        return Ok(());
    }
    let bases: HashSet<ShapeId> = program
        .objects
        .classes
        .values()
        .filter_map(|class| class.base)
        .collect();
    for base in &bases {
        if !program.objects.classes.contains_key(base) {
            bail!("a base class has no entry in the class table");
        }
    }
    let constructors = program
        .objects
        .classes
        .values()
        .filter_map(|class| class.constructor)
        .collect();
    let (members, owners) = MemberIndex::collect(&program.objects.classes);
    let layouts = CallLayouts::of(program, owners.keys().copied(), rest_parameters);
    let packing = RestPacking::of(program, rest_parameters);
    let classes = Classes {
        members,
        leaves: program
            .objects
            .classes
            .keys()
            .copied()
            .filter(|shape| !bases.contains(shape) || program.objects.classes[shape].built)
            .collect(),
        constructors,
        this_results: program
            .objects
            .classes
            .values()
            .flat_map(|class| class.this_results.iter().copied())
            .collect(),
    };
    let mut next = Next::after(program);
    let mut demand = Demand {
        next: &mut next,
        this_results: &classes.this_results,
        copies: HashMap::default(),
        pending: Vec::new(),
        named: HashMap::default(),
        constructor_copies: HashSet::default(),
        this_copies: HashSet::default(),
        forwarders: Forwarders::default(),
        failed: None,
    };
    // The shape each copy was made from, by the copy.
    let mut copied_from: HashMap<FunctionId, ShapeId> = HashMap::default();
    // The function each copy was made from.
    let mut origin_of: HashMap<FunctionId, FunctionId> = HashMap::default();
    let results: HashMap<FunctionId, ValueType> = program
        .functions
        .iter()
        .filter_map(|(&id, function)| match function.return_kind {
            ReturnKind::Value(result) => Some((id, result)),
            ReturnKind::Void => None,
        })
        .collect();
    let super_calls = std::mem::take(&mut program.objects.super_calls);
    let json_this = std::mem::take(&mut program.objects.json_this);
    let named_calls = call_graph::named_calls(program, &json_this);
    for declaration in &mut program.modules {
        let mut retarget = Retarget {
            owners: &owners,
            classes: &classes,
            layouts: &layouts,
            packing: &packing,
            demand: &mut demand,
            super_calls: &super_calls,
            json_this: &json_this,
            results: &results,
            objects: &program.objects,
            class: None,
            from: None,
            locals: HashMap::default(),
        };
        retarget.expr(&mut declaration.initializer);
    }
    // A view of a base answers a method by the declaration the frontend found above the class:
    // the class's own copy of that method is the answer now. Why only the members something
    // names: a view lists every member of its interface for every class, so copying them all
    // costs inherited members times classes for calls that are never made. The members nothing
    // names leave the view, so no helper is made for them and nothing dispatches to a base.
    for view in program.objects.views.values_mut() {
        let mut unnamed = HashSet::default();
        for (id, member) in &view.members {
            let helpers = match member {
                ViewMember::Field { get, set, .. } => [Some(*get), *set],
                ViewMember::Method {
                    function, present, ..
                } => [Some(*function), *present],
            };
            if !helpers
                .iter()
                .flatten()
                .any(|helper| named_calls.contains(helper))
            {
                unnamed.insert(*id);
            }
        }
        let mut dropped = HashSet::default();
        for (shape, targets) in &mut view.implementations {
            if !classes.leaves.contains(shape) {
                continue;
            }
            for (id, target) in targets.iter_mut() {
                let functions: Vec<&mut FunctionId> = match target {
                    ViewTarget::Method(function)
                    | ViewTarget::Getter(function)
                    | ViewTarget::Setter(function) => vec![function],
                    ViewTarget::Accessors { getter, setter } => vec![getter, setter],
                    _ => continue,
                };
                for function in functions {
                    if let Some(owner) = owners.get(&*function)
                        && !unnamed.contains(id)
                        && classes.members.hides(*shape, owner.member)
                    {
                        demand.failed.get_or_insert_with(hidden_accessor);
                    }
                    if let Some(owner) = owners.get(&*function)
                        && let Some((at, resolved)) = classes.members.method(*shape, owner.member)
                    {
                        if at == *shape {
                            *function = resolved;
                        } else if unnamed.contains(id) {
                            dropped.insert(*id);
                        } else {
                            let copy = demand.copy(*shape, resolved);
                            demand
                                .named
                                .entry(*shape)
                                .or_default()
                                .insert(owner.name.clone(), copy);
                            *function = copy;
                        }
                    }
                }
            }
        }
        // A dispatch helper needs a target in every class, so the member leaves all of them.
        view.members.retain(|id, _| !dropped.contains(id));
        for targets in view.implementations.values_mut() {
            targets.retain(|id, _| !dropped.contains(id));
        }
    }
    let mut queue: Vec<FunctionId> = program.functions.keys().copied().collect();
    queue.sort_unstable();
    // A copy is made when a retargeted body names it, and is itself retargeted in turn.
    loop {
        while let Some((leaf, origin, id)) = demand.pending.pop() {
            let mut copy =
                copy_sliced_function_as_recorded(program, demand.next, origin, id, copies)?;
            copy.object_shape = Some(leaf);
            // A built base keeps its constructor as the constructor of its own layout; the copy
            // a class below runs through `super(...)` is a method on that class's instance,
            // whose fields the class's own constructor initialized.
            if copy.kind == CallableKind::Constructor {
                copy.kind = CallableKind::ObjectMethod;
                copy.object_fields = None;
            }
            program.functions.insert(id, copy);
            copied_from.insert(id, owners[&origin].class);
            origin_of.insert(id, origin);
            queue.push(id);
        }
        let Some(id) = queue.pop() else { break };
        if let Some(function) = program.functions.get_mut(&id) {
            let class = function
                .object_shape
                .filter(|shape| classes.leaves.contains(shape));
            let mut retarget = Retarget {
                owners: &owners,
                classes: &classes,
                layouts: &layouts,
                packing: &packing,
                demand: &mut demand,
                super_calls: &super_calls,
                json_this: &json_this,
                results: &results,
                objects: &program.objects,
                class,
                from: copied_from.get(&id).copied(),
                locals: HashMap::default(),
            };
            retarget.function(function);
            if let (Some(class), Some(from)) = (class, copied_from.get(&id).copied())
                && origin_of
                    .get(&id)
                    .is_some_and(|origin| classes.this_results.contains(origin))
                && let ReturnKind::Value(result) = &mut function.return_kind
            {
                *result = result.map_shapes(&|shape| if shape == from { class } else { shape });
            }
        }
        if let Some(error) = demand.failed.take() {
            return Err(error);
        }
    }
    if let Some(error) = demand.failed.take() {
        return Err(error);
    }
    demand.forwarders.materialize(program, demand.next)?;
    let named = std::mem::take(&mut demand.named);
    program
        .objects
        .constructor_methods
        .extend(std::mem::take(&mut demand.constructor_copies));
    // A call that still names a member of a base with no instance, or a field access that still
    // names its layout, was not tied to a class: the value it is made on was not followed from
    // the `this` it came from.
    let unbuilt: HashSet<ShapeId> = bases
        .iter()
        .copied()
        .filter(|shape| !classes.leaves.contains(shape))
        .collect();
    let removed: HashSet<FunctionId> = unbuilt
        .iter()
        .flat_map(|shape| {
            let class = &program.objects.classes[shape];
            class
                .methods
                .iter()
                .map(|(_, function)| *function)
                .chain(program.objects.constructors.get(shape).copied())
        })
        .collect();
    // The bases have no instance: their functions, layouts and table entries are gone with the
    // last class that took their members.
    for shape in bases.iter().filter(|shape| !classes.leaves.contains(shape)) {
        for (_, function) in &program.objects.classes[shape].methods {
            program.functions.remove(function);
        }
        if let Some(constructor) = program.objects.constructors.remove(shape) {
            program.functions.remove(&constructor);
        }
        program.objects.shapes.remove(shape);
        program.objects.headers.remove(shape);
        program.objects.classes.remove(shape);
    }
    for leaf in &classes.leaves {
        let class = program
            .objects
            .classes
            .get_mut(leaf)
            .ok_or_else(|| anyhow!("a class vanished from the class table"))?;
        class.base = None;
        if let Some(copies) = named.get(leaf) {
            class.methods.extend(
                copies
                    .iter()
                    .map(|(name, function)| (name.clone(), *function)),
            );
        }
        class.methods.sort_by_key(|(_, function)| *function);
    }
    if program
        .objects
        .classes
        .values()
        .any(|class| class.base.is_some())
    {
        bail!("a class still extends a class after its members were inherited");
    }
    if !call_graph::named_calls(program, &json_this).is_disjoint(&removed)
        || names_layout(program, &unbuilt)
    {
        return Err(typeudon_hir::Unsupported::reject(
            "a member of a base class that is never created is used on a value that cannot be tied to a subclass, such as a parameter, a field or a local that a closure reads: use it on `this` or a local that only holds `this`, or create the base class somewhere",
        ));
    }
    program.objects.super_calls = super_calls;
    Ok(())
}

/// Whether a field access of the program still names the layout of one of `shapes`.
fn names_layout(program: &Program, shapes: &HashSet<ShapeId>) -> bool {
    struct Named<'a> {
        shapes: &'a HashSet<ShapeId>,
        found: bool,
    }
    impl Named<'_> {
        fn target(&mut self, target: &FieldTarget) {
            match target {
                FieldTarget::Object { shape, .. } | FieldTarget::ObjectPresence { shape, .. } => {
                    self.found |= self.shapes.contains(shape);
                }
                FieldTarget::Builtin(_)
                | FieldTarget::MapSize(_)
                | FieldTarget::Behavior(_)
                | FieldTarget::Native(_)
                | FieldTarget::ArrayLength
                | FieldTarget::StringLength => {}
            }
        }
    }
    impl Visit for Named<'_> {
        fn expr(&mut self, expr: &Expr) {
            if let ExprKind::Get { target, .. } = &expr.kind {
                self.target(target);
            }
            visit::walk_expr(self, expr);
        }
        fn place(&mut self, place: &Place) {
            if let Place::Field { target, .. } = place {
                self.target(target);
            }
            visit::walk_place(self, place);
        }
    }
    let mut named = Named {
        shapes,
        found: false,
    };
    visit::program(&mut named, program);
    named.found
}

/// What a local of a copied body has been given.
#[derive(Clone, Copy, Default)]
struct Holds {
    /// The class of this instance, when a write gave the local this instance (`instance_class`).
    this: Option<ShapeId>,
    /// Whether a write gave it anything else.
    other: bool,
}

impl Holds {
    fn only_this(self) -> Option<ShapeId> {
        self.this.filter(|_| !self.other)
    }
}

struct Retarget<'a, 'b> {
    owners: &'a Owners,
    classes: &'a Classes,
    layouts: &'a CallLayouts,
    packing: &'a RestPacking,
    demand: &'a mut Demand<'b>,
    super_calls: &'a HashSet<u32>,
    /// The text of `JSON.stringify(this)` for each class below the method's, by call span.
    json_this: &'a HashMap<(u32, u32), Vec<(ShapeId, ExprKind)>>,
    /// The result of each declared method.
    results: &'a HashMap<FunctionId, ValueType>,
    objects: &'a Objects,
    /// The class whose member the body is, when it is one.
    class: Option<ShapeId>,
    /// The base the body was copied from: its layout is the class's now.
    from: Option<ShapeId>,
    /// What the writes seen so far put in each local of a copied body.
    locals: HashMap<BindingId, Holds>,
}

impl Retarget<'_, '_> {
    /// Read or store the field that implements the accessor `call` names on an instance of
    /// `class`; whether it did.
    fn use_accessor_field(&mut self, expr: &mut Expr, class: ShapeId, name: MemberKey) -> bool {
        let ExprKind::Call {
            receiver,
            arguments,
            ..
        } = &mut expr.kind
        else {
            return false;
        };
        if arguments.len() > 1 {
            return false;
        }
        let Some((_, AccessorOrMethod::Field(field))) =
            self.classes.members.accessor_or_method(class, name)
        else {
            return false;
        };
        let target = FieldTarget::Object {
            shape: class,
            field,
        };
        let receiver = receiver.take();
        // A setter remains an assignment, of the receiver then the value, and gives the stored
        // value as the result, not the value of any getter.
        expr.kind = match arguments.pop() {
            None => ExprKind::Get { target, receiver },
            Some(value) => ExprKind::Assign {
                operator: AssignmentOperator::Assign,
                target: Place::Field { target, receiver },
                value: Box::new(value),
            },
        };
        true
    }
    fn function(&mut self, function: &mut Function) {
        // Why: a parameter holds its argument, whatever is written to it later.
        for parameter in &function.parameters {
            self.holds_another(parameter.binding);
        }
        for parameter in &mut function.parameters {
            if let ParameterInit::Default(value) = &mut parameter.initialization {
                self.expr(value);
            }
        }
        for field in function.object_fields.iter_mut().flatten() {
            if let Some(value) = &mut field.initializer {
                self.expr(value);
            }
        }
        for statement in &mut function.body.statements {
            self.stmt(statement);
        }
        // Why after the walk: a local declared without its value is written further on.
        if let Some(from) = self.from
            && !retype_block_bindings(&mut function.body, from, &self.locals)
        {
            self.demand.failed.get_or_insert_with(mixed_local);
        }
    }
    /// The class of the instance `expr` evaluates to, when it can only be the receiver of the
    /// member whose body this is, or of a `this`-typed call: `this`, such a call, and whatever
    /// hands one of those on.
    fn instance_class(&self, expr: &Expr) -> Option<ShapeId> {
        let same = |left: &Expr, right: &Expr| {
            self.instance_class(left)
                .filter(|class| self.instance_class(right) == Some(*class))
        };
        match &expr.kind {
            ExprKind::This => self.class,
            ExprKind::Local(binding) => {
                self.locals.get(binding).and_then(|holds| holds.only_this())
            }
            ExprKind::Call {
                target:
                    CallTarget::Project {
                        function,
                        shape: Some(class),
                        ..
                    },
                ..
            } => (self.demand.this_results.contains(function)
                || self.demand.this_copies.contains(function))
            .then_some(*class),
            ExprKind::Assign {
                operator: AssignmentOperator::Assign,
                value,
                ..
            } => self.instance_class(value),
            ExprKind::Conditional { yes, no, .. } => same(yes, no),
            ExprKind::Logical { left, right, .. } => same(left, right),
            ExprKind::Call { .. }
            | ExprKind::Assign { .. }
            | ExprKind::Await(_)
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
            | ExprKind::Module(_)
            | ExprKind::Unary { .. }
            | ExprKind::Binary { .. }
            | ExprKind::Update { .. }
            | ExprKind::New { .. }
            | ExprKind::Get { .. }
            | ExprKind::Index(_)
            | ExprKind::Record { .. }
            | ExprKind::Array { .. }
            | ExprKind::Template { .. } => None,
        }
    }
    /// Note what a write puts in a local of a copied body.
    fn write_local(&mut self, binding: BindingId, value: &Expr) {
        let stored = match &value.kind {
            ExprKind::ViewUpcast { value, .. } => value,
            _ => value,
        };
        // Why `null` and `undefined` say nothing: there is no instance to call a member on.
        if self.from.is_none()
            || matches!(
                stored.kind,
                ExprKind::Literal(Literal::Null | Literal::Undefined | Literal::Unset(_))
            )
        {
            return;
        }
        let class = self.instance_class(value);
        let holds = self.locals.entry(binding).or_default();
        match class {
            Some(class) if holds.this.is_none_or(|held| held == class) => holds.this = Some(class),
            Some(_) | None => holds.other = true,
        }
    }
    fn holds_another(&mut self, binding: BindingId) {
        self.locals.entry(binding).or_default().other = true;
    }
    fn declarations(&mut self, declarations: &mut [Declaration]) {
        for declaration in declarations {
            self.expr(&mut declaration.initializer);
            self.write_local(declaration.binding.id, &declaration.initializer);
        }
    }
    fn target(&self, target: &mut FieldTarget) {
        if let (Some(class), Some(from)) = (self.class, self.from)
            && let FieldTarget::Object { shape, .. } | FieldTarget::ObjectPresence { shape, .. } =
                target
            && *shape == from
        {
            *shape = class;
        }
    }
}

impl VisitMut for Retarget<'_, '_> {
    fn stmt(&mut self, stmt: &mut Stmt) {
        // A declaration, on its own or of a `for`, is a write. Why the walk comes after: a
        // loop's test, body and update read what it declares.
        for (binding, value) in declared_values(stmt) {
            if value.is_none() {
                self.holds_another(binding);
            }
        }
        match &mut stmt.kind {
            StmtKind::Declare(declarations) => {
                self.declarations(declarations);
                return;
            }
            StmtKind::For {
                init: Some(ForInit::Declarations(declarations)),
                ..
            } => {
                let mut declared = std::mem::take(declarations);
                self.declarations(&mut declared);
                visit_mut::walk_stmt(self, stmt);
                if let StmtKind::For {
                    init: Some(ForInit::Declarations(declarations)),
                    ..
                } = &mut stmt.kind
                {
                    *declarations = declared;
                }
                return;
            }
            _ => {}
        }
        visit_mut::walk_stmt(self, stmt);
    }
    fn expr(&mut self, expr: &mut Expr) {
        // The outermost expression of the call: the text the call writes for an instance of the
        // class the body is copied for. Its pieces share the span, so they are not looked at.
        if let Some(class) = self.class
            && let Some(alternatives) = self.json_this.get(&(expr.origin.start, expr.origin.end))
            && let Some((_, text)) = alternatives.iter().find(|(shape, _)| *shape == class)
        {
            expr.kind = text.clone();
            return;
        }
        // The receiver first: a chain `this.a().b()` of `this`-typed results is the class of
        // the copy at each link.
        visit_mut::walk_expr(self, expr);
        let mut field_of = None;
        // The view the result of an override is converted to for this call.
        let mut read_as = None;
        match &mut expr.kind {
            ExprKind::Call {
                target:
                    CallTarget::Project {
                        function,
                        shape,
                        kind,
                    },
                receiver,
                arguments,
            } => {
                let by_super = receiver.as_ref().is_some_and(|receiver| {
                    matches!(receiver.kind, ExprKind::This)
                        && self.super_calls.contains(&receiver.origin.start)
                });
                if by_super {
                    // The base's own method, not the class's override of it.
                    if let Some(class) = self.class
                        && self.owners.contains_key(function)
                    {
                        let constructor = self.classes.constructors.contains(function);
                        *function = self.demand.copy(class, *function);
                        *shape = Some(class);
                        if *kind == CallableKind::Constructor {
                            *kind = CallableKind::ObjectMethod;
                        }
                        if constructor {
                            self.demand.constructor_copies.insert(*function);
                        }
                    }
                } else if let Some(owner) = self.owners.get(function) {
                    let class = match receiver.as_deref() {
                        Some(receiver) if matches!(receiver.kind, ExprKind::This) => self.class,
                        Some(receiver) => self.instance_class(receiver).or(*shape),
                        None => *shape,
                    };
                    if let Some(class) = class
                        && self.classes.leaves.contains(&class)
                    {
                        let name = owner.member;
                        if self.classes.members.hides(class, name) {
                            self.demand.failed.get_or_insert_with(hidden_accessor);
                        }
                        if class != owner.class
                            && let Some((at, resolved)) = self.classes.members.method(class, name)
                        {
                            if let Err(error) = self.packing.check(&owner.name, *function, resolved)
                            {
                                self.demand.failed.get_or_insert(error);
                            }
                            // The call expects the result of the member it names.
                            if let (Some(&expected), Some(&given)) =
                                (self.results.get(function), self.results.get(&resolved))
                                && !expected.accepts(given)
                            {
                                read_as = result_view(self.objects, given, expected);
                            }
                            let target = if at == class {
                                resolved
                            } else {
                                let copy = self.demand.copy(class, resolved);
                                self.demand
                                    .named
                                    .entry(class)
                                    .or_default()
                                    .insert(owner.name.clone(), copy);
                                copy
                            };
                            *function = self.demand.forward(
                                Selection {
                                    class,
                                    declared: *function,
                                    resolved,
                                    target,
                                    count: arguments.len(),
                                },
                                self.layouts,
                            );
                            *shape = Some(class);
                        }
                        field_of = Some((class, name));
                    }
                }
            }
            ExprKind::Get { target, .. } => self.target(target),
            _ => {}
        }
        if let Some(binding) = assigned_local(expr)
            && let Some((_, value)) = expr.assignment()
        {
            self.write_local(binding, value);
        }
        if let Some((class, name)) = field_of
            && self.use_accessor_field(expr, class, name)
        {
            match &mut expr.kind {
                ExprKind::Get { target, .. }
                | ExprKind::Assign {
                    target: Place::Field { target, .. },
                    ..
                } => self.target(target),
                _ => {}
            }
        }
        if let Some(view) = read_as {
            match self.demand.next.expression() {
                Ok(id) => {
                    let origin = expr.origin;
                    let placeholder = Expr {
                        id,
                        origin,
                        kind: ExprKind::This,
                    };
                    let call = std::mem::replace(expr, placeholder);
                    expr.kind = ExprKind::ViewUpcast {
                        value: Box::new(call),
                        view,
                        narrowing: false,
                    };
                }
                Err(error) => {
                    self.demand.failed.get_or_insert(error);
                }
            }
        }
    }
    fn place(&mut self, place: &mut Place) {
        if let Place::Field { target, .. } = place {
            self.target(target);
        }
        visit_mut::walk_place(self, place);
    }
}

/// Give each copied local that holds this instance the copy's class in place of the copied one,
/// wherever a block or a declaration states its type. False when such a local also takes another
/// value: its calls are tied to one class, whichever write reaches them.
fn retype_block_bindings(
    block: &mut Block,
    from: ShapeId,
    locals: &HashMap<BindingId, Holds>,
) -> bool {
    struct Retype<'a> {
        from: ShapeId,
        locals: &'a HashMap<BindingId, Holds>,
        mixed: bool,
    }
    impl Retype<'_> {
        fn binding(&mut self, binding: &mut Binding) {
            if let Some(&holds) = self.locals.get(&binding.id)
                && let Some(class) = holds.this
                && matches!(
                    binding.declared.payload,
                    Some(PayloadKind::Object(shape)) if shape == self.from
                )
            {
                self.mixed |= holds.other;
                let from = self.from;
                binding.declared = binding
                    .declared
                    .map_shapes(&|shape| if shape == from { class } else { shape });
            }
        }
        fn block(&mut self, block: &mut Block) {
            for binding in &mut block.bindings {
                self.binding(binding);
            }
            for statement in &mut block.statements {
                self.stmt(statement);
            }
        }
    }
    impl VisitMut for Retype<'_> {
        fn stmt(&mut self, stmt: &mut Stmt) {
            match &mut stmt.kind {
                StmtKind::Block(block) => {
                    self.block(block);
                    return;
                }
                StmtKind::Try {
                    body,
                    catch,
                    finalizer,
                    ..
                } => {
                    self.block(body);
                    for block in catch.iter_mut().chain(finalizer) {
                        self.block(block);
                    }
                    return;
                }
                StmtKind::Declare(declarations)
                | StmtKind::For {
                    init: Some(ForInit::Declarations(declarations)),
                    ..
                } => {
                    for declaration in declarations {
                        self.binding(&mut declaration.binding);
                    }
                }
                _ => {}
            }
            visit_mut::walk_stmt(self, stmt);
        }
    }
    let mut retype = Retype {
        from,
        locals,
        mixed: false,
    };
    retype.block(block);
    !retype.mixed
}
