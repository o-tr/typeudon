//! Give construction sites of a class their own classes: so that each can keep its instance in
//! fixed cells, or so that what the constructor is passed at one site is not joined with another's.
//!
//! A class whose instances are only ever receivers, but of which two can be alive at once, needs a
//! cell array per instance, because its methods read the one cell set of the class
//! (`analysis::receiver_objects`). Here every site after the first gets a copy of the class: the
//! constructor and the methods are copied for it, and every function that takes the instance as an
//! argument (a view helper, a factory that returns it) is copied for the site that passes it. The
//! copies are what the analysis then finds to have one site each.
//!
//! A class that already has its fixed cells has one set of fields, so the range of a field joins
//! the arguments of every construction: one unbounded site leaves a cursor bounded by such a field
//! a Double everywhere. Its sites are grouped by the integer constants they pass, and the caller
//! chooses which groups get a copy. Why by group and not by site: sites that pass the same
//! constants pass the constructor the same integers, so a copy between them is not for constants.
//!
//! A copy is only made where the instance's flow is closed: every use of the local, and of the
//! parameter it reaches, is a receiver, a `const` copy, or an argument to a function that is
//! copied in turn. Anything else, such as a function that receives instances of two sites, leaves
//! the class as it was. The caller decides which classes qualify (`ClassSites`); this pass does
//! not prove that no other value of the class exists.
use super::specialise_calls::Body;
use super::split_entries::{Next, copy_expression, copy_sliced_function_as};
use anyhow::{Result, anyhow};
use std::collections::BTreeSet;
use typeudon_hir::visit::{self, Visit};
use typeudon_hir::visit_mut::{self, VisitMut};
use typeudon_hir::{HashMap, HashSet, *};

/// A local that holds one instance of the class.
pub struct Site {
    pub binding: BindingId,
    pub function: FunctionId,
    /// The function the local is bound from, when its initializer is a call and not `new`.
    pub factory: Option<FunctionId>,
    /// The integer each constructor argument is, where it is one constant; empty when the
    /// construction is inside a factory.
    pub constants: Vec<Option<i64>>,
}

pub struct Class {
    pub shape: ShapeId,
    pub sites: Vec<Site>,
    /// The class of each site, numbered from 0 without gaps; 0 is the class itself.
    pub variants: Vec<usize>,
}

/// A class that was split, and the classes made for the variants from 1 on.
pub struct Copied {
    pub shape: ShapeId,
    /// Each new class, with its field for each field of the original.
    pub classes: Vec<(ShapeId, HashMap<FieldId, FieldId>)>,
}

/// The most classes one class is copied into for differing constants.
const MAX_CONSTANT_CLASSES: usize = 8;
/// The most constructor and method nodes the copies made for differing constants may have together.
/// The functions copied for passing an instance are not counted.
const MAX_CONSTANT_NODES: usize = 8_000;

/// Whether some constructor argument is a constant at one site and not at another.
///
/// Why sites that only pass different constants do not count: joined, they still bound the argument
/// from both sides, so what a copy would prove beyond that comes from which methods each site calls
/// and not from the constants. That gives up constants too far apart for one integer cell.
fn mixes_constants(sites: &[Site]) -> bool {
    let arguments = sites.iter().map(|site| site.constants.len()).max();
    (0..arguments.unwrap_or(0)).any(|position| {
        let constant = |site: &Site| site.constants.get(position).copied().flatten().is_some();
        sites.iter().any(constant) && !sites.iter().all(constant)
    })
}

/// The classes of `built` in which some argument is a constant at one site and not at another, with
/// a variant for each distinct tuple of constants. Whether a variant is worth its copy is the caller's to decide.
///
/// Why only a class that holds an array: the facts at stake are those of indexes and lengths, and
/// deciding about any other class costs solves for no proof.
pub fn constant_groups(program: &Program, built: Vec<(ShapeId, Vec<Site>)>) -> Vec<Class> {
    let mut budget = MAX_CONSTANT_NODES;
    let mut methods: HashMap<ShapeId, Vec<&Function>> = HashMap::default();
    for function in program.functions.values() {
        if let Some(shape) = function.object_shape {
            methods.entry(shape).or_default().push(function);
        }
    }
    built
        .into_iter()
        .filter_map(|(shape, sites)| {
            let holds_array = program.objects.shapes[&shape].iter().any(|field| {
                matches!(
                    field.writable_value(),
                    Ok((ty, _)) if matches!(
                        ty.payload,
                        Some(
                            PayloadKind::Array(_)
                                | PayloadKind::TypedArray(_)
                                | PayloadKind::NativeArray(_)
                                | PayloadKind::List(_)
                        )
                    )
                )
            });
            if !holds_array || !mixes_constants(&sites) {
                return None;
            }
            let mut groups: HashMap<&[Option<i64>], usize> = HashMap::default();
            let variants: Vec<usize> = sites
                .iter()
                .map(|site| {
                    let next = groups.len();
                    *groups.entry(&site.constants).or_insert(next)
                })
                .collect();
            let count = groups.len();
            if !(2..=MAX_CONSTANT_CLASSES).contains(&count) {
                return None;
            }
            let nodes: usize = methods
                .get(&shape)
                .into_iter()
                .flatten()
                .map(|function| Body::of(function, None).nodes)
                .sum();
            budget = budget.checked_sub(nodes.saturating_mul(count - 1))?;
            Some(Class {
                shape,
                sites,
                variants,
            })
        })
        .collect()
}

enum Role {
    /// The constructor or a method, run on the instance of this class.
    Method(usize),
    /// A function that takes the instance of this class as the argument at `parameter`.
    Carrier { parameter: usize, site: usize },
    /// A function that builds the instance of this class.
    Factory(usize),
}

struct Job {
    original: FunctionId,
    copy: FunctionId,
    role: Role,
}

/// What a class's split changes, kept until every body has been made so that a body that cannot be
/// rewritten leaves the program as it was.
struct Staged {
    functions: Vec<Function>,
    declaring: Vec<Declaring>,
    shapes: Vec<ShapeId>,
    fields: Vec<HashMap<FieldId, FieldId>>,
    constructors: Vec<(ShapeId, FunctionId)>,
}

/// One function that declares sites, and the top-level statements of it a split rewrites.
struct Declaring {
    function: FunctionId,
    owners: HashMap<BindingId, usize>,
    factories: HashMap<BindingId, FunctionId>,
    statements: Vec<usize>,
}

/// Which top-level statements of one body name each local, class and function. Why: a body that
/// declares sites of many classes is rewritten once for each, and copying all of it every time
/// costs classes x statements.
#[derive(Default)]
struct Mentions {
    bindings: HashMap<BindingId, Vec<usize>>,
    shapes: HashMap<ShapeId, Vec<usize>>,
    functions: HashMap<FunctionId, Vec<usize>>,
}

struct Indexer<'m> {
    mentions: &'m mut Mentions,
    statement: usize,
}

impl Indexer<'_> {
    fn note<K: std::hash::Hash + Eq>(map: &mut HashMap<K, Vec<usize>>, key: K, statement: usize) {
        let statements = map.entry(key).or_default();
        if statements.last() != Some(&statement) {
            statements.push(statement);
        }
    }
    fn binding(&mut self, binding: BindingId) {
        Self::note(&mut self.mentions.bindings, binding, self.statement);
    }
    fn shape(&mut self, shape: ShapeId) {
        Self::note(&mut self.mentions.shapes, shape, self.statement);
    }
}

/// Notes everything [`Rewriter`] can change or refuse in a body that declares sites.
impl Visit for Indexer<'_> {
    fn stmt(&mut self, stmt: &Stmt) {
        if let StmtKind::Declare(declarations) = &stmt.kind {
            for declaration in declarations {
                self.binding(declaration.binding.id);
            }
        }
        visit::walk_stmt(self, stmt);
    }
    fn expr(&mut self, expr: &Expr) {
        match &expr.kind {
            ExprKind::Local(binding) => self.binding(*binding),
            ExprKind::New {
                target: NewTarget::Constructor { function, shape },
                ..
            } => {
                Self::note(&mut self.mentions.functions, *function, self.statement);
                if let Some(shape) = shape {
                    self.shape(*shape);
                }
            }
            ExprKind::New {
                target: NewTarget::Ready(shape),
                ..
            }
            | ExprKind::Record { shape, .. }
            | ExprKind::ViewDowncast { shape, .. } => self.shape(*shape),
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                ..
            } => Self::note(&mut self.mentions.functions, *function, self.statement),
            ExprKind::Get {
                target:
                    FieldTarget::Object { shape, .. } | FieldTarget::ObjectPresence { shape, .. },
                ..
            } => self.shape(*shape),
            _ => {}
        }
        visit::walk_expr(self, expr);
    }
    fn place(&mut self, place: &Place) {
        match place {
            Place::Local(binding) => self.binding(*binding),
            Place::Field {
                target: FieldTarget::Object { shape, .. },
                ..
            } => self.shape(*shape),
            _ => {}
        }
        visit::walk_place(self, place);
    }
}

impl Mentions {
    fn add(&mut self, statement: usize, stmt: &Stmt) {
        Indexer {
            mentions: self,
            statement,
        }
        .stmt(stmt);
    }
}

struct Ctx<'a> {
    program: &'a mut Program,
    next: &'a mut Next,
    shape: ShapeId,
    methods: HashSet<FunctionId>,
    /// The class of each site: the class itself for the first.
    classes: Vec<ShapeId>,
    copies: HashMap<(FunctionId, usize, usize), FunctionId>,
    pending: Vec<Job>,
    /// The identity each field of the class has in the class of each site. Why a field of its own:
    /// the analyses name a field by its identity alone.
    fields: Vec<HashMap<FieldId, FieldId>>,
}

impl Ctx<'_> {
    fn copy(
        &mut self,
        original: FunctionId,
        key: (usize, usize),
        role: Role,
    ) -> Result<FunctionId> {
        if let Some(&copy) = self.copies.get(&(original, key.0, key.1)) {
            return Ok(copy);
        }
        let copy = self.next.reserve_function()?;
        self.copies.insert((original, key.0, key.1), copy);
        self.pending.push(Job {
            original,
            copy,
            role,
        });
        Ok(copy)
    }

    /// The method or constructor `original` of the class, run on the instance of `site`.
    fn method(&mut self, original: FunctionId, site: usize) -> Result<FunctionId> {
        self.copy(original, (usize::MAX, site), Role::Method(site))
    }

    fn carrier(
        &mut self,
        original: FunctionId,
        parameter: usize,
        site: usize,
    ) -> Result<FunctionId> {
        self.copy(
            original,
            (parameter, site),
            Role::Carrier { parameter, site },
        )
    }

    fn factory(&mut self, original: FunctionId, site: usize) -> Result<FunctionId> {
        self.copy(original, (usize::MAX - 1, site), Role::Factory(site))
    }

    /// A field of the class named as the field of the class of `site`.
    fn retarget_field(&self, shape: &mut ShapeId, field: &mut FieldId, site: usize) {
        *shape = self.classes[site];
        if let Some(own) = self.fields[site].get(field) {
            *field = *own;
        }
    }

    /// `ty` as the type of what the instance of `site` is held in.
    fn typed(&self, ty: ValueType, site: usize) -> ValueType {
        let (from, to) = (self.shape, self.classes[site]);
        ty.map_shapes(&|shape| if shape == from { to } else { shape })
    }

    fn builds(&self, target: NewTarget) -> bool {
        match target {
            NewTarget::Constructor { function, shape } => {
                shape == Some(self.shape) || self.methods.contains(&function)
            }
            NewTarget::Ready(shape) => shape == self.shape,
            _ => false,
        }
    }

    fn rebuild(&mut self, target: &mut NewTarget, site: usize) -> Result<()> {
        match *target {
            NewTarget::Constructor { function, .. } => {
                let function = self.method(function, site)?;
                *target = NewTarget::Constructor {
                    function,
                    shape: Some(self.classes[site]),
                };
            }
            NewTarget::Ready(_) => *target = NewTarget::Ready(self.classes[site]),
            _ => {}
        }
        Ok(())
    }
}

/// Names the class `to` in the downcasts around an instance that were to `from`.
fn retarget_casts(expr: &mut Expr, from: ShapeId, to: ShapeId) {
    match &mut expr.kind {
        ExprKind::ViewDowncast { value, shape } => {
            if *shape == from {
                *shape = to;
            }
            retarget_casts(value, from, to);
        }
        ExprKind::ViewUpcast { value, .. } => retarget_casts(value, from, to),
        _ => {}
    }
}

struct Rewriter<'c, 'a> {
    ctx: &'c mut Ctx<'a>,
    /// The site each local holds the instance of.
    owners: HashMap<BindingId, usize>,
    /// The locals given a site since this was last emptied.
    added: Vec<BindingId>,
    /// Whether the body is changed. Why not always: a body that declares sites is first only
    /// checked in place, since a later body may yet refuse the split, and copying it to have
    /// something to discard costs its size once for every class.
    apply: bool,
    /// The functions the locals of declaring sites are bound from.
    factories: HashMap<BindingId, FunctionId>,
    /// The site of `this`, in a copied method.
    this: Option<usize>,
    /// The site a copied factory builds.
    creates: Option<usize>,
    failed: Option<anyhow::Error>,
}

impl Rewriter<'_, '_> {
    fn fail(&mut self, reason: &str) {
        self.failed.get_or_insert_with(|| anyhow!("{reason}"));
    }

    fn attempt<T>(&mut self, result: Result<T>) -> Option<T> {
        match result {
            Ok(value) => Some(value),
            Err(error) => {
                self.failed.get_or_insert(error);
                None
            }
        }
    }

    fn owner(&self, expr: &Expr) -> Option<usize> {
        match &expr.under_view_casts().kind {
            ExprKind::Local(binding) => self.owners.get(binding).copied(),
            ExprKind::This => self.this,
            _ => None,
        }
    }

    /// A receiver or argument that names an instance: the casts around it are the class of its site.
    fn operand(&mut self, expr: &mut Expr) {
        let Some(site) = self.owner(expr) else {
            self.expr(expr);
            return;
        };
        let (from, to) = (self.ctx.shape, self.ctx.classes[site]);
        if self.apply {
            retarget_casts(expr, from, to);
        }
    }

    fn retype(&self, ty: &mut ValueType, site: usize) {
        if self.apply {
            *ty = self.ctx.typed(*ty, site);
        }
    }

    fn rebuild(&mut self, target: &mut NewTarget, site: usize) {
        let mut built = *target;
        let result = self.ctx.rebuild(&mut built, site);
        self.attempt(result);
        if self.apply {
            *target = built;
        }
    }

    fn retarget_field(&mut self, shape: &mut ShapeId, field: &mut FieldId, site: usize) {
        if self.apply {
            self.ctx.retarget_field(shape, field, site);
        }
    }

    fn declare(&mut self, declaration: &mut Declaration) {
        let binding = declaration.binding.id;
        let site = self.owners.get(&binding).copied();
        let mut initializer = &mut declaration.initializer;
        while matches!(initializer.kind, ExprKind::ViewUpcast { .. }) {
            let ExprKind::ViewUpcast { value, .. } = &mut initializer.kind else {
                unreachable!()
            };
            initializer = value;
        }
        match &mut initializer.kind {
            ExprKind::New { target, arguments } if self.ctx.builds(*target) => {
                match site.or(self.creates) {
                    Some(0) => {}
                    Some(site) => self.rebuild(target, site),
                    None => self.fail("an instance is built where no site owns it"),
                }
                if let Some(site) = site.or(self.creates) {
                    self.owners.insert(binding, site);
                    self.added.push(binding);
                    self.retype(&mut declaration.binding.declared, site);
                }
                for argument in arguments {
                    self.expr(argument);
                }
            }
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                receiver,
                arguments,
            } if site.is_some() && self.factories.get(&binding) == Some(function) => {
                if let Some(site) = site.filter(|site| *site > 0) {
                    let result = self.ctx.factory(*function, site);
                    if let Some(copy) = self.attempt(result)
                        && self.apply
                    {
                        *function = copy;
                    }
                    self.retype(&mut declaration.binding.declared, site);
                }
                if let Some(receiver) = receiver {
                    self.expr(receiver);
                }
                for argument in arguments {
                    self.expr(argument);
                }
            }
            ExprKind::Local(original) if self.owners.contains_key(original) => {
                let site = self.owners[original];
                self.owners.insert(binding, site);
                self.added.push(binding);
                self.retype(&mut declaration.binding.declared, site);
            }
            _ => self.expr(&mut declaration.initializer),
        }
    }

    fn parameters(&mut self, parameters: &mut [Parameter]) {
        for parameter in parameters {
            if let ParameterInit::Default(value) = &mut parameter.initialization {
                self.expr(value);
            }
        }
    }

    fn run(&mut self, function: &mut Function) {
        self.parameters(&mut function.parameters);
        for statement in &mut function.body.statements {
            self.stmt(statement);
        }
    }
}

impl VisitMut for Rewriter<'_, '_> {
    fn stmt(&mut self, stmt: &mut Stmt) {
        if self.failed.is_some() {
            return;
        }
        if let StmtKind::Declare(declarations) = &mut stmt.kind {
            for declaration in declarations {
                self.declare(declaration);
            }
            return;
        }
        if let StmtKind::Return(Some(value)) = &mut stmt.kind
            && self.creates.is_some()
            && self.owner(value).is_some()
        {
            self.operand(value);
            return;
        }
        visit_mut::walk_stmt(self, stmt);
    }

    fn expr(&mut self, expr: &mut Expr) {
        if self.failed.is_some() {
            return;
        }
        match &mut expr.kind {
            ExprKind::New { target, arguments } if self.ctx.builds(*target) => {
                match self.creates {
                    Some(site) => self.rebuild(target, site),
                    None => self.fail("an instance is built outside a declaration of a site"),
                }
                for argument in arguments {
                    self.expr(argument);
                }
            }
            ExprKind::Call {
                target:
                    CallTarget::Project {
                        function, shape, ..
                    },
                receiver,
                arguments,
            } => {
                let receiver_site = match receiver.as_deref() {
                    Some(receiver) => self.owner(receiver),
                    None if self.ctx.methods.contains(function) => self.this,
                    None => None,
                };
                if self.ctx.methods.contains(function) {
                    // Why not an argument of another site: the method is copied for the site of
                    // its receiver, and its parameters are typed with the class of the original.
                    let others = arguments.iter().filter_map(|argument| self.owner(argument));
                    if others
                        .into_iter()
                        .any(|site| Some(site) != receiver_site || site > 0)
                    {
                        self.fail("a method takes an instance as an argument");
                    }
                    match receiver_site {
                        None => self.fail("a method is called on a value no site owns"),
                        Some(0) => {}
                        Some(site) => {
                            let result = self.ctx.method(*function, site);
                            if let Some(copy) = self.attempt(result)
                                && self.apply
                            {
                                *function = copy;
                                *shape = Some(self.ctx.classes[site]);
                            }
                        }
                    }
                } else if receiver_site.is_some() {
                    self.fail("an instance is the receiver of another function");
                } else {
                    let owned: Vec<(usize, usize)> = arguments
                        .iter()
                        .enumerate()
                        .filter_map(|(index, argument)| {
                            self.owner(argument).map(|site| (index, site))
                        })
                        .collect();
                    match owned.as_slice() {
                        [] | [(_, 0)] => {}
                        [(index, site)] => {
                            let result = self.ctx.carrier(*function, *index, *site);
                            if let Some(copy) = self.attempt(result)
                                && self.apply
                            {
                                *function = copy;
                            }
                        }
                        _ => self.fail("a call passes instances of two sites"),
                    }
                }
                if let Some(receiver) = receiver {
                    self.operand(receiver);
                }
                for argument in arguments {
                    self.operand(argument);
                }
            }
            ExprKind::Get {
                target:
                    FieldTarget::Object { shape, field }
                    | FieldTarget::ObjectPresence { shape, field, .. },
                receiver,
            } if *shape == self.ctx.shape => {
                let site = match receiver.as_deref() {
                    Some(receiver) => self.owner(receiver),
                    None => self.this,
                };
                match site {
                    None => self.fail("a field is read from a value no site owns"),
                    Some(site) => self.retarget_field(shape, field, site),
                }
                if let Some(receiver) = receiver {
                    self.operand(receiver);
                }
            }
            ExprKind::Record { shape, .. } if *shape == self.ctx.shape => {
                self.fail("the class is built as an object literal");
            }
            ExprKind::Local(binding) if self.owners.contains_key(binding) => {
                self.fail("an instance is used as a value");
            }
            ExprKind::This if self.this.is_some() => self.fail("`this` is used as a value"),
            ExprKind::ViewDowncast { shape, .. } if *shape == self.ctx.shape => {
                self.fail("a cast of a value no site owns");
            }
            _ => visit_mut::walk_expr(self, expr),
        }
    }

    fn place(&mut self, place: &mut Place) {
        if self.failed.is_some() {
            return;
        }
        match place {
            Place::Field {
                target: FieldTarget::Object { shape, field },
                receiver,
            } if *shape == self.ctx.shape => {
                let site = match receiver.as_deref() {
                    Some(receiver) => self.owner(receiver),
                    None => self.this,
                };
                match site {
                    None => self.fail("a field is written on a value no site owns"),
                    Some(site) => self.retarget_field(shape, field, site),
                }
                if let Some(receiver) = receiver {
                    self.operand(receiver);
                }
            }
            Place::Local(binding) if self.owners.contains_key(binding) => {
                self.fail("a local that holds an instance is assigned");
            }
            _ => visit_mut::walk_place(self, place),
        }
    }
}

/// The identities for the new classes and their fields, which no class, field, header or
/// discriminator field uses.
struct Ids {
    next: u32,
    taken: HashSet<u32>,
}

impl Ids {
    fn after(program: &Program) -> Self {
        let objects = &program.objects;
        let mut taken: HashSet<u32> = HashSet::default();
        taken.extend(
            objects
                .shapes
                .keys()
                .chain(objects.constructors.keys())
                .chain(objects.headers.keys())
                .chain(objects.classes.keys())
                .chain(objects.valued.keys())
                .map(|shape| shape.0),
        );
        taken.extend(objects.headers.values().map(|header| header.layout().0));
        taken.extend(
            objects
                .shapes
                .values()
                .flatten()
                .map(|field| field.identity().0),
        );
        taken.extend(
            program
                .functions
                .values()
                .flat_map(|function| function.object_fields.iter().flatten())
                .map(|field| field.identity.0),
        );
        taken.extend(program.fields.iter().map(|field| field.identity.0));
        taken.extend(objects.persistent.iter().map(|object| object.identity.0));
        taken.extend(objects.valued.values().map(|valued| valued.field.0));
        // Why below the top of the range: the frontend hands synthesized identities out from there.
        let next = taken
            .iter()
            .copied()
            .filter(|id| *id < SYNTHETIC)
            .max()
            .map_or(0, |id| id + 1);
        Ids { next, taken }
    }

    fn take(&mut self) -> Result<u32> {
        while self.taken.contains(&self.next) {
            self.next = self
                .next
                .checked_add(1)
                .ok_or_else(|| anyhow!("identity overflow"))?;
        }
        let id = self.next;
        self.taken.insert(id);
        Ok(id)
    }
}

/// The first identity the frontend synthesizes, counting down from the top of the range.
const SYNTHETIC: u32 = 0x8000_0000;

/// Splits each class by its variants. A class whose instances' flow is not closed is left as it
/// is and is not listed in the result.
pub fn split(program: &mut Program, classes: &[Class]) -> Result<Vec<Copied>> {
    let mut copied = Vec::new();
    if classes.is_empty() {
        return Ok(copied);
    }
    let mut next = Next::after(program);
    let mut ids = Ids::after(program);
    let mut methods: HashMap<ShapeId, Vec<FunctionId>> = HashMap::default();
    for function in program.functions.values() {
        if let Some(shape) = function.object_shape {
            methods.entry(shape).or_default().push(function.id);
        }
    }
    let mut mentions: HashMap<FunctionId, Mentions> = HashMap::default();
    for class in classes {
        if program.objects.owner_reference(class.shape)
            || program.objects.remote_reference_shape(class.shape)
        {
            continue;
        }
        let own = methods.get(&class.shape).map_or(&[][..], Vec::as_slice);
        let staged = match stage(program, &mut next, &mut ids, &mut mentions, own, class) {
            Ok(staged) => staged,
            Err(_) => continue,
        };
        for function in staged.functions {
            if let Some(shape) = function.object_shape {
                methods.entry(shape).or_default().push(function.id);
            }
            program.functions.insert(function.id, function);
        }
        for rewritten in staged.declaring {
            let index = mentions.entry(rewritten.function).or_default();
            let body = &program.functions[&rewritten.function].body;
            for at in rewritten.statements {
                index.add(at, &body.statements[at]);
            }
        }
        let objects = &mut program.objects;
        for (shape, renamed) in staged.shapes.iter().zip(&staged.fields) {
            objects.instance_copies.insert(*shape, class.shape);
            let fields = objects.shapes[&class.shape]
                .iter()
                .map(|field| field.renamed(renamed[&field.identity()]))
                .collect();
            objects.shapes.insert(*shape, fields);
            objects
                .headers
                .insert(*shape, objects.headers[&class.shape]);
            let optional: Vec<FieldId> = objects
                .optional_fields
                .iter()
                .filter(|(owner, _)| *owner == class.shape)
                .map(|(_, field)| *field)
                .collect();
            for field in optional {
                objects.optional_fields.insert((*shape, renamed[&field]));
            }
            let required: Vec<(FieldId, String)> = objects
                .required_fields
                .iter()
                .filter(|((owner, _), _)| *owner == class.shape)
                .map(|((_, field), name)| (*field, name.clone()))
                .collect();
            for (field, name) in required {
                objects
                    .required_fields
                    .insert((*shape, renamed[&field]), name);
            }
        }
        for (shape, constructor) in staged.constructors {
            objects.constructors.insert(shape, constructor);
        }
        copied.push(Copied {
            shape: class.shape,
            classes: staged.shapes.into_iter().zip(staged.fields).collect(),
        });
    }
    Ok(copied)
}

/// Runs a rewriter over a body that declares sites, held out of the program meanwhile so that it
/// is neither copied nor borrowed: `sweep` rewrites the statements and lists them in `declaring`.
fn in_place(
    ctx: &mut Ctx<'_>,
    declaring: &mut Declaring,
    apply: bool,
    sweep: impl FnOnce(&mut Rewriter<'_, '_>, &mut [Stmt], &mut Vec<usize>),
) -> Result<()> {
    let function = ctx
        .program
        .functions
        .get_mut(&declaring.function)
        .ok_or_else(|| anyhow!("a site is declared in no function"))?;
    let mut parameters = std::mem::take(&mut function.parameters);
    let mut statements = std::mem::take(&mut function.body.statements);
    let mut rewriter = Rewriter {
        ctx: &mut *ctx,
        owners: declaring.owners.clone(),
        added: Vec::new(),
        apply,
        factories: declaring.factories.clone(),
        this: None,
        creates: None,
        failed: None,
    };
    rewriter.parameters(&mut parameters);
    sweep(&mut rewriter, &mut statements, &mut declaring.statements);
    let failed = rewriter.failed.take();
    if let Some(function) = ctx.program.functions.get_mut(&declaring.function) {
        function.parameters = parameters;
        function.body.statements = statements;
    }
    failed.map_or(Ok(()), Err)
}

fn stage(
    program: &mut Program,
    next: &mut Next,
    ids: &mut Ids,
    mentions: &mut HashMap<FunctionId, Mentions>,
    methods: &[FunctionId],
    class: &Class,
) -> Result<Staged> {
    let objects = &program.objects;
    let shape = class.shape;
    let variants = &class.variants;
    let count = variants.iter().max().map_or(0, |last| last + 1);
    if count < 2
        || objects.classes.contains_key(&shape)
        || objects.valued.contains_key(&shape)
        || objects.statics.contains_key(&shape)
        || objects
            .persistent
            .iter()
            .any(|object| object.shape == shape)
    {
        return Err(anyhow!("class is not split"));
    }
    let methods: HashSet<FunctionId> = methods.iter().copied().collect();
    let constructor = objects.constructors.get(&shape).copied();
    let mut classes = vec![shape];
    for _ in 1..count {
        classes.push(ShapeId(ids.take()?));
    }
    let mut ctx = Ctx {
        program,
        next,
        shape,
        methods,
        classes: classes.clone(),
        copies: HashMap::default(),
        pending: Vec::new(),
        fields: Vec::new(),
    };
    let own: Vec<FieldId> = ctx.program.objects.shapes[&shape]
        .iter()
        .map(ReadyField::identity)
        .collect();
    for site in 0..classes.len() {
        let renamed = if site == 0 {
            HashMap::default()
        } else {
            own.iter()
                .map(|field| Ok((*field, FieldId(ids.take()?))))
                .collect::<Result<_>>()?
        };
        ctx.fields.push(renamed);
    }
    let mut constructors = Vec::new();
    if let Some(constructor) = constructor {
        for (site, class) in classes.iter().enumerate().skip(1) {
            constructors.push((*class, ctx.method(constructor, site)?));
        }
    }
    let mut staged = Vec::new();
    // The functions that declare sites hold the locals; their statements are rewritten in place.
    let mut declaring: Vec<FunctionId> = class.sites.iter().map(|site| site.function).collect();
    declaring.sort_unstable();
    declaring.dedup();
    let mut declared = Vec::new();
    for function in declaring {
        let index = mentions.entry(function).or_insert_with(|| {
            let mut index = Mentions::default();
            let body = &ctx.program.functions[&function].body;
            for (at, statement) in body.statements.iter().enumerate() {
                index.add(at, statement);
            }
            index
        });
        let mut owners = HashMap::default();
        let mut factories = HashMap::default();
        for (entry, &site) in class.sites.iter().zip(variants) {
            if entry.function == function {
                owners.insert(entry.binding, site);
                if let Some(factory) = entry.factory {
                    factories.insert(entry.binding, factory);
                }
            }
        }
        let mut pending: BTreeSet<usize> = index
            .shapes
            .get(&shape)
            .into_iter()
            .chain(
                ctx.methods
                    .iter()
                    .filter_map(|method| index.functions.get(method)),
            )
            .chain(
                owners
                    .keys()
                    .filter_map(|binding| index.bindings.get(binding)),
            )
            .flatten()
            .copied()
            .collect();
        let mut declaring = Declaring {
            function,
            owners,
            factories,
            statements: Vec::new(),
        };
        in_place(
            &mut ctx,
            &mut declaring,
            false,
            |rewriter, statements, at| {
                while let Some(next) = pending.pop_first() {
                    rewriter.stmt(&mut statements[next]);
                    for binding in rewriter.added.drain(..) {
                        let later = index.bindings.get(&binding).into_iter().flatten();
                        pending.extend(later.copied().filter(|later| *later > next));
                    }
                    at.push(next);
                }
            },
        )?;
        declared.push(declaring);
    }
    while let Some(job) = ctx.pending.pop() {
        let mut copy = copy_sliced_function_as(ctx.program, ctx.next, job.original, job.copy)?;
        let mut owners = HashMap::default();
        let (this, creates) = match job.role {
            Role::Method(site) => {
                copy.object_shape = Some(ctx.classes[site]);
                let mut fields = std::mem::take(&mut copy.object_fields);
                for field in fields.iter_mut().flatten() {
                    field.identity = *ctx.fields[site]
                        .get(&field.identity)
                        .ok_or_else(|| anyhow!("constructor field outside the class"))?;
                    if let Some(initializer) = &mut field.initializer {
                        *initializer = copy_expression(ctx.program, ctx.next, initializer)?;
                    }
                }
                copy.object_fields = fields;
                (Some(site), None)
            }
            Role::Carrier { parameter, site } => {
                let held = copy
                    .parameters
                    .get_mut(parameter)
                    .ok_or_else(|| anyhow!("carrier without the parameter"))?;
                held.ty = ctx.typed(held.ty, site);
                owners.insert(held.binding, site);
                (None, None)
            }
            Role::Factory(site) => {
                if let ReturnKind::Value(ty) = &mut copy.return_kind {
                    *ty = ctx.typed(*ty, site);
                }
                (None, Some(site))
            }
        };
        let mut rewriter = Rewriter {
            ctx: &mut ctx,
            owners,
            added: Vec::new(),
            apply: true,
            factories: HashMap::default(),
            this,
            creates,
            failed: None,
        };
        rewriter.run(&mut copy);
        if let Some(fields) = &mut copy.object_fields {
            for field in fields.iter_mut() {
                if let Some(initializer) = &mut field.initializer {
                    rewriter.expr(initializer);
                }
            }
        }
        if let Some(error) = rewriter.failed {
            return Err(error);
        }
        staged.push(copy);
    }
    // Nothing can refuse the split from here: the bodies that declare sites are changed last, as
    // they were checked.
    for declaring in &mut declared {
        in_place(&mut ctx, declaring, true, |rewriter, statements, at| {
            for next in at {
                rewriter.stmt(&mut statements[*next]);
            }
        })?;
    }
    Ok(Staged {
        functions: staged,
        declaring: declared,
        shapes: classes[1..].to_vec(),
        fields: ctx.fields.split_off(1),
        constructors,
    })
}
