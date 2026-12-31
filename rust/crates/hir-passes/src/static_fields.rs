//! Give a class its own static field when a write reaches it through that class.
//!
//! `Sub.x = v`, `Sub.x += v`, `Sub.x++`, `this.x = v` in a body lowered for `Sub`, and
//! `super.x = v` in a body run for `Sub` give `Sub` a property of its own in ECMAScript: from
//! then on `Sub` and the classes below it find that one, while the declaring class keeps its own.
//! The frontend lowers every access to the binding of the declaring class and lists the class
//! each access reaches (`Objects::static_field_reads` and `static_field_writes`). A lexical
//! `this` or `super` site in a copy for another receiver class uses that class instead. For each
//! class that a write stores in this pass adds two module bindings, whether the class has written
//! the field and its value; a read names the nearest class that has written it, or the declaring
//! class's binding; a write calls a helper that stores the value and sets the flag.
//!
//! Why a helper and not the two assignments in place: the property exists only once the value is
//! computed, so a value that throws leaves the class without one, and the IR has no expression
//! that runs one effect and then another. Why a flag and not a copy of the value when the
//! program starts: the declaring class's field changes until the subclass writes it, and the
//! subclass sees those changes.
use super::split_entries::Next;
use anyhow::{Result, anyhow};
use std::collections::BTreeMap;
use typeudon_hir::actions::{Action, action};
use typeudon_hir::visit::{self, Visit};
use typeudon_hir::visit_mut::{self, VisitMut};
use typeudon_hir::{HashMap, HashSet, *};

/// A class that writes a field it inherits: the field's name and the class that declares it.
type Stored = BTreeMap<(ShapeId, String), ShapeId>;

struct Shared<'a> {
    statics: &'a HashMap<ShapeId, StaticClass>,
    /// The class and name each static field goes by.
    fields: &'a HashMap<BindingId, (ShapeId, String)>,
}

impl Shared<'_> {
    /// The classes from `start` up to `declaring` (not included) that store `name`, the nearest
    /// first.
    fn owners(
        &self,
        stored: &Stored,
        start: ShapeId,
        declaring: ShapeId,
        name: &str,
    ) -> Result<Vec<ShapeId>> {
        let mut owners = Vec::new();
        let mut at = start;
        let mut steps = 0;
        while at != declaring {
            if stored.contains_key(&(at, name.to_owned())) {
                owners.push(at);
            }
            at = self
                .statics
                .get(&at)
                .and_then(|class| class.base)
                .ok_or_else(|| {
                    anyhow::anyhow!("a static field is reached through a class that does not extend its declaring class")
                })?;
            steps += 1;
            if steps > self.statics.len() {
                anyhow::bail!("the classes of a static field form a cycle");
            }
        }
        Ok(owners)
    }

    /// The class the lookup of a `super` member starts at: the base of the home class that wrote
    /// it.
    fn super_start(&self, home: ShapeId) -> Result<ShapeId> {
        self.statics
            .get(&home)
            .and_then(|class| class.base)
            .ok_or_else(|| {
                anyhow!("a static field is reached through `super` in a class with no base")
            })
    }
}

/// The class a lexical `this` or `super` site reaches in a body lowered for `class`.
fn lexical_class(
    this: &HashMap<u32, ShapeId>,
    super_sites: &HashMap<u32, ShapeId>,
    class: Option<ShapeId>,
    at: u32,
    site: ShapeId,
) -> ShapeId {
    if (this.contains_key(&at) || super_sites.contains_key(&at))
        && let Some(class) = class
    {
        class
    } else {
        site
    }
}

/// The writes of static fields: the classes that store one, and the writes that name no class.
struct Writes<'a> {
    shared: &'a Shared<'a>,
    sites: &'a HashMap<u32, ShapeId>,
    this: &'a HashMap<u32, ShapeId>,
    super_sites: &'a HashMap<u32, ShapeId>,
    copies: &'a HashMap<FunctionId, ShapeId>,
    class: Option<ShapeId>,
    stored: Stored,
    /// The static fields written where no class is named.
    unnamed: HashSet<(ShapeId, String)>,
}

impl Writes<'_> {
    fn scan_program(&mut self, program: &Program) {
        visit::initializers(self, program);
        let mut ids: Vec<FunctionId> = program.functions.keys().copied().collect();
        ids.sort_unstable();
        for id in ids {
            self.class = self.copies.get(&id).copied();
            if let Some(function) = program.functions.get(&id) {
                visit::function(self, function);
            }
        }
    }
}

impl Visit for Writes<'_> {
    fn expr(&mut self, expr: &Expr) {
        if let Action::Write(Place::Module(binding)) = action(expr)
            && let Some(field) = self.shared.fields.get(binding)
        {
            match self.sites.get(&expr.origin.start) {
                Some(site) => {
                    let class = lexical_class(
                        self.this,
                        self.super_sites,
                        self.class,
                        expr.origin.start,
                        *site,
                    );
                    if class != field.0 {
                        self.stored.insert((class, field.1.clone()), field.0);
                    }
                }
                None => {
                    self.unnamed.insert(field.clone());
                }
            }
        }
        visit::walk_expr(self, expr);
    }
}

/// What a helper does to the field.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Helper {
    Store,
    Update { prefix: bool, decrement: bool },
}

struct Rewrite<'a> {
    shared: &'a Shared<'a>,
    stored: &'a Stored,
    /// The declaring class and name of each field some class stores.
    groups: HashSet<(ShapeId, String)>,
    reads: &'a HashMap<u32, ShapeId>,
    writes: &'a HashMap<u32, ShapeId>,
    this: &'a HashMap<u32, ShapeId>,
    super_sites: &'a HashMap<u32, ShapeId>,
    copies: &'a HashMap<FunctionId, ShapeId>,
    class: Option<ShapeId>,
    /// The flag and the value of each class that stores a field.
    storage: &'a HashMap<(ShapeId, String), (BindingId, BindingId)>,
    types: &'a HashMap<BindingId, ValueType>,
    next: Next,
    helpers: BTreeMap<(ShapeId, ShapeId, String, Helper), FunctionId>,
    generated: Vec<Function>,
    failed: Option<anyhow::Error>,
}

impl Rewrite<'_> {
    fn fail(&mut self, error: anyhow::Error) {
        self.failed.get_or_insert(error);
    }

    fn lexical(&self, at: u32, site: ShapeId) -> ShapeId {
        lexical_class(self.this, self.super_sites, self.class, at, site)
    }

    /// The read of the field `name` of `declaring` as `start` finds it.
    fn read(
        &mut self,
        start: ShapeId,
        declaring: ShapeId,
        name: &str,
        declared: BindingId,
        origin: Origin,
    ) -> Result<Expr> {
        let owners = self.shared.owners(self.stored, start, declaring, name)?;
        let mut read = self.next.expr(ExprKind::Module(declared))?;
        read.origin = origin;
        for class in owners.into_iter().rev() {
            let (flag, value) = self.storage[&(class, name.to_owned())];
            let test = self.next.expr(ExprKind::Module(flag))?;
            let yes = self.next.expr(ExprKind::Module(value))?;
            let mut chosen = self.next.expr(ExprKind::Conditional {
                test: Box::new(test),
                yes: Box::new(yes),
                no: Box::new(read),
            })?;
            chosen.origin = origin;
            read = chosen;
        }
        Ok(read)
    }

    fn helper(
        &mut self,
        class: ShapeId,
        read_start: ShapeId,
        declaring: ShapeId,
        name: &str,
        declared: BindingId,
        helper: Helper,
    ) -> Result<FunctionId> {
        let read_start = if matches!(helper, Helper::Store) {
            class
        } else {
            read_start
        };
        let key = (class, read_start, name.to_owned(), helper);
        if let Some(function) = self.helpers.get(&key) {
            return Ok(*function);
        }
        let function = self.next.reserve_function()?;
        let ty = self.types[&declared];
        let (flag, value) = self.storage[&(class, name.to_owned())];
        let mut parameters = Vec::new();
        let mut statements = Vec::new();
        match helper {
            Helper::Store => {
                let parameter = BindingId(self.next.binding_id()?);
                parameters.push(Parameter {
                    binding: parameter,
                    name: "value".to_owned(),
                    ty,
                    initialization: ParameterInit::Required,
                    stable_reference: false,
                });
                let target = self.next.local(parameter)?;
                statements.push(self.assign(value, target)?);
                let set = self.next.expr(ExprKind::Literal(Literal::Boolean(true)))?;
                statements.push(self.assign(flag, set)?);
                let result = self.next.local(parameter)?;
                statements.push(self.next.stmt(StmtKind::Return(Some(result)))?);
            }
            Helper::Update { prefix, decrement } => {
                // The value the update starts from: the class the receiver finds, or for `super`
                // the base path of the home class, ignoring the receiver's own property.
                let current =
                    self.read(read_start, declaring, name, declared, Origin::default())?;
                let copy = self.assign(value, current)?;
                let set = self.next.expr(ExprKind::Literal(Literal::Boolean(true)))?;
                let mark = self.assign(flag, set)?;
                statements.push(copy);
                statements.push(mark);
                let update = self.next.expr(ExprKind::Update {
                    operator: if decrement {
                        UpdateOperator::Decrement
                    } else {
                        UpdateOperator::Increment
                    },
                    target: Place::Module(value),
                    prefix,
                })?;
                statements.push(self.next.stmt(StmtKind::Return(Some(update)))?);
            }
        }
        self.generated.push(Function {
            id: function,
            is_async: false,
            kind: CallableKind::FreeFunction,
            parameters,
            return_kind: ReturnKind::Value(ty),
            body: Block {
                bindings: Vec::new(),
                statements,
            },
            object_shape: None,
            object_fields: None,
            default_locals: Vec::new(),
            never: false,
        });
        self.helpers.insert(key, function);
        Ok(function)
    }

    fn assign(&mut self, binding: BindingId, value: Expr) -> Result<Stmt> {
        let assign = self.next.expr(ExprKind::Assign {
            operator: AssignmentOperator::Assign,
            target: Place::Module(binding),
            value: Box::new(value),
        })?;
        self.next.stmt(StmtKind::Eval(assign))
    }

    fn call(function: FunctionId, arguments: Vec<Expr>) -> ExprKind {
        ExprKind::Call {
            target: CallTarget::Project {
                function,
                kind: CallableKind::FreeFunction,
                shape: None,
            },
            receiver: None,
            arguments,
        }
    }

    fn write(&mut self, expr: &mut Expr) -> Result<()> {
        let origin = expr.origin;
        let (binding, update, operator) = match &expr.kind {
            ExprKind::Assign {
                target: Place::Module(binding),
                operator,
                ..
            } => (*binding, None, Some(*operator)),
            ExprKind::Update {
                target: Place::Module(binding),
                operator,
                prefix,
            } => (
                *binding,
                Some(Helper::Update {
                    prefix: *prefix,
                    decrement: *operator == UpdateOperator::Decrement,
                }),
                None,
            ),
            _ => return Ok(()),
        };
        let Some((declaring, name)) = self.shared.fields.get(&binding).cloned() else {
            return Ok(());
        };
        let Some(&site) = self.writes.get(&origin.start) else {
            if self.groups.contains(&(declaring, name.clone())) {
                typeudon_hir::bail_unsupported!(
                    "a static field that a subclass writes is written where no class is named"
                );
            }
            return Ok(());
        };
        let class = self.lexical(origin.start, site);
        if class == declaring {
            return Ok(());
        }
        let read_start = if self.super_sites.contains_key(&origin.start) {
            self.shared.super_start(site)?
        } else {
            class
        };
        if let Some(helper) = update {
            let function = self.helper(class, read_start, declaring, &name, binding, helper)?;
            expr.kind = Self::call(function, Vec::new());
            return Ok(());
        }
        let ExprKind::Assign { value, .. } =
            std::mem::replace(&mut expr.kind, ExprKind::Literal(Literal::Undefined))
        else {
            unreachable!("an assignment was matched above")
        };
        let operator = operator.expect("an assignment has an operator");
        let value = match binary(operator)? {
            None => *value,
            Some(binary) => {
                let current = self.read(read_start, declaring, &name, binding, origin)?;
                self.next.expr(ExprKind::Binary {
                    operator: binary,
                    left: Box::new(current),
                    right: value,
                })?
            }
        };
        let function = self.helper(class, read_start, declaring, &name, binding, Helper::Store)?;
        expr.kind = Self::call(function, vec![value]);
        Ok(())
    }

    fn walk_program(&mut self, program: &mut Program) {
        let copies = self.copies.clone();
        let walk_initializers = |rewrite: &mut Self, program: &mut Program| {
            rewrite.class = None;
            for declaration in &mut program.modules {
                rewrite.expr(&mut declaration.initializer);
            }
            for field in &mut program.fields {
                if let FieldInitializer::Runtime(value) = &mut field.initializer {
                    rewrite.expr(value);
                }
            }
            for field in &mut program.objects.persistent {
                if let Some(value) = &mut field.initializer {
                    rewrite.expr(value);
                }
            }
        };
        walk_initializers(self, program);
        let mut ids: Vec<FunctionId> = program.functions.keys().copied().collect();
        ids.sort_unstable();
        for id in ids {
            self.class = copies.get(&id).copied();
            if let Some(function) = program.functions.get_mut(&id) {
                for fields in function.object_fields.iter_mut() {
                    for field in fields {
                        if let Some(value) = &mut field.initializer {
                            self.expr(value);
                        }
                    }
                }
                for parameter in &mut function.parameters {
                    if let ParameterInit::Default(value) = &mut parameter.initialization {
                        self.expr(value);
                    }
                }
                for statement in &mut function.body.statements {
                    self.stmt(statement);
                }
            }
        }
        self.class = None;
    }
}

/// The operator a compound assignment applies, or `None` for `=`. A logical one skips the write
/// and is not stored.
fn binary(operator: AssignmentOperator) -> Result<Option<BinaryOperator>> {
    use AssignmentOperator as A;
    Ok(Some(match operator {
        A::Assign => return Ok(None),
        A::Addition => BinaryOperator::Addition,
        A::Subtraction => BinaryOperator::Subtraction,
        A::Multiplication => BinaryOperator::Multiplication,
        A::Division => BinaryOperator::Division,
        A::Remainder => BinaryOperator::Remainder,
        A::Exponential => BinaryOperator::Exponential,
        A::BitwiseAnd => BinaryOperator::BitwiseAnd,
        A::BitwiseOR => BinaryOperator::BitwiseOR,
        A::BitwiseXor => BinaryOperator::BitwiseXor,
        A::ShiftLeft => BinaryOperator::ShiftLeft,
        A::ShiftRight => BinaryOperator::ShiftRight,
        A::ShiftRightZeroFill => BinaryOperator::ShiftRightZeroFill,
        A::LogicalAnd | A::LogicalOr | A::LogicalNullish => {
            typeudon_hir::bail_unsupported!(
                "an inherited static field is written through a subclass only by `=`, an arithmetic compound assignment, `++` or `--`"
            )
        }
    }))
}

impl VisitMut for Rewrite<'_> {
    fn expr(&mut self, expr: &mut Expr) {
        visit_mut::walk_expr(self, expr);
        if self.failed.is_some() {
            return;
        }
        if let Err(error) = self.write(expr) {
            self.fail(error);
            return;
        }
        let ExprKind::Module(binding) = expr.kind else {
            return;
        };
        let Some((declaring, name)) = self.shared.fields.get(&binding).cloned() else {
            return;
        };
        if !self.groups.contains(&(declaring, name.clone())) {
            return;
        }
        // Why a failure and not the declaring class's field: a read that names no class (a name
        // that is not a class) could find the storage of a class, and the binding it holds is the
        // declaring class's.
        let Some(&site) = self.reads.get(&expr.origin.start) else {
            self.fail(typeudon_hir::Unsupported::reject(format!(
                "the static field `{name}` is read where no class is named, and a subclass writes it"
            )));
            return;
        };
        let start = if self.super_sites.contains_key(&expr.origin.start) {
            match self.shared.super_start(site) {
                Ok(start) => start,
                Err(error) => {
                    self.fail(error);
                    return;
                }
            }
        } else {
            self.lexical(expr.origin.start, site)
        };
        if start == declaring {
            return;
        }
        match self.read(start, declaring, &name, binding, expr.origin) {
            Ok(mut read) => {
                // The read keeps the identity the analyses know the original by.
                std::mem::swap(&mut read.id, &mut expr.id);
                *expr = read;
            }
            Err(error) => self.fail(error),
        }
    }
}

pub fn resolve(program: &mut Program) -> Result<()> {
    if program.objects.static_field_writes.is_empty() && program.objects.static_copies.is_empty() {
        return Ok(());
    }
    let fields: HashMap<BindingId, (ShapeId, String)> = program
        .objects
        .statics
        .iter()
        .flat_map(|(class, own)| {
            own.fields
                .iter()
                .map(|(name, binding)| (*binding, (*class, name.clone())))
        })
        .collect();
    let statics = program.objects.statics.clone();
    let shared = Shared {
        statics: &statics,
        fields: &fields,
    };
    let reads = program.objects.static_field_reads.clone();
    let writes = program.objects.static_field_writes.clone();
    let this = program.objects.static_this.clone();
    let super_sites = program.objects.static_super.clone();
    let copies = program.objects.static_copies.clone();
    let mut found = Writes {
        shared: &shared,
        sites: &writes,
        this: &this,
        super_sites: &super_sites,
        copies: &copies,
        class: None,
        stored: Stored::new(),
        unnamed: HashSet::default(),
    };
    found.scan_program(program);
    let (stored, unnamed) = (found.stored, found.unnamed);
    // A write to a static field the frontend did not name a receiver class for has no storage
    // identity to place it on (a destructuring target is the one remaining form).
    if !unnamed.is_empty() {
        typeudon_hir::bail_unsupported!(
            "an inherited static field is written through a subclass only by `=`, an arithmetic compound assignment, `++` or `--`"
        );
    }
    if stored.is_empty() {
        return Ok(());
    }
    let groups: HashSet<(ShapeId, String)> = stored
        .iter()
        .map(|((_, name), declaring)| (*declaring, name.clone()))
        .collect();
    let types: HashMap<BindingId, ValueType> = program
        .modules
        .iter()
        .map(|declaration| (declaration.binding.id, declaration.binding.declared))
        .collect();
    let mut next = Next::after(program);
    let mut storage = HashMap::default();
    let mut added: Vec<(BindingId, Declaration, Declaration)> = Vec::new();
    for ((class, name), declaring) in &stored {
        let declared = statics
            .get(declaring)
            .and_then(|own| own.fields.iter().find(|(each, _)| each == name))
            .map(|(_, binding)| *binding)
            .ok_or_else(|| anyhow!("a stored static field has no declaration"))?;
        let ty = types[&declared];
        let flag = BindingId(next.binding_id()?);
        let value = BindingId(next.binding_id()?);
        storage.insert((*class, name.clone()), (flag, value));
        let initial = next.expr(ExprKind::Literal(Literal::Boolean(false)))?;
        let copy = next.expr(ExprKind::Module(declared))?;
        let binding = |id, name: &str, declared| Binding {
            id,
            name: name.to_owned(),
            declared,
            mutable: true,
            generated: true,
            label_jump_flag: false,
        };
        added.push((
            declared,
            Declaration {
                binding: binding(
                    flag,
                    "static field written",
                    ValueType::plain(ScalarKind::Boolean),
                ),
                initializer: initial,
            },
            Declaration {
                binding: binding(value, "static field value", ty),
                initializer: copy,
            },
        ));
    }
    let mut types = types;
    for (_, flag, value) in &added {
        types.insert(flag.binding.id, flag.binding.declared);
        types.insert(value.binding.id, value.binding.declared);
    }
    let mut rewrite = Rewrite {
        shared: &shared,
        stored: &stored,
        groups,
        reads: &reads,
        writes: &writes,
        this: &this,
        super_sites: &super_sites,
        copies: &copies,
        class: None,
        storage: &storage,
        types: &types,
        next,
        helpers: BTreeMap::new(),
        generated: Vec::new(),
        failed: None,
    };
    rewrite.walk_program(program);
    if let Some(error) = rewrite.failed {
        return Err(error);
    }
    let generated = std::mem::take(&mut rewrite.generated);
    // Each pair follows the declaration of the field it starts as, so that its initializer
    // reads a binding that has its value.
    for (declared, flag, value) in added.into_iter().rev() {
        let at = program
            .modules
            .iter()
            .position(|declaration| declaration.binding.id == declared)
            .ok_or_else(|| anyhow!("a stored static field has no module declaration"))?;
        program.modules.insert(at + 1, value);
        program.modules.insert(at + 1, flag);
    }
    for function in generated {
        program.functions.insert(function.id, function);
    }
    Ok(())
}
