//! The range solve's view of program-owned Number storage: private Behaviour fields and
//! complete mutable module entries are fields of one singleton object.
//!
//! Why a view and not a case in each field analysis: the invariant of a field, the guards that
//! narrow it and the counting of its steps are proved of `(shape, field)` of an object, and the
//! Behaviour is one object. The emitter reads the program itself, so only the ranges the solve
//! files by expression reach the generated code.
use crate::hir::flow::{FieldKey, Index, UnitKind};
use crate::hir::visit::{self, Visit};
use crate::hir::visit_mut::{self, VisitMut};
use crate::hir::*;
use std::collections::{HashMap, HashSet};
use std::ops::Deref;

/// The shape the fields are filed under, which no object of the program has.
pub const SHAPE: ShapeId = ShapeId(u32::MAX);
/// The most fields the view moves. Why a limit: a walk carries what it knows of each field it has
/// read and forgets it store by store, so its cost grows with the square of their number. The
/// fields past the limit keep their declared range, which is none.
const MAX_FIELDS: usize = 16;

/// One selected source module's physical field and exact ordered initial Number.
#[derive(Clone, Copy)]
pub struct ModuleField {
    pub identity: FieldId,
    pub initial_bits: u64,
}

/// The single program-owned object view, and the exact module bindings it projects.
pub struct View {
    program: Program,
    module_fields: HashMap<BindingId, ModuleField>,
}

impl Deref for View {
    type Target = Program;
    fn deref(&self) -> &Program {
        &self.program
    }
}

impl View {
    pub fn module_fields(&self) -> &HashMap<BindingId, ModuleField> {
        &self.module_fields
    }
}

/// `None` when no field or module qualifies, so that the solve reads the program.
pub fn view(program: &Program) -> Option<View> {
    view_with_index(&Index::build(program))
}

/// The production solve already owns the exact original HIR index.
pub fn view_with_index(index: &Index<'_>) -> Option<View> {
    let program = index.program();
    let mut scan = Scan::default();
    visit::program(&mut scan, program);
    // Why not a field an initializer mentions: it is read there as the object is built, which the
    // walk of a Behaviour field follows and the walk of an object's field does not.
    let mut built = Scan::default();
    visit::initializers(&mut built, program);
    let mut starts: Vec<ReadyField> = program
        .fields
        .iter()
        .filter(|field| !built.mentioned.contains(&field.identity))
        .filter(|field| scan.written.contains(&field.identity))
        .filter_map(|field| start(field, true))
        .take(MAX_FIELDS)
        .collect();
    // Keep every old written-field choice ahead of the new read-only projections.
    // A setter dispatched through a view can write even when no explicit place does.
    if starts.len() < MAX_FIELDS && !scan.external_write {
        let dispatched: HashSet<_> = crate::effects::dispatch_targets(program)
            .into_values()
            .flat_map(|(_, fields)| fields)
            .collect();
        starts.extend(
            program
                .fields
                .iter()
                .filter(|field| {
                    scan.mentioned.contains(&field.identity)
                        && !scan.written.contains(&field.identity)
                        && !built.mentioned.contains(&field.identity)
                        && !dispatched.contains(&field.identity)
                })
                .filter_map(|field| start(field, false))
                .take(MAX_FIELDS - starts.len()),
        );
    }
    let fields = starts.iter().map(ReadyField::identity).collect();
    let (module_fields, functions) = if scan.external_write || built.external_write {
        (HashMap::new(), HashSet::new())
    } else {
        project_modules(index, &mut starts)
    };
    if starts.is_empty() {
        return None;
    }
    let mut moved = Move {
        fields,
        modules: &module_fields,
        next: typeudon_hir_passes::split_entries::Next::after(program),
    };
    let mut view = program.clone();
    visit_mut::program(&mut moved, &mut view);
    for function in view.functions.values_mut() {
        if function.object_shape.is_none()
            && (function.kind == CallableKind::InstanceMethod || functions.contains(&function.id))
        {
            function.object_shape = Some(SHAPE);
        }
    }
    view.objects.shapes.insert(SHAPE, starts);
    Some(View {
        program: view,
        module_fields,
    })
}

/// The functions reachable while the program is materializing its storage.
/// A projected module's initial literal is not an entry fact in these bodies.
fn initializer_functions(index: &Index<'_>) -> HashSet<FunctionId> {
    let mut pending: Vec<_> = index
        .module_calls()
        .iter()
        .chain(index.initialiser_calls())
        .chain(index.ready_calls())
        .map(|site| site.callee)
        .chain(index.program().module_origins.statements.iter().copied())
        .collect();
    let mut reached = HashSet::new();
    while let Some(function) = pending.pop() {
        if reached.insert(function) {
            pending.extend(index.callees(function));
        }
    }
    reached
}

/// Exact scalar module sites share the same one program-owned object. Only
/// complete synchronous, receiverless units after initialization participate.
fn project_modules(
    index: &Index<'_>,
    starts: &mut Vec<ReadyField>,
) -> (HashMap<BindingId, ModuleField>, HashSet<FunctionId>) {
    let program = index.program();
    let mut projected = HashMap::new();
    let mut functions = HashSet::new();
    if starts.len() == MAX_FIELDS {
        return (projected, functions);
    }
    // Only a real mutable scalar candidate needs the initializer reachability scan.
    let mut initializers = None;
    // Only already initialized, never-written source names can lend their
    // exact value to this ordered initialization walk, not to later entries.
    let mut previous = HashMap::new();
    let mut next = program
        .fields
        .iter()
        .map(|f| f.identity.0)
        .max()
        .unwrap_or(0);
    for declaration in &program.modules {
        if starts.len() == MAX_FIELDS {
            break;
        }
        let binding = &declaration.binding;
        // Only the original checked declaration can establish a module's
        // program-owned storage. Generated transport/module cells have their
        // own lifetime and must not borrow this source-entry receipt.
        if binding.declared != ValueType::plain(ScalarKind::Number)
            || program
                .module_origins
                .declared
                .binary_search_by_key(&binding.id.0, |(id, _)| id.0)
                .is_err()
        {
            continue;
        }
        let Some(literal) = initial_number(declaration, &previous) else {
            continue;
        };
        let sites = index.field(FieldKey::Module(binding.id));
        if sites.writes.is_empty() {
            previous.insert(binding.id, literal);
            continue;
        }
        if !binding.mutable || sites.reads.is_empty() {
            continue;
        }
        let initializers = initializers.get_or_insert_with(|| initializer_functions(index));
        let users: Option<HashSet<_>> = sites
            .reads
            .iter()
            .map(|site| site.unit)
            .chain(sites.writes.iter().map(|site| site.unit))
            .map(|unit| {
                let UnitKind::Function(function) = index.unit(unit).kind else {
                    return None;
                };
                let body = program.functions.get(&function)?;
                (!initializers.contains(&function)
                    && body.object_shape.is_none()
                    && !body.is_async
                    && body
                        .parameters
                        .iter()
                        .all(|p| !matches!(p.initialization, ParameterInit::Default(_))))
                .then_some(function)
            })
            .collect();
        let Some(users) = users else {
            continue;
        };
        let Some(id) = next.checked_add(1) else {
            break;
        };
        next = id;
        let identity = FieldId(id);
        projected.insert(
            binding.id,
            ModuleField {
                identity,
                initial_bits: literal.to_bits(),
            },
        );
        starts.push(ReadyField::Scalar(ReadyScalar {
            identity,
            ty: binding.declared,
            kind: ScalarKind::Number,
            literal: format!("{:016x}", literal.to_bits()),
            mutable: true,
        }));
        functions.extend(users);
    }
    // A receiverless caller that reaches a selected module uses the same
    // program-owned cell. Reuse the actual indexed call sites, not name matches.
    let mut pending: Vec<_> = functions.iter().copied().collect();
    while let Some(function) = pending.pop() {
        for site in index.calls(function) {
            let UnitKind::Function(caller) = index.unit(site.unit).kind else {
                continue;
            };
            if program
                .functions
                .get(&caller)
                .is_some_and(|f| f.object_shape.is_none())
                && functions.insert(caller)
            {
                pending.push(caller);
            }
        }
    }
    (projected, functions)
}

/// Exact computation during initialization, through prior stable source
/// declarations only. The common evaluator handles pure ECMAScript operations,
/// including the distinction between -0 and +0; a read with no receipt or a
/// call whose value cannot be computed gives no initial Number.
fn initial_number(declaration: &Declaration, previous: &HashMap<BindingId, f64>) -> Option<f64> {
    use crate::hir::constant::{Constant, evaluate};
    evaluate(&declaration.initializer, &mut |leaf| {
        let ExprKind::Module(binding) = leaf.kind else {
            return None;
        };
        previous.get(&binding).copied().map(Constant::Number)
    })?
    .number()
}

/// What the field starts as, when the program's stores are its only other values.
/// A field with no store in the entire program is immutable in this analysis view.
fn start(field: &Field, written: bool) -> Option<ReadyField> {
    let FieldInitializer::ScalarLiteral(ScalarKind::Number, literal) = &field.initializer else {
        return None;
    };
    // The Inspector, the network or the importer writes the excluded fields.
    ((!written || field.mutable)
        && !field.host_writable()
        && field.sub_behaviour.is_none()
        && field.owner.is_none()
        && field.ty == ValueType::plain(ScalarKind::Number))
    .then(|| {
        ReadyField::Scalar(ReadyScalar {
            identity: field.identity,
            ty: field.ty,
            kind: ScalarKind::Number,
            literal: literal.clone(),
            mutable: written,
        })
    })
}

#[derive(Default)]
struct Scan {
    written: HashSet<FieldId>,
    mentioned: HashSet<FieldId>,
    external_write: bool,
}

impl Visit for Scan {
    fn expr(&mut self, expr: &Expr) {
        if let ExprKind::Get {
            target: FieldTarget::Behavior(field),
            ..
        } = expr.kind
        {
            self.mentioned.insert(field);
        }
        use crate::host_effects::{Reach, host_effect};
        use typeudon_hir::actions::{Action, action};
        match action(expr) {
            Action::Host(call) => {
                self.external_write |=
                    matches!(host_effect(call).reach, Reach::Engine | Reach::Program);
            }
            Action::NativeRead(member @ NativeMember::External(_)) => {
                self.external_write |= !crate::host_effects::member_runs_no_project_code(member);
            }
            Action::Nothing
            | Action::Write(_)
            | Action::Enter(..)
            | Action::Construct(_)
            | Action::NativeRead(_)
            | Action::Wait
            | Action::Register
            | Action::ReplaceCaught(_) => {}
        }
        visit::walk_expr(self, expr);
    }

    fn place(&mut self, place: &Place) {
        if let Place::Field { target, .. } = place {
            match target {
                FieldTarget::Behavior(field) => {
                    self.written.insert(*field);
                    self.mentioned.insert(*field);
                }
                FieldTarget::Native(NativeMember::External(member)) => {
                    self.external_write |=
                        !crate::host_effects::member_store_runs_no_project_code(member);
                }
                FieldTarget::Builtin(_)
                | FieldTarget::MapSize(_)
                | FieldTarget::Object { .. }
                | FieldTarget::ObjectPresence { .. }
                | FieldTarget::Native(_)
                | FieldTarget::ArrayLength
                | FieldTarget::StringLength => {}
            }
        }
        visit::walk_place(self, place);
    }
}

struct Move<'a> {
    fields: HashSet<FieldId>,
    modules: &'a HashMap<BindingId, ModuleField>,
    next: typeudon_hir_passes::split_entries::Next,
}

impl Move<'_> {
    /// Why an explicit `this`: a Behaviour field has no receiver in the IR, and the walks of an
    /// object's field read one.
    fn access(
        &mut self,
        target: &mut FieldTarget,
        receiver: &mut Option<Box<Expr>>,
        origin: Origin,
    ) {
        let FieldTarget::Behavior(field) = *target else {
            return;
        };
        if !self.fields.contains(&field) {
            return;
        }
        *target = FieldTarget::Object {
            shape: SHAPE,
            field,
        };
        if receiver.is_none() {
            *receiver = Some(Box::new(Expr {
                id: self.next.expression().expect("expression identity"),
                origin,
                kind: ExprKind::This,
            }));
        }
    }
}

impl VisitMut for Move<'_> {
    fn expr(&mut self, expr: &mut Expr) {
        let origin = expr.origin;
        match &mut expr.kind {
            ExprKind::Module(binding) => {
                if let Some(field) = self.modules.get(binding) {
                    expr.kind = ExprKind::Get {
                        target: FieldTarget::Object {
                            shape: SHAPE,
                            field: field.identity,
                        },
                        receiver: None,
                    };
                }
            }
            ExprKind::Get { target, receiver } => self.access(target, receiver, origin),
            ExprKind::Assign {
                target: Place::Field { target, receiver },
                ..
            }
            | ExprKind::Update {
                target: Place::Field { target, receiver },
                ..
            } => self.access(target, receiver, origin),
            _ => {}
        }
        visit_mut::walk_expr(self, expr);
    }

    fn place(&mut self, place: &mut Place) {
        // A place outside an assignment or an update.
        match place {
            Place::Module(binding) => {
                if let Some(field) = self.modules.get(binding) {
                    *place = Place::Field {
                        target: FieldTarget::Object {
                            shape: SHAPE,
                            field: field.identity,
                        },
                        receiver: None,
                    };
                }
            }
            Place::Field { target, receiver } => {
                let origin = receiver.as_ref().map(|receiver| receiver.origin);
                if let Some(origin) = origin {
                    self.access(target, receiver, origin);
                } else if let FieldTarget::Behavior(field) = *target
                    && self.fields.contains(&field)
                {
                    *target = FieldTarget::Object {
                        shape: SHAPE,
                        field,
                    };
                }
            }
            Place::Local(_) | Place::Index { .. } => {}
        }
        visit_mut::walk_place(self, place);
    }
}
