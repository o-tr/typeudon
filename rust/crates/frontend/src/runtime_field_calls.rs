use crate::hir as h;
use anyhow::Result;
use h::actions::{Action, action_with};
use h::visit::{self, Visit};
use typeudon_analysis::effects;
use typeudon_analysis::exception_flow;
use typeudon_externs::host_effects::computes_only;
use typeudon_hir::{HashMap, HashSet};
mod early_owner;

/// Whether a behaviour field initializer that runs code may run. It is evaluated once before the
/// first event, after every module is evaluated and untouched literals hold their values; the
/// initializers that run code then run in declaration order. It matches Node only when nothing it or
/// its callees reach can tell the two apart: it reads no field but an earlier ordinary one and
/// writes a declaration-initialized scalar. A later scalar needs a store at its declaration,
/// and the write cannot depend on the old value. A write cannot survive
/// an abrupt bootstrap that can be retried.
/// Module variables are already in place, so writing one is in order.
///
/// Why the declaration order decides instead of requiring code that reads nothing: a method over
/// an earlier field is the ordinary use and matches Node, while a read of a later field sees its
/// literal here and `undefined` in Node.
pub(crate) fn check_runtime_field_calls(
    program: &mut h::Program,
    next_expr: &mut u32,
    declaration_initialized: &HashSet<h::FieldId>,
    early_owner_fields: &HashMap<
        h::FieldId,
        typeudon_frontend_registration::check::EarlyOwnerField,
    >,
    ordinary_constructors: &HashSet<h::ShapeId>,
    constructors: &[h::FunctionId],
) -> Result<()> {
    // The importer fills a child behaviour's reference before anything runs.
    let ordinary = |field: &h::Field| !field.host_writable() || field.sub_behaviour.is_some();
    let mut writes = Writes::default();
    for (index, field) in program.fields.iter().enumerate() {
        let h::FieldInitializer::Runtime(initializer) = &field.initializer else {
            continue;
        };
        let mut earlier = HashSet::default();
        let mut writable = HashSet::default();
        for (position, field) in program.fields.iter().enumerate() {
            // A scalar assigned in the constructor body can have an earlier slot
            // but no value yet. Only an explicit undefined start represents absence.
            if position < index
                && ordinary(field)
                && declaration_ready(field, declaration_initialized)
            {
                earlier.insert(field.identity);
            }
            if position != index && writable_scalar(field, declaration_initialized) {
                writable.insert(field.identity);
            }
        }
        check_initializer(program, initializer, &earlier, &writable, true, &mut writes)?;
    }
    let mut early = early_owner::Proof::new(program, early_owner_fields)?;
    let mut prior_ready = HashSet::default();
    let mut predecessors_checked = true;
    // Objects the behaviour keeps are built in declaration order among the field initializers.
    for (index, object) in program.objects.persistent.iter().enumerate() {
        let Some(initializer) = &object.initializer else {
            prior_ready.clear();
            predecessors_checked = false;
            continue;
        };
        let needs_early_proof = early.requires(object);
        let root_identity = object.identity.0;
        let earlier_fields = |needs_readiness: bool| {
            program
                .fields
                .iter()
                .filter(|field| {
                    ordinary(field)
                        && field.identity.0 < object.identity.0
                        && (!needs_readiness
                            || initialized_at_declaration(field, declaration_initialized))
                })
                .map(|field| field.identity)
                // A kept object ordinarily may use the importer-filled slots and earlier kept
                // objects. Erased-owner calls require an authored declaration readiness receipt;
                // importer slots and unproved constructors have no readiness receipt.
                .chain(
                    object
                        .child_slots
                        .iter()
                        .copied()
                        .filter(|_| !needs_readiness),
                )
                .chain(
                    program.objects.persistent[..index]
                        .iter()
                        .filter(|object| {
                            !needs_readiness
                                || (object.identity.0 < root_identity
                                    && prior_ready.contains(&object.identity))
                        })
                        .map(|object| object.identity),
                )
                .collect::<HashSet<_>>()
        };
        let earlier = earlier_fields(needs_early_proof);
        if needs_early_proof {
            let writable = program
                .fields
                .iter()
                .filter(|field| {
                    earlier.contains(&field.identity)
                        && writable_scalar(field, declaration_initialized)
                })
                .map(|field| field.identity)
                .collect();
            // This root may write only preceding declaration-initialized
            // scalar behaviour slots. Record which actual checked stores ran
            // through the same body authority, independently of prior roots.
            let mut checked = Writes {
                any: writes.any,
                established: Some(HashSet::default()),
                ..Writes::default()
            };
            check_initializer(
                program,
                initializer,
                &earlier,
                &writable,
                true,
                &mut checked,
            )
            .map_err(early_owner::refusal)?;
            early.prove(
                program,
                object,
                initializer,
                checked.established.as_ref().unwrap(),
                writes.early_started,
            )?;
            if !writes.any && checked.any {
                writes.early_started = true;
            }
            writes.any |= checked.any;
        } else {
            let result = check_initializer(
                program,
                initializer,
                &earlier,
                &HashSet::default(),
                false,
                &mut writes,
            );
            if writes.early_started {
                result.map_err(early_owner::refusal)?;
            } else {
                result?;
            }
            if early.ready_predecessor(program, object, || {
                // A demanded earlier constructor read uses precisely the
                // same established-field census and body authority as the
                // owner call itself; the proof establishes no new writes.
                predecessors_checked
                    && check_initializer(
                        program,
                        initializer,
                        &earlier_fields(true),
                        &HashSet::default(),
                        true,
                        &mut Writes::default(),
                    )
                    .is_ok()
            }) {
                prior_ready.insert(object.identity);
            } else {
                prior_ready.clear();
                predecessors_checked = false;
            }
        }
    }
    early.finish()?;
    // A ready layout used to guarantee completion before the object was
    // published. The implicit constructor must retain that guarantee, including
    // the initializers of its fields and the callees they enter.
    if writes.any || !ordinary_constructors.is_empty() {
        let raises = exception_flow::analyze_unproven(program);
        for shape in ordinary_constructors {
            if let Some(id) = program.objects.constructors.get(shape) {
                typeudon_hir::ensure_supported!(!raises.escapes(*id), "{THROWS}");
            }
        }
        if !writes.any {
            return Ok(());
        }
        // A failed first-entry bootstrap can run again. A write into a preloaded field must
        // not survive such a failure, so use the same shared exception authority as other
        // construction checks, conservatively before any range proof.
        if program.fields.iter().any(|field| matches!(&field.initializer, h::FieldInitializer::Runtime(value) if raises.expression(value)))
            || program.objects.persistent.iter().any(|object| object.initializer.as_ref().is_some_and(|value| raises.expression(value)))
            || !constructors.iter().all(|function| program.functions.contains_key(function) && !raises.escapes(*function))
        {
            if writes.early_started {
                return Err(early_owner::refusal(WRITE));
            }
            typeudon_hir::bail_unsupported!("{WRITE}");
        }
        writes.install_stores(program, next_expr)?;
    }
    Ok(())
}

fn writable_scalar(field: &h::Field, declaration_initialized: &HashSet<h::FieldId>) -> bool {
    declaration_initialized.contains(&field.identity)
        && field.mutable
        && !field.host_writable()
        && !field.ty.nullable()
        && matches!(field.ty.payload, Some(h::PayloadKind::Scalar(_)))
}

fn declaration_ready(field: &h::Field, declaration_initialized: &HashSet<h::FieldId>) -> bool {
    !matches!(field.ty.payload, Some(h::PayloadKind::Scalar(_)))
        || initialized_at_declaration(field, declaration_initialized)
}

fn initialized_at_declaration(
    field: &h::Field,
    declaration_initialized: &HashSet<h::FieldId>,
) -> bool {
    declaration_initialized.contains(&field.identity)
        || matches!(field.initializer, h::FieldInitializer::Undefined)
}

#[derive(Default)]
struct Writes {
    any: bool,
    /// The first provisionally accepted write was reached from an early owner.
    early_started: bool,
    later: HashSet<h::FieldId>,
    /// Present only while one early-owner root is being authenticated.
    established: Option<HashSet<h::FieldId>>,
}

impl Writes {
    fn record(&mut self, id: h::FieldId, earlier: bool) {
        self.any = true;
        if earlier {
            if let Some(established) = &mut self.established {
                established.insert(id);
            }
        } else {
            self.later.insert(id);
        }
    }

    fn install_stores(mut self, program: &mut h::Program, next_expr: &mut u32) -> Result<()> {
        // A runtime initializer already replaces the early write. Preloading a literal
        // would leave the write in place, so give it the same ordered store instead.
        for field in &program.fields {
            if matches!(field.initializer, h::FieldInitializer::Runtime(_)) {
                self.later.remove(&field.identity);
            }
        }
        if self.later.is_empty() {
            return Ok(());
        }

        // An implicit call or an unknown effect anywhere before the declaration
        // could observe the temporary value even without a direct field read.
        let analysis = effects::Analysis::of(program);
        let check = |pending: &HashSet<h::FieldId>, value: &h::Expr| -> Result<()> {
            if pending.is_empty() {
                return Ok(());
            }
            let effects = analysis.evaluation(value);
            typeudon_hir::ensure_supported!(
                !effects.unknown
                    && !effects.unnamed
                    && !effects.reads.unknown
                    && !effects.suspends
                    && pending.is_disjoint(&effects.reads.fields),
                "{WRITE}"
            );
            Ok(())
        };
        let mut pending = self.later.clone();
        for field in &program.fields {
            pending.remove(&field.identity);
            if let h::FieldInitializer::Runtime(value) = &field.initializer {
                check(&pending, value)?;
            }
        }
        for object in &program.objects.persistent {
            let pending = self
                .later
                .iter()
                .copied()
                .filter(|id| id.0 > object.identity.0)
                .collect();
            if let Some(value) = &object.initializer {
                check(&pending, value)?;
            } else {
                typeudon_hir::ensure_supported!(
                    pending.is_empty() || !program.objects.constructors.contains_key(&object.shape),
                    "{WRITE}"
                );
            }
        }

        for field in &mut program.fields {
            if !self.later.contains(&field.identity) {
                continue;
            }
            let Some(literal) = ordinary_literal(&field.initializer) else {
                typeudon_hir::bail_unsupported!("{WRITE}");
            };
            field.initializer = h::FieldInitializer::Runtime(Box::new(h::Expr {
                id: h::ExprId(*next_expr),
                origin: h::Origin::default(),
                kind: h::ExprKind::Literal(literal),
            }));
            *next_expr += 1;
        }
        Ok(())
    }
}

fn ordinary_literal(initializer: &h::FieldInitializer) -> Option<h::Literal> {
    use h::{FieldInitializer::ScalarLiteral, Literal, ScalarKind};
    Some(match initializer {
        // Heap Number text encodes the bits, including the sign of zero.
        ScalarLiteral(ScalarKind::Number, bits) => {
            Literal::Number(f64::from_bits(u64::from_str_radix(bits, 16).ok()?))
        }
        ScalarLiteral(ScalarKind::Boolean, text) => Literal::Boolean(text.parse().ok()?),
        ScalarLiteral(ScalarKind::String, text) => Literal::String(text.clone()),
        _ => return None,
    })
}

fn check_initializer(
    program: &h::Program,
    initializer: &h::Expr,
    earlier: &HashSet<h::FieldId>,
    writable: &HashSet<h::FieldId>,
    moment_matters: bool,
    writes: &mut Writes,
) -> Result<()> {
    // The initializer is checked here; what it calls, below.
    let mut own = Body {
        earlier,
        writable,
        moment_matters,
        own_receiver: false,
        writes,
        constructors: &program.objects.constructors,
        callees: Vec::new(),
        refusal: None,
    };
    own.expr(initializer);
    if let Some(refusal) = own.refusal {
        let refusal = if writes.any { WRITE } else { refusal };
        typeudon_hir::bail_unsupported!("{refusal}");
    }
    let mut seen = HashSet::default();
    let mut pending = own.callees;
    while let Some(id) = pending.pop() {
        if !seen.insert(id) {
            continue;
        }
        let Some(function) = program.functions.get(&id) else {
            let refusal = if writes.any {
                WRITE
            } else {
                "a field initializer must reach only known function bodies"
            };
            typeudon_hir::bail_unsupported!("{refusal}");
        };
        if function.is_async {
            let refusal = if writes.any {
                WRITE
            } else {
                "a field initializer cannot call an async method"
            };
            typeudon_hir::bail_unsupported!("{refusal}");
        }
        let mut body = Body {
            earlier,
            writable,
            moment_matters,
            own_receiver: function.kind != h::CallableKind::InstanceMethod,
            writes,
            constructors: &program.objects.constructors,
            callees: Vec::new(),
            refusal: None,
        };
        visit::function(&mut body, function);
        if let Some(refusal) = body.refusal {
            let refusal = if writes.any { WRITE } else { refusal };
            typeudon_hir::bail_unsupported!("{refusal}");
        }
        pending.extend(body.callees);
    }
    Ok(())
}

const TIMED: &str = "a field initializer, or a method it calls, cannot log, read the time, or use a Unity object: Node does that while the instance is built";
const THROWS: &str = "a method that a field initializer calls cannot throw: Node ends the construction of the instance there";
const WRITE: &str = "a field initializer, or a method it calls, cannot assign a field";

struct Body<'a> {
    earlier: &'a HashSet<h::FieldId>,
    writable: &'a HashSet<h::FieldId>,
    /// Whether an effect or a value that depends on the moment, or a throw, is refused too. Why
    /// not for a kept object: its constructor has always been allowed to log, and only the
    /// field rules decide which of the two orders it can tell apart.
    moment_matters: bool,
    /// The function runs on an object of its own, whose `this` is not the behaviour.
    own_receiver: bool,
    // The first otherwise-refused write has been seen; if any proof later fails,
    // preserve that original first refusal rather than replacing its diagnostic.
    writes: &'a mut Writes,
    constructors: &'a h::HashMap<h::ShapeId, h::FunctionId>,
    callees: Vec<h::FunctionId>,
    refusal: Option<&'static str>,
}

impl Visit for Body<'_> {
    fn expr(&mut self, expr: &h::Expr) {
        if matches!(expr.kind, h::ExprKind::This) && !self.own_receiver {
            self.refusal
                .get_or_insert("a field initializer, or a method it calls, cannot pass `this` on");
        }
        if let h::ExprKind::Get {
            target: h::FieldTarget::Behavior(id),
            ..
        } = &expr.kind
            && !self.earlier.contains(id)
        {
            self.refusal.get_or_insert(
                "a field initializer, or a method it calls, reads only fields declared above that field, which hold no Inspector or synced value",
            );
        }
        match action_with(expr, self.constructors) {
            Action::Enter(function, _) => self.callees.push(function),
            // A member that computes from its operands answers the same at every moment.
            Action::NativeRead(member) if computes_only(member) => {}
            Action::Host(h::HostCall::Native(member)) if computes_only(*member) => {}
            // ECMAScript leaves the value to the engine, so no moment is the wrong one.
            Action::Host(h::HostCall::Math(h::MathIntrinsic::Random)) => {}
            // Why these: Node performs them while the instance is built, and here they run when
            // the first event installs the initializers, so an effect or a value that depends on
            // the moment is not the same.
            Action::Host(
                h::HostCall::DebugLog(_) | h::HostCall::ConsoleLog(_)
                        | h::HostCall::DateNow
                        | h::HostCall::Native(_)
                        | h::HostCall::PropagateCompletion
                        | h::HostCall::PromiseReject
                        | h::HostCall::PromiseResolve(_)
                        | h::HostCall::PromiseCellReason | h::HostCall::PromiseCellReasonValue(_)
                        | h::HostCall::PromiseExecutorCell { .. }
                        | h::HostCall::PromiseExecutorSettle { .. }
                        | h::HostCall::PromiseExecutorAdopt
                        | h::HostCall::PromiseExecutorPending
                        | h::HostCall::PromiseExecutorResult
                        | h::HostCall::PromiseAdopt(_)
                        | h::HostCall::PromiseAdoptThenable { .. }
                        | h::HostCall::PromiseCellValue(..)
                        | h::HostCall::PromiseStart,
            )
            // A Unity property (`Time.time`) is read at the moment too.
            | Action::NativeRead(_) => {
                if self.moment_matters {
                    self.refusal.get_or_insert(TIMED);
                }
            }
            Action::Write(place) => match place {
                h::Place::Field {
                    target: h::FieldTarget::Native(_),
                    ..
                } if self.moment_matters => {
                    self.refusal.get_or_insert(TIMED);
                }
                h::Place::Field {
                    target: h::FieldTarget::Behavior(id),
                    receiver: None,
                } if self.writable.contains(id)
                    && (self.earlier.contains(id)
                        || expr.write().is_some_and(|write| write.stored.is_some())) =>
                {
                    // A plain assignment reads only its operands, which the same walk
                    // checks below. Compound assignments and updates read the slot too.
                    if self.refusal.is_none() {
                        self.writes.record(*id, self.earlier.contains(id));
                    }
                }
                h::Place::Field {
                    target: h::FieldTarget::Behavior(_),
                    ..
                } => {
                    self.refusal.get_or_insert(WRITE);
                }
                // A module variable is in place before any initializer runs; the rest is
                // storage of a value the initializer already reached.
                h::Place::Module(_)
                | h::Place::Local(_)
                | h::Place::Index { .. }
                | h::Place::Field { .. } => {}
            },
            Action::Host(_)
            | Action::Construct(_)
            | Action::Wait | Action::Register
            | Action::ReplaceCaught(_)
            | Action::Nothing => {}
        }
        visit::walk_expr(self, expr);
    }
    fn stmt(&mut self, stmt: &h::Stmt) {
        // Node ends the construction at a throw; here the first event would meet it, and the
        // initializers would start again at the next one.
        if self.moment_matters && matches!(stmt.kind, h::StmtKind::Throw(_)) {
            self.refusal.get_or_insert(THROWS);
        }
        visit::walk_stmt(self, stmt);
    }
}
