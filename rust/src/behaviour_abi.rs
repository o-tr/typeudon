//! Cross-program ABI diagnostics use the same signatures as the runtime guard, without
//! assuming that an Inspector field, a parameter or a lookup is wired to a particular program.
use crate::{CompileOptions, Location};
use serde::Serialize;
use std::{collections::BTreeSet, path::PathBuf, sync::Arc};
use typeudon_frontend::project::LinkedProject;
use typeudon_hir::{
    AssignmentOperator, BehaviourCallAbi, BehaviourExportAbi, BindingId, CallTarget, Declaration,
    Expr, ExprKind, ExternalAccess, FieldId, FieldTarget, ForInit, FunctionId, HashMap, HashSet,
    HostCall, Literal, NativeKind, NativeMember, Origin, ParameterInit, PayloadKind, Place,
    Program, ShapeId, Stmt, StmtKind,
    actions::{self, Action},
    visit::{self, Visit},
};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct OwnedTarget {
    pub program: String,
    pub prefix: String,
    pub field: String,
}

/// The owner of an authenticated token is either the current allocation
/// owner or an exact generated incoming wire slot. The latter still needs
/// a complete batch provider graph before it denotes a published program.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum OwnerSource {
    OwnProgram,
    Ingress(String),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct OwnerTransfer {
    pub wire: String,
    pub sources: Option<Arc<BTreeSet<OwnerSource>>>,
}

#[derive(Clone)]
pub(crate) struct CallSite {
    pub expression: Option<typeudon_hir::ExprId>,
    pub abi: BehaviourCallAbi,
    /// The call helper the site calls.
    pub function: FunctionId,
    /// None is open-world; Some lists the origins of all possible non-null receivers.
    pub targets: Option<Arc<BTreeSet<StaticTarget>>>,
    /// Incoming Behaviour-argument wires this call site's receiver was read from. This is
    /// diagnostic evidence only; it never changes the ABI target set above.
    pub receiver_inputs: Option<Arc<BTreeSet<String>>>,
    /// Programs whose own handle a live call site delivered to this receiver's parameter.
    /// Resolved by the batch diagnostic from actual call sites and export delivery records.
    pub delivered_programs: Option<Arc<BTreeSet<String>>>,
    pub owner_origins: Option<Arc<BTreeSet<OwnerSource>>>,
    pub owner_transfers: Vec<OwnerTransfer>,
    /// Actual published programs required by the resolved owner transport graph,
    /// including forwarding paths that the result closure must not prune.
    pub owner_dependencies: BTreeSet<String>,
    pub origin: Option<Origin>,
    pub position: Option<(PathBuf, u32, u32)>,
    pub location: Option<Location>,
}

impl CallSite {
    pub(crate) fn has_open_origin(&self) -> bool {
        self.targets.as_ref().is_none_or(|targets| {
            targets
                .iter()
                .any(|origin| matches!(origin, StaticTarget::WiredField(_)))
        })
    }

    pub fn place(&self) -> String {
        self.position
            .as_ref()
            .map_or_else(String::new, |(path, line, column)| {
                format!("{}:{line}:{column}: ", path.display())
            })
    }
}

/// Only the importer-owned child declaration and the current program are closed-world
/// roots. A type annotation, even a final-looking class, is not a points-to proof.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum StaticTarget {
    Owned(OwnedTarget),
    /// An unchanged serialized reference. Its initial value is only known at scene wiring time,
    /// and other behaviours can still write it through the public host API.
    WiredField(String),
    OwnProgram,
    /// A concrete program reached through an actual owner-reference transport
    /// graph, not a serialized field or a type prefix candidate.
    OwnerProgram {
        program: String,
        prefix: String,
    },
}

impl StaticTarget {
    pub(crate) fn matches(&self, stem: &str, target: &str, export: &BehaviourExportAbi) -> bool {
        match self {
            Self::Owned(owned) => owned.program == target && owned.prefix == export.own_prefix,
            Self::OwnProgram => stem == target,
            Self::OwnerProgram { program, prefix } => {
                program == target && prefix == &export.own_prefix
            }
            Self::WiredField(_) => false,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Node {
    Binding(BindingId),
    Return(FunctionId),
    Receiver(FunctionId),
    Field(FieldId),
    Member(ShapeId, FieldId),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Source {
    Node(Node),
    OwnProgram,
    Ingress(FieldId),
    HandleInput(FieldId),
    Null,
    Open,
}

struct PendingSite {
    expression: typeudon_hir::ExprId,
    function: FunctionId,
    abi: BehaviourCallAbi,
    origin: Origin,
    receiver: Vec<Source>,
    transfers: Vec<(String, Vec<Source>)>,
}

/// Collect every possible definition before asking about a receiver. The graph deliberately
/// overapproximates control flow, including loop iterations, branch joins and captured writes.
/// A single unmodelled origin makes the set open. It is never safe to turn an incomplete
/// set of candidates into a hard error; a compatible member of a closed set may also be the
/// only reachable target at a particular call (e.g. when correlated with a branch condition).
struct Definitions<'a> {
    program: &'a Program,
    inputs: HashMap<Node, Vec<Source>>,
    retained: HashSet<FunctionId>,
    written_fields: HashSet<FieldId>,
    raw_program_write: bool,
    raw_write_receivers: Vec<Vec<Source>>,
    current: Option<FunctionId>,
    owner_inputs: HashMap<FieldId, String>,
    dispatch_receivers: HashMap<FunctionId, Vec<FunctionId>>,
    sites: Vec<PendingSite>,
}

impl Definitions<'_> {
    fn arguments(&mut self, function: FunctionId, arguments: &[Expr]) {
        // An uncalled forwarding method has no parameter origins. Its calls cannot
        // supply values to a retained body. Keep collecting ABI sites and raw writes.
        if self.current.is_some_and(|id| !self.retained.contains(&id)) {
            return;
        }
        if let Some(callee) = self.program.functions.get(&function) {
            for (index, parameter) in callee.parameters.iter().enumerate() {
                let node = Node::Binding(parameter.binding);
                if let Some(argument) = arguments.get(index) {
                    self.define(node, argument);
                } else if !matches!(parameter.initialization, ParameterInit::Default(_)) {
                    self.open(node);
                }
            }
        }
    }

    fn sources(&self, expression: &Expr, out: &mut Vec<Source>) {
        match &expression.kind {
            ExprKind::This => {
                if let Some(function) = self.current
                    && self
                        .program
                        .functions
                        .get(&function)
                        .is_some_and(|f| f.object_shape.is_some())
                {
                    out.push(Source::Node(Node::Receiver(function)));
                } else {
                    out.push(Source::Open);
                }
            }
            ExprKind::Call {
                target: CallTarget::Host(HostCall::OwnerReferenceReadOwner { .. }),
                receiver: None,
                arguments,
            } => {
                if let [value] = arguments.as_slice() {
                    self.sources(value, out);
                } else {
                    out.push(Source::Open);
                }
            }
            ExprKind::Call {
                target: CallTarget::Host(HostCall::OwnerReferenceReceive { .. }),
                receiver: None,
                arguments,
            } => {
                let mut roots = Vec::new();
                if let [owner, _] = arguments.as_slice() {
                    self.sources(owner, &mut roots);
                }
                if let [Source::Node(Node::Field(field))] = roots.as_slice()
                    && self.owner_inputs.contains_key(field)
                {
                    out.push(Source::Ingress(*field));
                } else {
                    out.push(Source::Open);
                }
            }
            ExprKind::Local(binding) | ExprKind::Module(binding) => {
                out.push(Source::Node(Node::Binding(*binding)));
            }
            ExprKind::Get {
                target: FieldTarget::Behavior(field),
                receiver: None,
            } => {
                out.push(Source::Node(Node::Field(*field)));
            }
            ExprKind::Get {
                target: FieldTarget::Object { shape, field },
                ..
            } => out.push(Source::Node(Node::Member(*shape, *field))),
            ExprKind::Get {
                target: FieldTarget::Native(NativeMember::External(member)),
                receiver: None,
            } if matches!(member.access, ExternalAccess::Owner)
                && typeudon_frontend_registration::check::is_behaviour_handle(member.receiver) =>
            {
                out.push(Source::OwnProgram);
            }
            ExprKind::Conditional { yes, no, .. } => {
                self.sources(yes, out);
                self.sources(no, out);
            }
            ExprKind::Logical { left, right, .. } => {
                self.sources(left, out);
                self.sources(right, out);
            }
            ExprKind::Assign {
                operator: AssignmentOperator::Assign,
                value,
                ..
            }
            | ExprKind::ViewUpcast { value, .. }
            | ExprKind::ViewDowncast { value, .. } => self.sources(value, out),
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                ..
            } => {
                if self.program.functions.contains_key(function) {
                    out.push(Source::Node(Node::Return(*function)));
                } else {
                    out.push(Source::Open);
                }
            }
            ExprKind::Literal(Literal::Null | Literal::Undefined) => out.push(Source::Null),
            _ => out.push(Source::Open),
        }
    }

    fn define(&mut self, node: Node, value: &Expr) {
        let mut sources = Vec::new();
        self.sources(value, &mut sources);
        self.inputs.entry(node).or_default().extend(sources);
    }

    fn open(&mut self, node: Node) {
        self.inputs.entry(node).or_default().push(Source::Open);
    }

    fn declarations(&mut self, declarations: &[Declaration]) {
        for declaration in declarations {
            self.define(
                Node::Binding(declaration.binding.id),
                &declaration.initializer,
            );
        }
    }

    fn write(&mut self, place: &Place, value: Option<&Expr>) {
        match place {
            Place::Local(binding) | Place::Module(binding) => {
                if let Some(value) = value {
                    self.define(Node::Binding(*binding), value);
                } else {
                    self.open(Node::Binding(*binding));
                }
            }
            Place::Field {
                target: FieldTarget::Behavior(field),
                ..
            } => {
                self.written_fields.insert(*field);
                if let Some(value) = value {
                    self.define(Node::Field(*field), value);
                } else {
                    self.open(Node::Field(*field));
                }
            }
            Place::Field {
                target: FieldTarget::Object { shape, field },
                ..
            } => {
                let node = Node::Member(*shape, *field);
                if self.inputs.contains_key(&node) {
                    if let Some(value) = value {
                        self.define(node, value);
                    } else {
                        self.open(node);
                    }
                }
            }
            Place::Field { .. } | Place::Index { .. } => {}
        }
    }
}

/// This view is built only once all definitions, writes and wiring roots are final.
struct ReceiverGraph<'a> {
    inputs: &'a HashMap<Node, Vec<Source>>,
    fields: &'a HashMap<FieldId, StaticTarget>,
    owner_inputs: &'a HashMap<FieldId, String>,
    handle_inputs: &'a HashMap<FieldId, String>,
    raw_program_write: bool,
    exports_self: bool,
}

impl ReceiverGraph<'_> {
    fn call_sites(&self, sites: &[PendingSite]) -> Vec<CallSite> {
        // Borrow the complete ordered query, not any one binding visited in the DFS.
        // A subgraph that looks seedless mid-cycle can resolve through its caller.
        // Cache negative answers too; retain no per-node copies of a target set.
        let mut completed = HashMap::default();
        let mut completed_inputs = HashMap::default();
        let mut completed_owner = HashMap::default();
        sites
            .iter()
            .map(|site| {
                let targets = if sites.len() == 1 {
                    self.resolve_native(&site.receiver).map(Arc::new)
                } else {
                    completed
                        .entry(site.receiver.as_slice())
                        .or_insert_with(|| self.resolve_native(&site.receiver).map(Arc::new))
                        .clone()
                };
                let receiver_inputs = if sites.len() == 1 {
                    self.resolve_receiver_inputs(&site.receiver).map(Arc::new)
                } else {
                    completed_inputs
                        .entry(site.receiver.as_slice())
                        .or_insert_with(|| {
                            self.resolve_receiver_inputs(&site.receiver).map(Arc::new)
                        })
                        .clone()
                };
                CallSite {
                    expression: Some(site.expression),
                    abi: site.abi.clone(),
                    function: site.function,
                    targets,
                    receiver_inputs,
                    delivered_programs: None,
                    owner_origins: site.abi.owner_reference.as_ref().and_then(|_| {
                        completed_owner
                            .entry(site.receiver.as_slice())
                            .or_insert_with(|| self.resolve_owner(&site.receiver).map(Arc::new))
                            .clone()
                    }),
                    owner_transfers: site
                        .transfers
                        .iter()
                        .map(|(wire, sources)| OwnerTransfer {
                            wire: wire.clone(),
                            sources: completed_owner
                                .entry(sources.as_slice())
                                .or_insert_with(|| self.resolve_owner(sources).map(Arc::new))
                                .clone(),
                        })
                        .collect(),
                    owner_dependencies: BTreeSet::new(),
                    origin: Some(site.origin),
                    position: None,
                    location: None,
                }
            })
            .collect()
    }

    fn resolve_native(&self, sources: &[Source]) -> Option<BTreeSet<StaticTarget>> {
        self.resolve(sources)?
            .into_iter()
            .map(|root| match root {
                ResolvedOrigin::Target(target) => Some(target),
                ResolvedOrigin::Ingress(_) | ResolvedOrigin::HandleInput(_) => None,
            })
            .collect()
    }

    fn resolve_owner(&self, sources: &[Source]) -> Option<BTreeSet<OwnerSource>> {
        self.resolve(sources)?
            .into_iter()
            .map(|root| match root {
                ResolvedOrigin::Target(StaticTarget::OwnProgram) => Some(OwnerSource::OwnProgram),
                ResolvedOrigin::Ingress(wire) => Some(OwnerSource::Ingress(wire)),
                ResolvedOrigin::Target(_) | ResolvedOrigin::HandleInput(_) => None,
            })
            .collect()
    }

    /// A receiver is evidence for a delivered Behaviour argument only when every origin of it is
    /// such an incoming parameter wire. A branch mixing it with another receiver is left open.
    fn resolve_receiver_inputs(&self, sources: &[Source]) -> Option<BTreeSet<String>> {
        let origins = self.resolve(sources)?;
        let mut wires = BTreeSet::new();
        for origin in origins {
            let ResolvedOrigin::HandleInput(wire) = origin else {
                return None;
            };
            wires.insert(wire);
        }
        (!wires.is_empty()).then_some(wires)
    }

    fn resolve(&self, sources: &[Source]) -> Option<BTreeSet<ResolvedOrigin>> {
        let mut pending = sources.to_vec();
        let mut seen = HashSet::default();
        let mut targets = BTreeSet::new();
        while let Some(source) = pending.pop() {
            match source {
                Source::Node(node) => {
                    if seen.insert(node) {
                        if self.raw_program_write && matches!(node, Node::Field(_)) {
                            return None;
                        }
                        if let Node::Field(field) = node
                            && let Some(target) = self.fields.get(&field)
                        {
                            targets.insert(ResolvedOrigin::Target(target.clone()));
                        } else {
                            pending.extend(self.inputs.get(&node)?.iter().copied());
                        }
                    }
                }
                Source::OwnProgram if self.exports_self => {
                    targets.insert(ResolvedOrigin::Target(StaticTarget::OwnProgram));
                }
                Source::Ingress(field) if !self.raw_program_write => {
                    targets.insert(ResolvedOrigin::Ingress(
                        self.owner_inputs.get(&field)?.clone(),
                    ));
                }
                Source::HandleInput(field) if !self.raw_program_write => {
                    targets.insert(ResolvedOrigin::HandleInput(
                        self.handle_inputs.get(&field)?.clone(),
                    ));
                }
                // Null/undefined fail the independent null guard, not the ABI guard.
                Source::Null => {}
                Source::OwnProgram | Source::Ingress(_) | Source::HandleInput(_) | Source::Open => {
                    return None;
                }
            }
        }
        // A cycle without a concrete origin or a wholly null receiver is not evidence.
        (!targets.is_empty()).then_some(targets)
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum ResolvedOrigin {
    Target(StaticTarget),
    Ingress(String),
    HandleInput(String),
}

impl Visit for Definitions<'_> {
    fn stmt(&mut self, stmt: &Stmt) {
        match &stmt.kind {
            StmtKind::Declare(declarations)
            | StmtKind::For {
                init: Some(ForInit::Declarations(declarations)),
                ..
            } => self.declarations(declarations),
            StmtKind::ForOf { binding, .. } => self.open(Node::Binding(binding.id)),
            StmtKind::Return(Some(value)) => {
                if let Some(function) = self.current {
                    self.define(Node::Return(function), value);
                }
            }
            _ => {}
        }
        visit::walk_stmt(self, stmt);
    }

    fn expr(&mut self, expr: &Expr) {
        match &expr.kind {
            ExprKind::Assign {
                operator,
                target,
                value,
            } => {
                self.write(
                    target,
                    (*operator == AssignmentOperator::Assign).then_some(value),
                );
            }
            ExprKind::Update { target, .. } => self.write(target, None),
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                receiver,
                arguments,
            } => {
                if let Some(receiver) = receiver {
                    self.define(Node::Receiver(*function), receiver);
                }
                if let Some(targets) = self.dispatch_receivers.get(function).cloned()
                    && let Some(receiver) = arguments.first()
                {
                    for target in targets {
                        self.define(Node::Receiver(target), receiver);
                    }
                }
                if let Some(abi) = self.program.behaviour_call_abis.get(function) {
                    let mut sources = Vec::new();
                    if let Some(receiver) = arguments.first() {
                        self.sources(receiver, &mut sources);
                    }
                    let transfers = abi
                        .owner_arguments
                        .iter()
                        .map(|transfer| {
                            let mut owners = Vec::new();
                            if let Some(value) = arguments.get(transfer.position + 1) {
                                if transfer.local_owner {
                                    owners.push(Source::OwnProgram);
                                } else {
                                    self.sources(value, &mut owners);
                                }
                            } else {
                                owners.push(Source::Open);
                            }
                            (transfer.wire.clone(), owners)
                        })
                        .collect();
                    self.sites.push(PendingSite {
                        expression: expr.id,
                        function: *function,
                        abi: abi.clone(),
                        origin: expr.origin,
                        receiver: sources,
                        transfers,
                    });
                }
                self.arguments(*function, arguments);
            }
            ExprKind::New { arguments, .. } => {
                if let Action::Enter(function, _) =
                    actions::action_with(expr, &self.program.objects.constructors)
                {
                    self.arguments(function, arguments);
                }
            }
            ExprKind::Call {
                target: CallTarget::Host(HostCall::Native(NativeMember::External(member))),
                receiver,
                ..
            } if is_program_write(member)
                && !self
                    .current
                    .is_some_and(|id| self.program.behaviour_call_helpers.contains(&id)) =>
            {
                // Raw program-variable writes can name any slot, including a serialized field.
                // Generated ABI helpers only write the callee's dedicated parameter slots.
                self.raw_program_write = true;
                let mut sources = Vec::new();
                if let Some(receiver) = receiver {
                    self.sources(receiver, &mut sources);
                } else {
                    sources.push(Source::Open);
                }
                self.raw_write_receivers.push(sources);
            }
            ExprKind::PromiseThen {
                promise,
                fulfilled,
                rejected,
            } => {
                // Callback parameters arrive through the promise machinery, not the direct calls
                // above. Its returns are not returns of the enclosing function.
                self.expr(promise);
                let enclosing = self.current.take();
                for handler in [fulfilled, rejected].into_iter().flatten() {
                    for parameter in &handler.parameters {
                        self.open(Node::Binding(parameter.id));
                    }
                    match &handler.body {
                        typeudon_hir::PromiseHandlerBody::Expression(value) => self.expr(value),
                        typeudon_hir::PromiseHandlerBody::Block(block) => {
                            for statement in &block.statements {
                                self.stmt(statement);
                            }
                        }
                    }
                }
                self.current = enclosing;
                return;
            }
            _ => {}
        }
        visit::walk_expr(self, expr);
    }
}

/// An owned child is created from a particular declaration by the importer, unlike an
/// ordinary behaviour reference. Do not use that fact for a field the program can overwrite.
pub(crate) struct Collected {
    pub calls: Vec<CallSite>,
    pub raw_program_write: bool,
}

fn is_program_write(member: &typeudon_hir::ExternalMember) -> bool {
    matches!(&member.access, ExternalAccess::Method { signature, .. }
        if typeudon_externs::entry(signature).is_some_and(|row| row.id.is_program_variable_write()))
}

#[derive(Default)]
struct ProgramWriteCensus(bool);

impl Visit for ProgramWriteCensus {
    fn expr(&mut self, expr: &Expr) {
        if self.0 {
            return;
        }
        if matches!(&expr.kind, ExprKind::Call { target: CallTarget::Host(HostCall::Native(NativeMember::External(member))), .. } if is_program_write(member))
        {
            self.0 = true;
        } else {
            visit::walk_expr(self, expr);
        }
    }
}

fn needs_receiver_graph(program: &Program, batch_result_contracts: bool) -> bool {
    if !program.behaviour_call_abis.is_empty() {
        return true;
    }
    if !batch_result_contracts {
        return false;
    }
    let mut census = ProgramWriteCensus::default();
    visit::program(&mut census, program);
    census.0
}

pub(crate) fn collect(
    program: &Program,
    options: &CompileOptions<'_>,
    batch_result_contracts: bool,
) -> Collected {
    if !needs_receiver_graph(program, batch_result_contracts) {
        return Collected {
            calls: Vec::new(),
            raw_program_write: false,
        };
    }
    let handle_inputs: HashMap<FieldId, String> = program
        .behaviour_export_abi
        .iter()
        .flat_map(|export| &export.methods)
        .flat_map(|method| &method.handle_inputs)
        .map(|input| (input.field, input.wire.clone()))
        .collect();
    let mut definitions = Definitions {
        program,
        inputs: HashMap::default(),
        retained: typeudon_analysis::call_graph::analyze(program).retained_with_initialisers(),
        written_fields: HashSet::default(),
        raw_program_write: false,
        raw_write_receivers: Vec::new(),
        current: None,
        owner_inputs: program
            .behaviour_export_abi
            .iter()
            .flat_map(|export| &export.methods)
            .flat_map(|method| &method.owner_inputs)
            .map(|input| (input.field, input.wire.clone()))
            .collect(),
        dispatch_receivers: program
            .objects
            .views
            .values()
            .flat_map(typeudon_hir::actions::view_dispatch)
            .fold(
                HashMap::default(),
                |mut dispatch, (helper, (targets, _))| {
                    dispatch
                        .entry(helper)
                        .or_insert_with(Vec::new)
                        .extend(targets);
                    dispatch
                },
            ),
        sites: Vec::new(),
    };
    // Only class slots with a local construction layout have a complete store census.
    // Join every instance so a store through an alias or another constructor entrance
    // cannot disappear. An ordinary slot never supplies wiring evidence of its own.
    for function in program.functions.values() {
        let (Some(shape), Some(fields)) = (function.object_shape, &function.object_fields) else {
            continue;
        };
        if program.objects.owner_reference(shape) || program.objects.remote_reference_shape(shape) {
            continue;
        }
        definitions.current = Some(function.id);
        for field in fields {
            let Some(PayloadKind::Native(NativeKind::External(ty))) = field.ty.payload else {
                continue;
            };
            if ty.0.behaviour.is_none() {
                continue;
            }
            let node = Node::Member(shape, field.identity);
            if let Some(value) = &field.initializer {
                definitions.define(node, value);
            } else {
                definitions.inputs.entry(node).or_default();
            }
        }
    }
    definitions.current = None;
    definitions.declarations(&program.modules);
    for declaration in &program.modules {
        definitions.expr(&declaration.initializer);
    }
    for field in &program.fields {
        let node = Node::Field(field.identity);
        let delivered = handle_inputs.contains_key(&field.identity);
        // An ordinary private field has only the initial value and the stores in this program.
        // A serialized field can also be populated by the host; never derive its value from
        // only the program's own stores. Generated exported parameter fields are instead the
        // delivery wires an actual cross-program call writes just before sending the event.
        if delivered {
            definitions
                .inputs
                .entry(node)
                .or_default()
                .push(Source::HandleInput(field.identity));
        } else if field.serialized_name.is_some() {
            definitions.open(node);
        }
        match &field.initializer {
            typeudon_hir::FieldInitializer::Runtime(value) => {
                definitions.define(node, value);
                definitions.expr(value);
            }
            typeudon_hir::FieldInitializer::Null | typeudon_hir::FieldInitializer::Undefined => {
                definitions
                    .inputs
                    .entry(node)
                    .or_default()
                    .push(Source::Null);
            }
            _ if delivered => {}
            _ => definitions.open(node),
        }
    }
    for field in &program.objects.persistent {
        if let Some(value) = &field.initializer {
            definitions.expr(value);
        }
    }
    let open = typeudon_analysis::call_graph::open_functions_following_new(program);
    let open_after_dispatch = (!definitions.dispatch_receivers.is_empty())
        .then(|| typeudon_analysis::call_graph::open_functions_following_dispatch(program));
    for function in program.functions.values() {
        definitions.current = Some(function.id);
        for (position, parameter) in function.parameters.iter().enumerate() {
            let node = Node::Binding(parameter.binding);
            // An actual lowered view helper has explicit call entrances; its
            // receiver is the first argument. The shared call-graph entry
            // census distinguishes that helper from an open exported body.
            let closed_dispatch_receiver = position == 0
                && definitions.dispatch_receivers.contains_key(&function.id)
                && open_after_dispatch
                    .as_ref()
                    .is_some_and(|open| !open.contains(&function.id));
            if open.contains(&function.id) && !closed_dispatch_receiver {
                definitions.open(node);
            }
            if let ParameterInit::Default(value) = &parameter.initialization {
                definitions.define(node, value);
            }
        }
        visit::function(&mut definitions, function);
    }
    let fields: HashMap<_, _> = program
        .fields
        .iter()
        .filter_map(|field| {
            if definitions.written_fields.contains(&field.identity)
                || !program.behaviour_wiring_fields.contains(&field.identity)
            {
                return None;
            }
            let name = field.serialized_name.as_ref()?;
            let Some(PayloadKind::Native(NativeKind::External(external))) = field.ty.payload else {
                return None;
            };
            let class = external.0.behaviour?;
            let target = if let Some(child) = &field.sub_behaviour {
                let (_, prefix) = options
                    .type_id_prefixes
                    .iter()
                    .find(|(name, _)| name == class)?;
                StaticTarget::Owned(OwnedTarget {
                    program: child.name.clone(),
                    prefix: prefix.text(),
                    field: name.clone(),
                })
            } else {
                StaticTarget::WiredField(name.clone())
            };
            Some((field.identity, target))
        })
        .collect();

    let graph = ReceiverGraph {
        inputs: &definitions.inputs,
        fields: &fields,
        owner_inputs: &definitions.owner_inputs,
        handle_inputs: &handle_inputs,
        raw_program_write: definitions.raw_program_write,
        exports_self: program.behaviour_export_abi.is_some(),
    };
    let mut sites = graph.call_sites(&definitions.sites);
    // Own writes already invalidate this program's field proofs. Only a write
    // that may target another program can invalidate the batch owner graph.
    let raw_program_write = definitions.raw_write_receivers.iter().any(|sources| {
        !graph.resolve_native(sources).is_some_and(|targets| {
            targets
                .iter()
                .all(|target| *target == StaticTarget::OwnProgram)
        })
    });
    sites.sort_by(|a, b| {
        (
            a.origin.map(|at| (at.start, at.end)),
            &a.abi.target_prefix,
            &a.abi.label,
            &a.abi.accepted,
            &a.targets,
            &a.receiver_inputs,
            &a.owner_origins,
            &a.owner_transfers,
        )
            .cmp(&(
                b.origin.map(|at| (at.start, at.end)),
                &b.abi.target_prefix,
                &b.abi.label,
                &b.abi.accepted,
                &b.targets,
                &b.receiver_inputs,
                &b.owner_origins,
                &b.owner_transfers,
            ))
    });
    sites.dedup_by(|a, b| {
        a.origin == b.origin
            && a.abi == b.abi
            && a.targets == b.targets
            && a.receiver_inputs == b.receiver_inputs
            && a.owner_origins == b.owner_origins
            && a.owner_transfers == b.owner_transfers
    });
    Collected {
        calls: sites,
        raw_program_write,
    }
}

/// Attach the backend's conditional wire obligations to the actual call
/// census. A result demand without a source receiver cannot disappear at the
/// publication boundary: keep it as an unknown origin, which cannot discharge
/// this stronger contract.
pub(crate) fn apply_wire_contracts(
    program: &Program,
    sites: &mut Vec<CallSite>,
    contracts: &typeudon_backend::WireContracts,
) -> anyhow::Result<()> {
    let mut missing = contracts.result_presence_calls.clone();
    let apply = |helper: FunctionId, abi: &mut BehaviourCallAbi| {
        if contracts.hole_free_calls.contains(&helper) {
            abi.accept_hole_free();
        }
        abi.requires_result_presence = contracts.result_presence_calls.contains(&helper);
    };
    for site in sites.iter_mut() {
        apply(site.function, &mut site.abi);
        missing.remove(&site.function);
    }
    let mut missing: Vec<_> = missing.into_iter().collect();
    missing.sort_unstable();
    for helper in missing {
        let Some(mut abi) = program.behaviour_call_abis.get(&helper).cloned() else {
            return Err(typeudon_hir::Unsupported::reject(
                "a required array result contract has no actual behaviour call helper",
            ));
        };
        apply(helper, &mut abi);
        sites.push(CallSite {
            expression: None,
            abi,
            function: helper,
            targets: None,
            receiver_inputs: None,
            delivered_programs: None,
            owner_origins: None,
            owner_transfers: Vec::new(),
            owner_dependencies: BTreeSet::new(),
            origin: None,
            position: None,
            location: None,
        });
    }
    Ok(())
}

/// Optional evidence for an editor preflight. It describes only exhaustive receiver origins,
/// not guesses from a declared type. The batch output already authenticates the caller bytes
/// with its TASM SHA-256; no new TASM schema member or run-time heap slot is needed.
#[derive(Clone, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct WiringCall {
    /// The embedded caller section; absent for the root program.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub program: Option<String>,
    pub receiver_fields: Vec<String>,
    pub own_program: bool,
    pub all_owned: bool,
    pub target_prefix: String,
    pub label: String,
    pub accepted: Vec<String>,
    pub source: String,
}

pub(crate) fn wiring_calls(calls: &[CallSite]) -> Vec<WiringCall> {
    calls
        .iter()
        .filter_map(|call| {
            let targets = call.targets.as_ref()?;
            let fields = targets
                .iter()
                .filter_map(|target| match target {
                    StaticTarget::Owned(owned) => Some(owned.field.clone()),
                    StaticTarget::WiredField(field) => Some(field.clone()),
                    StaticTarget::OwnProgram | StaticTarget::OwnerProgram { .. } => None,
                })
                .collect::<BTreeSet<_>>();
            // A call on the current program alone is decidable during compilation.
            if fields.is_empty() {
                return None;
            }
            Some(WiringCall {
                program: None,
                receiver_fields: fields.into_iter().collect(),
                own_program: targets.contains(&StaticTarget::OwnProgram),
                all_owned: targets
                    .iter()
                    .all(|target| !matches!(target, StaticTarget::WiredField(_))),
                target_prefix: call.abi.target_prefix.clone(),
                label: call.abi.label.clone(),
                accepted: call.abi.wire_requirements(),
                source: call.place().trim_end_matches(": ").to_owned(),
            })
        })
        .collect()
}

pub(crate) fn locate(project: &LinkedProject, calls: &mut [CallSite]) {
    if calls.is_empty() {
        return;
    }
    let Some(locator) = project.locator() else {
        return;
    };
    let paths: Vec<_> = locator.paths().collect();
    for call in calls {
        let Some(origin) = call.origin else {
            continue;
        };
        call.position = locator
            .position(origin.start)
            .map(|(file, line, column)| (paths[file].to_owned(), line, column));
        call.location = project.location((origin.start, origin.end.saturating_sub(origin.start)));
    }
}

/// The declarations for which an open-world call must examine this export. These are
/// declaration identities, not class/interface names; a declared interface may still fail
/// the separate ABI-advertisement check.
pub(crate) fn candidate_prefixes(export: &BehaviourExportAbi) -> impl Iterator<Item = &str> {
    std::iter::once(&export.own_prefix)
        .chain(&export.ancestors)
        .chain(&export.declared_interfaces)
        .chain(&export.interfaces)
        .map(String::as_str)
}

/// Why a call does not fit a target's export: the message, and whether the target exports no
/// method of the called name at all, as opposed to one whose layout or ownership rule the call
/// does not meet.
pub(crate) struct Mismatch {
    pub(crate) message: String,
    pub(crate) left_out: bool,
}

pub(crate) fn incompatibility(call: &CallSite, export: &BehaviourExportAbi) -> Option<Mismatch> {
    let prefix = &call.abi.target_prefix;
    let interface = prefix.starts_with('&');
    let identity_matches = if interface {
        export.interfaces.contains(prefix)
    } else {
        export.advertises_class(prefix)
    };
    let available: Vec<_> = export
        .methods
        .iter()
        .filter(|method| method.label == call.abi.label || call.abi.accepts_layout(method))
        .collect();
    let exact_result = !call.abi.requires_result_presence
        || available
            .iter()
            .filter(|method| call.abi.accepts_layout(method))
            .count()
            == 1;
    let result_identity = exact_result
        && (!call.abi.requires_result_presence
            || interface
            || call.abi.match_nominal_export(export) == typeudon_hir::NominalExportMatch::Matched);
    if identity_matches
        && result_identity
        && available
            .iter()
            .any(|method| call.abi.accepts_method(method))
    {
        return None;
    }
    // The forms the caller spells whatever it can prove of its arrays.
    let spelled: Vec<_> = call
        .abi
        .accepted
        .iter()
        .filter(|signature| {
            !call
                .abi
                .accepted
                .iter()
                .any(|plain| typeudon_hir::hole_free_signature(plain) == **signature)
        })
        .map(String::as_str)
        .collect();
    let requires_hole_free = |signature: &str| {
        spelled
            .iter()
            .any(|plain| typeudon_hir::hole_free_signature(plain) == signature)
    };
    let reason = if !identity_matches {
        "target does not advertise the receiver declaration"
    } else if available.is_empty() {
        "target does not export the method"
    } else if call.abi.requires_result_presence
        && available
            .iter()
            .any(|method| call.abi.accepts_layout(method) && !method.result_presence)
    {
        "the returned scalar array is not proven to have every element present"
    } else if !result_identity
        && available
            .iter()
            .any(|method| call.abi.accepts_method(method))
    {
        "the result contract has no unique exact published provider method"
    } else if available
        .iter()
        .any(|method| requires_hole_free(&method.signature))
    {
        "the export copies or passes on an array it receives, so it requires arrays without holes; the caller cannot prove that of every array it hands over"
    } else if spelled.len() == 1 && available.iter().any(|method| method.requires_ownership) {
        "the export requires ownership transfer; the caller cannot prove the argument is unshared"
    } else {
        "wire layout or parameter/result kind differs"
    };
    let left_out = identity_matches && available.is_empty();
    let mut message = format!(
        "cross-behaviour ABI mismatch for {}: {}; expected {}; available {} ({reason})",
        prefix,
        call.abi.label,
        spelled.join(" or "),
        if available.is_empty() {
            "(none)".to_owned()
        } else {
            available
                .iter()
                .map(|method| method.signature.as_str())
                .collect::<Vec<_>>()
                .join(" or ")
        }
    );
    // Why the wrapper and not only the label: an interface omission is evidence only for the
    // wrapper left out of that interface. A class prefix, own or inherited, reaches the
    // target's own entry, so its omission explains both.
    if left_out {
        let interface = export
            .interfaces
            .contains(prefix)
            .then_some(prefix.as_str());
        let mut omitted = export.omitted_methods.iter().filter(|method| {
            method.export_label == call.abi.label && method.interface_prefix.as_deref() == interface
        });
        if let Some(method) = omitted.next()
            && omitted.next().is_none()
        {
            message.push_str("; callee left out this export: ");
            message.push_str(&method.reason);
        }
    }
    Some(Mismatch { message, left_out })
}
