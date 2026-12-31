//! The refined type of every expression, established before emission.
//!
//! Three types of an expression must not be confused, and the query publishes all three side by
//! side so a consumer names the one it reads:
//!
//! - the *source* type: what the source checker assigned, recorded during lowering on
//!   `Program::operand_types` (and `Program::target_types` for an assignment's place). It is
//!   flow-insensitive: a checker type does not narrow at a guard the checker could not see.
//! - the *semantic* type: the `Value.ty` the emitter holds for the expression in its natural
//!   (not Int32-demanded) reading, after the flow refinements the emitter applies (a local read
//!   narrowed at its guard, an asserted element read). This is the
//!   table this module computes, from the typed HIR and the program facts alone, without
//!   emitting anything.
//! - the *carrier*: the physical cell a Number value is held in. That is not part of the
//!   semantic type: the same `Number` may sit in a Double, an Int32 or a UInt32 cell, and the
//!   numeric-storage analysis records which carriers each local can legally use
//!   (`numeric_carriers` below). An array's density travels likewise beside its type.
//!
//! Why a side table and not a field on `Expr`: the HIR is the frontend's output and is shared
//! with analyses that run before this one; the refined types are a backend fact, keyed by the
//! `ExprId` of the program instance they were computed from. The table is built once, at the
//! end of the program transforms that precede emission, so no id in it can name a node a
//! transform has replaced; a consumer that transforms the program afterwards must not read it.
//!
//! Why `None` is a result and not a fallback: an expression whose refined type the facts do
//! not establish has `semantic: None` with the reason in `unknown`. A consumer that needs the
//! type must treat `None` as "not proved here" and keep its own decision (the emitter drops
//! to its live value, which keeps refusing what it cannot type); a gap is never a
//! silent default to the declared type. The residuals are: element presence of an array read
//! (the emitter's bounds proofs decide it per visit), an assignment or update result whose
//! place type the typed-place facts do not establish (an indexed element's presence, an initializing receiver), a read
//! through a numeric carrier cell the emitter selects at emission (a counted loop's reads
//! materialize present whatever the declared type admits), a read of a copy whose source
//! storage type the walk does not establish (a source in a handler's frame, or one whose
//! initializer's type is unknown), a field read on a
//! constructor's initializing receiver (its type follows the readiness state decided while
//! emitting), and the result types of host calls whose tables live in the call dispatch
//! itself. Fulfillment of a direct homogeneous scalar combinator has an independent callable
//! return-slot contract. Heterogeneous, aggregate, or non-direct combinators retain the
//! async-emitter residual: its job or stored-cell transport decides whether a result exists.
use super::*;
use crate::async_await::{
    completion_type, direct_async_project_call, direct_combinator_completion,
    discarded_combinator_type,
};
use crate::hir::{ArrayElementKind, PayloadKind};
use operators::{binary_type_of, unary_type};
use typeudon_hir::HashMap;

/// Why an expression's type is not established before emission.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnknownReason {
    UnknownOperand,
    UnresolvedBinding,
    NoValue,
    ElementPresence,
    PlaceType,
    AsyncResult,
    HostResult,
    NativeResult,
    Join,
    BinaryKind,
    UnaryKind,
    CarrierRead,
    Readiness,
    ParamStorage,
    CopyDependent,
    ThisType,
}

impl UnknownReason {
    pub fn text(self) -> &'static str {
        match self {
            Self::UnknownOperand => "an operand type needed for this result is not established",
            Self::UnresolvedBinding => "the binding is not declared in the walked program",
            Self::NoValue => "the emitter produces no value here",
            Self::ElementPresence => {
                "element presence depends on the emitter's bounds proofs, visit by visit"
            }
            Self::PlaceType => "the result type is the target place's type",
            Self::AsyncResult => "the async suspension result type is not mirrored",
            Self::HostResult => "the host call result type is not mirrored",
            Self::NativeResult => "the native member result type is not mirrored",
            Self::Join => "the operand types do not join",
            Self::BinaryKind => "the binary result kind for these operand types is not mirrored",
            Self::UnaryKind => "the unary result kind for this operand type is not mirrored",
            Self::CarrierRead => {
                "the read materializes through a numeric carrier cell the storage plan chose"
            }
            Self::Readiness => {
                "a field read on the initializing receiver depends on the constructor readiness state at emission"
            }
            Self::ParamStorage => {
                "the parameter storage type joins the caller's presence at emission"
            }
            Self::CopyDependent => {
                "the copy refinement depends on storage types decided by the emission visit"
            }
            Self::ThisType => "this has no object shape in the walked function",
        }
    }
}

/// What is established about one expression before emission. `unknown` is `Some` exactly when
/// `semantic` is `None`, and names why.
#[derive(Clone, Debug)]
pub struct ExprTypeFact {
    /// The source checker's type, when lowering recorded one for this node.
    pub source: Option<ValueType>,
    /// The emitter's refined `Value.ty` in its natural reading, when the facts establish it.
    pub semantic: Option<ValueType>,
    /// Why no semantic type is established.
    pub unknown: Option<UnknownReason>,
    /// The carriers a Number local or module binding can legally be held in, from the
    /// numeric-storage analysis. `None` for an expression that is not such a read.
    pub numeric_carriers: Option<analysis::numeric_storage::Legal>,
    /// The density of an array literal (or a slice or concat of one), beside its type.
    /// `None` where the emitter does not establish the density from the facts alone.
    pub array_density: Option<ArrayDensity>,
}

impl ExprTypeFact {
    fn known(semantic: ValueType) -> Self {
        Self {
            source: None,
            semantic: Some(semantic),
            unknown: None,
            numeric_carriers: None,
            array_density: None,
        }
    }
    fn unknown(reason: UnknownReason) -> Self {
        Self {
            source: None,
            semantic: None,
            unknown: Some(reason),
            numeric_carriers: None,
            array_density: None,
        }
    }
}

/// The refined types of one program, keyed by `ExprId`. Built before emission; see the module
/// doc for its lifetime.
#[derive(Clone, Default)]
pub struct SemanticTypes {
    facts: HashMap<ExprId, ExprTypeFact>,
    /// The declared type of every binding the walk registered, retained so the place
    /// facts can name a local place's admissible payload before emission.
    bindings: HashMap<BindingId, ValueType>,
    /// The storage type each declared binding's reads see, where its declaration was
    /// walked: the declared type joined with its initializer's type.
    storage_tys: HashMap<BindingId, (Option<ValueType>, Option<UnknownReason>)>,
    saved_index_initializers: HashMap<BindingId, SavedIndex>,
    saved_index_reads: HashMap<ExprId, (BindingId, ExprId)>,
}

#[derive(Clone, Copy)]
struct SavedIndex {
    initializer: ExprId,
    unit: typeudon_hir::flow::UnitId,
}

/// The array and range proofs the expression types consult.
#[derive(Clone, Copy)]
pub(super) struct Proofs<'a> {
    pub(super) ranges: &'a analysis::integer_ranges::Analysis,
    /// The storage type each parameter's calls bound, from the settled frame contracts; empty
    /// before they exist.
    pub(super) parameters: &'a HashMap<BindingId, ValueType>,
    pub(super) presence: analysis::element_presence::ElementPresence<'a>,
}

impl SemanticTypes {
    /// This is a certificate for the exact initialization, not for the optional slot.
    pub(super) fn saved_index_initializer(&self, binding: BindingId, initializer: ExprId) -> bool {
        self.saved_index_initializers
            .get(&binding)
            .is_some_and(|saved| saved.initializer == initializer)
    }

    pub(super) fn saved_index_read(&self, read: ExprId, binding: BindingId) -> Option<ExprId> {
        self.saved_index_reads
            .get(&read)
            .and_then(|&(owner, initializer)| (owner == binding).then_some(initializer))
    }

    pub(super) fn build(
        program: &Program,
        presence: &refine::Analysis,
        proofs: Proofs<'_>,
        sparse: &array_layout::Analysis,
        storage: &analysis::numeric_storage::Storage,
    ) -> Self {
        Build::run(program, presence, proofs, sparse, storage)
    }

    pub fn fact(&self, id: ExprId) -> Option<&ExprTypeFact> {
        self.facts.get(&id)
    }
    /// The emitter's refined type of `id`, when established.
    pub fn semantic(&self, id: ExprId) -> Option<ValueType> {
        self.facts.get(&id).and_then(|fact| fact.semantic)
    }
    /// Every fact, for the audit that reports coverage by expression kind.
    pub fn facts(&self) -> &HashMap<ExprId, ExprTypeFact> {
        &self.facts
    }
    /// The storage type a binding's place admits.
    pub(super) fn binding_storage(
        &self,
        binding: BindingId,
    ) -> (Option<ValueType>, Option<UnknownReason>) {
        storage_type(&self.storage_tys, &self.bindings, binding)
    }
    /// Settle one expression's type after the build: the place facts answer an
    /// assignment or update result once the places they read are established.
    pub(super) fn set_semantic(&mut self, id: ExprId, ty: ValueType) {
        if let Some(fact) = self.facts.get_mut(&id) {
            fact.semantic = Some(ty);
            fact.unknown = None;
        }
    }
}

/// The join recorded at the binding's declaration, or its declared type where no declaration
/// statement has been walked yet.
fn storage_type(
    joined: &HashMap<BindingId, (Option<ValueType>, Option<UnknownReason>)>,
    declared: &HashMap<BindingId, ValueType>,
    binding: BindingId,
) -> (Option<ValueType>, Option<UnknownReason>) {
    if let Some((ty, reason)) = joined.get(&binding) {
        return (*ty, *reason);
    }
    match declared.get(&binding) {
        Some(ty) => (Some(*ty), None),
        None => (None, Some(UnknownReason::UnresolvedBinding)),
    }
}

struct Build<'a> {
    program: &'a Program,
    presence: &'a refine::Analysis,
    ranges: &'a analysis::integer_ranges::Analysis,
    parameters: &'a HashMap<BindingId, ValueType>,
    element_presence: analysis::element_presence::ElementPresence<'a>,
    sparse: &'a array_layout::Analysis,
    storage: &'a analysis::numeric_storage::Storage,
    facts: HashMap<ExprId, ExprTypeFact>,
    /// The declared type of every binding id met so far: parameters of the function being
    /// walked, the locals of the blocks entered, module bindings and handler parameters.
    bindings: HashMap<BindingId, ValueType>,
    /// Module storage is allocated at its declared type; unlike a local it
    /// does not depend on the declaration's emitting scope.
    module_bindings: HashSet<BindingId>,
    /// The bindings that are parameters of the function being walked.
    params: HashSet<BindingId>,
    /// The bindings a `for-of` header declares: their storage joins the iterated
    /// array's element type with the declared type, and whether the element may be
    /// absent follows the array's density in the visit that emits the loop.
    for_of_bindings: HashSet<BindingId>,
    /// The locals of the function being walked that are in scope and initialized at the
    /// statement being walked, in declaration order: the emitter's scope chain at the same
    /// point, where a local is found only after its declaration and until its block ends.
    live: HashSet<BindingId>,
    live_order: Vec<BindingId>,
    /// Whether the walk is inside a promise handler, which the emitter runs in a frame of
    /// its own, so its scope chain is not the one `live` models.
    in_handler: bool,
    /// The storage type of a declared binding: a declaration's storage holds the join of
    /// its declared type with its initializer's type, which is wider whenever the
    /// initializer may be absent where the declared type excludes it. `None` (with the
    /// reason) where the initializer's type is not established.
    storage_tys: HashMap<BindingId, (Option<ValueType>, Option<UnknownReason>)>,
    saved_index_initializers: HashMap<BindingId, SavedIndex>,
    saved_index_reads: HashMap<ExprId, (BindingId, ExprId)>,
    /// The declared type of every behaviour field, by field identity.
    fields: HashMap<FieldId, ValueType>,
    /// The shape a persistent-object field holds, by field identity.
    persistent: HashMap<FieldId, ShapeId>,
    /// The declared type of every record field, by (shape, field).
    record_fields: HashMap<(ShapeId, FieldId), ValueType>,
    /// The declared type by field identity alone, for a read whose target shape is a
    /// projection of the layout that declares the field: field identities are declared
    /// once, so the type is the same under every shape that projects it.
    fields_by_id: HashMap<FieldId, ValueType>,
    function: Option<&'a Function>,
}

impl<'a> Build<'a> {
    fn run(
        program: &'a Program,
        presence: &'a refine::Analysis,
        proofs: Proofs<'a>,
        sparse: &'a array_layout::Analysis,
        storage: &'a analysis::numeric_storage::Storage,
    ) -> SemanticTypes {
        let record_fields: HashMap<(ShapeId, FieldId), ValueType> = program
            .objects
            .shapes
            .iter()
            .flat_map(|(shape, fields)| {
                fields.iter().map(move |field| {
                    let ty = match field {
                        ReadyField::Scalar(field) => field.ty,
                        ReadyField::Object(field) => ValueType::object(field.shape),
                        ReadyField::ConstructedValue { ty, .. } => *ty,
                    };
                    ((*shape, ready_field_id(field)), ty)
                })
            })
            .collect();
        let mut fields_by_id: HashMap<FieldId, ValueType> = HashMap::default();
        let mut ambiguous: HashSet<FieldId> = HashSet::default();
        for ((_shape, field), ty) in &record_fields {
            match fields_by_id.get(field) {
                Some(existing) if existing != ty => {
                    ambiguous.insert(*field);
                }
                _ => {
                    fields_by_id.insert(*field, *ty);
                }
            }
        }
        for field in ambiguous {
            fields_by_id.remove(&field);
        }

        let mut build = Self {
            program,
            presence,
            ranges: proofs.ranges,
            parameters: proofs.parameters,
            element_presence: proofs.presence,
            sparse,
            storage,
            facts: HashMap::default(),
            bindings: HashMap::default(),
            module_bindings: program.modules.iter().map(|d| d.binding.id).collect(),
            params: HashSet::default(),
            for_of_bindings: HashSet::default(),
            live: HashSet::default(),
            live_order: Vec::new(),
            in_handler: false,
            storage_tys: HashMap::default(),
            saved_index_initializers: HashMap::default(),
            saved_index_reads: HashMap::default(),
            fields: program
                .fields
                .iter()
                .map(|field| (field.identity, field.ty))
                .collect(),
            persistent: program
                .objects
                .persistent
                .iter()
                .map(|field| (field.identity, field.shape))
                .collect(),
            record_fields,
            fields_by_id,
            function: None,
        };
        for declaration in &program.modules {
            build
                .bindings
                .insert(declaration.binding.id, declaration.binding.declared);
        }
        for declaration in &program.modules {
            build.expr(&declaration.initializer);
        }
        for field in &program.fields {
            if let FieldInitializer::Runtime(value) = &field.initializer {
                build.expr(value);
            }
        }
        for object in &program.objects.persistent {
            if let Some(value) = &object.initializer {
                build.expr(value);
            }
        }
        let mut identities: Vec<_> = program.functions.keys().copied().collect();
        identities.sort_unstable();
        for identity in identities {
            let function = &program.functions[&identity];
            build.function = Some(function);
            build.live.clear();
            build.live_order.clear();
            for local in &function.default_locals {
                build.bindings.insert(local.id, local.declared);
            }
            if let Some(fields) = &function.object_fields {
                for field in fields {
                    if let Some(value) = &field.initializer {
                        build.expr(value);
                    }
                }
            }
            for parameter in &function.parameters {
                build.params.insert(parameter.binding);
                build.bindings.insert(parameter.binding, parameter.ty);
            }
            for parameter in &function.parameters {
                if let ParameterInit::Default(value) = &parameter.initialization {
                    build.expr(value);
                }
            }
            build.block(&function.body);
            build.function = None;
        }
        // The lowered source types ride along unchanged: they were recorded by node identity
        // during lowering, and the transforms before this build kept the ids they kept.
        let mut facts = build.facts;
        for (id, fact) in &mut facts {
            fact.source = program.operand_types.get(id).copied();
        }
        SemanticTypes {
            facts,
            bindings: build.bindings,
            storage_tys: build.storage_tys,
            saved_index_initializers: build.saved_index_initializers,
            saved_index_reads: build.saved_index_reads,
        }
    }

    fn register(&mut self, binding: &Binding) {
        self.bindings.insert(binding.id, binding.declared);
    }

    /// The widest storage a parameter can take: what its calls bound once the frame contracts
    /// exist, and any caller's tags before that.
    fn widest_parameter_storage(
        &self,
        binding: BindingId,
        declared: ValueType,
    ) -> Option<ValueType> {
        if let Some(bound) = self.parameters.get(&binding) {
            return Some(*bound);
        }
        let both = ValueType {
            null: true,
            ..ValueType::UNDEFINED
        };
        crate::nullable::parameter_storage(declared, both).ok()
    }

    /// The storage type a binding's reads see.
    fn storage_type(&self, binding: BindingId) -> (Option<ValueType>, Option<UnknownReason>) {
        storage_type(&self.storage_tys, &self.bindings, binding)
    }

    /// Whether a copy's sources all hold a present value whatever the emitting visit,
    /// which is what strips the copy's absence tags. A parameter is in scope for the whole
    /// body, and its storage is its declared type, widened by caller tags only for a native
    /// reference. A local is in scope from its declaration until its block ends and is
    /// allocated at its declaration's storage type; a handler's frame is not modeled.
    /// `Some(false)` is also an answer: one source that is certainly not a present value
    /// keeps the read's own type however the other sources resolve.
    fn copy_sources_present(&self, sources: &HashSet<BindingId>) -> Option<bool> {
        let present = |ty: ValueType| !ty.nullable() && ty.payload.is_some() && !ty.is_opaque();
        let mut all_present = true;
        for source in sources {
            let verdict = match self.bindings.get(source) {
                // Module copies enter this relation only for a checked immutable
                // binding. Its storage has the same declared type as a Module
                // expression; actual emission checks the allocated module place.
                Some(declared) if self.module_bindings.contains(source) => {
                    // Returned at once, as for the sources below.
                    if present(*declared) {
                        Some(true)
                    } else {
                        return Some(false);
                    }
                }
                Some(declared) if self.params.contains(source) => {
                    let widest = self.widest_parameter_storage(*source, *declared)?;
                    if !present(*declared) {
                        // Storage never drops a declared absence tag or payload.
                        return Some(false);
                    }
                    present(widest).then_some(true)
                }
                // A for-of binding is allocated at the iterated element type, whose absence
                // follows the array's density in the emitting visit; a generated default
                // local is seeded in the function's held scope, not by a declaration.
                Some(_)
                    if self.in_handler
                        || (self.for_of_bindings.contains(source)
                            && !self.storage_tys.contains_key(source))
                        || self.function.is_some_and(|function| {
                            function
                                .default_locals
                                .iter()
                                .any(|local| local.id == *source)
                        }) =>
                {
                    None
                }
                Some(_) => {
                    if !self.live.contains(source) {
                        return Some(false);
                    }
                    match self.storage_type(*source) {
                        // Why not a `Some(false)` verdict: a later source with no answer would turn
                        // it into `None`, in an order the source set does not fix.
                        (Some(storage), _) if !present(storage) => return Some(false),
                        (Some(_), _) => Some(true),
                        (None, _) => None,
                    }
                }
                _ => None,
            };
            all_present &= verdict?;
        }
        all_present.then_some(true)
    }

    /// An ordinary immutable optional Number can copy a certified indexed value.
    /// Array facts were already fixed; the fact here never feeds back into layout.
    fn saved_index(
        &self,
        declaration: &Declaration,
        initial: Option<ValueType>,
    ) -> Option<SavedIndex> {
        use typeudon_hir::flow::Repeated;

        let binding = &declaration.binding;
        let initializer = &declaration.initializer;
        let id = binding.id;
        let number = ValueType::plain(ScalarKind::Number);
        if self.in_handler
            || binding.mutable
            || binding.declared
                != (ValueType {
                    undefined: true,
                    ..number
                })
            || initial != Some(number)
            || self.program.asserted_reads.contains(&initializer.id)
        {
            return None;
        }
        let ExprKind::Index(typeudon_hir::IndexRead { array, index, .. }) = &initializer.kind
        else {
            return None;
        };
        let function = self.function?.id;
        let flow = self.element_presence.index;
        let unit = flow.sole_local_initialization(id, initializer.id, function)?;
        if flow.repeated().iter().any(|repeat| {
            matches!(*repeat,
                Repeated::Expr(expr) if expr == array.id || expr == index.id
            )
        }) || !self
            .element_presence
            .index_read(Some(function), array, index)
        {
            return None;
        }
        Some(SavedIndex {
            initializer: initializer.id,
            unit,
        })
    }

    /// Walks a declaration and records its storage type: declared joined with the
    /// initializer's established type, as the emitter allocates it.
    fn declare_storage(&mut self, declaration: &Declaration) {
        self.register(&declaration.binding);
        let (initial, reason) = self.expr(&declaration.initializer);
        let declared = declaration.binding.declared;
        let storage = match initial {
            Some(initial) => {
                // A Single-carrier declaration keeps the initializer's own type as its
                // storage instead of the join, as the emitter allocates it.
                let single = !declared.nullable()
                    && matches!(
                        declared.payload,
                        Some(PayloadKind::Scalar(ScalarKind::Number | ScalarKind::Single))
                    )
                    && !initial.nullable()
                    && matches!(
                        initial.payload,
                        Some(PayloadKind::Scalar(
                            ScalarKind::Number | ScalarKind::Single | ScalarKind::UdonInt
                        ))
                    )
                    && (declared == ValueType::plain(ScalarKind::Single)
                        || initial == ValueType::plain(ScalarKind::Single));
                if single {
                    (Some(initial), None)
                } else {
                    match declared.join(initial) {
                        Ok(ty) => (Some(ty), None),
                        Err(_) => (None, Some(UnknownReason::Join)),
                    }
                }
            }
            None => (None, reason),
        };
        if let Some(saved) = self.saved_index(declaration, initial) {
            self.saved_index_initializers
                .insert(declaration.binding.id, saved);
        }
        self.storage_tys.insert(declaration.binding.id, storage);
        self.enter(declaration.binding.id);
    }

    fn enter(&mut self, binding: BindingId) {
        if self.live.insert(binding) {
            self.live_order.push(binding);
        }
    }

    /// Leaves every local declared since `mark`, as the emitter pops the scope that held them.
    fn leave(&mut self, mark: usize) {
        for binding in self.live_order.drain(mark..) {
            self.live.remove(&binding);
        }
    }

    fn block(&mut self, block: &Block) {
        let mark = self.live_order.len();
        for binding in &block.bindings {
            self.register(binding);
        }
        for statement in &block.statements {
            self.stmt(statement);
        }
        self.leave(mark);
    }

    fn stmt(&mut self, statement: &Stmt) {
        match &statement.kind {
            StmtKind::Block(block) => self.block(block),
            StmtKind::Declare(declarations) => {
                for declaration in declarations {
                    self.declare_storage(declaration);
                }
            }
            StmtKind::Eval(value) => {
                self.expr(value);
            }
            StmtKind::Empty => {}
            StmtKind::If { test, yes, no } => {
                self.expr(test);
                self.stmt(yes);
                if let Some(no) = no {
                    self.stmt(no);
                }
            }
            StmtKind::While { test, body } => {
                self.expr(test);
                self.stmt(body);
            }
            StmtKind::DoWhile { body, test } => {
                self.stmt(body);
                self.expr(test);
            }
            StmtKind::For {
                init,
                test,
                update,
                body,
            } => {
                let mark = self.live_order.len();
                if let Some(init) = init {
                    match init {
                        ForInit::Declarations(declarations) => {
                            for declaration in declarations {
                                self.declare_storage(declaration);
                            }
                        }
                        ForInit::Expression(value) => {
                            self.expr(value);
                        }
                    }
                }
                if let Some(test) = test {
                    self.expr(test);
                }
                self.stmt(body);
                if let Some(update) = update {
                    self.expr(update);
                }
                self.leave(mark);
            }
            StmtKind::ForOf {
                binding,
                iterable,
                body,
            } => {
                let (iterated, _) = self.expr(iterable);
                self.for_of_bindings.insert(binding.id);
                self.register(binding);
                // The loop allocates the binding at the element type joined with the declared
                // type, and the element is present wherever the array has no hole.
                if let Some(ValueType {
                    payload: Some(PayloadKind::Array(element)),
                    ..
                }) = iterated
                {
                    let walk = self
                        .element_presence
                        .walk_binding(iterable, binding, element);
                    if walk.present
                        && let Ok(storage) = (ValueType {
                            undefined: false,
                            ..element.value_type()
                        })
                        .join(walk.storage_declaration)
                    {
                        self.storage_tys.insert(binding.id, (Some(storage), None));
                    }
                }
                let mark = self.live_order.len();
                self.enter(binding.id);
                self.stmt(body);
                self.leave(mark);
            }
            StmtKind::Switch {
                discriminant,
                cases,
            } => {
                self.expr(discriminant);
                let mark = self.live_order.len();
                for case in cases {
                    if let Some(test) = &case.test {
                        self.expr(test);
                    }
                    for statement in &case.body {
                        self.stmt(statement);
                    }
                }
                self.leave(mark);
            }
            StmtKind::Break | StmtKind::Continue => {}
            StmtKind::Return(value) => {
                if let Some(value) = value {
                    self.expr(value);
                }
            }
            StmtKind::Try {
                body,
                catch,
                finalizer,
                ..
            } => {
                self.block(body);
                if let Some(catch) = catch {
                    self.block(catch);
                }
                if let Some(finalizer) = finalizer {
                    self.block(finalizer);
                }
            }
            StmtKind::Throw(value) => {
                self.expr(value);
            }
        }
    }

    fn place_children(&mut self, place: &Place) {
        match place {
            Place::Local(_) | Place::Module(_) => {}
            Place::Field { receiver, .. } => {
                if let Some(receiver) = receiver {
                    self.expr(receiver);
                }
            }
            Place::Index { array, index } => {
                self.expr(array);
                self.expr(index);
            }
        }
    }

    /// The semantic type of `expr`, recording its fact. Children are computed first, so a
    /// result built from operands reads facts that are already in the table.
    fn expr(&mut self, expr: &Expr) -> (Option<ValueType>, Option<UnknownReason>) {
        if let Some(fact) = self.facts.get(&expr.id) {
            return (fact.semantic, fact.unknown);
        }
        let (mut semantic, reason) = self.kind(expr);
        if semantic.is_some() {
            // The wrapper refinements the emitter applies to every natural reading, in the
            // order it applies them: an asserted read is present, a field or coalesce read
            // takes the flow's presence for it.
            if self.program.asserted_reads.contains(&expr.id) {
                semantic = semantic.map(|ty| ty.present());
            }
            let refined_here = matches!(
                &expr.kind,
                ExprKind::Get {
                    target: FieldTarget::Object { .. } | FieldTarget::Behavior(_),
                    ..
                } | ExprKind::Index(_)
                    | ExprKind::Logical {
                        operator: LogicalOperator::Coalesce,
                        ..
                    }
            );
            if refined_here
                && let Some(ty) = semantic
                && let Some(refined) = self.presence.refined_type(expr.id, ty)
            {
                semantic = Some(refined);
            }
        }
        let mut fact = match semantic {
            Some(ty) => ExprTypeFact::known(ty),
            None => ExprTypeFact::unknown(reason.unwrap_or(UnknownReason::UnknownOperand)),
        };
        if let ExprKind::Local(binding) | ExprKind::Module(binding) = &expr.kind
            && let Some(declared) = self.bindings.get(binding)
            && declared.payload == Some(PayloadKind::Scalar(ScalarKind::Number))
        {
            fact.numeric_carriers = Some(self.storage.local(*binding));
        }
        if let ExprKind::Array { .. } = &expr.kind {
            fact.array_density = Some(array::literal_density(self.sparse, expr.id));
        }
        self.facts.insert(expr.id, fact);
        (semantic, reason)
    }

    /// The operand's established type, or the reason it is not established.
    fn operand(&mut self, expr: &Expr) -> Result<ValueType, UnknownReason> {
        match self.expr(expr) {
            (Some(ty), _) => Ok(ty),
            (None, Some(reason)) => Err(reason),
            (None, None) => Err(UnknownReason::UnknownOperand),
        }
    }

    fn array_item_types(&mut self, items: &[ArrayItem]) {
        for item in items {
            match item {
                ArrayItem::Element(value) | ArrayItem::Spread(value) => {
                    self.expr(value);
                }
                ArrayItem::Guarded { test, value, .. } => {
                    self.expr(test);
                    self.expr(value);
                }
            }
        }
    }

    fn kind(&mut self, expr: &Expr) -> (Option<ValueType>, Option<UnknownReason>) {
        match &expr.kind {
            ExprKind::Literal(literal) => (Some(literal.value_type()), None),
            ExprKind::Local(binding) => {
                let Some(declared) = self.bindings.get(binding).copied() else {
                    return (None, Some(UnknownReason::UnresolvedBinding));
                };
                if self.for_of_bindings.contains(binding) && !self.storage_tys.contains_key(binding)
                {
                    return (None, Some(UnknownReason::ElementPresence));
                }
                let (storage_opt, storage_reason) = self.storage_type(*binding);
                let Some(storage) = storage_opt else {
                    return (None, storage_reason.or(Some(UnknownReason::UnknownOperand)));
                };
                let (ty, sources) = self.presence.local_read(expr.id, storage);
                if self.params.contains(binding) {
                    // A caller can add the absence tags the calls bound (both, before the
                    // contracts exist). Compare the read with that storage, not just the
                    // declaration. A guard can remove both, but a live copy dependency is
                    // not a proof.
                    let Some(widest) = self.widest_parameter_storage(*binding, declared) else {
                        return (None, Some(UnknownReason::ParamStorage));
                    };
                    if widest != storage && self.presence.local_read(expr.id, widest) != (ty, None)
                    {
                        return (None, Some(UnknownReason::ParamStorage));
                    }
                }
                // Even a source with a known declaration may have gone out of scope
                // by this visit. Do not substitute its declaration for a live lookup.
                let ty = match sources {
                    None => ty,
                    Some(sources) => match self.copy_sources_present(sources) {
                        Some(true) => ty.present(),
                        Some(false) => ty,
                        None => return (None, Some(UnknownReason::CopyDependent)),
                    },
                };
                let mut ty = ty;
                let number = ValueType::plain(ScalarKind::Number);
                let flow = self.element_presence.index;
                if storage
                    == (ValueType {
                        undefined: true,
                        ..number
                    })
                    && !self.in_handler
                    && self.live.contains(binding)
                    && let Some(saved) = self.saved_index_initializers.get(binding)
                    && flow.expr_unit(expr.id) == Some(saved.unit)
                    && !flow
                        .repeated()
                        .contains(&typeudon_hir::flow::Repeated::Expr(expr.id))
                {
                    self.saved_index_reads
                        .insert(expr.id, (*binding, saved.initializer));
                    ty = ty.present();
                }
                if ty.nullable()
                    && declared.payload == Some(PayloadKind::Scalar(ScalarKind::Number))
                    && (self.storage.local(*binding).any()
                        || (self.params.contains(binding)
                            && (self.storage.parameter(*binding).int32
                                || self.storage.parameter(*binding).bits)))
                {
                    return (None, Some(UnknownReason::CarrierRead));
                }
                (Some(ty), None)
            }
            ExprKind::Module(binding) => {
                let Some(declared) = self.bindings.get(binding).copied() else {
                    return (None, Some(UnknownReason::UnresolvedBinding));
                };
                let mut ty = declared;
                if let Some(refined) = self.presence.refined_type(expr.id, ty) {
                    ty = refined;
                }
                (Some(ty), None)
            }
            ExprKind::This => match self.function.and_then(|function| function.object_shape) {
                Some(shape) => (Some(ValueType::object(shape)), None),
                None => (None, Some(UnknownReason::ThisType)),
            },
            ExprKind::Caught(_) => (None, Some(UnknownReason::NoValue)),
            ExprKind::CaughtIsError(_) => (Some(ValueType::plain(ScalarKind::Boolean)), None),
            ExprKind::SetCaughtScalar { kind, value, .. } => {
                self.expr(value);
                (Some(kind.value_type()), None)
            }
            ExprKind::Await(argument) => self.await_type(argument),
            ExprKind::PromiseThen {
                promise,
                fulfilled,
                rejected,
            } => {
                self.expr(promise);
                for handler in [fulfilled, rejected].into_iter().flatten() {
                    self.handler(handler);
                }
                (None, Some(UnknownReason::NoValue))
            }
            ExprKind::ViewUpcast {
                value,
                view,
                narrowing: _,
            } => match self.operand(value) {
                Ok(ty) if ty.payload.is_none() => (Some(ty), None),
                Ok(ty) => (
                    Some(ValueType {
                        payload: Some(PayloadKind::View(*view)),
                        ..ty
                    }),
                    None,
                ),
                Err(reason) => (None, Some(reason)),
            },
            ExprKind::ViewDowncast { value, shape } => match self.operand(value) {
                Ok(ty) if ty.payload == Some(PayloadKind::Object(*shape)) => (Some(ty), None),
                Ok(_) => (Some(ValueType::object(*shape)), None),
                Err(reason) => (None, Some(reason)),
            },
            ExprKind::ViewIs { value, .. } => {
                let _ = self.expr(value);
                (Some(ValueType::plain(ScalarKind::Boolean)), None)
            }
            ExprKind::NumberText { value, .. } => {
                let _ = self.expr(value);
                (Some(ValueType::plain(ScalarKind::String)), None)
            }
            ExprKind::MixedNarrow { value, to } => match self.operand(value) {
                Ok(ty) if !matches!(ty.payload, Some(PayloadKind::Mixed(_))) => (Some(ty), None),
                Ok(ty) => {
                    let semantic = if to.payload.is_none() {
                        ValueType {
                            payload: None,
                            null: to.null,
                            undefined: to.undefined,
                        }
                    } else {
                        ty.narrowed_to(*to)
                    };
                    (Some(semantic), None)
                }
                Err(reason) => (None, Some(reason)),
            },
            ExprKind::Record { shape, fields } => {
                for field in fields {
                    self.expr(field.value());
                }
                (Some(ValueType::object(*shape)), None)
            }
            ExprKind::Array { element, items } => {
                self.array_item_types(items);
                (Some(ValueType::array(*element)), None)
            }
            ExprKind::Template {
                quasis: _,
                expressions,
            } => {
                for expression in expressions {
                    if !matches!(expression.kind, ExprKind::Caught(_)) {
                        self.expr(expression);
                    }
                }
                (Some(ValueType::plain(ScalarKind::String)), None)
            }
            ExprKind::Unary { operator, argument } => {
                if *operator == UnaryOperator::Void {
                    self.expr(argument);
                    return (Some(ValueType::UNDEFINED), None);
                }
                let (argument_ty, argument_reason) = self.expr(argument);
                match unary_type(*operator, argument_ty) {
                    Some(ty) => (Some(ty), None),
                    // An unknown operand carries its own reason; UnknownReason::UnaryKind is for an operand
                    // that is known but whose result kind this query does not mirror.
                    None if argument_ty.is_none() => (None, argument_reason),
                    None => (None, Some(UnknownReason::UnaryKind)),
                }
            }
            ExprKind::Binary {
                operator,
                left,
                right,
            } => self.binary_type(expr.id, *operator, left, right),
            ExprKind::Logical {
                operator,
                left,
                right,
            } => self.logical_type(*operator, left, right),
            ExprKind::Conditional { test, yes, no } => {
                self.expr(test);
                let yes_ty = self.expr(yes);
                let no_ty = self.expr(no);
                let never = [yes, no].map(|arm| completion_flow::calls_never(self.program, arm));
                if never[0] != never[1] {
                    let kept = if never[0] { no_ty } else { yes_ty };
                    return match kept {
                        (Some(ty), _) => (Some(ty), None),
                        (None, reason) => (None, reason),
                    };
                }
                match (yes_ty, no_ty) {
                    ((Some(a), _), (Some(b), _)) => match a.join(b) {
                        Ok(ty) => (Some(ty), None),
                        Err(_) => (None, Some(UnknownReason::Join)),
                    },
                    ((None, reason), _) | (_, (None, reason)) => (None, reason),
                }
            }
            ExprKind::Assign {
                operator,
                target,
                value,
            } => {
                self.place_children(target);
                let value_ty = self.expr(value);
                match operator {
                    AssignmentOperator::Assign => value_ty,
                    AssignmentOperator::LogicalAnd
                    | AssignmentOperator::LogicalOr
                    | AssignmentOperator::LogicalNullish => (None, Some(UnknownReason::PlaceType)),
                    _ => {
                        let Some(binary) = operator.to_binary_operator() else {
                            return (None, Some(UnknownReason::PlaceType));
                        };
                        match (target, value_ty) {
                            (Place::Local(binding), (Some(rhs), _)) => {
                                match self.storage_type(*binding) {
                                    (Some(previous), _) => {
                                        match binary_type_of(binary, previous, rhs) {
                                            Some(ty) => (Some(ty), None),
                                            None => (None, Some(UnknownReason::BinaryKind)),
                                        }
                                    }
                                    (None, reason) => (None, reason),
                                }
                            }
                            (_, (None, reason)) => (None, reason),
                            _ => (None, Some(UnknownReason::PlaceType)),
                        }
                    }
                }
            }
            ExprKind::Update {
                operator: _,
                target,
                prefix: _,
            } => {
                self.place_children(target);
                match target {
                    Place::Local(binding) => match self.storage_type(*binding) {
                        (Some(ty), _)
                            if ty.payload == Some(PayloadKind::Scalar(ScalarKind::Number)) =>
                        {
                            // Both readings answer the Number the operand conversion makes.
                            (Some(ValueType::plain(ScalarKind::Number)), None)
                        }
                        (Some(ty), _)
                            if ty == ValueType::plain(ScalarKind::BigInt)
                                || ty.is_branded_bigint() =>
                        {
                            (Some(ty), None)
                        }
                        (Some(_), _) => (None, Some(UnknownReason::PlaceType)),
                        (None, reason) => (None, reason),
                    },
                    _ => (None, Some(UnknownReason::PlaceType)),
                }
            }
            ExprKind::Get { target, receiver } => self.get_type(*target, receiver.as_deref()),
            ExprKind::Index(typeudon_hir::IndexRead { array, index, .. }) => {
                self.index_type(expr.id, array, index)
            }
            ExprKind::Call {
                target,
                receiver,
                arguments,
            } => self.call_type(*target, receiver.as_deref(), arguments),
            ExprKind::New { target, arguments } => {
                for argument in arguments {
                    self.expr(argument);
                }
                (new_type(self.program, *target), None)
            }
        }
    }

    fn handler(&mut self, handler: &PromiseHandler) {
        let outer = std::mem::replace(&mut self.in_handler, true);
        for parameter in &handler.parameters {
            self.register(parameter);
        }
        match &handler.body {
            PromiseHandlerBody::Expression(value) => {
                self.expr(value);
            }
            PromiseHandlerBody::Block(block) => self.block(block),
        }
        self.in_handler = outer;
    }

    fn await_type(&mut self, argument: &Expr) -> (Option<ValueType>, Option<UnknownReason>) {
        if let Some((_, function, receiver, arguments)) =
            direct_async_project_call(self.program, argument)
        {
            if let Some(receiver) = receiver {
                self.expr(receiver);
            }
            for argument in arguments {
                self.expr(argument);
            }
            return (
                Some(completion_type(
                    self.program.functions[&function].return_kind,
                )),
                None,
            );
        }
        if let ExprKind::Call {
            target: CallTarget::Host(HostCall::PromiseCellValue(ty, _)),
            receiver: Some(cell),
            ..
        } = &argument.kind
        {
            self.expr(cell);
            return (Some(*ty), None);
        }
        if let ExprKind::Call {
            target:
                CallTarget::Host(HostCall::PromiseCombinator {
                    race,
                    results,
                    held: None,
                }),
            arguments,
            ..
        } = &argument.kind
        {
            for argument in arguments {
                self.expr(argument);
            }
            return match discarded_combinator_type(*results)
                .or_else(|| direct_combinator_completion(self.program, *race, arguments))
            {
                Some(ty) => (Some(ty), None),
                None => (None, Some(UnknownReason::AsyncResult)),
            };
        }
        match self.expr(argument) {
            (Some(ty), _) => (Some(ty), None),
            (None, reason) => (None, reason),
        }
    }

    fn logical_type(
        &mut self,
        operator: LogicalOperator,
        left: &Expr,
        right: &Expr,
    ) -> (Option<ValueType>, Option<UnknownReason>) {
        let left_ty = self.expr(left);
        let right_ty = self.expr(right);
        let left_ty = match left_ty {
            (Some(ty), _) => ty,
            (None, reason) => return (None, reason.or(Some(UnknownReason::UnknownOperand))),
        };
        if completion_flow::calls_never(self.program, right) {
            let retained = logical_retained(operator, left_ty);
            return (Some(retained), None);
        }
        let right_ty = match right_ty {
            (Some(ty), _) => ty,
            (None, reason) => return (None, reason.or(Some(UnknownReason::UnknownOperand))),
        };
        // Why a byte left of a coalesce is not established: the emitter's byte coalesce
        // returns its own scalar kind there, decided by the operands' storage, not by a join.
        if operator == LogicalOperator::Coalesce
            && left_ty == ValueType::plain(ScalarKind::UdonByte)
        {
            return (None, Some(UnknownReason::BinaryKind));
        }
        match logical_retained(operator, left_ty).join(right_ty) {
            Ok(ty) => (Some(ty), None),
            Err(_) => (None, Some(UnknownReason::Join)),
        }
    }

    fn binary_type(
        &mut self,
        id: ExprId,
        operator: BinaryOperator,
        left: &Expr,
        right: &Expr,
    ) -> (Option<ValueType>, Option<UnknownReason>) {
        let _ = id;
        let left_caught = matches!(left.kind, ExprKind::Caught(_));
        let right_caught = matches!(right.kind, ExprKind::Caught(_));
        if operator == BinaryOperator::Addition && left_caught != right_caught {
            let other = if left_caught { right } else { left };
            let caught = if left_caught { left } else { right };
            self.expr(caught);
            return match self.expr(other) {
                (Some(ty), _) if ty == ValueType::plain(ScalarKind::String) => {
                    (Some(ValueType::plain(ScalarKind::String)), None)
                }
                (Some(_), _) => (None, Some(UnknownReason::BinaryKind)),
                (None, reason) => (None, reason),
            };
        }
        // Record the types of the real HIR operands as well as their checked
        // implicit Number source. Only this addition chooses the raw source.
        let left_ty = self.expr(left);
        let right_ty = self.expr(right);
        let (left_ty, right_ty) = if operator == BinaryOperator::Addition {
            let (left, right, choice) =
                numeric::optional_text_addition_operands(left, right, |operand| {
                    self.expr(operand).0
                });
            if choice.is_some() {
                (self.expr(left), self.expr(right))
            } else {
                (left_ty, right_ty)
            }
        } else {
            (left_ty, right_ty)
        };
        let (Some(a), Some(b)) = (left_ty.0, right_ty.0) else {
            return (
                None,
                left_ty
                    .1
                    .or(right_ty.1)
                    .or(Some(UnknownReason::UnknownOperand)),
            );
        };
        // Only a value addition uses the optional-String dispatcher. Place
        // assignment and compound assignment keep their existing contracts.
        let optional_text = if operator == BinaryOperator::Addition {
            numeric::number_optional_text_type(a, b)
        } else {
            None
        };
        match optional_text.or_else(|| binary_type_of(operator, a, b)) {
            Some(ty) => (Some(ty), None),
            None => (None, Some(UnknownReason::BinaryKind)),
        }
    }

    fn get_type(
        &mut self,
        target: FieldTarget,
        receiver: Option<&Expr>,
    ) -> (Option<ValueType>, Option<UnknownReason>) {
        if let Some(receiver) = receiver {
            self.expr(receiver);
        }
        let semantic = match target {
            FieldTarget::Builtin(member) => Some(ValueType::plain(builtin_member_kind(member))),
            FieldTarget::MapSize(_) => Some(ValueType::plain(ScalarKind::Number)),
            FieldTarget::Behavior(field) => {
                if let Some(shape) = self.persistent.get(&field) {
                    Some(ValueType::object(*shape))
                } else {
                    self.fields
                        .get(&field)
                        .copied()
                        .or_else(|| self.fields_by_id.get(&field).copied())
                }
            }
            FieldTarget::Object { shape, field } => {
                // A read on the initializing receiver of a constructor takes the field
                // type joined with `undefined`, narrowed back to the declared type where
                // the readiness state at emission proves the field initialized and still
                // live. That state is decided while emitting, call by call, so no type is
                // established for such a read here.
                let initializing = self
                    .function
                    .is_some_and(|function| function.kind == CallableKind::Constructor)
                    && matches!(
                        receiver,
                        None | Some(Expr {
                            kind: ExprKind::This,
                            ..
                        })
                    );
                if initializing {
                    return (None, Some(UnknownReason::Readiness));
                }
                self.record_fields
                    .get(&(shape, field))
                    .copied()
                    .or_else(|| self.fields_by_id.get(&field).copied())
            }
            FieldTarget::ObjectPresence { .. } => Some(ValueType::plain(ScalarKind::Boolean)),
            FieldTarget::Native(member) => member.read_type(),
            FieldTarget::ArrayLength | FieldTarget::StringLength => {
                Some(ValueType::plain(ScalarKind::Number))
            }
        };
        match semantic {
            Some(ty) => (Some(ty), None),
            None => (
                None,
                Some(match target {
                    FieldTarget::Native(_) => UnknownReason::NativeResult,
                    _ => UnknownReason::UnknownOperand,
                }),
            ),
        }
    }

    fn index_type(
        &mut self,
        id: ExprId,
        array: &Expr,
        index: &Expr,
    ) -> (Option<ValueType>, Option<UnknownReason>) {
        let array_ty = self.operand(array);
        let _ = self.expr(index);
        let array_ty = match array_ty {
            Ok(ty) => ty,
            Err(reason) => return (None, Some(reason)),
        };
        let semantic = match array_ty.payload {
            Some(PayloadKind::NativeArray(kind)) => Some(ValueType::plain(kind.element())),
            Some(PayloadKind::ExternalArray(element, reads)) => {
                if self.element_presence.fixed_index_inside(
                    self.function.map(|function| function.id),
                    array,
                    index,
                    0,
                ) {
                    Some(element.value_type())
                } else {
                    // The faulting read faults outside the array, so its element is present;
                    // the guarded read answers both absences.
                    match reads {
                        ExternalArrayReads::JsArray => Some(ValueType {
                            null: true,
                            undefined: true,
                            ..element.value_type()
                        }),
                        ExternalArrayReads::Native => Some(element.value_type()),
                    }
                }
            }
            Some(PayloadKind::TypedArray(_)) => {
                let mut ty = ValueType::plain(ScalarKind::Number);
                if !self.element_presence.typed_index_read(
                    self.function.map(|function| function.id),
                    array,
                    index,
                ) {
                    ty.undefined = true;
                }
                Some(ty)
            }
            Some(PayloadKind::Scalar(ScalarKind::String)) => {
                let mut ty = ValueType::plain(ScalarKind::String);
                if !self.ranges.index_inside(array.id, index.id) {
                    ty.undefined = true;
                }
                Some(ty)
            }
            // An asserted read halts where the element is absent, so its result is present
            // whether or not the index is proven inside; the wrapper in `expr` drops the
            // absence tags.
            Some(PayloadKind::Array(element))
                if self.program.asserted_reads.contains(&id)
                    // A test of the element that no write or call has followed.
                    || self.presence.present_value(id)
                    || self.element_presence.index_read(
                        self.function.map(|function| function.id),
                        array,
                        index,
                    ) =>
            {
                Some(ValueType {
                    null: element.null_holes() || element.null_payload(),
                    undefined: element.stores_undefined(),
                    ..element.value_type()
                })
            }
            _ => None,
        };
        match semantic {
            Some(ty) => (Some(ty), None),
            None => (None, Some(UnknownReason::ElementPresence)),
        }
    }

    fn call_type(
        &mut self,
        target: CallTarget,
        receiver: Option<&Expr>,
        arguments: &[Expr],
    ) -> (Option<ValueType>, Option<UnknownReason>) {
        if let Some(receiver) = receiver {
            self.expr(receiver);
        }
        for argument in arguments {
            self.expr(argument);
        }
        match target {
            CallTarget::Project { function, .. } => {
                let Some(callee) = self.program.functions.get(&function) else {
                    return (None, Some(UnknownReason::UnknownOperand));
                };
                if callee.is_async {
                    return (None, Some(UnknownReason::AsyncResult));
                }
                match callee.return_kind {
                    ReturnKind::Value(ty) => (Some(ty), None),
                    ReturnKind::Void => (None, Some(UnknownReason::NoValue)),
                }
            }
            CallTarget::Host(host) => self.host_type(host, receiver, arguments.len()),
        }
    }

    fn host_type(
        &mut self,
        host: HostCall,
        receiver: Option<&Expr>,
        arguments: usize,
    ) -> (Option<ValueType>, Option<UnknownReason>) {
        let receiver_ty = receiver
            .and_then(|expr| self.facts.get(&expr.id))
            .and_then(|fact| fact.semantic);
        // A receiver whose type is not established passes its reason on: the call's
        // result is unknown for the receiver's reason, not for a generic one.
        let receiver_reason = receiver
            .and_then(|expr| self.facts.get(&expr.id))
            .and_then(|fact| fact.unknown)
            .unwrap_or(UnknownReason::UnknownOperand);
        let plain = |kind: ScalarKind| (Some(ValueType::plain(kind)), None);
        let unknown = |reason: UnknownReason| (None, Some(reason));
        let narrowed = |to: ValueType| match receiver_ty {
            Some(ty) => (Some(ty.narrowed_to(to)), None),
            None => unknown(receiver_reason),
        };
        match host {
            HostCall::OwnerReference { layout, resolve } => (
                Some(if resolve {
                    layout.local_type()
                } else {
                    typeudon_hir::owner_reference_wire_type()
                }),
                None,
            ),
            HostCall::OwnerReferenceReceive { view } => (Some(ValueType::view(view)), None),
            HostCall::OwnerReferenceReadOwner { kind, .. } => (Some(ValueType::native(kind)), None),
            HostCall::OwnerReferenceReadToken { .. } => {
                (Some(typeudon_hir::owner_reference_wire_type()), None)
            }
            HostCall::Math(_) => plain(ScalarKind::Number),
            HostCall::NumberPredicate(_) => plain(ScalarKind::Boolean),
            HostCall::Number => plain(ScalarKind::Number),
            HostCall::StringFromCharCode => plain(ScalarKind::String),
            HostCall::DateNow => plain(ScalarKind::Number),
            HostCall::NumberToLong { unsigned } => plain(if unsigned {
                ScalarKind::UdonULong
            } else {
                ScalarKind::UdonLong
            }),
            HostCall::MinInt64 => plain(ScalarKind::UdonLong),
            HostCall::BitConverter(output) => plain(output),
            HostCall::Convert(contract) => plain(contract.output),
            HostCall::BigInt(representation) => plain(representation.kind()),
            HostCall::BigIntAsUdonInt => plain(ScalarKind::UdonInt),
            HostCall::UdonConvert(converter) => plain(udon_converter_kind(converter)),
            HostCall::Mathf(intrinsic) => plain(intrinsic.result_kind()),
            HostCall::SystemString(operation) => plain(match operation {
                StringOp::Length | StringOp::CharCodeAt => ScalarKind::UdonInt,
                StringOp::Replace | StringOp::Substring => ScalarKind::String,
            }),
            HostCall::StringSearch(StringSearch::CodePointAt) => {
                let mut ty = ValueType::plain(ScalarKind::Number);
                ty.undefined = true;
                (Some(ty), None)
            }
            HostCall::StringSearch(operation) => plain(match operation {
                StringSearch::IndexOf | StringSearch::CharCodeAt | StringSearch::LastIndexOf => {
                    ScalarKind::Number
                }
                StringSearch::Includes | StringSearch::StartsWith | StringSearch::EndsWith => {
                    ScalarKind::Boolean
                }
                StringSearch::CharAt
                | StringSearch::Substring
                | StringSearch::Repeat
                | StringSearch::Concat
                | StringSearch::Substr => ScalarKind::String,
                // Handled by the arm above; kept so the match stays exhaustive.
                StringSearch::CodePointAt => ScalarKind::Number,
            }),
            HostCall::StringTransform(_) => plain(ScalarKind::String),
            HostCall::StringSlice | HostCall::StringToString { .. } => plain(ScalarKind::String),
            HostCall::StringSplit => (
                Some(ValueType::array(ArrayElementKind::Scalar(
                    ScalarKind::String,
                ))),
                None,
            ),
            HostCall::ArrayPush | HostCall::ArrayUnshift => plain(ScalarKind::Number),
            HostCall::ArrayJoin | HostCall::JoinStored => plain(ScalarKind::String),
            HostCall::ArrayIndexOf | HostCall::ArrayLastIndexOf => plain(ScalarKind::Number),
            HostCall::ArrayIncludes | HostCall::ArrayIndexOccupied => plain(ScalarKind::Boolean),
            HostCall::PromiseCellReason => unknown(UnknownReason::AsyncResult),
            HostCall::PromiseCellReasonValue(ty) => (Some(ty), None),
            HostCall::PromiseCellReasonPacket(_)
            | HostCall::PromiseCellStartedReasonPacket(_)
            | HostCall::ReasonPacketPack(_) => {
                (Some(ValueType::builtin(BuiltinKind::ReasonPacket)), None)
            }
            HostCall::ReasonPacketValue(ty) => (Some(ty), None),
            HostCall::ReasonPacketIsError | HostCall::ReasonPacketIsPromise => {
                (Some(ValueType::plain(ScalarKind::Boolean)), None)
            }
            HostCall::ReasonPacketText => (Some(ValueType::plain(ScalarKind::String)), None),
            HostCall::PromiseResolve(_)
            | HostCall::PromiseReject
            | HostCall::PromiseExecutorCell { .. }
            | HostCall::PromiseExecutorResult
            | HostCall::PromiseAdopt(_)
            | HostCall::PromiseAdoptThenable { .. }
            | HostCall::PromiseStart => (Some(ValueType::builtin(BuiltinKind::Promise)), None),
            HostCall::PromiseExecutorPending => plain(ScalarKind::Boolean),
            HostCall::PromiseExecutorSettle { .. }
            | HostCall::PromiseExecutorAdopt
            | HostCall::PropagateCompletion => (Some(ValueType::UNDEFINED), None),
            HostCall::DebugLog(_)
            | HostCall::ConsoleLog(_)
            | HostCall::ArrayPushHole
            | HostCall::JoinStore
            | HostCall::ArrayLengthCheck
            | HostCall::ArrayRequireDense
            | HostCall::ArrayRequireHoleFree
            | HostCall::ArrayRequireUniformUnset
            | HostCall::ArrayRequireNoStoredUndefined
            | HostCall::ArrayRequireNoUndefinedStoredHere
            | HostCall::ArrayRequireNeverLacking
            | HostCall::ArrayRequireIndexOnlyKeys
            | HostCall::TypedArraySet
            | HostCall::SystemArray(_) => unknown(UnknownReason::NoValue),
            HostCall::PromiseCellValue(..) | HostCall::PromiseCombinator { .. } => {
                unknown(UnknownReason::AsyncResult)
            }
            HostCall::MapLoop(..) => unknown(UnknownReason::NoValue),
            // Only a `typeof` test narrows a caught value, which shows it present.
            HostCall::OpaqueNarrow(wanted)
                if receiver.is_some_and(|value| matches!(value.kind, ExprKind::Caught(_))) =>
            {
                plain(wanted)
            }
            HostCall::OpaqueNarrow(wanted) => narrowed(ValueType::plain(wanted)),
            HostCall::OpaqueFunction(view) => narrowed(ValueType::view(view)),
            HostCall::MapFirstKey(kind) => match kind.key_type().join(ValueType::UNDEFINED) {
                Ok(ty) => (Some(ty), None),
                Err(_) => unknown(UnknownReason::Join),
            },
            HostCall::MapToArray(kind, projection) => match kind.array_element(projection) {
                Some(element) => (Some(ValueType::array(element)), None),
                None => unknown(UnknownReason::HostResult),
            },
            HostCall::Map(kind, operation) => match operation {
                MapMember::Set => match receiver_ty {
                    Some(ty) => (Some(ty), None),
                    None => unknown(receiver_reason),
                },
                MapMember::Has | MapMember::Delete => plain(ScalarKind::Boolean),
                MapMember::Get => match kind.value_type().join(ValueType::UNDEFINED) {
                    Ok(ty) => (Some(ty), None),
                    Err(_) => unknown(UnknownReason::Join),
                },
                MapMember::GetPresent => (Some(kind.value_type()), None),
                MapMember::Clear => unknown(UnknownReason::NoValue),
            },
            HostCall::Native(NativeMember::External(member))
                if matches!(&member.access, ExternalAccess::Method { .. }) =>
            {
                match crate::external::external_method_result(&member.access) {
                    Ok(Some(result)) => (Some(result.ty), None),
                    Ok(None) => unknown(UnknownReason::NoValue),
                    Err(_) => unknown(UnknownReason::NativeResult),
                }
            }
            HostCall::Native(member) => match member.read_type() {
                Some(ty) => (Some(ty), None),
                None => match native_call_result(member) {
                    Some(Some(ty)) => (Some(ty), None),
                    Some(None) => unknown(UnknownReason::NoValue),
                    None => unknown(UnknownReason::NativeResult),
                },
            },
            HostCall::SystemNativeByteArray(operation)
            | HostCall::SystemInt32Array(operation)
            | HostCall::SystemBooleanArray(operation)
            | HostCall::SystemSingleArray(operation)
            | HostCall::SystemInt64Array(operation)
            | HostCall::SystemByteArray(operation) => {
                let carrier = match host {
                    HostCall::SystemNativeByteArray(_) => FixedArrayCarrier::Byte,
                    HostCall::SystemInt32Array(_) => FixedArrayCarrier::Int32,
                    HostCall::SystemBooleanArray(_) => FixedArrayCarrier::Boolean,
                    HostCall::SystemSingleArray(_) => FixedArrayCarrier::Single,
                    HostCall::SystemInt64Array(_) => FixedArrayCarrier::Int64,
                    _ => FixedArrayCarrier::Uint8,
                };
                match operation {
                    ByteArrayCall::Create => (Some(carrier_array_type(carrier)), None),
                    ByteArrayCall::Get => plain(carrier_element(carrier)),
                    ByteArrayCall::Length => plain(ScalarKind::UdonInt),
                    ByteArrayCall::Set => unknown(UnknownReason::NoValue),
                }
            }
            HostCall::List(operation) => {
                self.list_type(operation, receiver, receiver_ty, receiver_reason, arguments)
            }
            HostCall::ArraySlice | HostCall::ArrayCopy => match receiver_ty {
                Some(ValueType {
                    payload: Some(PayloadKind::TypedArray(kind)),
                    ..
                }) => (Some(ValueType::typed_array(kind)), None),
                Some(
                    ty @ ValueType {
                        payload: Some(PayloadKind::Array(_)),
                        ..
                    },
                ) => (Some(ty), None),
                _ => unknown(receiver_reason),
            },
            HostCall::TypedArraySubarray => match receiver_ty {
                Some(ValueType {
                    payload: Some(PayloadKind::TypedArray(kind)),
                    ..
                }) => (Some(ValueType::typed_array(kind)), None),
                _ => unknown(receiver_reason),
            },
            HostCall::ArrayConcat { .. }
            | HostCall::ArrayReverse
            | HostCall::ArrayCopyWithin
            | HostCall::ArrayFill
            | HostCall::ArraySplice => match receiver_ty {
                Some(
                    ty @ ValueType {
                        payload: Some(PayloadKind::Array(_)),
                        ..
                    },
                ) => (Some(ty), None),
                _ => unknown(receiver_reason),
            },
            HostCall::ArrayPop | HostCall::ArrayShift => self.removal_type(receiver, receiver_ty),
        }
    }

    fn list_type(
        &self,
        operation: ListOp,
        receiver: Option<&Expr>,
        receiver_ty: Option<ValueType>,
        receiver_reason: UnknownReason,
        arguments: usize,
    ) -> (Option<ValueType>, Option<UnknownReason>) {
        let plain = |kind: ScalarKind| (Some(ValueType::plain(kind)), None);
        let includes = crate::list::includes_result_type(operation);
        let length = (operation == ListOp::Length
            && typeudon_analysis::fault_contracts::list_length_has_number_result(arguments))
        .then(|| ValueType::plain(ScalarKind::Number));
        let fixed_result = includes.or(length);
        let kind = match receiver_ty {
            Some(ValueType {
                payload: Some(PayloadKind::List(kind)),
                ..
            }) => kind,
            // The checked operation can have a fixed successful result when the
            // exact receiver read is present, but its live copy storage is not known.
            // The result does not prove the list layout or replace call admission.
            None if receiver_reason == UnknownReason::CopyDependent
                && receiver.is_some_and(|expr| {
                    self.presence.present_value(expr.id)
                        && matches!(&expr.kind, ExprKind::Local(binding)
                        if operation != ListOp::Length
                            || self.bindings.get(binding).is_some_and(|ty| {
                                matches!(ty.payload, Some(PayloadKind::List(_)))
                            }))
                })
                && fixed_result.is_some() =>
            {
                return (fixed_result, None);
            }
            _ => return (None, Some(receiver_reason)),
        };
        match operation {
            ListOp::Length => (
                length,
                length.is_none().then_some(UnknownReason::HostResult),
            ),
            ListOp::Push | ListOp::IndexOf => plain(ScalarKind::Number),
            ListOp::Includes => (includes, None),
            ListOp::Get | ListOp::Pop | ListOp::RemoveAt => plain(kind.element()),
            ListOp::Slice | ListOp::Concat => (Some(ValueType::list(kind)), None),
            ListOp::ToNative => (Some(ValueType::native_array(kind)), None),
            ListOp::Reverse | ListOp::Sort | ListOp::Fill => match receiver_ty {
                Some(ty) => (Some(ty), None),
                None => (None, Some(receiver_reason)),
            },
            ListOp::Set
            | ListOp::Clear
            | ListOp::Truncate
            | ListOp::Resize
            | ListOp::Reserve
            | ListOp::Insert => (None, Some(UnknownReason::NoValue)),
        }
    }

    fn removal_type(
        &self,
        receiver: Option<&Expr>,
        receiver_ty: Option<ValueType>,
    ) -> (Option<ValueType>, Option<UnknownReason>) {
        let (
            Some(receiver_expr),
            Some(ValueType {
                payload: Some(PayloadKind::Array(element)),
                ..
            }),
        ) = (receiver, receiver_ty)
        else {
            let reason = receiver
                .and_then(|expr| self.facts.get(&expr.id))
                .and_then(|fact| fact.unknown)
                .unwrap_or(UnknownReason::UnknownOperand);
            return (None, Some(reason));
        };
        let present = self.element_presence.removal_read(receiver_expr);
        (
            Some(ValueType {
                undefined: !present || element.stores_undefined(),
                null: element.null_holes() || element.null_payload(),
                ..element.value_type()
            }),
            None,
        )
    }
}

fn ready_field_id(field: &ReadyField) -> FieldId {
    match field {
        ReadyField::Scalar(field) => field.identity,
        ReadyField::Object(field) => field.identity,
        ReadyField::ConstructedValue { identity, .. } => *identity,
    }
}

pub(super) fn builtin_member_kind(member: BuiltinMember) -> ScalarKind {
    // The emitter's own cell table decides the scalar kind a member reads as.
    Emitter::error_cell(member).2
}

fn logical_retained(operator: LogicalOperator, left: ValueType) -> ValueType {
    match operator {
        LogicalOperator::And => {
            if matches!(left.payload, Some(PayloadKind::Array(_))) {
                ValueType {
                    payload: None,
                    ..left
                }
            } else {
                left
            }
        }
        LogicalOperator::Or | LogicalOperator::Coalesce => left.present(),
    }
}

/// The result of a native call, from the same contract table the emitter dispatches on:
/// `None` when the member is not callable at all, `Some(None)` for a void call.
fn native_call_result(member: NativeMember) -> Option<Option<ValueType>> {
    crate::hir::NativeCallContract::for_member(member)
        .ok()
        .map(|contract| contract.result)
}

fn udon_converter_kind(converter: UdonConverter) -> ScalarKind {
    use ScalarKind as K;
    use UdonConverter as C;
    match converter {
        C::ToUdonFloat => K::Single,
        C::ToUdonInt | C::TruncToUdonInt => K::UdonInt,
        C::ToUdonByte => K::UdonByte,
        C::ToUdonUInt => K::UdonUInt,
        C::ToUdonDouble => K::Number,
        C::ToUdonLong => K::UdonLong,
        C::ToUdonULong => K::UdonULong,
    }
}

fn carrier_array_type(carrier: FixedArrayCarrier) -> ValueType {
    match carrier {
        FixedArrayCarrier::Uint8 => ValueType::typed_array(TypedArrayKind::Uint8),
        FixedArrayCarrier::Byte => ValueType::native_array(NativeArrayKind::Byte),
        FixedArrayCarrier::Int32 => ValueType::native_array(NativeArrayKind::Int32),
        FixedArrayCarrier::Int64 => ValueType::native_array(NativeArrayKind::Int64),
        FixedArrayCarrier::Boolean => ValueType::native_array(NativeArrayKind::Boolean),
        FixedArrayCarrier::Single => ValueType::native_array(NativeArrayKind::Single),
    }
}

fn carrier_element(carrier: FixedArrayCarrier) -> ScalarKind {
    match carrier {
        FixedArrayCarrier::Int32 => ScalarKind::UdonInt,
        FixedArrayCarrier::Int64 => ScalarKind::UdonLong,
        FixedArrayCarrier::Boolean => ScalarKind::Boolean,
        FixedArrayCarrier::Single => ScalarKind::Single,
        FixedArrayCarrier::Uint8 | FixedArrayCarrier::Byte => ScalarKind::UdonByte,
    }
}

fn new_type(program: &Program, target: NewTarget) -> Option<ValueType> {
    let array = ValueType::array;
    Some(match target {
        NewTarget::Builtin(kind, _) => ValueType::builtin(kind),
        NewTarget::Map(kind) => ValueType::map(kind),
        NewTarget::TypedArray(kind) | NewTarget::TypedArrayLiteral(kind) => {
            ValueType::typed_array(kind)
        }
        NewTarget::ArrayFromNative(kind) | NewTarget::ArrayFromNativeElements(kind) => {
            ValueType::array_from_native(kind)
        }
        NewTarget::ArrayFromNativeNulls => array(ArrayElementKind::NullHoles(ScalarKind::String)),
        NewTarget::NativeArrayOfNulls | NewTarget::JoinTexts => {
            ValueType::native_array(NativeArrayKind::String)
        }
        NewTarget::NativeArrayOfElements(kind) | NewTarget::NativeArray(kind) => {
            ValueType::native_array(kind)
        }
        NewTarget::NativeArrayOfPositions(kind) => ValueType::native_array(kind),
        NewTarget::NativeArrayOfPresence => ValueType::native_array(NativeArrayKind::Boolean),
        NewTarget::List(kind) | NewTarget::ListOf(kind) | NewTarget::ListFromNative(kind, _) => {
            ValueType::list(kind)
        }
        NewTarget::Ready(shape) => ValueType::object(shape),
        NewTarget::Constructor { function, shape } => {
            let shape = shape.or_else(|| {
                program
                    .functions
                    .get(&function)
                    .and_then(|f| f.object_shape)
            })?;
            ValueType::object(shape)
        }
        NewTarget::Native(constructor) => ValueType::native(match constructor {
            NativeConstructor::External(member) => NativeKind::External(member.receiver),
            NativeConstructor::Vector3 => NativeKind::Vector3,
            NativeConstructor::Vector2 => NativeKind::Vector2,
            NativeConstructor::List => NativeKind::List,
            NativeConstructor::Dictionary => NativeKind::Dictionary,
            NativeConstructor::Token(_)
            | NativeConstructor::TokenEnum(_)
            | NativeConstructor::TokenNative(_)
            | NativeConstructor::TokenNull => NativeKind::Token,
        }),
        NewTarget::Array(element) => array(element),
        NewTarget::ArrayFromBoxedElements(element) => array(element),
        NewTarget::ArrayFromJagged(element) => array(element),
        NewTarget::JaggedPositions
        | NewTarget::JaggedPresence
        | NewTarget::BoxedArrayOfElements => {
            ValueType::native(NativeKind::External(ExternalType(&BOXED_ARRAY)))
        }
    })
}
