use super::*;

/// Contracts cross analysis/code generation boundaries without heap identities.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) struct ValueContract {
    pub ty: ValueType,
    pub array_bounds: ArrayBounds,
    pub array_density: ArrayDensity,
    /// Whether some value merged here was an array with holes. Why beside the density: it joins
    /// to `Unknown` with a dense one, and an unrecorded density joins to the same.
    pub sparse: bool,
}
impl ValueContract {
    pub fn unknown(ty: ValueType) -> Self {
        Self {
            ty,
            array_bounds: ArrayBounds::UNKNOWN,
            array_density: ArrayDensity::Unknown,
            sparse: false,
        }
    }
    pub fn merge(&mut self, other: Self) -> Result<()> {
        self.ty = self.ty.join(other.ty)?;
        self.array_density = self.array_density.join(other.array_density);
        self.sparse |= other.sparse;
        self.array_bounds = self.array_bounds.join(other.array_bounds);
        Ok(())
    }
}
impl From<Value> for ValueContract {
    fn from(value: Value) -> Self {
        Self {
            ty: value.ty,
            array_bounds: value.array_bounds,
            array_density: value.array_density,
            sparse: value.array_density == ArrayDensity::Sparse,
        }
    }
}
#[derive(Clone)]
pub(super) struct FrameContract {
    pub arguments: Vec<ValueContract>,
    pub result: Option<ValueContract>,
    /// Per parameter, the join over every recorded call of the type its storage takes
    /// (`nullable::parameter_storage` of the declaration and that call's argument). `None` where
    /// a call's storage is not a function of the argument type (a defaulted parameter), so no
    /// call set bounds it. Why it travels with the arguments: the join of the argument types
    /// alone cannot say which tag a call stored once the declaration absorbs it.
    pub storage: Vec<Option<ValueType>>,
}
impl FrameContract {
    /// Takes the arguments of one more call.
    fn join_arguments(
        &mut self,
        supplied: &[ValueContract],
        storage: &[Option<ValueType>],
    ) -> Result<()> {
        for (old, new) in self.arguments.iter_mut().zip(supplied) {
            old.merge(*new)?;
        }
        self.merge_storage(storage);
        Ok(())
    }
    pub fn merge_storage(&mut self, other: &[Option<ValueType>]) {
        for (old, new) in self.storage.iter_mut().zip(other) {
            *old = match (*old, *new) {
                (Some(a), Some(b)) => a.join(b).ok(),
                _ => None,
            };
        }
    }
}

/// Slot-independent array storage of a settled callable argument. The read view has a Sparse
/// physical frame for calls that pass arrays of either class.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum FrameArrayStorage {
    Ordinary(ArrayDensity),
    ReadView,
}
impl FrameArrayStorage {
    /// The storage of a parameter over every recorded call, or `None` where one frame cannot hold
    /// what they pass: an array of objects with holes from one call, and from another an array
    /// without or no array. Why not whether each call is expanded in place: that depends on the
    /// depth and the remaining budget, which must not decide what is refused.
    fn settle(value: ValueContract, read_view: impl FnOnce() -> bool) -> Option<Self> {
        let mixed = value.sparse
            && value.array_density == ArrayDensity::Unknown
            && matches!(value.ty.payload, Some(PayloadKind::Array(element)) if element.is_reference());
        if !mixed {
            Some(Self::Ordinary(value.array_density))
        } else {
            read_view().then_some(Self::ReadView)
        }
    }
    pub(super) fn density(self) -> ArrayDensity {
        match self {
            Self::Ordinary(density) => density,
            Self::ReadView => ArrayDensity::Sparse,
        }
    }
    /// The class an outlined call passes the argument as. `None` where an uncalled root passes a
    /// value its frame does not take: that argument has no real holder.
    pub(super) fn passed_density(
        self,
        source: &Value,
        destination: ValueType,
        uncalled_root: bool,
    ) -> Option<ArrayDensity> {
        if uncalled_root {
            return destination.accepts(source.ty).then(|| self.density());
        }
        Some(match self {
            Self::Ordinary(_) => source.array_density,
            Self::ReadView => ArrayDensity::Sparse,
        })
    }
}

pub(super) struct FrameArgumentPlan {
    pub value: ValueContract,
    pub storage: FrameArrayStorage,
}
pub(super) struct FramePlan {
    pub arguments: Vec<FrameArgumentPlan>,
    pub result: Option<ValueContract>,
    pub body: Option<FrameBodyPlan>,
}

/// Whether the body may write directly into its settled result storage, or
/// must copy a returned value afterward. A guarded copy runs only on normal
/// completion of a frame which can still report a throw.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum FrameReturnPlan {
    Reuse,
    GuardedCopy,
    Copy,
}
impl FrameReturnPlan {
    fn select(
        kind: CallableKind,
        declared: ReturnKind,
        result: Option<ValueContract>,
        optimize: bool,
        escapes: bool,
    ) -> Self {
        if !optimize || escapes {
            Self::GuardedCopy
        } else if kind != CallableKind::Constructor
            && result.is_some_and(
                |value| matches!(declared, ReturnKind::Value(kind) if kind == value.ty),
            )
        {
            Self::Reuse
        } else {
            Self::Copy
        }
    }
}

/// Selection of a retained outlined body before physical frame allocation.
/// The emitter owns labels and slots, not the decision to emit this body.
#[derive(Clone, Copy)]
pub(super) struct FrameBodyPlan {
    pub id: FunctionId,
    pub uncalled_root: bool,
    pub sliced: bool,
    pub result: FrameReturnPlan,
}

pub(super) struct FrameSchedule {
    pub logical_multi: bool,
    pub direct_entry: bool,
    pub frames: Vec<(FunctionId, FramePlan)>,
}

/// Settle argument storage and the ordered body schedule before allocating
/// any VM frame. Skipped bodies still have the same physical frame storage
/// allocated as before; direct entry and sliced expansion consume one plan. This is the one place
/// that refuses a parameter for the array classes its calls pass, before any frame is emitted.
pub(super) fn frame_schedule(
    program: &Program,
    facts: &ProgramFacts<'_>,
    admission: Admission,
    optimize: bool,
    sliced: bool,
) -> Result<FrameSchedule> {
    let logical_multi = program.entries.len() > 1;
    let direct_entry = !logical_multi
        && optimize
        && !facts.exceptions.escapes(program.sole_entry())
        && direct_entry::unreferenced(program, &facts.index);
    let direct = direct_entry.then(|| program.entries[0].method);
    let Admission {
        contracts,
        uncalled,
    } = admission;
    let mut contracts: Vec<_> = contracts.into_iter().collect();
    // Permute only method slots. Moving free functions relative to their
    // callers can change which jumps fall through.
    let mut methods: Vec<_> = contracts
        .iter()
        .filter_map(|(id, _)| {
            let shape = program.functions[id].object_shape?;
            Some((*program.objects.declaration_order.get(&shape)?, *id))
        })
        .collect();
    let mut slots: Vec<_> = methods.iter().map(|&(_, id)| id).collect();
    slots.sort_unstable();
    methods.sort_unstable();
    let positions: HashMap<_, _> = methods.into_iter().map(|(_, id)| id).zip(slots).collect();
    contracts.sort_unstable_by_key(|(id, _)| positions.get(id).copied().unwrap_or(*id));
    let frames = contracts
        .into_iter()
        .map(|(id, contract)| {
            let function = &program.functions[&id];
            // Why no body for an inlined sliced callee: every call is
            // expanded in place, so nothing jumps to one.
            let body = (direct != Some(id) && !facts.inlined_sliced.contains(&id)).then(|| {
                FrameBodyPlan {
                    id,
                    uncalled_root: uncalled.contains(&id),
                    sliced: facts.sliced_function(id, sliced),
                    result: FrameReturnPlan::select(
                        function.kind,
                        function.return_kind,
                        contract.result,
                        optimize,
                        facts.exceptions.escapes(id),
                    ),
                }
            });
            Ok((
                id,
                FramePlan {
                    arguments: frame_arguments(function, facts, contract.arguments)?,
                    result: contract.result,
                    body,
                },
            ))
        })
        .collect::<Result<_>>()?;
    Ok(FrameSchedule {
        logical_multi,
        direct_entry,
        frames,
    })
}

fn frame_arguments(
    function: &Function,
    facts: &ProgramFacts<'_>,
    contracts: Vec<ValueContract>,
) -> Result<Vec<FrameArgumentPlan>> {
    contracts
        .into_iter()
        .zip(&function.parameters)
        .map(|(value, parameter)| {
            let storage = FrameArrayStorage::settle(value, || match parameter.initialization {
                ParameterInit::Required | ParameterInit::Optional => {
                    facts.array_layout.read_view(parameter.binding)
                }
                // The default is a dense array the parameter holds beside the arguments.
                ParameterInit::Default(_) => false,
            })
            .ok_or_else(|| mixed_parameter(function, parameter))?;
            Ok(FrameArgumentPlan { storage, value })
        })
        .collect()
}

fn mixed_parameter(function: &Function, parameter: &Parameter) -> anyhow::Error {
    let rule = crate::refusals::RuleId::SparseReferenceArrayStorageRequiresDense;
    let error = crate::refusals::reject(
        rule,
        format_args!(
            "{}; parameter `{}` takes an array with holes from one call, and from another one without holes or no array",
            rule.rule().text,
            parameter.name
        ),
    );
    match function.body.statements.first() {
        Some(statement) => hir::placed(error, "statement", statement.origin),
        None => error,
    }
}

#[derive(Clone, PartialEq, Eq, Hash)]
pub(super) struct Query {
    function: FunctionId,
    arguments: Vec<(ValueContract, proof::Fact)>,
    // Whether an active caller of this component can cut the analysis. The exact set of
    // active callers would make a component cost 2^S queries. Sharing a result between sets
    // loses no obligation that a cut does not already skip: a cut call still merges its
    // arguments into the callee's contract, and the callee's body is analysed by the
    // expansion that is active, exactly as for a self-recursive call.
    cut: bool,
    // Initialization roots can see a different subset of module contracts.
    // Cache declaration facts, never the referenced objects or their VM slots.
    modules: Vec<(BindingId, Option<ValueContract>)>,
    unreachable: bool,
    receiver: bool,
}
#[derive(Default, Clone)]
pub(super) struct Cache {
    // The ledger holds the proofs the expansion left unresolved; it is only tracked per
    // expansion in validating roots, where it is replayed on every hit.
    completed: HashMap<Query, (Option<ValueContract>, Arc<Ledger>)>,
    expansions: HashMap<FunctionId, usize>,
    // Calls cut because their callee was active. A cached result is shared between contexts
    // with different active callers, so each cut call is analysed again once nothing is
    // active; the cache above makes a repeated context free.
    deferred: Vec<(FunctionId, Vec<Value>, Option<object::ObjectHandle>)>,
    // Validating expansions that queued a cut call, with their result. Until the root has
    // analysed every cut call their flag is not final, so they are shared only after that.
    settling: Vec<(Query, Option<ValueContract>)>,
    // Set while frames are settled: a call inside a body is then answered by the frame of its
    // callee and not expanded for its own arguments (`call_through_frames`).
    settling_frames: Option<FixedFrames>,
}
/// The functions whose frames were settled before and hold for the frames being settled now.
pub(super) type FixedFrames = HashSet<FunctionId>;
/// What validating roots learn from a nested call, shared between them: the result contract
/// and whether the expansion left a proof unresolved. Nothing else of an expansion is read from a
/// validating root, so a hit needs no replay.
pub(super) type SharedValidation =
    std::sync::Arc<std::sync::Mutex<HashMap<Query, (Option<ValueContract>, Arc<Ledger>)>>>;

/// Distinct contexts a callee is expanded in before its scalar arguments lose their facts.
/// Without a bound, call chains whose arguments differ per call site expand exponentially.
const EXPANSIONS_PER_FUNCTION: usize = 16;

impl Emitter<'_> {
    /// Analyses the calls that were cut while a root was expanded, in a context where nothing
    /// is active, until no new context appears.
    pub(super) fn analyze_deferred_calls(&mut self) -> Result<()> {
        ensure!(
            self.call.calls.is_empty(),
            "deferred calls need an idle emitter"
        );
        while let Some((identity, arguments, receiver)) = self.call.call_analysis.deferred.pop() {
            self.invoke_with_receiver(identity, arguments, receiver)?;
        }
        // Each settling expansion's flag is at most the root's, which now includes every cut call
        // it queued. A root left unresolved cannot tell which expansion caused it, so a later
        // root expands them again rather than replay a flag that may be too strong.
        if let Some(shared) = &self.call.shared_validation
            && !self.unresolved()
        {
            let mut shared = shared.lock().unwrap();
            for (query, result) in self.call.call_analysis.settling.drain(..) {
                shared.entry(query).or_insert((result, Arc::default()));
            }
        }
        Ok(())
    }

    /// From here on a call inside a body goes through the frame of its callee, and the `fixed`
    /// frames take no further arguments.
    pub(super) fn call_through_frames(&mut self, fixed: FixedFrames) {
        self.call.call_analysis.settling_frames = Some(fixed);
    }

    /// Analyses every function with a frame that is not fixed as it is emitted: once,
    /// for the arguments of all its calls joined, with each call in it answered by the frame of
    /// the callee. It repeats until no frame changes. Why not only the arguments of each call: the
    /// joined body reaches calls that no single call reached, and copies arrays whose class no
    /// single call left open, so a refusal there would come after the program was admitted.
    pub(super) fn settle_frames(&mut self) -> Result<()> {
        let mut frames = self.open_frames();
        loop {
            self.call.call_analysis.completed.clear();
            for (id, ..) in &frames {
                // Why not the arguments the round began with: they would carry what a body adds
                // only one call further per round.
                let contract = self.call.contracts[id].arguments.clone();
                let function = &self.program.functions[id];
                let arguments = frame_arguments(function, self.facts, contract)?
                    .into_iter()
                    .map(|argument| self.frame_argument(&argument))
                    .collect();
                let receiver = self.frame_receiver(function);
                self.analyze_call(*id, arguments, receiver)?;
            }
            self.analyze_deferred_calls()?;
            let joined = self.open_frames();
            if joined == frames {
                return Ok(());
            }
            frames = joined;
        }
    }

    /// The arguments and result of every frame that is being settled.
    fn open_frames(&self) -> Vec<(FunctionId, Vec<ValueContract>, Option<ValueContract>)> {
        let mut frames: Vec<_> = self
            .call
            .contracts
            .iter()
            .filter(|(id, _)| !self.frame_is_fixed(**id) && !self.facts.inlined_sliced.contains(id))
            .map(|(id, contract)| (*id, contract.arguments.clone(), contract.result))
            .collect();
        frames.sort_unstable_by_key(|(id, _, _)| *id);
        frames
    }

    /// Whether bodies are analysed as their frames are emitted (`call_through_frames`).
    pub(super) fn settles_frames(&self) -> bool {
        self.call.call_analysis.settling_frames.is_some()
    }

    pub(super) fn frame_is_fixed(&self, id: FunctionId) -> bool {
        self.call
            .call_analysis
            .settling_frames
            .as_ref()
            .is_some_and(|fixed| fixed.contains(&id))
    }

    /// The result of a call in a body whose frame is being settled, from the frame of its callee,
    /// which takes the arguments. `None` where the call is expanded: the callee has no frame, or
    /// no call reached it before.
    fn call_through_frame(
        &mut self,
        identity: FunctionId,
        supplied: &[Value],
    ) -> Result<Option<Option<Value>>> {
        if !self.settles_frames()
            || self.call.calls.is_empty()
            || self.facts.inlined_sliced.contains(&identity)
        {
            return Ok(None);
        }
        let fixed = self.frame_is_fixed(identity);
        let (arguments, storage) = self.frame_call_inputs(identity, supplied);
        let Some(contract) = self.call.contracts.get_mut(&identity) else {
            return Ok(None);
        };
        if !fixed {
            contract.join_arguments(&arguments, &storage)?;
        }
        let result = contract.result;
        Ok(Some(result.map(|contract| self.stored(contract))))
    }

    /// Storage of the class and bounds the frame of a callable gives one argument.
    pub(super) fn frame_argument(&mut self, argument: &FrameArgumentPlan) -> Value {
        let mut value = self.stored(argument.value);
        value.array_density = argument.storage.density();
        value
    }

    /// New storage for a value of this contract.
    pub(super) fn stored(&mut self, contract: ValueContract) -> Value {
        let mut value = self.allocate(contract.ty);
        value.array_bounds = contract.array_bounds;
        value.array_density = contract.array_density;
        value
    }

    pub(super) fn frame_receiver(&mut self, function: &Function) -> Option<object::ObjectHandle> {
        if function.kind != CallableKind::ObjectMethod {
            return None;
        }
        function
            .object_shape
            .map(|shape| self.symbolic_ready_object(shape))
    }

    pub(super) fn argument_fact(&self, value: Value) -> proof::Fact {
        if value.ty == ValueType::UNDEFINED {
            return proof::Fact::Undefined;
        }
        if value.ty == ValueType::NULL {
            return proof::Fact::Null;
        }
        if value.ty.nullable() {
            return proof::Fact::Unknown;
        }
        value
            .payload
            .and_then(|slot| {
                self.proof.values.get(&slot).cloned().or_else(|| {
                    self.proof
                        .known_numbers
                        .get(&slot)
                        .copied()
                        .map(proof::Fact::Number)
                })
            })
            .unwrap_or(proof::Fact::Unknown)
    }

    fn without_scalar_facts(&mut self, value: Value) -> Value {
        match value.ty.payload {
            Some(PayloadKind::Scalar(_)) if !value.ty.nullable() => self.allocate(value.ty),
            _ => value,
        }
    }

    /// The input view and storage each parameter takes at the actual call
    /// boundary. A view conversion changes no physical handle: consume the
    /// same successful slot adaptation used by copy_value before joining the
    /// frame contract. No receipt means the original argument contract stays
    /// intact; the normal store fit still decides whether it can be passed.
    /// Preserve raw arguments for actual operand evaluation and body analysis.
    fn frame_call_inputs(
        &self,
        identity: FunctionId,
        supplied: &[Value],
    ) -> (Vec<ValueContract>, Vec<Option<ValueType>>) {
        self.methods[&identity]
            .parameters
            .iter()
            .zip(supplied)
            .map(|(parameter, value)| {
                let storage = match parameter.initialization {
                    ParameterInit::Default(_) => None,
                    _ => crate::nullable::parameter_storage(parameter.ty, value.ty).ok(),
                };
                let mut contract = ValueContract::from(*value);
                if let Some(expected) = storage
                    && let Ok(Some((adapted, _))) =
                        store_fit::view_adaptation(&self.program.objects, value.ty, expected)
                {
                    contract.ty = adapted;
                }
                (contract, storage)
            })
            .unzip()
    }

    pub(super) fn analyze_call(
        &mut self,
        identity: FunctionId,
        arguments: Vec<Value>,
        receiver: Option<object::ObjectHandle>,
    ) -> Result<Option<Value>> {
        let parameters = &self.methods[&identity].parameters;
        ensure!(
            arguments.len() <= parameters.len(),
            "method argument count mismatch"
        );
        let mut supplied = arguments.clone();
        for parameter in &parameters[arguments.len()..] {
            ensure!(
                !matches!(parameter.initialization, ParameterInit::Required),
                "required argument is missing"
            );
            supplied.push(Value::absent(ValueType::UNDEFINED));
        }
        if let Some(result) = self.call_through_frame(identity, &supplied)? {
            return Ok(result);
        }
        if let Some(result) = self.scalar_summary(identity, &arguments, receiver.is_some())? {
            return Ok(result);
        }
        let arguments = if self
            .call
            .call_analysis
            .expansions
            .get(&identity)
            .is_some_and(|count| *count >= EXPANSIONS_PER_FUNCTION)
        {
            arguments
                .into_iter()
                .map(|value| self.without_scalar_facts(value))
                .collect()
        } else {
            arguments
        };
        supplied[..arguments.len()].copy_from_slice(&arguments);
        let result = if self.call.calls.contains(&identity) {
            ensure!(
                self.facts.call_graph.recursive(identity),
                "unexpected recursive call graph edge"
            );
            self.call
                .call_analysis
                .deferred
                .push((identity, arguments.clone(), receiver));
            match self.methods[&identity].return_kind {
                ReturnKind::Void => None,
                ReturnKind::Value(ty) => Some(self.allocate(ty)),
            }
        } else {
            let cut = self
                .call
                .calls
                .iter()
                .any(|id| self.facts.call_graph.saves(identity, *id));
            let query = Query {
                function: identity,
                arguments: supplied
                    .iter()
                    .map(|value| ((*value).into(), self.argument_fact(*value)))
                    .collect(),
                cut,
                modules: self
                    .facts
                    .module_calls
                    .module_contracts(identity, &self.storage.modules),
                unreachable: self.mode.unreachable,
                receiver: receiver.is_some(),
            };
            let mut cached = self.call.call_analysis.completed.get(&query).cloned();
            if let Some((_, ledger)) = &cached {
                self.mode.ledger.absorb(ledger);
            }
            if cached.is_none()
                && let Some(shared) = &self.call.shared_validation
                && let Some((result, ledger)) = shared.lock().unwrap().get(&query).cloned()
            {
                self.mode.ledger.absorb(&ledger);
                self.call
                    .call_analysis
                    .completed
                    .insert(query.clone(), (result, ledger.clone()));
                cached = Some((result, ledger));
            }
            if let Some((result, _)) = cached {
                result.map(|contract| self.stored(contract))
            } else {
                let instruction_start = self.buffer.code.len();
                #[cfg(feature = "expansion-counter")]
                scalar_summaries::record_expansion();
                let shared = self.call.shared_validation.clone();
                let deferred_before = self.call.call_analysis.deferred.len();
                let ledger_before = shared
                    .is_some()
                    .then(|| std::mem::take(&mut self.mode.ledger));
                let result = self.expand_function(identity, arguments, receiver)?;
                let mut expansion_ledger = Arc::<Ledger>::default();
                if let Some(shared) = shared {
                    let unresolved = Arc::new(std::mem::take(&mut self.mode.ledger));
                    self.mode.ledger = ledger_before.unwrap_or_default();
                    self.mode.ledger.absorb(&unresolved);
                    expansion_ledger = unresolved.clone();
                    // A cut call is analysed later by the root that queued it, so an
                    // expansion that queued one has not learned everything yet.
                    if self.call.call_analysis.deferred.len() == deferred_before {
                        shared
                            .lock()
                            .unwrap()
                            .insert(query.clone(), (result.map(Into::into), unresolved));
                    } else if !query.cut {
                        // With no active caller in its component, every call it cut is to a
                        // frame of its own expansion, so another root would queue the same ones.
                        // A cut expansion's result depends on callers outside it.
                        self.call
                            .call_analysis
                            .settling
                            .push((query.clone(), result.map(Into::into)));
                    }
                }
                if self.extern_supported.is_some() {
                    for instruction in &self.buffer.code[instruction_start..] {
                        if let Instruction::Extern(signature, _) = instruction {
                            self.require_implemented(signature)?;
                        }
                    }
                }
                self.buffer.code.truncate(instruction_start);
                *self
                    .call
                    .call_analysis
                    .expansions
                    .entry(identity)
                    .or_default() += 1;
                // This cache belongs to one analysis root. All transitive call
                // contracts, invoked bodies and deferred obligations from the miss
                // remain in that root's monotone collections. Never reuse VM slots,
                // reference identities or emitted effects on a hit.
                self.call
                    .call_analysis
                    .completed
                    .insert(query, (result.map(Into::into), expansion_ledger));
                result
            }
        };
        if (!self.mode.validating || self.mode.collecting_contracts)
            && !self.frame_is_fixed(identity)
        {
            let (arguments, storage) = self.frame_call_inputs(identity, &supplied);
            if let Some(contract) = self.call.contracts.get_mut(&identity) {
                contract.join_arguments(&arguments, &storage)?;
                match (&mut contract.result, result) {
                    (Some(old), Some(new)) => old.merge(new.into())?,
                    (None, None) => {}
                    _ => bail!("inconsistent callable result contract"),
                }
            } else {
                self.call.contracts.insert(
                    identity,
                    FrameContract {
                        arguments,
                        result: result.map(Into::into),
                        storage,
                    },
                );
            }
        }
        Ok(result)
    }
}
