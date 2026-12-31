use super::*;
use crate::construction::ConstructionRefusal;
use crate::equality::Compared;

impl Emitter<'_> {
    /// Retire the local carrier facts of the actual lexical scope that reserved the
    /// storage. A delayed declaration in a transparent block can initialize storage
    /// of an enclosing scope, so the block that executes the declaration does not
    /// own its facts.
    pub(super) fn leave_local_scope(&mut self) {
        let scope = self.control.scopes.pop().expect("local scope");
        for (binding, place) in &scope {
            // A reservation that was never initialized never installed local carrier facts.
            if place.is_none() {
                continue;
            }
            self.int32_counters.remove(binding);
            self.int32_saturating.remove(binding);
            self.uint32_locals.remove(binding);
            self.int64_bigints.remove(binding);
            self.int32_shadows.remove(binding);
            self.uint32_shadows.remove(binding);
            self.loop_counters.remove(binding);
        }
    }

    pub(super) fn block(&mut self, block: &Block) -> Result<()> {
        let facts = self.facts;
        self.control.scopes.push(
            block
                .bindings
                .iter()
                .map(|binding| (binding.id, None))
                .collect(),
        );
        let mut lengths = Vec::new();
        let mut loops: Option<Arc<Loops>> = None;
        // Why the length of an array is read before the first statement that needs it and not
        // where the array is bound: a function that returns before its loop, as one whose first
        // test settles the common case does, would otherwise pay for a read it never uses.
        let mut deferred = std::mem::take(&mut self.control.deferred_lengths);
        for (index, statement) in block.statements.iter().enumerate() {
            if !deferred.is_empty()
                && (facts.index.loops_in(facts.index.stmt_span(statement.id))
                    || names_any(&facts.index, statement, &deferred))
            {
                for (_, value) in deferred.drain(..) {
                    if let Some(entry) = self.typed_array_length_entry(value)? {
                        lengths.push(entry);
                    }
                }
            }
            if self.optimize_number_inputs
                && let StmtKind::Declare(declarations) = &statement.kind
                && let [declaration] = declarations.as_slice()
                && let Some(action) = self
                    .facts
                    .byte_words()
                    .initializer(declaration.initializer.id)
            {
                if action.anchor {
                    let plan = self.facts.byte_words().plan(action.plan);
                    let raw = self.load_byte_word(plan)?;
                    self.byte_word_values.insert(plan.id, raw);
                }
                continue;
            }
            if let StmtKind::Declare(declarations) = &statement.kind
                && let [declaration] = declarations.as_slice()
                && let Some(plan) = self.int32_local_plan(declaration)
            {
                self.int32_local_declare(declaration, plan)?;
                continue;
            }
            if let StmtKind::Declare(declarations) = &statement.kind
                && let [declaration] = declarations.as_slice()
                && self.uint32_local_plan(declaration)
            {
                self.uint32_local_declare(declaration)?;
                continue;
            }
            if let StmtKind::Declare(declarations) = &statement.kind
                && let [declaration] = declarations.as_slice()
                && self.int64_local_plan(declaration)
            {
                self.int64_local_declare(declaration)?;
                continue;
            }
            self.storage.held_receiver = self.publish_held_receiver(&block.statements[index..])?;
            let declared = self.statement(statement);
            self.storage.held_receiver = None;
            declared?;
            if let StmtKind::Declare(declarations) = &statement.kind {
                // Why only a binding with a loop after it: the length is read once here, and a
                // binding that is read outside any loop would pay that read without saving any.
                // Why not in a function that can suspend: the cell would have to stay valid across
                // an await, which the frame snapshot of a suspension does not promise.
                let suspends = self.call.calls.last().is_some_and(|function| {
                    self.methods[function].is_async
                        || self.facts.suspending_functions.contains(function)
                });
                if !suspends
                    && loops
                        .get_or_insert_with(|| Arc::new(Loops::new(&facts.index, block)))
                        .loop_after(index)
                {
                    for declaration in declarations {
                        let place = self
                            .control
                            .scopes
                            .last()
                            .and_then(|scope| scope.get(&declaration.binding.id))
                            .cloned()
                            .flatten();
                        if let Some(place) = place
                            && typed_array::present_typed_array(place.value)
                            && !self.facts.assigned_locals.contains(&declaration.binding.id)
                        {
                            deferred.push((declaration.binding.id, place.value));
                        }
                    }
                }
            }
        }
        for (slot, previous) in lengths.into_iter().rev() {
            match previous {
                Some(previous) => self.typed_array_lengths.insert(slot, previous),
                None => self.typed_array_lengths.remove(&slot),
            };
        }
        self.leave_local_scope();
        Ok(())
    }
    pub(super) fn declare(&mut self, declarations: &[Declaration]) -> Result<()> {
        for declaration in declarations {
            let facts = self.facts;
            if self.optimize_number_inputs
                && let Some(action) = facts.byte_words().initializer(declaration.initializer.id)
            {
                if action.anchor {
                    let plan = facts.byte_words().plan(action.plan);
                    let raw = self.load_byte_word(plan)?;
                    self.byte_word_values.insert(plan.id, raw);
                }
                continue;
            }
            let binding = &declaration.binding;
            let number_as = if !binding.mutable
                && binding.declared == ValueType::plain(ScalarKind::Number)
                && matches!(declaration.initializer.kind, ExprKind::Conditional { .. })
                && self.int32_exact(&declaration.initializer)
            {
                NumberAs::Int32
            } else {
                NumberAs::Natural
            };
            let initial = self.expression_as(&declaration.initializer, false, number_as);
            let initial =
                initial.with_context(|| format!("initializer for {}", declaration.binding.name))?;
            let ty = binding.declared;
            // Why a null that is not stored: a lowering declares the temporary of an expression
            // before the statement that assigns it, and every read follows that assignment, so the
            // local holds a value of its declared type whenever it is read.
            let placeholder = match declaration.initializer.kind {
                ExprKind::Literal(Literal::Null) => binding.generated && !ty.nullable(),
                ExprKind::Literal(Literal::Unset(_)) => true,
                _ => false,
            };
            store_fit::require_local_initializer(initial.ty, ty)?;
            if let Some(PayloadKind::Object(shape)) = ty.payload {
                anyhow::ensure!(
                    self.objects.shapes.contains_key(&shape),
                    "local object requires a Ready shape"
                );
            }
            let single = store_fit::local_single_storage(initial.ty, ty, binding.mutable)?;
            let storage_type = if single {
                ensure!(
                    matches!(
                        ty.payload,
                        Some(PayloadKind::Scalar(ScalarKind::Number | ScalarKind::Single))
                    ) && !ty.nullable()
                        && matches!(
                            initial.ty.payload,
                            Some(PayloadKind::Scalar(
                                ScalarKind::Number | ScalarKind::Single | ScalarKind::UdonInt
                            ))
                        )
                        && !initial.ty.nullable(),
                    "Single local requires an actual numeric value"
                );
                // A TS assertion/annotation does not perform a runtime cast.
                // Retain an actual Int32 carrier just as we retain Double here.
                initial.ty
            } else {
                if nullable::object_layouts_differ(initial.ty, ty) {
                    return Err(crate::refusals::width_subtyping(
                        crate::refusals::RuleId::WidthSubtyping,
                        initial.ty,
                        ty,
                    ));
                }
                if placeholder {
                    ty
                } else {
                    // Storage fitting chooses a representation for the existing value;
                    // the actual copy below applies that same scalar plan once.
                    ty.join(store_fit::scalar_escape_type(
                        initial.ty,
                        store_fit::ScalarStorage::Slot(ty),
                    ))?
                }
            };
            // An unconsumed conditional or native result is already private storage of the right
            // type, so the declaration can adopt it instead of copying it.
            // A `const`, or a `let` nothing writes again, that names a Vector3 heap constant for the first time is the constant itself
            // (never written, and known to folding): copying it into a cell would hide its value
            // from later folds. A second name copies, as assignment of a value type does.
            let constant = (!binding.mutable || !self.facts.assigned_locals.contains(&binding.id))
                && initial.payload.is_some_and(|slot| {
                    self.slots.known_vectors.contains_key(&slot)
                        && !self.slots.named_vector_constants.contains(&slot)
                });
            let adopted = initial.tag.is_none()
                && initial.ty == storage_type
                && (constant
                    || initial
                        .payload
                        .is_some_and(|slot| self.slots.fresh_results.remove(&slot)));
            if adopted && constant {
                self.slots.named_vector_constants.extend(initial.payload);
            }
            let mut storage = if adopted {
                initial
            } else {
                self.allocate(storage_type)
            };
            storage.array_density = initial.array_density;
            if !binding.mutable {
                storage.array_bounds = initial.array_bounds;
            }
            if !adopted && !placeholder {
                self.copy_value(initial, storage)?;
                if !binding.mutable || !self.facts.assigned_locals.contains(&binding.id) {
                    self.private_enum_copy(initial, storage);
                    self.record_known_box(storage, initial);
                }
            }
            // Why the slot of an adopted initial value is marked only for a local that is never
            // assigned: the slot is not the local's own, and a later write would leave it marked.
            if let Some(slot) = storage.payload
                && matches!(storage.ty.payload, Some(PayloadKind::Mixed(kinds)) if kinds.contains(ScalarKind::Number))
                && (!adopted || !self.facts.assigned_locals.contains(&binding.id))
                && self.facts.joined_number_arms().contains(&binding.id)
            {
                self.slots.joined_number_arms.insert(slot);
            }
            // The declarative certificate is not enough: this actual emission must have
            // initialized both cells with a present Double. Keep the stored tag and narrow
            // only subsequent reads whose live place still names this exact pair.
            let number = ValueType::plain(ScalarKind::Number);
            if !binding.mutable
                && !placeholder
                && storage.ty
                    == (ValueType {
                        undefined: true,
                        ..number
                    })
                && initial.ty == number
                && let (Some(payload), Some(tag)) = (storage.payload, storage.tag)
                && self
                    .facts
                    .expr_types()
                    .saved_index_initializer(binding.id, declaration.initializer.id)
            {
                self.slots
                    .saved_index_slots
                    .insert((payload, tag), (binding.id, declaration.initializer.id));
            }
            self.slots.declared_local_slots.extend(storage.payload);
            self.slots.declared_local_slots.extend(storage.tag);
            if self.facts.owned_lengths.contains(&binding.id)
                && let Some(owner) = storage.payload
                && matches!(storage.ty.payload, Some(PayloadKind::Array(_)))
            {
                self.own_array_length(owner);
            }
            self.int32_shadow(binding, initial, Some(&declaration.initializer))?;
            if initial.ty == ValueType::plain(ScalarKind::Number)
                && !self.int32_shadows.contains_key(&binding.id)
                && !self.uint32_shadows.contains_key(&binding.id)
            {
                self.census("none", "local", "Double");
            }
            let known_number =
                if !binding.mutable && initial.ty == ValueType::plain(ScalarKind::Number) {
                    initial
                        .payload
                        .and_then(|slot| self.proof.known_numbers.get(&slot).copied())
                } else {
                    None
                };
            let scope = self.control.reserving_scope(binding.id);
            ensure!(
                scope.contains_key(&binding.id),
                "declaration requires reserved lexical binding"
            );
            scope.insert(
                binding.id,
                Some(StoragePlace {
                    value: storage,
                    // Nothing writes an adopted constant, so reading it need not snapshot it.
                    mutable: binding.mutable && !(adopted && constant),
                    stable_reference: false,
                    known_number,
                }),
            );
        }
        Ok(())
    }
    pub(super) fn statement(&mut self, statement: &Stmt) -> Result<()> {
        self.slots.views.clear();
        self.mode.byte_element = None;
        // Why the outer record is restored below: an inlined callee is emitted as nested statements
        // while the outer expression is still being evaluated and its operands stay valid.
        let outer_byte_copy = std::mem::take(&mut self.mode.byte_copy);
        let previous = self.mode.unreachable;
        self.mode.unreachable |= self.facts.integer_ranges.unreachable(statement.id)
            || self
                .proof
                .frames
                .last()
                .is_some_and(|frame| frame.unreachable_stmts.contains(&statement.id));
        let outer_site = self
            .mode
            .source_site
            .replace(hir::flow::Site::Stmt(statement.id));
        self.enter_statement(statement.id);
        let start = self.buffer.code.len();
        let claim_depth = self.claim_depth();
        let result = self
            .statement_inner(statement)
            .map_err(|error| typeudon_hir::in_construct(error, "statement", statement.origin));
        self.leave_statement(statement.id);
        self.mode.source_site = outer_site;
        self.claim_statement(claim_depth);
        self.attribute_externs(start, statement.origin);
        self.mode.unreachable = previous;
        self.mode.byte_copy = outer_byte_copy;
        result
    }
    fn statement_inner(&mut self, statement: &Stmt) -> Result<()> {
        // Why a statement after a `return`, `throw`, `break` or `continue` of a constructor is not
        // emitted: no path reaches it, and its readiness-sensitive operations (publishing the
        // object) assert the state of a path that exists.
        if self
            .storage
            .readiness
            .as_ref()
            .is_some_and(|state| !state.live)
        {
            return Ok(());
        }
        match &statement.kind {
            StmtKind::Block(block) => self.block(block)?,
            StmtKind::Declare(declarations) => self.declare(declarations)?,
            StmtKind::Try {
                body,
                catch,
                finalizer,
                catch_binding,
            } => {
                self.try_statement(body, catch.as_ref(), *catch_binding, finalizer.as_ref())?;
            }
            StmtKind::Throw(value) => {
                self.throw_statement(value)?;
            }
            StmtKind::Empty => {}
            StmtKind::Eval(expr) => self.discard_expression(expr)?,
            StmtKind::Return(expression) => {
                self.return_statement(expression.as_ref())?;
            }
            StmtKind::If { test, yes, no } => {
                self.if_statement(test, yes, no.as_deref())?;
            }
            StmtKind::While { test, body } => {
                let head = self.label();
                let run = self.label();
                let end = self.label();
                self.mark(&head);
                self.condition(test, &run, &end)?;
                self.mark(&run);
                self.loop_body(body, &end, &head)?;
                self.buffer.code.push(Instruction::Jump(head));
                self.mark(&end);
            }
            StmtKind::DoWhile { body, test } => {
                let head = self.label();
                let check = self.label();
                let end = self.label();
                self.mark(&head);
                self.loop_body(body, &end, &check)?;
                self.mark(&check);
                if !self.constructor_path_dead() {
                    self.condition(test, &head, &end)?;
                }
                self.mark(&end);
            }
            StmtKind::For {
                init,
                test,
                update,
                body,
            } => {
                self.for_loop(init.as_ref(), test.as_ref(), update.as_ref(), body)?;
            }
            StmtKind::ForOf {
                binding,
                iterable,
                body,
            } => self.for_of(binding, iterable, body)?,
            StmtKind::Switch {
                discriminant,
                cases,
            } => self.switch(discriminant, cases)?,
            StmtKind::Break => {
                let end = match self.control.breakables.last() {
                    Some(Breakable::Loop { end, .. } | Breakable::Switch { end }) => *end,
                    None => bail!("break outside loop or switch"),
                };
                self.complete(end, None)?;
            }
            StmtKind::Continue => {
                let next = self
                    .control
                    .breakables
                    .iter()
                    .rev()
                    .find_map(|target| match target {
                        Breakable::Loop { next, .. } => Some(*next),
                        _ => None,
                    })
                    .ok_or_else(|| anyhow::anyhow!("continue outside loop"))?;
                self.complete(next, None)?;
            }
        }
        Ok(())
    }
    fn throw_statement(&mut self, value: &Expr) -> Result<()> {
        if let ExprKind::Caught(binding) = value.kind {
            let packet = self
                .catch_binding_packet(binding)
                .ok_or_else(|| anyhow::anyhow!("catch packet is not in scope"))?;
            self.copy(packet.0, self.control.pending_exception.0);
        } else if let ExprKind::Local(binding) = value.kind
            && let Some(packet) = self.control.promise_rethrows.get(&binding).copied()
        {
            self.copy(packet, self.control.pending_exception.0);
        } else if let ExprKind::Call {
            target: CallTarget::Host(HostCall::PromiseCellReason),
            receiver: Some(cell),
            ..
        } = &value.kind
        {
            self.load_cell_reason(cell)?;
        } else {
            let value = if let ExprKind::Call {
                target,
                receiver,
                arguments,
            } = &value.kind
            {
                self.call_site(value.id, false);
                self.call(*target, receiver.as_deref(), arguments)?
                    .unwrap_or_else(|| Value::absent(ValueType::UNDEFINED))
            } else {
                self.expression(value)?
            };
            self.capture_exception(value)?;
        }
        self.raise()?;
        if let Some(readiness) = &mut self.storage.readiness {
            // An abrupt path contributes no incomplete state to the
            // normal constructor exit or branch join.
            readiness.live = false;
        }
        Ok(())
    }
    fn return_statement(&mut self, expression: Option<&Expr>) -> Result<()> {
        // The array leaves with its length in the descriptor, which is what the caller reads.
        if let Some(Expr {
            kind: ExprKind::Local(binding),
            ..
        }) = expression
            && self.facts.owned_lengths.contains(binding)
            && let Some(array) = self.lookup(*binding)?.value.payload
        {
            self.publish_array_length(array);
        }
        self.return_value(expression)
    }
    fn return_value(&mut self, expression: Option<&Expr>) -> Result<()> {
        if let Some(end) = self.control.promise_return {
            if let Some(expression) = expression {
                let value = if let ExprKind::Call {
                    target,
                    receiver,
                    arguments,
                } = &expression.kind
                {
                    self.call_site(expression.id, false);
                    self.call(*target, receiver.as_deref(), arguments)?
                } else {
                    Some(self.expression(expression)?)
                };
                if let Some(value) = value
                    && !typeudon_hir_passes::lift_promise_handlers::handler_result_fits(value.ty)
                {
                    return Err(
                        crate::refusals::RuleId::PromiseHandlerReturnRequiresPrimitive.error(),
                    );
                }
            }
            // No walk encloses a handler (a loop that reaches one is refused), so every open walk
            // is the handler's own.
            let left = self.control.map_walks.clone();
            self.close_map_walks(&left);
            self.buffer.code.push(Instruction::Jump(end));
            return Ok(());
        }
        if let Some(readiness) = &mut self.storage.readiness {
            readiness.complete()?;
            readiness.live = false;
        }
        let frame = self
            .call
            .returns
            .last()
            .ok_or_else(|| anyhow::anyhow!("return outside callable"))?;
        let end = frame.end;
        let output = frame.result;
        let mut returned = None;
        match (expression, output) {
            (Some(expression), Some(output)) => {
                let suspending = self
                    .call
                    .calls
                    .last()
                    .is_some_and(|id| self.facts.suspending_functions.contains(id));
                let value = if let ExprKind::Await(argument) = &expression.kind
                    && !suspending
                {
                    self.tail_await_value(argument)?
                } else {
                    // A returned conditional that is an exact Int32 merges in an Int32
                    // cell, which `return_int32_view` then hands to the caller as the
                    // source of the Double, instead of a Double the caller converts back.
                    // Why only in an inlined body: nobody reads the result of an entry, and
                    // its Double constants need no conversion.
                    let number_as = if matches!(expression.kind, ExprKind::Conditional { .. })
                        && output.ty == ValueType::plain(ScalarKind::Number)
                        && self.optimize_number_inputs
                        && self.call.expansion.active()
                        && self.int32_exact(expression)
                    {
                        NumberAs::Int32
                    } else {
                        NumberAs::Natural
                    };
                    self.expression_as(expression, true, number_as)?
                };
                self.refuse_adopted_return(value)?;
                returned = Some(value);
                self.return_int32_view(value);
                if matches!(
                    output.ty.payload,
                    Some(
                        PayloadKind::Array(_)
                            | PayloadKind::TypedArray(_)
                            | PayloadKind::NativeArray(_)
                    )
                ) {
                    let value = if self.control.finalizers.is_empty() {
                        value
                    } else {
                        // A finalizer can mutate the returned reference after
                        // the return expression's bounds were established.
                        Value {
                            array_bounds: ArrayBounds::UNKNOWN,
                            array_density: ArrayDensity::Unknown,
                            ..value
                        }
                    };
                    // Why `return null` is skipped: it returns no array, so its unrecorded
                    // density and bounds would erase what the arrays returned elsewhere prove.
                    if value.ty.payload.is_some() {
                        let frame = self.call.returns.last_mut().unwrap();
                        frame.array_density = Some(
                            frame
                                .array_density
                                .map_or(value.array_density, |old| old.join(value.array_density)),
                        );
                        frame.array_bounds = Some(match frame.array_bounds {
                            None => value.array_bounds,
                            Some(old) => old.join(value.array_bounds),
                        });
                    }
                }
            }
            (None, Some(output)) if output.ty.accepts(ValueType::UNDEFINED) => {
                returned = Some(Value::absent(ValueType::UNDEFINED));
                self.call.returns.last_mut().unwrap().int32 = ReturnInt32::Lost;
            }
            (Some(expression), None) => {
                // A void body can return an expression that actually has no value. Evaluate it
                // once, including any suspension or abrupt completion, before leaving the body;
                // a value of another type still cannot be returned through a missing slot.
                let value = if let ExprKind::Call {
                    target,
                    receiver,
                    arguments,
                } = &expression.kind
                {
                    self.call_site(expression.id, false);
                    self.call(*target, receiver.as_deref(), arguments)?
                        .unwrap_or_else(|| Value::absent(ValueType::UNDEFINED))
                } else {
                    self.expression_as(expression, true, NumberAs::Natural)?
                };
                self.refuse_adopted_return(value)?;
                if value.ty != ValueType::UNDEFINED {
                    return Err(
                        ConstructionRefusal::ReturnValueDoesNotMatchCallableReturnType.error(),
                    );
                }
            }
            (None, None) => {}
            _ => {
                return Err(ConstructionRefusal::ReturnValueDoesNotMatchCallableReturnType.error());
            }
        }
        self.complete(
            Destination {
                label: end,
                depth: 0,
                packet_depth: 0,
                walks: 0,
                exception: false,
            },
            returned,
        )?;
        Ok(())
    }
    /// The Promise of an async function adopts the state of a Promise that it returns, which a
    /// cell copied into the result, or dropped where there is none, would not do.
    fn refuse_adopted_return(&self, value: Value) -> Result<()> {
        if value.ty.payload == Some(PayloadKind::Builtin(BuiltinKind::Promise))
            && self
                .call
                .calls
                .last()
                .is_some_and(|id| self.methods[id].is_async)
        {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::AnAsyncFunctionReturnsAPromiseOnly,
                format_args!(
                    "an async function returns a Promise only as `return Promise.reject(reason)` or `return Promise.resolve(value)`: adopting another Promise is not supported yet"
                ),
            ));
        }
        Ok(())
    }
    fn if_statement(&mut self, test: &Expr, yes: &Stmt, no: Option<&Stmt>) -> Result<()> {
        if self.view_if_search(test, yes, no)? {
            return Ok(());
        }
        let yes_label = self.label();
        let no_label = self.label();
        let end = self.label();
        if let Some(taken) = self.emit_condition(test, &yes_label, &no_label)? {
            self.mark(if taken { &yes_label } else { &no_label });
            let branch = if taken { Some(yes) } else { no };
            if let Some(branch) = branch {
                self.statement(branch)?;
            }
            return Ok(());
        }
        self.mark(&yes_label);
        self.statement(yes)?;
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&no_label);
        if let Some(no) = no {
            self.statement(no)?;
        }
        self.mark(&end);
        Ok(())
    }
    pub(super) fn loop_body(&mut self, body: &Stmt, end: &LabelId, next: &LabelId) -> Result<()> {
        self.control.breakables.push(Breakable::Loop {
            end: self.destination(*end),
            next: self.destination(*next),
        });
        let result = self.statement(body);
        self.control.breakables.pop();
        result
    }
    /// Whether the constructor path being emitted cannot be reached, as where every path of a loop
    /// body left by `break`, so the test or update that follows it runs on no path.
    fn constructor_path_dead(&self) -> bool {
        self.storage
            .readiness
            .as_ref()
            .is_some_and(|state| !state.live)
    }
    fn for_loop<'a>(
        &mut self,
        init: Option<&'a ForInit>,
        test: Option<&'a Expr>,
        update: Option<&'a Expr>,
        body: &'a Stmt,
    ) -> Result<()> {
        if let Some(plan) = self.int32_counter_plan(init) {
            self.census("int32_counter_plan", "counter", "Int32");
            return self.int32_counter_loop(plan, test.expect("planned loops have a test"), body);
        }
        let mut scope = Scope::default();
        if let Some(ForInit::Declarations(declarations)) = init {
            for declaration in declarations {
                scope.insert(declaration.binding.id, None);
            }
        }
        self.control.scopes.push(scope);
        if let Some(init) = init {
            match init {
                ForInit::Declarations(ds) => {
                    if let [declaration] = ds.as_slice()
                        && let Some(plan) = self.int32_local_plan(declaration)
                    {
                        self.int32_local_declare(declaration, plan)?;
                    } else if let [declaration] = ds.as_slice()
                        && self.uint32_local_plan(declaration)
                    {
                        self.uint32_local_declare(declaration)?;
                    } else {
                        self.declare(ds)?;
                    }
                }
                ForInit::Expression(expr) => {
                    self.expression(expr)?;
                }
            }
        }
        let head = self.label();
        let run = self.label();
        let next = self.label();
        let end = self.label();
        self.for_loop_iterations(test, update, body, end, [head, run, next])?;
        self.mark(&end);
        self.leave_local_scope();
        Ok(())
    }
    pub(super) fn for_loop_iterations(
        &mut self,
        test: Option<&Expr>,
        update: Option<&Expr>,
        body: &Stmt,
        end: LabelId,
        labels: [LabelId; 3],
    ) -> Result<()> {
        let [head, run, next] = labels;
        self.mark(&head);
        if let Some(test) = test {
            self.condition(test, &run, &end)?;
        } else {
            self.buffer.code.push(Instruction::Jump(run));
        }
        self.mark(&run);
        self.loop_body(body, &end, &next)?;
        self.mark(&next);
        if let Some(update) = update
            && !self.constructor_path_dead()
        {
            self.expression(update)?;
        }
        self.buffer.code.push(Instruction::Jump(head));
        Ok(())
    }
    fn switch(&mut self, discriminant: &Expr, cases: &[SwitchCase]) -> Result<()> {
        let tests: Vec<&Expr> = cases.iter().filter_map(|case| case.test.as_ref()).collect();
        let compared = self.hold_compared(BinaryOperator::StrictEquality, discriminant, &tests)?;
        let value = compared.value();
        let labels: Vec<_> = cases.iter().map(|_| self.label()).collect();
        let end = self.label();
        // A default clause before the last case must still be reached only after every
        // test has failed, so its tests cannot sit between the bodies.
        let table = self.plan_switch_table(discriminant, value, cases);
        let interleaved = table.is_none()
            && cases
                .iter()
                .position(|case| case.test.is_none())
                .is_none_or(|index| index + 1 == cases.len());
        let mut default = end;
        if let (Some(table), Some(value)) = (&table, value) {
            if let Some(index) = cases.iter().position(|case| case.test.is_none()) {
                default = labels[index];
            }
            self.emit_switch_dispatch(table, value, &labels, default)?;
        } else if !interleaved {
            for (case, label) in cases.iter().zip(&labels) {
                if let Some(test) = &case.test {
                    let next = self.label();
                    self.switch_test(&compared, test, &next)?;
                    self.buffer.code.push(Instruction::Jump(*label));
                    self.mark(&next);
                } else {
                    default = *label;
                }
            }
            self.buffer.code.push(Instruction::Jump(default));
        }
        self.control.scopes.push(Scope::default());
        self.control.breakables.push(Breakable::Switch {
            end: self.destination(end),
        });
        for (index, (case, label)) in cases.iter().zip(&labels).enumerate() {
            let mut skipped = None;
            if interleaved && let Some(test) = &case.test {
                let next = self.label();
                self.restore_compared(&compared);
                self.switch_test(&compared, test, &next)?;
                skipped = Some(next);
            }
            self.mark(label);
            for statement in &case.body {
                self.statement(statement)?;
            }
            if let Some(next) = skipped {
                if cases
                    .get(index + 1)
                    .is_some_and(|following| following.test.is_some())
                {
                    self.buffer.code.push(Instruction::Jump(labels[index + 1]));
                }
                self.mark(&next);
            }
        }
        self.control.breakables.pop();
        self.control.scopes.pop();
        self.mark(&end);
        Ok(())
    }
    fn switch_test(&mut self, compared: &Compared, test: &Expr, body: &LabelId) -> Result<()> {
        let equal = self.compare_held(compared, test, None)?;
        self.push(equal.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(*body));
        Ok(())
    }
    /// Records, for the call whose body is being expanded, that this `return` hands back an exact
    /// view of an Int32 cell, copying the cell to the one all returns share. Why: the Double the
    /// call returns is then a view of that cell, so a comparison or an index in the caller stays
    /// Int32 instead of converting the Double again.
    fn return_int32_view(&mut self, value: Value) {
        let source = value
            .plain()
            .ok()
            .filter(|number| number.kind == ScalarKind::Number)
            .and_then(|number| {
                self.int32_source(number)
                    .or_else(|| self.int32_literal_source(number))
            });
        let frame = self.call.returns.last().unwrap();
        let (Some(source), Some(output)) = (source, frame.result) else {
            self.call.returns.last_mut().unwrap().int32 = ReturnInt32::Lost;
            return;
        };
        if output.ty != ValueType::plain(ScalarKind::Number) {
            self.call.returns.last_mut().unwrap().int32 = ReturnInt32::Lost;
            return;
        }
        let cell = match frame.int32 {
            ReturnInt32::Lost => return,
            ReturnInt32::Cell(cell) => cell,
            ReturnInt32::Unseen => self.int32_temporary().0,
        };
        self.copy(source.slot, cell);
        self.call.returns.last_mut().unwrap().int32 = ReturnInt32::Cell(cell);
    }
    /// A Boolean emitted for a strict typeof test, if its value was established by evaluation.
    /// Do not substitute declared TypeScript types or an unevaluated operand for this witness.
    pub(super) fn evaluated_typeof_test(&self, test: &Expr, value: Value) -> Option<bool> {
        let ExprKind::Binary {
            operator,
            left,
            right,
        } = &test.kind
        else {
            return None;
        };
        if !matches!(
            operator,
            BinaryOperator::StrictEquality | BinaryOperator::StrictInequality
        ) {
            return None;
        }
        typeof_operand_and_text(left, right)?;
        match self.slot_constant(value.plain_scalar()?.slot) {
            Some(crate::fold::Const::Bool(taken)) => Some(taken),
            _ => None,
        }
    }

    pub(super) fn condition(
        &mut self,
        expression: &Expr,
        yes: &LabelId,
        no: &LabelId,
    ) -> Result<()> {
        self.emit_condition(expression, yes, no).map(|_| ())
    }

    /// Emit the test. A known outcome constrains the edges on normal completion only;
    /// the code that evaluated the test (including throws) has already been emitted.
    fn emit_condition(
        &mut self,
        expression: &Expr,
        yes: &LabelId,
        no: &LabelId,
    ) -> Result<Option<bool>> {
        if self.optimize_number_inputs
            && let ExprKind::Literal(Literal::Boolean(value)) = expression.kind
        {
            self.buffer
                .code
                .push(Instruction::Jump(if value { *yes } else { *no }));
            return Ok(None);
        }
        match &expression.kind {
            ExprKind::Unary {
                operator: UnaryOperator::LogicalNot,
                argument,
            } => {
                return self
                    .emit_condition(argument, no, yes)
                    .map(|known| known.map(|taken| !taken));
            }
            ExprKind::Logical {
                operator,
                left,
                right,
            } if *operator != LogicalOperator::Coalesce => {
                let next = self.label();
                let known_left = match operator {
                    LogicalOperator::And => self.emit_condition(left, &next, no)?,
                    LogicalOperator::Or => self.emit_condition(left, yes, &next)?,
                    _ => unreachable!(),
                };
                // The right operand is reached when the left is true (`&&`) or false (`||`).
                let value = *operator == LogicalOperator::And;
                if known_left == Some(!value) {
                    return Ok(known_left);
                }
                self.mark(&next);
                let known_right = self.emit_condition(right, yes, no)?;
                // A dynamic left retains the bypass edge. RHS observations do not
                // establish effects for that edge, even when both edges happen to have
                // the same Boolean outcome.
                return Ok(if known_left == Some(value) {
                    known_right
                } else {
                    None
                });
            }
            _ => {}
        }
        let value = self.expression(expression)?;
        if let Some(taken) = self.evaluated_typeof_test(expression, value) {
            self.buffer
                .code
                .push(Instruction::Jump(if taken { *yes } else { *no }));
            return Ok(Some(taken));
        }
        if let Some(decided) = self.decided_comparisons.get(&expression.id).copied()
            && let Some(crate::fold::Const::Bool(taken)) = self.slot_constant(value.slot())
        {
            self.buffer
                .code
                .push(Instruction::Jump(if taken { *yes } else { *no }));
            return Ok(match decided {
                // Why the arm that cannot run is not lowered: a recursive callee whose argument is
                // a known number is lowered once per distinct argument, and the arm that recurses
                // past its own guard (`if (n > 0) f(n - 1)` at `n` of 0) would otherwise be lowered
                // for every value below it, including ones the program refuses (a negative Array
                // length).
                DecidedBy::Values => Some(taken),
                // Why `None`: the untaken arm still has to be walked for admission refusals; the
                // unconditional jump leaves it unreachable for the late pass to drop.
                DecidedBy::Ranges => None,
            });
        }
        let value = self.truthiness(value)?;
        self.push(value.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(*no));
        self.buffer.code.push(Instruction::Jump(*yes));
        Ok(None)
    }
}

/// The runtime operand of a typeof and the text it is compared with, in either order.
fn typeof_operand_and_text<'e>(left: &'e Expr, right: &'e Expr) -> Option<(&'e Expr, &'e str)> {
    let (operand, text) = match (&left.kind, &right.kind) {
        (ExprKind::Unary { .. }, ExprKind::Literal(Literal::String(text))) => (left, text),
        (ExprKind::Literal(Literal::String(text)), ExprKind::Unary { .. }) => (right, text),
        _ => return None,
    };
    let ExprKind::Unary {
        operator: UnaryOperator::Typeof,
        argument,
    } = &operand.kind
    else {
        return None;
    };
    Some((argument, text))
}

/// What the rest of a block holds, from the spans of the index, so that it is answered without a
/// walk of the rest of the block for each declaration.
pub(super) struct Loops {
    /// The last statement that is or contains a loop.
    last_loop: Option<usize>,
}

impl Loops {
    fn new(index: &typeudon_hir::flow::Index<'_>, block: &Block) -> Self {
        Self {
            last_loop: block
                .statements
                .iter()
                .rposition(|stmt| index.loops_in(index.stmt_span(stmt.id))),
        }
    }

    /// Whether a statement after the one at `index` is or contains a loop.
    fn loop_after(&self, index: usize) -> bool {
        self.last_loop.is_some_and(|last| last > index)
    }
}

/// Whether a statement reads or writes one of the locals.
fn names_any(
    index: &typeudon_hir::flow::Index<'_>,
    statement: &Stmt,
    locals: &[(BindingId, Value)],
) -> bool {
    let span = index.stmt_span(statement.id);
    locals
        .iter()
        .any(|(local, _)| index.mentioned_in(*local, span))
}
