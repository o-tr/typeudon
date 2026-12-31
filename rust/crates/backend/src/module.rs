use super::*;

/// What is left of a module that threw while it loaded.
#[derive(Clone, Copy)]
pub(super) struct ModuleFailure {
    flag: SlotId,
    /// The thrown value. Why apart from the pending exception: a later event overwrites that.
    packet: SlotId,
}

impl Emitter<'_> {
    pub(super) fn initialize_modules(&mut self, declarations: &[Declaration]) -> Result<()> {
        let previous = std::mem::replace(&mut self.mode.initializing_storage, true);
        let result = self.initialize_modules_storage(declarations);
        self.mode.initializing_storage = previous;
        result
    }
    fn initialize_modules_storage(&mut self, declarations: &[Declaration]) -> Result<()> {
        if declarations.is_empty() {
            return Ok(());
        }
        let initialized = self.literal(ScalarKind::Boolean, "false".into());
        let initialize = self.label();
        let end = self.label();
        self.push(initialized.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(initialize));
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&initialize);
        for declaration in declarations {
            Arc::make_mut(&mut self.storage.modules).insert(declaration.binding.id, None);
        }
        // An exception nothing catches here means the module did not load, so it cannot be left
        // to the handler of the entry that happens to be running.
        let failed = declarations
            .iter()
            .any(|declaration| self.facts.exceptions.expression(&declaration.initializer))
            .then(|| self.label());
        let outer = failed.map(|failed| {
            let destination = self.destination(failed);
            self.control.exception_exit.replace(destination)
        });
        for declaration in declarations {
            let initial = self.expression(&declaration.initializer)?;
            // Each global owns its payload/tag cells. Copying another binding's
            // initial value must not alias the mutable binding's storage itself.
            let mut storage = self.allocate(declaration.binding.declared);
            if matches!(
                storage.ty.payload,
                Some(PayloadKind::Array(
                    ArrayElementKind::Scalar(_)
                        | ArrayElementKind::Int32Number
                        | ArrayElementKind::Int64BigInt
                        | ArrayElementKind::NullHoles(_)
                        | ArrayElementKind::SparseNullableScalar(_)
                        | ArrayElementKind::NullableScalar(_)
                ))
            ) {
                storage.array_density =
                    if self.facts.array_layout.dense_module(declaration.binding.id) {
                        ArrayDensity::Dense
                    } else {
                        ArrayDensity::Sparse
                    };
            }
            if !declaration.binding.mutable
                && !self.program.arrays_may_shrink
                && self
                    .facts
                    .array_mutation
                    .stable_binding(declaration.binding.id)
                && matches!(storage.ty.payload, Some(PayloadKind::Array(_)))
            {
                // Const fixes the descriptor identity, not its elements. Alias
                // writes may erase presence even when the length cannot shrink.
                // These facts must hold during initialization and later outlined
                // calls, not only when this declaration first receives its value.
                storage.array_bounds = if self
                    .facts
                    .array_mutation
                    .presence_preserved(declaration.initializer.id)
                {
                    initial.array_bounds
                } else {
                    ArrayBounds::length(initial.array_bounds.minimum_len())
                };
            }
            self.copy_value(initial, storage)?;
            self.hold_module_in_int32(declaration, storage);
            if self.facts.shadow_modules.contains(&declaration.binding.id)
                && let Some(owner) = storage.payload
                && let Some(PayloadKind::Array(element)) = storage.ty.payload
            {
                self.shadow_descriptor(owner, element, storage.array_density);
            }
            let known_number = (!declaration.binding.mutable)
                .then(|| {
                    initial
                        .payload
                        .and_then(|slot| self.proof.known_numbers.get(&slot).copied())
                })
                .flatten();
            Arc::make_mut(&mut self.storage.modules).insert(
                declaration.binding.id,
                Some(StoragePlace {
                    value: storage,
                    mutable: declaration.binding.mutable,
                    stable_reference: false,
                    known_number,
                }),
            );
        }
        let yes = self.literal(ScalarKind::Boolean, "true".into());
        self.copy(yes.slot, initialized.slot);
        self.module_checkpoint();
        if let (Some(failed), Some(outer)) = (failed, outer) {
            self.control.exception_exit = outer;
            self.buffer.code.push(Instruction::Jump(end));
            self.mark(&failed);
            let thrown = self.control.pending_exception.0;
            self.report_uncaught(thrown, "static initialization")?;
            let failure = ModuleFailure {
                flag: self.literal(ScalarKind::Boolean, "false".into()).slot,
                packet: self.object_slot(),
            };
            self.copy(thrown, failure.packet);
            self.copy(yes.slot, failure.flag);
            self.copy(yes.slot, initialized.slot);
            self.module_failure = Some(failure);
        }
        self.mark(&end);
        Ok(())
    }

    /// Branches over what only a loaded module may run, and answers where to mark its end.
    pub(super) fn skip_unless_loaded(&mut self) -> Option<LabelId> {
        let failure = self.module_failure?;
        let loaded = self.label();
        let end = self.label();
        self.push(failure.flag);
        self.buffer.code.push(Instruction::JumpIfFalse(loaded));
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&loaded);
        Some(end)
    }

    /// The body of an entry of a module that did not load does not run. A typed caller gets the
    /// error the module threw, as each importer of a failed module does; a host event was
    /// reported when the module failed, and does nothing.
    pub(super) fn enter_loaded_module(&mut self, typed_caller: bool) -> Result<Option<LabelId>> {
        let Some(failure) = self.module_failure else {
            return Ok(None);
        };
        if !typed_caller {
            return Ok(self.skip_unless_loaded());
        }
        let loaded = self.label();
        self.push(failure.flag);
        self.buffer.code.push(Instruction::JumpIfFalse(loaded));
        self.copy(failure.packet, self.control.pending_exception.0);
        self.raise()?;
        self.mark(&loaded);
        Ok(None)
    }

    /// Module storage and then field storage, which a module that did not load has no use for.
    pub(super) fn initialize_program_storage(&mut self, modules: &[Declaration]) -> Result<()> {
        self.initialize_modules(modules)?;
        let skipped = self.skip_unless_loaded();
        self.initialize_persistent_objects()?;
        if let Some(skipped) = skipped {
            self.mark(&skipped);
        }
        Ok(())
    }
}
