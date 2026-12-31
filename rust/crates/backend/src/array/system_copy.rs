use super::*;

impl Emitter<'_> {
    pub(crate) fn copy_js_array_range(
        &mut self,
        source: Value,
        source_start: integer::Int32Value,
        destination: Value,
        destination_start: integer::Int32Value,
        count: integer::Int32Value,
    ) -> Result<()> {
        let source = ArrayDescriptor::from_value(source)?;
        let destination = ArrayDescriptor::from_value(destination)?;
        let source_dynamic = self.presence_is_dynamic(source);
        let destination_dynamic = self.presence_is_dynamic(destination);
        let src = if source_dynamic {
            self.array_storage_without_presence(source)
        } else {
            self.array_storage(source)?
        };
        let dst = if destination_dynamic {
            self.array_storage_without_presence(destination)
        } else {
            self.array_storage(destination)?
        };
        // Copying absence into an existing flag-free array would invalidate the
        // layout of its aliases. Unlike a fresh copy, it cannot be widened here.
        if !(self.mode.validating
            || !(source_dynamic || src.presence.is_some())
            || dst.presence.is_some())
        {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::SystemArrayCopyOfPossiblyAbsentElements,
                format_args!(
                    "System.Array copy of possibly absent elements requires a destination with presence cells"
                ),
            ));
        };
        self.copy_backing_range(
            src.payload,
            dst.payload,
            Some(source_start),
            destination_start,
            count,
        );
        if let Some(flags) = dst.presence {
            if source_dynamic {
                let cell = self.descriptor_presence(source);
                let dense = self.label();
                let end = self.label();
                self.jump_if_null(cell.slot, dense);
                self.copy_backing_range(cell, flags, Some(source_start), destination_start, count);
                self.buffer.code.push(Instruction::Jump(end));
                self.mark(&dense);
                self.mark_existing_range(flags, destination_start, count);
                self.mark(&end);
            } else if let Some(cell) = src.presence {
                self.copy_backing_range(cell, flags, Some(source_start), destination_start, count);
            } else {
                self.mark_existing_range(flags, destination_start, count);
            }
        } else if destination_dynamic {
            self.mark_dynamic_range(destination, destination_start, count);
        }
        Ok(())
    }
}
