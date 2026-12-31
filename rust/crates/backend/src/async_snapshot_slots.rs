use super::*;

pub(super) fn reuse(e: &mut Emitter<'_>, init: Option<&SharedInit>) {
    // Every category of slot with a role of its own is named here. The destructuring has no `..`
    // on purpose: adding a category to `SlotFacts` stops this from compiling until someone decides
    // whether its slots may be shared, so an omitted category cannot become shareable by default.
    let SlotFacts {
        views,
        coalescible_results,
        conditional_results,
        fresh_results,
        snapshot_slots,
        exception_packet_temps,
        error_object_temps,
        error_values,
        unknown_values: _,
        empty_strings,
        known_singles,
        known_wide,
        known_strings,
        known_vectors,
        // Only cells of declared locals are recorded, which are protected through `declared_local_slots`.
        known_boxes: _,
        joined_number_arms: _,
        // Each of these slots is also a key of `known_vectors` (a name is only recorded for a
        // slot that is one), so it is protected through that.
        named_vector_constants: _,
        declared_local_slots,
        // The certificate is cleared before async slot rewriting. Both cells are already
        // protected as declared locals, not additional shareable temporaries.
        saved_index_slots: _,
        serialized_strings,
        serialized_nullable_payloads,
        stack_scratch,
        empty_array_backings,
        random_state,
        null_objects,
        typed_nulls,
    } = &e.slots;
    let mut protected = stack_scratch.clone();
    // Never written, so nothing may take one of them for a temporary.
    protected.extend(null_objects.iter().copied());
    protected.extend(typed_nulls.values().copied());
    protected.extend(exception_packet_temps.iter().copied());
    protected.extend(error_object_temps.iter().copied());
    protected.extend(error_values.iter().copied());
    protected.extend(coalescible_results.iter().copied());
    protected.extend(conditional_results.iter().copied());
    protected.extend(fresh_results.iter().copied());
    protected.extend(snapshot_slots.iter().copied());
    protected.extend(declared_local_slots.iter().copied());
    protected.extend(serialized_strings.iter().copied());
    protected.extend(serialized_nullable_payloads.iter().copied());
    protected.extend(empty_strings.iter().copied());
    protected.extend(known_singles.keys().copied());
    protected.extend(known_wide.keys().copied());
    protected.extend(known_strings.keys().copied());
    protected.extend(known_vectors.keys().copied());
    // Persistent lazy backings and generator state live across calls and events.
    protected.extend(
        empty_array_backings
            .values()
            .flat_map(|&(slot, built)| [slot, built]),
    );
    protected.extend(random_state.iter().copied());
    protected.extend(views.pairs().flat_map(|(a, b)| [a, b]));
    protected.extend(e.buffer.owner_slots.iter().copied());
    protected.insert(e.control.pending_exception.0);
    for routine in &e.buffer.routines {
        protected.insert(routine.return_address);
        protected.extend(routine.slots);
        protected.extend(routine.code.iter().filter_map(|op| match op {
            Instruction::Push(slot) | Instruction::JumpIndirect(slot) => Some(*slot),
            _ => None,
        }));
    }
    if let Some(init) = init {
        protected.insert(init.return_address);
        protected.extend(init.code.iter().filter_map(|op| match op {
            Instruction::Push(slot) | Instruction::JumpIndirect(slot) => Some(*slot),
            _ => None,
        }));
    }
    for frame in e.call.frames.values() {
        protected.extend([frame.return_address, frame.thrown, frame.exception_packet.0]);
        protected.extend(frame.receiver.map(|receiver| receiver.slot));
        protected.extend(frame.int32_arguments.iter().flatten());
        for value in frame.arguments.iter().chain(frame.result.iter()) {
            protected.extend(value.payload);
            protected.extend(value.tag);
        }
    }
    for place in e
        .storage
        .fields
        .values()
        .chain(e.storage.modules.values().flatten())
    {
        protected.extend(place.value.payload);
        protected.extend(place.value.tag);
    }
    protected.extend(
        e.storage
            .persistent_objects
            .values()
            .map(|object| object.slot),
    );
    let heap = e.buffer.heap.as_slice();
    let redirects = instruction::share_temporaries::share_before_frames(
        &mut e.buffer.code,
        heap,
        &e.buffer.relocations,
        &e.buffer.extern_inputs,
        &protected,
    );
    for slots in e.call.frame_slots.values_mut() {
        for slot in slots.iter_mut() {
            *slot = redirects.get(slot).copied().unwrap_or(*slot);
        }
        slots.sort_unstable_by_key(|slot| slot.0);
        slots.dedup();
    }
}
