//! The snapshot plan of each suspending function.
use super::*;

impl Emitter<'_> {
    /// For each suspending function, keyed by its save, what a guard needs to save only the slots
    /// live at it. What the calls of a region read is not said here (`sliced_passes`).
    pub(super) fn snapshot_plans(
        &self,
        jobs: &AsyncJobs,
        ends: HashMap<FunctionId, (LabelId, SlotId)>,
        resume_cost: usize,
    ) -> HashMap<LabelId, instruction::slicing::SnapshotPlan> {
        let calls = std::sync::Arc::new(instruction::slicing::Calls::default());
        let pending = self.control.pending_exception.0;
        jobs.saves
            .iter()
            .map(|(function, save)| {
                let frame = &self.call.frames[function];
                let values = frame.arguments.iter().chain(frame.result.iter());
                let exit = values
                    .flat_map(|value| [value.payload, value.tag])
                    .flatten()
                    .chain(frame.int32_arguments.iter().flatten().copied())
                    .chain(frame.receiver.map(|receiver| receiver.slot))
                    .chain([frame.thrown, frame.exception_packet.0, pending])
                    .collect();
                let (tail, snapshot) = ends[function];
                let plan = instruction::slicing::SnapshotPlan {
                    slots: jobs.snapshots[function].clone(),
                    always: vec![pending],
                    exit,
                    return_address: frame.return_address,
                    calls: calls.clone(),
                    tail,
                    snapshot,
                    restore: jobs.restore,
                    back: jobs.back,
                    empty: jobs.queue.empty,
                    resume_cost,
                };
                (*save, plan)
            })
            .collect()
    }
}
