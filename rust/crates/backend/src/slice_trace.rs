//! Detached explanations of a single accepted sliced listing. Locations are human-only,
//! and lowering-local IDs are not stable source identifiers.
use std::fmt;
use typeudon_hir::HashSet;
use typeudon_instruction::{
    HeapSlot, LabelAddress, SlotId, SlotType,
    slicing::{GuardSelection, GuardTrace, GuardTraceRow, SlotRetention},
};

#[derive(Default)]
pub struct SliceTraceReport {
    rows: Vec<SliceSite>,
    omitted: usize,
}

struct SliceSite {
    row: GuardTraceRow,
    pc: Option<u32>,
    anchor: Option<String>,
}

impl SliceTraceReport {
    pub(crate) fn from_layout(
        trace: &GuardTrace,
        heap: &[HeapSlot],
        hidden: &HashSet<SlotId>,
        relocations: &[LabelAddress],
    ) -> Self {
        let wanted: HashSet<_> = trace.rows().iter().map(|row| row.address_cell).collect();
        let surviving: HashSet<_> = relocations
            .iter()
            .map(|link| link.slot)
            .filter(|slot| wanted.contains(slot) && !hidden.contains(slot))
            .collect();
        let mut rows: Vec<SliceSite> = trace
            .rows()
            .iter()
            .map(|&row| SliceSite {
                row,
                pc: resolved_pc(row.address_cell, heap, &surviving),
                anchor: None,
            })
            .collect();
        // Two regions of the same shape would share a key, and a truncated report cannot show
        // that none does; an unusable key must read as absent, not as an identity.
        let mut seen = HashSet::default();
        let mut shared = HashSet::default();
        for key in rows.iter().filter_map(|site| site.row.site) {
            if !seen.insert(key) {
                shared.insert(key);
            }
        }
        for site in &mut rows {
            if trace.omitted() != 0 || site.row.site.is_some_and(|key| shared.contains(&key)) {
                site.row.site = None;
            }
        }
        Self {
            rows,
            omitted: trace.omitted(),
        }
    }

    #[doc(hidden)]
    pub fn has_following_origins(&self) -> bool {
        self.rows
            .iter()
            .any(|site| site.row.following_origin.is_some())
    }

    #[doc(hidden)]
    pub fn remap_following_origins(&mut self, mut map: impl FnMut(u32) -> Option<u32>) {
        for site in &mut self.rows {
            site.row.following_origin = site.row.following_origin.and_then(&mut map);
        }
    }

    #[doc(hidden)]
    pub fn locate_anchors(&mut self, mut map: impl FnMut(u32) -> Option<String>) {
        // A truncated report cannot exclude two lowered locations mapping to one source point.
        if self.omitted != 0 {
            return;
        }
        let mut seen = HashSet::default();
        let mut ambiguous = HashSet::default();
        for site in &mut self.rows {
            site.anchor = site.pc.and(site.row.following_origin).and_then(&mut map);
            if let Some(anchor) = &site.anchor
                && !seen.insert(anchor.clone())
            {
                ambiguous.insert(anchor.clone());
            }
        }
        for site in &mut self.rows {
            if site
                .anchor
                .as_ref()
                .is_some_and(|anchor| ambiguous.contains(anchor))
            {
                site.anchor = None;
            }
        }
    }
}

fn resolved_pc(address: SlotId, heap: &[HeapSlot], surviving: &HashSet<SlotId>) -> Option<u32> {
    // A hidden/non-relocated heap entry can still carry its pre-layout initializer.
    // Zero itself is a valid PC for a genuine link, not a stand-in for an absent one.
    if !surviving.contains(&address) {
        return None;
    }
    heap.get(address.0)
        .filter(|cell| cell.ty == SlotType::UINT32)?
        .initializer
        .as_deref()?
        .parse()
        .ok()
}

fn retention(value: Option<SlotRetention>) -> &'static str {
    match value {
        Some(SlotRetention::NotSaved) => "not-saved",
        Some(SlotRetention::Modeled) => "modeled",
        Some(SlotRetention::WholePlan) => "whole-plan",
        Some(SlotRetention::Mandatory) => "mandatory",
        Some(SlotRetention::SharedVariantPadding) => "shared-padding",
        Some(SlotRetention::Unmapped) | None => "unmapped",
    }
}

impl fmt::Display for SliceTraceReport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for SliceSite { row, pc, anchor } in &self.rows {
            let mode = if row.timed { "timed" } else { "budget" };
            let pc = pc.map_or_else(|| "unmapped".into(), |pc| pc.to_string());
            write!(
                f,
                "slice-trace: {mode} region={} group={} resume-pc={pc} ",
                row.region.0, row.group_offset
            )?;
            match row.site {
                Some(key) => write!(
                    f,
                    "site={:016x}+{}/chunk{} ",
                    key.region_shape, key.offset, key.chunk
                )?,
                None => f.write_str("site=unmatchable ")?,
            }
            match row.selection {
                GuardSelection::ModeledLiveSet => f.write_str("modeled-live-set")?,
                GuardSelection::MissingGuardSet => f.write_str("whole-plan (missing guard set)")?,
                GuardSelection::WholePlan(cause) => write!(f, "whole-plan ({cause:?})")?,
            }
            if let Some(anchor) = anchor {
                write!(f, " before-extern={anchor:?}")?;
            } else {
                f.write_str(" before-extern=unmatchable")?;
            }
            if let Some(cause) = row.call_cause {
                write!(
                    f,
                    " live-from=[direct:{}, described-callee-reads:{}, open-call:{}]",
                    cause.direct, cause.described_callee, cause.open_call
                )?;
            }
            let mandatory = row.requested_slots.saturating_sub(row.selected_slots);
            let padding = row
                .emitted_slots
                .and_then(|width| width.checked_sub(row.requested_slots));
            write!(
                f,
                " selected={}, mandatory-added={mandatory}, shared-padding={}, return-address={}, pending-exception={}, emitted=",
                row.selected_slots,
                padding.map_or_else(|| "unmapped".into(), |width| width.to_string()),
                retention(row.return_address),
                retention(row.pending_exception),
            )?;
            match row.emitted_slots {
                Some(width) => writeln!(f, "{width}")?,
                None => writeln!(f, "unmapped")?,
            }
        }
        if self.omitted != 0 {
            writeln!(f, "slice-trace: {} observations omitted", self.omitted)?;
        }
        Ok(())
    }
}
