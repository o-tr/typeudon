//! The gap kind of the field invariants: the pieces of the bound of a number field that every
//! store leaves the field in (a few values such as the squares of a board, or a sentinel and a
//! range), proposed once the bound has settled and kept only where the stores have a gap. Like
//! every kind it says what it assumes (each read of the field holds one of the pieces) and
//! whether the stores kept it; the bound it is proposed from belongs to `field_intervals`.
use super::*;
use field_intervals::Intervals;

type Key = (ShapeId, FieldId);

/// How many different piece lists a field is proposed from, which bounds the loop since a
/// proposal restarts the solve.
const ATTEMPTS: usize = 4;

#[derive(Clone, Default)]
pub(super) struct Gaps {
    held: HashMap<Key, points::Shape>,
    /// The pieces each field was proposed from. A field is proposed again when its stores leave
    /// it in other pieces than before, at most `ATTEMPTS` times. Why not once: the first look
    /// comes before a store through a parameter has been walked (`this.ep = (a + b) >> 1` seen
    /// while its callers were still unreached), and the sentinel alone shows no gap.
    tried: HashMap<Key, Vec<Vec<(i64, i64)>>>,
}

impl Gaps {
    pub(super) fn is_empty(&self) -> bool {
        self.held.is_empty()
    }

    pub(super) fn held(&self) -> &HashMap<Key, points::Shape> {
        &self.held
    }

    /// Proposes, for each field whose bound has settled, the pieces the stores leave it in when
    /// they have a gap, and reports whether any was proposed. The next solve assumes it in
    /// every read and `remove_unproved` checks it against every store, so it is an induction.
    pub(super) fn propose(&mut self, fields: &Intervals, analysis: &Analysis) -> bool {
        let mut gaps: HashMap<Key, points::Shape> = HashMap::default();
        for (key, source) in fields.gap_sources() {
            if !source.eligible() {
                continue;
            }
            if self
                .tried
                .get(&key)
                .is_some_and(|tried| tried.len() >= ATTEMPTS)
            {
                continue;
            }
            let pieces = source
                .stored_pieces(analysis)
                .map(|stored| points::union(&stored, &[]))
                .unwrap_or_default();
            let tried = self.tried.entry(key).or_default();
            if tried.contains(&pieces) {
                continue;
            }
            tried.push(pieces.clone());
            if pieces.len() > 1 {
                gaps.insert(key, pieces.into());
            }
        }
        // Why a field that only copies another inherits its gap: what `this.ep = u.ep` stores is
        // what `u.ep` holds, and `u.ep = this.ep` stores what `ep` holds, so neither shows a gap
        // before the other has one. The stores are checked against it in `remove_unproved`.
        loop {
            let mut inherited = Vec::new();
            for (key, source) in fields.gap_sources() {
                if gaps.contains_key(&key) || !self.tried.contains_key(&key) || !source.has_copies()
                {
                    continue;
                }
                let sources: Vec<Option<points::Shape>> = source
                    .copied()
                    .map(|copied| gaps.get(&copied).cloned())
                    .collect();
                if let Some(Some(shape)) = sources.first().cloned()
                    && sources.iter().all(|other| other.as_ref() == Some(&shape))
                    && source.keeps_without_copies(analysis, &shape)
                {
                    inherited.push((key, shape));
                }
            }
            if inherited.is_empty() {
                break;
            }
            gaps.extend(inherited);
        }
        let proposed = !gaps.is_empty();
        self.held.extend(gaps);
        proposed
    }

    /// Forgets the gaps of fields that are no candidates any longer and, when `quiet`, gives up
    /// those a store, initializer or start leaves the field out of; reports whether one was
    /// given up or coarsened. Why only when quiet: a store seen under bounds still growing can
    /// show values the settled bounds rule out. Why a coarser shape before giving up: pieces
    /// that miss one value of a store still say where the widest gap lies, which is all a
    /// field that keeps one interval and a sentinel needs.
    pub(super) fn remove_unproved(
        &mut self,
        fields: &Intervals,
        analysis: &Analysis,
        quiet: bool,
    ) -> bool {
        let mut moved = false;
        self.held.retain(|key, shape| {
            let Some(source) = fields.gap_source(key) else {
                return false;
            };
            if quiet && !source.keeps(analysis, shape) {
                moved = true;
                let coarse = points::widest_gap_only(shape);
                if coarse.len() < shape.len() && source.keeps(analysis, &coarse) {
                    *shape = coarse.into();
                    return true;
                }
                return false;
            }
            true
        });
        moved
    }
}
