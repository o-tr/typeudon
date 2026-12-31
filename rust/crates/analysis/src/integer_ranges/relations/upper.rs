//! Indexing and memoization of linear upper-bound proofs.
use super::*;

pub(super) fn interval<T>(
    terms: &[(T, i64)],
    constant: i64,
    range: impl Fn(&T) -> Option<Range>,
) -> Option<i128> {
    let mut high = i128::from(constant);
    for (term, coefficient) in terms {
        let range = range(term)?;
        let bound = if *coefficient > 0 {
            range.max
        } else {
            range.min
        };
        high += i128::from(*coefficient) * i128::from(bound);
    }
    Some(high)
}

type IndexedTerm = (usize, i64);

/// `scale * (terms + constant)`.
fn scaled(terms: &[IndexedTerm], constant: i64, scale: i64) -> Option<(Vec<IndexedTerm>, i64)> {
    let terms = terms
        .iter()
        .map(|&(id, coefficient)| Some((id, coefficient.checked_mul(scale).and_then(negatable)?)))
        .collect::<Option<Vec<_>>>()?;
    Some((terms, constant.checked_mul(scale)?))
}
/// A reduced form already searched from a node: its terms, their count and its constant.
type SeenForm = ([IndexedTerm; WIDTH], usize, i64);
type Bounds = Option<(i64, i64)>;
/// The least bound of one term through any fact that names it, by how many terms the step adds to
/// a form (first none but the term itself gone, last `WIDTH - 1` more).
type Through = [Option<i128>; WIDTH + 1];

#[derive(Debug)]
struct IndexedFact {
    /// Shared with the index this one was made from when the numbering did not move.
    terms: Arc<[IndexedTerm]>,
    bound: i64,
    /// The relation the fact numbers, by which a later index finds it again.
    source: Key,
}

/// Shared across cloned states. Terms are numbered in their original order so the first divisible
/// shared coefficient is unchanged. A state that changed its relations makes its next index from
/// its last one: comparing and cloning terms, which can contain boxed paths, is then needed only
/// for the relations that are new.
#[derive(Debug)]
pub(super) struct RelationIndex {
    terms: Vec<Term>,
    /// Whether the term at the same position is a ghost counter.
    ghosts: Vec<bool>,
    facts: Vec<IndexedFact>,
    /// Facts mentioning each term, as CSR slices of `by_term_facts`: term `t`'s facts are
    /// `by_term_facts[by_term[t]..by_term[t + 1]]`. Why flat: an index is made at every
    /// relation change, and a `Vec` per term would dominate that.
    by_term: Vec<u32>,
    by_term_facts: Vec<u32>,
}

impl RelationIndex {
    /// The index of `linear`. `prior` is any earlier index; the result does not depend on it.
    fn new(linear: &LinearFacts, prior: Option<&RelationIndex>) -> Self {
        let held = linear.mutable.len() + linear.fixed.len();
        // A relation is found again by the address of its key, which `prior` keeps alive.
        let address = |key: &Key| key.as_ptr().addr();
        let (old_terms, old_facts) = match prior {
            Some(prior) => (&prior.terms[..], &prior.facts[..]),
            None => (&[][..], &[][..]),
        };
        let mut found: Vec<(usize, usize)> = old_facts
            .iter()
            .enumerate()
            .map(|(at, fact)| (address(&fact.source), at))
            .collect();
        found.sort_unstable();
        // The bound each old fact holds now, if its relation is still held.
        let mut kept: Vec<Option<i64>> = vec![None; old_facts.len()];
        let mut new = Vec::new();
        let mut used = vec![false; old_terms.len()];
        let fixed = linear.fixed.iter().map(|(key, bound)| (key, bound));
        for (key, &bound) in linear.mutable.iter().chain(fixed) {
            let old = found
                .binary_search_by_key(&address(key), |&(address, _)| address)
                .ok()
                .map(|at| found[at].1)
                // One key held twice takes its old fact once and is numbered anew once.
                .filter(|&at| kept[at].is_none());
            match old {
                Some(at) => {
                    for &(id, _) in old_facts[at].terms.iter() {
                        used[id] = true;
                    }
                    kept[at] = Some(bound);
                }
                None => new.push((key, bound)),
            }
        }
        // The terms of the new relations that `prior` does not number.
        let mut added: Vec<&Term> = Vec::new();
        for (key, _) in &new {
            for (term, _) in key.iter() {
                match old_terms.binary_search(term) {
                    Ok(id) => used[id] = true,
                    Err(_) => added.push(term),
                }
            }
        }
        added.sort_unstable();
        added.dedup();
        // Merge the old terms still used with the added ones, noting where each old one went.
        let mut terms: Vec<Term> = Vec::with_capacity(old_terms.len() + added.len());
        let mut moved = vec![usize::MAX; old_terms.len()];
        let mut same = true;
        let mut added = added.into_iter().peekable();
        for (id, term) in old_terms.iter().enumerate() {
            if !used[id] {
                continue;
            }
            while let Some(next) = added.next_if(|next| *next < term) {
                terms.push(next.clone());
            }
            moved[id] = terms.len();
            same &= moved[id] == id;
            terms.push(term.clone());
        }
        terms.extend(added.cloned());
        let mut facts = Vec::with_capacity(held);
        // Why in the old order: the facts that stay are then already sorted.
        for (fact, bound) in old_facts.iter().zip(kept) {
            let Some(bound) = bound else { continue };
            // Why the numbering stays sorted: the merge keeps the order of the old terms.
            let numbered = if same {
                fact.terms.clone()
            } else {
                fact.terms
                    .iter()
                    .map(|&(id, coefficient)| (moved[id], coefficient))
                    .collect()
            };
            facts.push(IndexedFact {
                terms: numbered,
                bound,
                source: fact.source.clone(),
            });
        }
        for (key, bound) in new {
            facts.push(IndexedFact {
                terms: key
                    .iter()
                    .map(|(term, coefficient)| {
                        (
                            terms.binary_search(term).expect("indexed relation term"),
                            *coefficient,
                        )
                    })
                    .collect(),
                bound,
                source: key.clone(),
            });
        }
        // Why the stable sort: it merges the sorted run of old facts with the few new ones.
        facts.sort_by(|a, b| (&a.terms, a.bound).cmp(&(&b.terms, b.bound)));
        let mut by_term = vec![0u32; terms.len() + 1];
        for fact in &facts {
            for &(id, _) in fact.terms.iter() {
                by_term[id + 1] += 1;
            }
        }
        for t in 0..terms.len() {
            by_term[t + 1] += by_term[t];
        }
        let mut by_term_facts = vec![0u32; by_term[terms.len()] as usize];
        let mut cursor = by_term.clone();
        for (fi, fact) in facts.iter().enumerate() {
            for &(id, _) in fact.terms.iter() {
                by_term_facts[cursor[id] as usize] = fi as u32;
                cursor[id] += 1;
            }
        }
        Self {
            ghosts: terms.iter().map(Term::ghost).collect(),
            terms,
            facts,
            by_term,
            by_term_facts,
        }
    }

    fn facts_of(&self, term: usize) -> &[u32] {
        &self.by_term_facts[self.by_term[term] as usize..self.by_term[term + 1] as usize]
    }
}

/// Everything a proof reads, as one exact key: the form, the relations that can reach it (those
/// connected to its terms through shared terms) and the ranges of the terms they mention. Why not
/// the whole state: a state that differs only in relations or ranges the proof cannot reach has
/// the same answer, and every state of a loop body differs in some of them.
type SearchKey = Vec<i64>;

/// Shared only by the walks of one integer-range analysis. Eviction limits the memory used by
/// the optimization, never the work a proof is allowed to do.
#[derive(Default)]
pub(in super::super) struct UpperCache {
    answers: std::sync::Arc<Answers>,
}
#[derive(Default)]
struct CacheAnswers {
    map: HashMap<SearchKey, Option<i128>>,
    /// Total key bytes held, so eviction bounds memory for long keys as well as entry count.
    key_bytes: usize,
}
type Answers = std::sync::Mutex<CacheAnswers>;
const CACHED_ANSWERS: usize = 1 << 16;
const CACHED_KEY_BYTES: usize = 1 << 26;
// Keys grow with the relations a proof reaches; a longer one is searched again instead.
const CACHED_KEY_LEN: usize = 2048;
// Small sets are cheap to search directly; do not put them in the shared cache.
const CACHE_MIN_FACTS: usize = 8;
// Fewer facts of one term are cheaper to visit than to look up.
const FEW_FACTS: usize = 4;

/// The indexed terms one term reaches through facts, in order.
#[derive(Default)]
pub(in super::super) struct Component(Vec<usize>);

/// The terms, ranges and relations of one immutable state, numbered once instead of cloning
/// references (which can contain boxed paths) and looking up their ranges for every search edge.
pub(in super::super) struct UpperQuery<F> {
    index: Arc<RelationIndex>,
    extra: Vec<Bounds>,
    range: F,
    answers: Option<std::sync::Arc<Answers>>,
    /// Ranges by indexed term, filled only for terms a form reaches. Why lazy: most queries
    /// read a few of the indexed terms, and the range closure hashes the state's maps per term.
    ranges: Vec<Bounds>,
    /// One stamp buffer in three regions (terms, facts, filled ranges): `stamps[id] == generation`
    /// when a term is reached by the current closure, `stamps[terms + f] == generation` when fact `f`
    /// is taken, and `stamps[terms + facts + id] == 1` once term `id`'s range is filled. Why
    /// one buffer: a query is built per proof, and separate vectors per region would make its
    /// construction the cost the laziness was meant to remove.
    stamps: Vec<u32>,
    generation: u32,
    /// The cache key under construction, reused for lookups; an owned copy is stored on a miss.
    keybuf: Vec<i64>,
    /// Answers of the reduced forms the proof under way has searched, by form, constant and
    /// depth. Why: two facts applied in either order reach the same remainder, and a search tree
    /// repeats it once per order. Why cleared per proof: the ids past the indexed terms are
    /// numbered per proof, so another proof's id can name another term.
    nodes: HashMap<(SeenForm, u8), Option<i128>>,
    /// `through` by term and coefficient. Why kept across proofs: it names indexed terms only,
    /// and a range once filled stays.
    through: HashMap<(usize, i64), Through>,
}

fn next_gen(stamps: &mut [u32], current: u32) -> u32 {
    let next = current.wrapping_add(1);
    if next == 0 {
        stamps.iter_mut().for_each(|stamp| *stamp = 0);
        1
    } else {
        next
    }
}

impl<F: Fn(&Term) -> Option<Range>> UpperQuery<F> {
    pub(super) fn new(facts: &Facts, range: F, cache: Option<&UpperCache>) -> Self {
        let index = facts
            .linear
            .index
            .get_or_init(|| {
                let prior = facts.linear.prior.as_deref();
                Arc::new(RelationIndex::new(&facts.linear, prior))
            })
            .clone();
        let answers = cache
            .filter(|_| index.facts.len() >= CACHE_MIN_FACTS)
            .map(|cache| cache.answers.clone());
        let terms = index.terms.len();
        let facts = index.facts.len();
        Self {
            index,
            extra: Vec::new(),
            range,
            answers,
            ranges: vec![None; terms],
            stamps: vec![0; 2 * terms + facts],
            generation: 0,
            keybuf: Vec::new(),
            nodes: HashMap::default(),
            through: HashMap::default(),
        }
    }

    pub(in super::super) fn upper(&mut self, form: &Form, depth: u8) -> Option<i128> {
        if depth == 0 || self.index.facts.is_empty() {
            return interval(&form.terms, form.constant, &self.range);
        }
        self.extra.clear();
        let known = self.index.terms.len();
        let mut terms: Vec<_> = form
            .terms
            .iter()
            .map(|(term, coefficient)| {
                let id = self.index.terms.binary_search(term).unwrap_or_else(|_| {
                    // Terms not mentioned in any fact still participate in interval evaluation.
                    let id = known + self.extra.len();
                    self.extra.push((self.range)(term).map(|r| (r.min, r.max)));
                    id
                });
                (id, *coefficient)
            })
            .collect();
        terms.sort_unstable_by_key(|(id, _)| *id);
        // Every term a search of this form can touch is in the closure, so filling ranges for
        // the closure up front makes the lazy ranges below exact for the whole search.
        let taken = self.closure(&terms, false).0;
        let filled_off = known + self.index.facts.len();
        for id in 0..known {
            if self.stamps[id] == self.generation && self.stamps[filled_off + id] == 0 {
                let bounds = {
                    let term = &self.index.terms[id];
                    (self.range)(term).map(|r| (r.min, r.max))
                };
                self.ranges[id] = bounds;
                self.stamps[filled_off + id] = 1;
            }
        }
        if taken == 0 {
            // No fact shares a term with the form: the search can only return the interval.
            return self.interval_of(&terms, form.constant);
        }
        let mut keyed = self.answers.is_some() && terms.len() <= WIDTH;
        if keyed {
            self.build_key(&terms, form.constant, depth);
            keyed = self.keybuf.len() <= CACHED_KEY_LEN;
        }
        if keyed {
            let answers = self.answers.clone().expect("keyed implies answers");
            let hit = answers
                .lock()
                .unwrap()
                .map
                .get(self.keybuf.as_slice())
                .copied();
            if let Some(answer) = hit {
                return answer;
            }
        }
        self.nodes.clear();
        let mut result = self.search(&terms, form.constant, depth);
        // Every term is an exact integer, so `d * form <= b` is `form <= floor(b / d)`. A fact
        // that holds a multiple of a term (`2 * middle <= low + high`) only cancels in the
        // multiple of the form.
        for scale in self.scales(&terms) {
            let Some((scaled, constant)) = scaled(&terms, form.constant, scale) else {
                continue;
            };
            if let Some(value) = self.search(&scaled, constant, depth) {
                let value = value.div_euclid(i128::from(scale));
                result = Some(result.map_or(value, |old| old.min(value)));
            }
        }
        if keyed {
            let answers = self.answers.clone().expect("keyed implies answers");
            let mut answers = answers.lock().unwrap();
            let key_bytes = self.keybuf.len() * size_of::<i64>();
            if answers.map.len() >= CACHED_ANSWERS
                || answers.key_bytes + key_bytes > CACHED_KEY_BYTES
            {
                answers.map.clear();
                answers.key_bytes = 0;
            }
            answers.key_bytes += key_bytes;
            answers.map.insert(self.keybuf.clone(), result);
        }
        result
    }

    /// The facts connected to `terms` through shared terms, marked in `stamps` under a fresh
    /// generation. Returns the number of facts taken, and whether a ghost counter was reached
    /// (only when `stop_at_ghost`). The work stack is a local array (spilling to a `Vec` only
    /// past 128 terms) because a query usually serves one form and would free it right away.
    fn closure(&mut self, terms: &[IndexedTerm], stop_at_ghost: bool) -> (usize, bool) {
        self.generation = next_gen(&mut self.stamps, self.generation);
        let generation = self.generation;
        let known = self.index.terms.len();
        let facts_off = known;
        let mut stack = [0u32; 128];
        let mut sp = 0usize;
        let mut overflow: Vec<u32> = Vec::new();
        let push = |id: u32, stack: &mut [u32; 128], sp: &mut usize, overflow: &mut Vec<u32>| {
            if *sp < stack.len() {
                stack[*sp] = id;
                *sp += 1;
            } else {
                overflow.push(id);
            }
        };
        for &(id, _) in terms {
            if id < known && self.stamps[id] != generation {
                self.stamps[id] = generation;
                push(id as u32, &mut stack, &mut sp, &mut overflow);
                if stop_at_ghost && self.index.ghosts[id] {
                    return (0, true);
                }
            }
        }
        let mut taken = 0;
        loop {
            let id = if let Some(id) = overflow.pop() {
                id
            } else if sp > 0 {
                sp -= 1;
                stack[sp]
            } else {
                break;
            };
            let mentions = self.index.facts_of(id as usize);
            for &fid in mentions {
                let fi = fid as usize;
                if self.stamps[facts_off + fi] == generation {
                    continue;
                }
                self.stamps[facts_off + fi] = generation;
                taken += 1;
                for &(tid, _) in self.index.facts[fi].terms.iter() {
                    if self.stamps[tid] != generation {
                        self.stamps[tid] = generation;
                        push(tid as u32, &mut stack, &mut sp, &mut overflow);
                        if stop_at_ghost && self.index.ghosts[tid] {
                            return (taken, true);
                        }
                    }
                }
            }
        }
        (taken, false)
    }

    /// The two smallest coefficients by which a fact holds a term of the form more often than
    /// the form does, both with the same sign.
    fn scales(&self, terms: &[IndexedTerm]) -> impl Iterator<Item = i64> + use<F> {
        let mut scales = [i64::MAX; 2];
        let known = self.index.terms.len();
        for &(id, held) in terms {
            if id >= known {
                continue;
            }
            for &fid in self.index.facts_of(id) {
                for &(other, coefficient) in self.index.facts[fid as usize].terms.iter() {
                    if other == id && (coefficient > 0) == (held > 0) && held % coefficient != 0 {
                        let scale = coefficient.saturating_abs();
                        if scale < scales[0] {
                            scales = [scale, scales[0]];
                        } else if scale > scales[0] && scale < scales[1] {
                            scales[1] = scale;
                        }
                    }
                }
            }
        }
        scales.into_iter().filter(|&scale| scale != i64::MAX)
    }

    /// The interval bound of `terms` under the filled ranges, as `search` at depth zero answers.
    fn interval_of(&self, terms: &[IndexedTerm], constant: i64) -> Option<i128> {
        let known = self.index.terms.len();
        let mut high = i128::from(constant);
        for &(id, coefficient) in terms {
            let (min, max) = if id < known {
                self.ranges[id]?
            } else {
                self.extra[id - known]?
            };
            high += i128::from(coefficient) * i128::from(if coefficient > 0 { max } else { min });
        }
        Some(high)
    }

    /// The exact cache key of a proof, from the closure `upper` just computed, in `self.keybuf`.
    fn build_key(&mut self, terms: &[IndexedTerm], constant: i64, depth: u8) {
        let mut key = std::mem::take(&mut self.keybuf);
        key.clear();
        let bounds = |bounds: Bounds, key: &mut Vec<i64>| match bounds {
            Some((min, max)) => key.extend([1, min, max]),
            None => key.push(0),
        };
        key.push(i64::from(depth));
        key.push(constant);
        key.push(terms.len() as i64);
        for &(id, coefficient) in terms {
            key.extend([id as i64, coefficient]);
        }
        let known = self.index.terms.len();
        for (fi, fact) in self.index.facts.iter().enumerate() {
            if self.stamps[known + fi] == self.generation {
                key.push(fact.terms.len() as i64);
                key.push(fact.bound);
                for &(id, coefficient) in fact.terms.iter() {
                    key.extend([id as i64, coefficient]);
                }
            }
        }
        key.push(-1);
        for id in 0..known {
            if self.stamps[id] == self.generation {
                key.push(id as i64);
                bounds(self.ranges[id], &mut key);
            }
        }
        for range in &self.extra {
            bounds(*range, &mut key);
        }
        self.keybuf = key;
    }

    /// The indexed terms that facts join to `term` through shared terms, directly or by a chain.
    /// Why one closure per term: a caller pairs one term with many, and each pair would
    /// otherwise pay a full query to learn that nothing relates them.
    pub(in super::super) fn component_of(&mut self, term: &Term) -> Component {
        let Ok(id) = self.index.terms.binary_search(term) else {
            return Component(Vec::new());
        };
        self.closure(&[(id, 1)], false);
        let generation = self.generation;
        Component(
            (0..self.index.terms.len())
                .filter(|&id| self.stamps[id] == generation)
                .collect(),
        )
    }

    /// Whether `term` is in `component`; a term in no fact is in none.
    pub(in super::super) fn in_component(&self, component: &Component, term: &Term) -> bool {
        self.index
            .terms
            .binary_search(term)
            .is_ok_and(|id| component.0.binary_search(&id).is_ok())
    }

    /// Whether a ghost term is among the terms that relations connect to `form`: only then can
    /// the extra hop of a ghost chain change a proof. Why not any ghost in the state: a state
    /// holds ghosts of many arrays and fields, and most forms are unrelated to them.
    pub(in super::super) fn ghost_reachable(&mut self, form: &Form) -> bool {
        if !self.index.ghosts.contains(&true) {
            return false;
        }
        let seeds: Vec<IndexedTerm> = form
            .terms
            .iter()
            .filter_map(|(term, _)| self.index.terms.binary_search(term).ok())
            .map(|id| (id, 1))
            .collect();
        self.closure(&seeds, true).1
    }

    /// The interval bound of `terms - factor * key` plus `constant`, as `search` at depth zero
    /// would answer for the reduced form.
    fn reduced_interval(
        &self,
        terms: &[IndexedTerm],
        key: &[IndexedTerm],
        factor: i64,
        constant: i64,
    ) -> Option<i128> {
        let known = self.index.terms.len();
        let mut high = i128::from(constant);
        let mut len = 0;
        let merged = merge(terms, key, factor, |(id, coefficient)| {
            len += 1;
            if len > WIDTH {
                return None;
            }
            let (min, max) = if id < known {
                self.ranges[id]?
            } else {
                self.extra[id - known]?
            };
            high += i128::from(coefficient) * i128::from(if coefficient > 0 { max } else { min });
            Some(())
        });
        merged.map(|()| high)
    }

    /// The contribution of `coefficient` times term `id` to an interval bound.
    fn contribution(&self, id: usize, coefficient: i64) -> Option<i128> {
        let known = self.index.terms.len();
        let (min, max) = if id < known {
            self.ranges[id]?
        } else {
            self.extra[id - known]?
        };
        Some(i128::from(coefficient) * i128::from(if coefficient > 0 { max } else { min }))
    }

    /// The least of `bound + sup(coefficient * id - fact)` over the facts that name term `id`,
    /// each taken as often as it cancels the term, and once.
    fn through(&mut self, id: usize, coefficient: i64) -> Through {
        if let Some(known) = self.through.get(&(id, coefficient)) {
            return *known;
        }
        let mut least = Through::default();
        for &fid in self.index.facts_of(id) {
            let fact = &self.index.facts[fid as usize];
            let own = fact.terms.iter().find(|(other, _)| *other == id);
            let own = own.expect("a fact of a term names it").1;
            let multiple = coefficient / own;
            let cancels = coefficient % own == 0 && multiple > 1;
            for factor in std::iter::once(1).chain(cancels.then_some(multiple)) {
                let value = || {
                    let mut high = i128::from(fact.bound.checked_mul(factor)?);
                    let mut added = fact.terms.len();
                    for &(other, held) in fact.terms.iter() {
                        let taken = held.checked_mul(factor)?.checked_neg()?;
                        let left = if other == id {
                            coefficient.checked_add(taken)?
                        } else {
                            taken
                        };
                        if left == 0 {
                            added -= 1;
                        } else {
                            high += self.contribution(other, left)?;
                        }
                    }
                    Some((added, high))
                };
                // Why the check: a guard can state a relation of more terms than a form may have.
                if let Some((added, high)) = value()
                    && added <= WIDTH
                {
                    let slot = &mut least[added];
                    *slot = Some(slot.map_or(high, |old| old.min(high)));
                }
            }
        }
        self.through.insert((id, coefficient), least);
        least
    }

    /// `search` at depth one: the least interval bound over the form and its reductions by one
    /// fact. Why not `reduced_interval` per reduction: a reduction only changes the terms of
    /// the fact, so the bound follows from the form's own sum and the contributions of those
    /// terms, instead of a merge over every term of the form for each of the many facts.
    fn search_leaf(&mut self, terms: &[IndexedTerm], constant: i64) -> Option<i128> {
        let known = self.index.terms.len();
        let mut held = [None::<i128>; WIDTH];
        let mut total = 0i128;
        let mut missing = 0usize;
        for (at, &(id, coefficient)) in terms.iter().enumerate() {
            held[at] = self.contribution(id, coefficient);
            match held[at] {
                Some(value) => total += value,
                None => missing += 1,
            }
        }
        let mut best = (missing == 0).then(|| total + i128::from(constant));
        // Why the facts of the most named term are not visited one by one: thousands of leaves
        // share it (a loop counter, a length), and each would pay for all its facts. A fact that
        // names no other term of the form adds the same amount to every form, so its least is
        // kept. One that names another is visited below; its amount here is no better than there.
        let shared = (0..terms.len())
            .filter(|&at| terms[at].0 < known)
            .max_by_key(|&at| self.index.facts_of(terms[at].0).len())
            .filter(|&at| self.index.facts_of(terms[at].0).len() > FEW_FACTS)
            // Why: past it, the sum with the bound of a fact can leave the integers it is made in,
            // which drops that fact alone.
            .filter(|_| constant.unsigned_abs() < 1 << 62);
        if let Some(at) = shared
            && missing == usize::from(held[at].is_none())
        {
            let rest = total - held[at].unwrap_or(0) + i128::from(constant);
            let least = self.through(terms[at].0, terms[at].1);
            // The form's own terms without this one, then what the step adds.
            for high in least.iter().take(WIDTH + 2 - terms.len()).flatten() {
                let high = rest + high;
                best = Some(best.map_or(high, |old| old.min(high)));
            }
        }
        self.generation = next_gen(&mut self.stamps, self.generation);
        let stamp = self.generation;
        let facts_off = known;
        for (at, &(id, _)) in terms.iter().enumerate() {
            if id >= known || shared == Some(at) {
                continue;
            }
            for &fid in self.index.facts_of(id) {
                if self.stamps[facts_off + fid as usize] == stamp {
                    continue;
                }
                self.stamps[facts_off + fid as usize] = stamp;
                let fact = &self.index.facts[fid as usize];
                let mut multiples = [1; WIDTH];
                let mut count = 0;
                for &(fact_id, coefficient) in fact.terms.iter() {
                    let Some(&(_, held)) = terms.iter().find(|(tid, _)| *tid == fact_id) else {
                        continue;
                    };
                    if coefficient != 0 && held % coefficient == 0 {
                        let multiple = held / coefficient;
                        if multiple > 1 && count < WIDTH && !multiples[..count].contains(&multiple)
                        {
                            multiples[count] = multiple;
                            count += 1;
                        }
                    }
                }
                for factor in std::iter::once(1).chain(multiples[..count].iter().copied()) {
                    let Some(constant) = fact
                        .bound
                        .checked_mul(factor)
                        .and_then(|bound| constant.checked_add(bound))
                    else {
                        continue;
                    };
                    let mut high = total + i128::from(constant);
                    let mut absent = missing;
                    let mut len = terms.len();
                    let mut within = true;
                    for &(fact_id, coefficient) in fact.terms.iter() {
                        let Some(delta) =
                            coefficient.checked_mul(factor).and_then(i64::checked_neg)
                        else {
                            within = false;
                            break;
                        };
                        let mut brought = false;
                        let new = match terms.iter().position(|(tid, _)| *tid == fact_id) {
                            Some(at) => {
                                match held[at] {
                                    Some(value) => high -= value,
                                    None => absent -= 1,
                                }
                                let Some(left) = terms[at].1.checked_add(delta) else {
                                    within = false;
                                    break;
                                };
                                if left == 0 {
                                    len -= 1;
                                }
                                left
                            }
                            None => {
                                len += 1;
                                brought = true;
                                delta
                            }
                        };
                        // Why a zero still needs its range: the merge keeps a zero coefficient
                        // that a fact brings in, and refuses it when the term has no range.
                        if new != 0 || brought {
                            match self.contribution(fact_id, new) {
                                Some(value) => high += value,
                                None => absent += 1,
                            }
                        }
                    }
                    if within && len <= WIDTH && absent == 0 {
                        best = Some(best.map_or(high, |old| old.min(high)));
                    }
                }
            }
        }
        best
    }

    fn search(&mut self, terms: &[IndexedTerm], constant: i64, depth: u8) -> Option<i128> {
        if depth == 1 && terms.len() <= WIDTH {
            return self.search_leaf(terms, constant);
        }
        let mut best = self.interval_of(terms, constant);
        if depth == 0 {
            return best;
        }
        // Only facts mentioning a term of the form can share one; the rest cannot change the
        // answer.
        let index = self.index.clone();
        for (at, &(id, _)) in terms.iter().enumerate() {
            if id >= index.terms.len() {
                continue;
            }
            for &fid in index.facts_of(id) {
                let fact = &index.facts[fid as usize];
                // Why not a stamp for a fact that shares several terms: the searches below
                // overwrite it. The first of those terms takes the fact.
                let taken = |&(id, _): &IndexedTerm| terms[..at].iter().any(|(tid, _)| *tid == id);
                if fact.terms.iter().any(taken) {
                    continue;
                }
                let value = self.search_without(fact, terms, constant, depth);
                best = match (best, value) {
                    (Some(old), Some(value)) => Some(old.min(value)),
                    (old, value) => old.or(value),
                };
            }
        }
        best
    }

    /// The least bound of the form once a multiple of `fact` is taken away from it.
    fn search_without(
        &mut self,
        fact: &IndexedFact,
        terms: &[IndexedTerm],
        constant: i64,
        depth: u8,
    ) -> Option<i128> {
        // Why every shared term proposes a factor: the fact may name another shared
        // term first, one the form holds a multiple of that is not the one to cancel.
        let mut multiples = [1; WIDTH];
        let mut count = 0;
        // Why linear: a form has at most a handful of terms, so a scan beats the
        // branchy binary search the sorted order would allow.
        for &(id, coefficient) in fact.terms.iter() {
            let Some(&(_, held)) = terms.iter().find(|(tid, _)| *tid == id) else {
                continue;
            };
            if coefficient != 0 && held % coefficient == 0 {
                let multiple = held / coefficient;
                if multiple > 1 && count < WIDTH && !multiples[..count].contains(&multiple) {
                    multiples[count] = multiple;
                    count += 1;
                }
            }
        }
        let mut best: Option<i128> = None;
        for factor in std::iter::once(1).chain(multiples[..count].iter().copied()) {
            let Some(constant) = fact
                .bound
                .checked_mul(factor)
                .and_then(|bound| constant.checked_add(bound))
            else {
                continue;
            };
            // Why not recurse at depth one: the callee only sums the interval of the reduced
            // form, and most visits of a search are such leaves.
            let value = if depth == 1 {
                self.reduced_interval(terms, &fact.terms, factor, constant)
            } else {
                let mut reduced = [(0, 0); WIDTH];
                let Some(len) = subtract(terms, &fact.terms, factor, &mut reduced) else {
                    continue;
                };
                let node = ((reduced, len, constant), depth - 1);
                if let Some(&answer) = self.nodes.get(&node) {
                    answer
                } else {
                    let answer = self.search(&reduced[..len], constant, depth - 1);
                    self.nodes.insert(node, answer);
                    answer
                }
            };
            if let Some(value) = value {
                best = Some(best.map_or(value, |old| old.min(value)));
            }
        }
        best
    }
}

/// A sorted merge of `form - factor * key`, the terms that remain in order. Rejects when the
/// final width or checked arithmetic would have rejected the original subtraction.
fn merge(
    mut form: &[IndexedTerm],
    mut key: &[IndexedTerm],
    factor: i64,
    mut emit: impl FnMut(IndexedTerm) -> Option<()>,
) -> Option<()> {
    while !form.is_empty() || !key.is_empty() {
        let term = match (form.first(), key.first()) {
            (Some(&(id, held)), Some(&(other, coefficient))) if id == other => {
                form = &form[1..];
                key = &key[1..];
                let coefficient = held
                    .checked_add(coefficient.checked_mul(factor)?.checked_neg()?)
                    .and_then(negatable)?;
                if coefficient == 0 {
                    continue;
                }
                (id, coefficient)
            }
            (Some(&term), other) if other.is_none_or(|other| term.0 < other.0) => {
                form = &form[1..];
                term
            }
            (_, Some(&(id, coefficient))) => {
                key = &key[1..];
                (
                    id,
                    coefficient
                        .checked_mul(factor)?
                        .checked_neg()
                        .and_then(negatable)?,
                )
            }
            _ => unreachable!("the merge has an input"),
        };
        emit(term)?;
    }
    Some(())
}

fn subtract(
    form: &[IndexedTerm],
    key: &[IndexedTerm],
    factor: i64,
    out: &mut [IndexedTerm; WIDTH],
) -> Option<usize> {
    let mut len = 0;
    merge(form, key, factor, |term| {
        *out.get_mut(len)? = term;
        len += 1;
        Some(())
    })?;
    Some(len)
}
