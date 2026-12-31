//! Positions in the text the frontend stages reprinted, carried back to the linked text the author
//! wrote by aligning the tokens of the two texts.
//!
//! Why an alignment and not a map recorded by each stage: some twenty stages splice or reprint the
//! text, and a stage added later without such a map would silently drop or misplace positions. The
//! alignment needs nothing from the stages; a token it cannot place keeps no position, which only
//! leaves an `EXTERN` out of the source map.
use oxc_allocator::Allocator;
use oxc_parser::config::TokensParserConfig;
use oxc_parser::{Kind, Parser};
use oxc_span::SourceType;
use std::collections::HashMap;

/// A matched token keeps its position only inside a run of at least this many tokens matched in
/// sequence in both texts, so that a short piece of generated text that happens to read like the
/// author's is not taken for it.
const MIN_RUN: usize = 4;

/// For each token start in the reprinted text, the start of the same token in the original text.
pub struct Alignment {
    starts: Vec<u32>,
    originals: Vec<Option<u32>>,
}

impl Alignment {
    pub fn new(original: &str, reprinted: &str) -> Self {
        let mut interned = HashMap::new();
        let original = Tokens::new(original, &mut interned);
        let reprinted = Tokens::new(reprinted, &mut interned);
        let matched = keep_runs(&matches(&original.ids, &reprinted.ids, &mut 0));
        let originals = matched
            .into_iter()
            .map(|index| index.map(|index| original.starts[index]))
            .collect();
        Self {
            starts: reprinted.starts,
            originals,
        }
    }

    /// The offset in the original text of the token that starts at `offset` of the reprinted text.
    pub fn original(&self, offset: u32) -> Option<u32> {
        let index = self.starts.binary_search(&offset).ok()?;
        self.originals[index]
    }
}

/// The tokens of a text as the parser lexes them: the offset each starts at and an id equal for
/// equal token text. Comments and white space are no tokens, since a reprinting stage drops or
/// reflows them. A text the parser cannot read has no tokens, so nothing in it is placed.
///
/// Why the parser's lexer and not a scan of the text: whether `/` divides or opens a regular
/// expression, and where template text ends, depend on the grammar around them.
struct Tokens {
    starts: Vec<u32>,
    ids: Vec<u32>,
}

impl Tokens {
    fn new<'a>(text: &'a str, interned: &mut HashMap<&'a str, u32>) -> Self {
        let allocator = Allocator::default();
        let parsed = Parser::new(&allocator, text, SourceType::ts())
            .with_config(TokensParserConfig)
            .parse();
        let mut tokens = Self {
            starts: Vec::new(),
            ids: Vec::new(),
        };
        for token in &parsed.tokens {
            let (start, end) = (token.start() as usize, token.end() as usize);
            let key = match token.kind() {
                Kind::Eof => continue,
                // A string is compared without its quotes: a reprinting stage may change them.
                Kind::Str if end - start >= 2 => &text[start + 1..end - 1],
                _ => &text[start..end],
            };
            let next = interned.len() as u32;
            tokens.ids.push(*interned.entry(key).or_insert(next));
            tokens.starts.push(start as u32);
        }
        tokens
    }
}

/// The positions of each token id in one token sequence, ascending, grouped by id.
struct Occurrences {
    offsets: Vec<u32>,
    positions: Vec<u32>,
}

impl Occurrences {
    fn new(ids: &[u32], distinct: usize) -> Self {
        let mut offsets = vec![0u32; distinct + 1];
        for &id in ids {
            offsets[id as usize + 1] += 1;
        }
        for id in 0..distinct {
            offsets[id + 1] += offsets[id];
        }
        let mut next = offsets.clone();
        let mut positions = vec![0u32; ids.len()];
        for (index, &id) in ids.iter().enumerate() {
            positions[next[id as usize] as usize] = index as u32;
            next[id as usize] += 1;
        }
        Self { offsets, positions }
    }

    fn of(&self, id: u32) -> &[u32] {
        &self.positions[self.offsets[id as usize] as usize..self.offsets[id as usize + 1] as usize]
    }

    /// The only position of `id` in `lo..hi`, if it has exactly one there.
    fn only_in(&self, id: u32, lo: usize, hi: usize) -> Option<usize> {
        let all = self.of(id);
        let first = all.partition_point(|&at| (at as usize) < lo);
        let at = *all.get(first)? as usize;
        (at < hi && all.get(first + 1).is_none_or(|&next| next as usize >= hi)).then_some(at)
    }

    /// Whether the `length` tokens of `ids` from `start` also occur from another position
    /// in `lo..=hi - length`.
    fn repeats(&self, ids: &[u32], start: usize, length: usize, lo: usize, hi: usize) -> bool {
        let Some(last) = hi.checked_sub(length) else {
            return false;
        };
        let all = self.of(ids[start]);
        let first = all.partition_point(|&at| (at as usize) < lo);
        all[first..]
            .iter()
            .map(|&at| at as usize)
            .take_while(|&at| at <= last)
            .any(|at| at != start && ids[at..at + length] == ids[start..start + length])
    }
}

/// How many times each token occurs in the current range of `a` and of `b`, and the tokens that
/// have become candidates for an anchor: those occurring once in both.
struct Counts {
    of: HashMap<u32, [u32; 2]>,
    candidates: Vec<u32>,
}

impl Counts {
    fn new(a: &[u32], b: &[u32], scanned: &mut u64) -> Self {
        *scanned += (a.len() + b.len()) as u64;
        let mut of: HashMap<u32, [u32; 2]> = HashMap::new();
        for &id in a {
            of.entry(id).or_default()[0] += 1;
        }
        for &id in b {
            of.entry(id).or_default()[1] += 1;
        }
        let candidates = of
            .iter()
            .filter(|(_, counts)| **counts == [1, 1])
            .map(|(&id, _)| id)
            .collect();
        Self { of, candidates }
    }

    fn remove(&mut self, id: u32, side: usize) {
        let counts = self.of.get_mut(&id).expect("a removed token was counted");
        counts[side] -= 1;
        if *counts == [1, 1] {
            self.candidates.push(id);
        }
    }
}

/// A range of both token sequences still to align, and whether an anchor already fixes its left
/// and right ends.
struct Range {
    a: (usize, usize),
    b: (usize, usize),
    left_fixed: bool,
    right_fixed: bool,
}

/// For each token of `b`, the token of `a` it is aligned with: a patience alignment, which
/// anchors on tokens occurring once in both ranges, extends the anchors over the equal tokens
/// around them and aligns the ranges between anchors the same way.
///
/// The counts of a range are not rebuilt for each round: the child range holding most of the
/// tokens keeps its parent's counts and only the tokens that left the range are subtracted, so a
/// token is counted again only when it lands in a smaller child, which at least halves its range.
/// `scanned` adds up the tokens counted or subtracted.
///
/// Why an equal run at an end no anchor fixes is dropped when it occurs twice in a range: the
/// alignment would bind it to the leftmost (or rightmost) copy whichever copy the author's text
/// meant, and a wrong position misleads more than none.
fn matches(a: &[u32], b: &[u32], scanned: &mut u64) -> Vec<Option<usize>> {
    let distinct = a.iter().chain(b).max().map_or(0, |&id| id as usize + 1);
    let (in_a, in_b) = (Occurrences::new(a, distinct), Occurrences::new(b, distinct));
    let mut matched = vec![None; b.len()];
    let mut ranges = vec![Range {
        a: (0, a.len()),
        b: (0, b.len()),
        left_fixed: false,
        right_fixed: false,
    }];
    while let Some(Range {
        a: (mut a0, mut a1),
        b: (mut b0, mut b1),
        left_fixed,
        right_fixed,
    }) = ranges.pop()
    {
        let mut counts: Option<Counts> = None;
        let (mut left_fixed, mut right_fixed) = (left_fixed, right_fixed);
        loop {
            let (start_a, start_b) = (a0, b0);
            while a0 < a1 && b0 < b1 && a[a0] == b[b0] {
                a0 += 1;
                b0 += 1;
            }
            let length = a0 - start_a;
            if length > 0 {
                let repeated = !left_fixed
                    && (in_a.repeats(a, start_a, length, start_a, a1)
                        || in_b.repeats(b, start_b, length, start_b, b1));
                if !repeated {
                    for offset in 0..length {
                        matched[start_b + offset] = Some(start_a + offset);
                    }
                }
                if let Some(counts) = &mut counts {
                    *scanned += 2 * length as u64;
                    (start_a..a0).for_each(|at| counts.remove(a[at], 0));
                    (start_b..b0).for_each(|at| counts.remove(b[at], 1));
                }
            }
            let (end_a, end_b) = (a1, b1);
            while a0 < a1 && b0 < b1 && a[a1 - 1] == b[b1 - 1] {
                a1 -= 1;
                b1 -= 1;
            }
            let length = end_a - a1;
            if length > 0 {
                let repeated = !right_fixed
                    && (in_a.repeats(a, a1, length, a0, end_a)
                        || in_b.repeats(b, b1, length, b0, end_b));
                if !repeated {
                    for offset in 0..length {
                        matched[b1 + offset] = Some(a1 + offset);
                    }
                }
                if let Some(counts) = &mut counts {
                    *scanned += 2 * length as u64;
                    (a1..end_a).for_each(|at| counts.remove(a[at], 0));
                    (b1..end_b).for_each(|at| counts.remove(b[at], 1));
                }
            }
            if a0 == a1 || b0 == b1 {
                break;
            }
            let counts_here =
                counts.get_or_insert_with(|| Counts::new(&a[a0..a1], &b[b0..b1], scanned));
            let mut unique: Vec<(usize, usize)> = std::mem::take(&mut counts_here.candidates)
                .into_iter()
                .filter(|id| counts_here.of[id] == [1, 1])
                .filter_map(|id| Some((in_a.only_in(id, a0, a1)?, in_b.only_in(id, b0, b1)?)))
                .collect();
            unique.sort_unstable();
            let anchors = increasing(&unique);
            if anchors.is_empty() {
                break;
            }
            let mut children = Vec::new();
            let (mut from_a, mut from_b) = (a0, b0);
            for &(index_a, index_b) in &anchors {
                matched[index_b] = Some(index_a);
                children.push(((from_a, index_a), (from_b, index_b)));
                (from_a, from_b) = (index_a + 1, index_b + 1);
            }
            children.push(((from_a, a1), (from_b, b1)));
            let last = children.len() - 1;
            let mut live: Vec<(usize, Range)> = children
                .into_iter()
                .enumerate()
                .filter(|(_, (a, b))| a.0 < a.1 && b.0 < b.1)
                .map(|(at, (a, b))| {
                    let range = Range {
                        a,
                        b,
                        left_fixed: at > 0 || left_fixed,
                        right_fixed: at < last || right_fixed,
                    };
                    (at, range)
                })
                .collect();
            let Some(biggest) = (0..live.len()).max_by_key(|&at| {
                live[at].1.a.1 - live[at].1.a.0 + live[at].1.b.1 - live[at].1.b.0
            }) else {
                break;
            };
            let (_, keep) = live.swap_remove(biggest);
            ranges.extend(live.into_iter().map(|(_, range)| range));
            *scanned += (a1 - a0 - (keep.a.1 - keep.a.0) + b1 - b0 - (keep.b.1 - keep.b.0)) as u64;
            (a0..keep.a.0)
                .chain(keep.a.1..a1)
                .for_each(|at| counts_here.remove(a[at], 0));
            (b0..keep.b.0)
                .chain(keep.b.1..b1)
                .for_each(|at| counts_here.remove(b[at], 1));
            (a0, a1) = keep.a;
            (b0, b1) = keep.b;
            (left_fixed, right_fixed) = (keep.left_fixed, keep.right_fixed);
        }
    }
    matched
}

/// The longest subsequence of `pairs`, sorted by their first index, whose second index increases.
fn increasing(pairs: &[(usize, usize)]) -> Vec<(usize, usize)> {
    // `tails[k]`: the pair ending the best increasing subsequence of length k + 1 found so far.
    let mut tails: Vec<usize> = Vec::new();
    let mut previous: Vec<Option<usize>> = vec![None; pairs.len()];
    for (index, &(_, second)) in pairs.iter().enumerate() {
        let length = tails.partition_point(|&tail| pairs[tail].1 < second);
        previous[index] = length.checked_sub(1).map(|before| tails[before]);
        if length == tails.len() {
            tails.push(index);
        } else {
            tails[length] = index;
        }
    }
    let mut sequence = Vec::with_capacity(tails.len());
    let mut at = tails.last().copied();
    while let Some(index) = at {
        sequence.push(pairs[index]);
        at = previous[index];
    }
    sequence.reverse();
    sequence
}

/// `matched` with every match outside a run of `MIN_RUN` consecutive matches removed.
fn keep_runs(matched: &[Option<usize>]) -> Vec<Option<usize>> {
    let mut kept = vec![None; matched.len()];
    let mut start = 0;
    while start < matched.len() {
        let Some(first) = matched[start] else {
            start += 1;
            continue;
        };
        let mut end = start + 1;
        while end < matched.len() && matched[end] == Some(first + (end - start)) {
            end += 1;
        }
        if end - start >= MIN_RUN {
            kept[start..end].copy_from_slice(&matched[start..end]);
        }
        start = end;
    }
    kept
}
