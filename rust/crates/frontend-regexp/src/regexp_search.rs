//! The search for one constant pattern's match, written as two deterministic automata: one reads
//! forwards to the end of the match `__typeudon_regex_find` finds, keeping the states in the order
//! a backtracking matcher tries them, and one reads back from there to the leftmost start of a
//! match that ends at it, which is where that match starts.

use crate::regexp_code::dispatch;
use crate::regexp_dfa::{condition, consumed, partition, word};
use crate::regexp_program::{ANY, ANY_ALL, BOL, CHAR, CLASS, CLEAR, EOL, JMP, MATCH, SAVE, SPLIT};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write as _;

/// The states and tested ranges a written search may have, as for `test` (regexp_dfa.rs).
const MAX_STATES: usize = 32;
const MAX_RANGES: usize = 160;

/// A written search.
pub(crate) struct Search {
    pub source: String,
    /// Whether it reads only a bounded distance past the end of its match.
    pub bounded: bool,
}

/// What the positions `seeds`, in their order, reach without reading a unit: the instructions
/// that read one, in order, up to the end of the program, which cuts off the ones after it.
struct Closure {
    matched: bool,
    reads: Vec<usize>,
}

/// `None` for an instruction a search does not model.
fn closure(program: &[i32], seeds: &[usize], start: bool, end: bool) -> Option<Closure> {
    let mut found = Closure {
        matched: false,
        reads: Vec::new(),
    };
    let mut seen = BTreeSet::new();
    for &seed in seeds {
        let mut pending = vec![seed];
        while let Some(pc) = pending.pop() {
            if !seen.insert(pc) {
                continue;
            }
            match *program.get(pc)? {
                MATCH => {
                    found.matched = true;
                    return Some(found);
                }
                CHAR | ANY | ANY_ALL | CLASS => found.reads.push(pc),
                SPLIT => pending.extend([word(program, pc + 2)?, word(program, pc + 1)?]),
                JMP => pending.push(word(program, pc + 1)?),
                SAVE => pending.push(pc + 2),
                CLEAR => pending.push(pc + 3),
                BOL => pending.extend(start.then_some(pc + 1)),
                EOL => pending.extend(end.then_some(pc + 1)),
                _ => return None,
            }
        }
    }
    Some(found)
}

/// The numbers of the states of an automaton, in the order they are met.
struct States<K> {
    numbers: BTreeMap<K, usize>,
    pending: VecDeque<K>,
}

impl<K: Clone + Ord> States<K> {
    fn new() -> Self {
        Self {
            numbers: BTreeMap::new(),
            pending: VecDeque::new(),
        }
    }

    fn number(&mut self, key: K) -> Option<usize> {
        let count = self.numbers.len();
        let number = *self.numbers.entry(key.clone()).or_insert(count);
        if number == count {
            if count >= MAX_STATES {
                return None;
            }
            self.pending.push_back(key);
        }
        Some(number)
    }
}

/// One `if` chain over the unit, running the code of the place it leads to.
fn branch(out: &mut String, branches: &[(String, Vec<(u32, u32)>)], otherwise: &str) {
    for (code, ranges) in branches {
        let _ = write!(out, "if ({}) {{ {code} }} else ", condition(ranges));
    }
    let _ = write!(out, "{{ {otherwise} }}");
}

/// The forward automaton: the arms of its states, the states a search starts in at the start of
/// a text and elsewhere, and whether a match found is read past by a bounded distance only.
fn forward(program: &[i32], ranges_left: &mut usize) -> Option<(Vec<String>, [usize; 2], bool)> {
    // The positions to resume at, whether a match was found before, and whether at the start.
    let mut states = States::new();
    let first = [
        states.number((vec![0], false, true))?,
        states.number((vec![0], false, false))?,
    ];
    let mut arms = Vec::new();
    // The states that read on after a match without finding another, and where they lead.
    let mut beyond: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    while let Some((seeds, found, start)) = states.pending.pop_front() {
        let reached = closure(program, &seeds, start, false)?;
        let ends = closure(program, &seeds, start, true)?.matched;
        // Past the start, a pattern anchored there has nothing to begin: each later position
        // would be this state again, so the search ends here.
        if !start && !found && !ends && !reached.matched && reached.reads.is_empty() && seeds == [0]
        {
            arms.push("state = -1;".to_owned());
            continue;
        }
        let found_now = found || reached.matched;
        let reads = reached
            .reads
            .iter()
            .map(|&pc| consumed(program, pc))
            .collect::<Option<Vec<_>>>()?;
        let classes: Vec<&[(u32, u32)]> = reads.iter().map(|(ranges, _)| &ranges[..]).collect();
        let number = arms.len();
        let mut targets = Vec::new();
        let (branches, otherwise) = partition(&classes, |taken| {
            let mut after: Vec<usize> = reads
                .iter()
                .zip(taken)
                .filter(|(_, taken)| **taken)
                .map(|((_, after), _)| *after)
                .collect();
            if !found_now {
                after.push(0);
            }
            if after.is_empty() {
                return Some("state = -1;".to_owned());
            }
            let next = states.number((after, found_now, false))?;
            targets.push(next);
            Some(format!("state = {next};"))
        })?;
        *ranges_left =
            ranges_left.checked_sub(branches.iter().map(|(_, ranges)| ranges.len()).sum())?;
        if found && !reached.matched {
            beyond.insert(number, targets);
        }
        let mut arm = String::from("if (position >= length) { ");
        if ends {
            arm.push_str("end = position; ");
        }
        arm.push_str("state = -1; } else { ");
        if reached.matched {
            arm.push_str("end = position; ");
        }
        arm.push_str("const unit = text.charCodeAt(position); position++; ");
        branch(&mut arm, &branches, &otherwise);
        arm.push_str(" }");
        arms.push(arm);
    }
    Some((arms, first, !cycles(beyond)))
}

/// Whether `graph` has a cycle among its own nodes.
fn cycles(mut graph: BTreeMap<usize, Vec<usize>>) -> bool {
    loop {
        let leaves: Vec<usize> = graph
            .iter()
            .filter(|(_, next)| next.iter().all(|node| !graph.contains_key(node)))
            .map(|(&node, _)| node)
            .collect();
        if leaves.is_empty() {
            return !graph.is_empty();
        }
        for node in leaves {
            graph.remove(&node);
        }
    }
}

/// An instruction that reads a unit, as the backward automaton sees it.
struct Node {
    ranges: Vec<(u32, u32)>,
    /// The instructions that may read the next unit.
    next: BTreeSet<usize>,
    /// Whether a match may end after its unit, inside a text and at its end.
    last: [bool; 2],
}

fn nodes(program: &[i32]) -> Option<BTreeMap<usize, Node>> {
    let mut nodes = BTreeMap::new();
    let mut pc = 0;
    while pc < program.len() {
        if let Some((ranges, after)) = consumed(program, pc) {
            let inside = every(program, after, false, false)?;
            let end = every(program, after, false, true)?;
            nodes.insert(
                pc,
                Node {
                    ranges,
                    next: inside.0,
                    last: [inside.1, end.1],
                },
            );
            pc = after;
        } else {
            pc += match program[pc] {
                SPLIT | CLEAR => 3,
                JMP | SAVE => 2,
                MATCH | BOL | EOL => 1,
                _ => return None,
            };
        }
    }
    Some(nodes)
}

/// The instructions that read a unit and are reached from `pc` by any order, and whether the end
/// of the program is.
fn every(program: &[i32], pc: usize, start: bool, end: bool) -> Option<(BTreeSet<usize>, bool)> {
    let mut reads = BTreeSet::new();
    let mut matched = false;
    let mut seen = BTreeSet::new();
    let mut pending = vec![pc];
    while let Some(pc) = pending.pop() {
        if !seen.insert(pc) {
            continue;
        }
        match *program.get(pc)? {
            MATCH => matched = true,
            CHAR | ANY | ANY_ALL | CLASS => {
                reads.insert(pc);
            }
            SPLIT => pending.extend([word(program, pc + 1)?, word(program, pc + 2)?]),
            JMP => pending.push(word(program, pc + 1)?),
            SAVE => pending.push(pc + 2),
            CLEAR => pending.push(pc + 3),
            BOL => pending.extend(start.then_some(pc + 1)),
            EOL => pending.extend(end.then_some(pc + 1)),
            _ => return None,
        }
    }
    Some((reads, matched))
}

/// The backward automaton: the arms of its states, and the states it starts in when the match
/// ends inside the text and at its end (-1 when nothing can be read).
fn backward(program: &[i32], ranges_left: &mut usize) -> Option<(Vec<String>, [i32; 2])> {
    let nodes = nodes(program)?;
    let starts = [
        every(program, 0, false, false)?.0,
        every(program, 0, true, false)?.0,
    ];
    // The instructions that may have read the unit before the position.
    let mut states = States::new();
    let mut first = [-1, -1];
    for (end, number) in first.iter_mut().enumerate() {
        let last: BTreeSet<usize> = nodes
            .iter()
            .filter(|(_, node)| node.last[end])
            .map(|(&pc, _)| pc)
            .collect();
        if !last.is_empty() {
            *number = i32::try_from(states.number(last)?).ok()?;
        }
    }
    let mut arms = Vec::new();
    while let Some(set) = states.pending.pop_front() {
        let classes: Vec<&[(u32, u32)]> = set.iter().map(|pc| &nodes[pc].ranges[..]).collect();
        let (branches, otherwise) = partition(&classes, |taken| {
            let read: BTreeSet<usize> = set
                .iter()
                .zip(taken)
                .filter(|(_, taken)| **taken)
                .map(|(&pc, _)| pc)
                .collect();
            let mut code = String::new();
            if !read.is_disjoint(&starts[0]) {
                code.push_str("start = position; ");
            } else if !read.is_disjoint(&starts[1]) {
                code.push_str("if (position === 0) { start = 0; } ");
            }
            let before: BTreeSet<usize> = nodes
                .iter()
                .filter(|(_, node)| !node.next.is_disjoint(&read))
                .map(|(&pc, _)| pc)
                .collect();
            if before.is_empty() {
                code.push_str("state = -1;");
            } else {
                let _ = write!(code, "state = {};", states.number(before)?);
            }
            Some(code)
        })?;
        *ranges_left =
            ranges_left.checked_sub(branches.iter().map(|(_, ranges)| ranges.len()).sum())?;
        let mut arm = String::from("const unit = text.charCodeAt(position); ");
        branch(&mut arm, &branches, &otherwise);
        arms.push(arm);
    }
    Some((arms, first))
}

/// The search for `program` as the function `name` of a text and the position to search from,
/// which gives the start and end of the match, or none. `None` when the interpreter has to run it.
pub(crate) fn function(program: &[i32], name: &str) -> Option<Search> {
    let mut ranges_left = MAX_RANGES;
    let (ahead, [at_start, elsewhere], bounded) = forward(program, &mut ranges_left)?;
    let (back, [inside, at_end]) = backward(program, &mut ranges_left)?;
    // Whether the pattern matches the empty text at a position, by whether that is the start and
    // the end of the text.
    let mut empty = Vec::new();
    for (start, end) in [(false, false), (false, true), (true, false), (true, true)] {
        if every(program, 0, start, end)?.1 {
            empty.push(match (start, end) {
                (false, false) => "(end !== 0 && end !== length)",
                (false, true) => "(end !== 0 && end === length)",
                (true, false) => "(end === 0 && end !== length)",
                (true, true) => "(end === 0 && end === length)",
            });
        }
    }
    let mut out = format!(
        "function {name}(text: string, from: number): number[] {{\n\
         const length = text.length;\nif (from > length) {{ return []; }}\n\
         let state = from === 0 ? {at_start} : {elsewhere};\n\
         let end = -1;\nlet position = from;\nwhile (state >= 0) {{\n"
    );
    dispatch(&mut out, "state", &ahead, 0);
    out.push_str("\n}\nif (end < 0) { return []; }\n");
    let _ = writeln!(
        out,
        "let start = {};",
        if empty.is_empty() {
            "-1".to_owned()
        } else {
            format!("{} ? end : -1", empty.join(" || "))
        }
    );
    if !back.is_empty() {
        let _ = writeln!(
            out,
            "state = end === length ? {at_end} : {inside};\nposition = end;\n\
             while (state >= 0 && position > from) {{\nposition--;"
        );
        dispatch(&mut out, "state", &back, 0);
        out.push_str("\n}\n");
    }
    out.push_str("return [start, end];\n}\n");
    Some(Search {
        source: out,
        bounded,
    })
}
