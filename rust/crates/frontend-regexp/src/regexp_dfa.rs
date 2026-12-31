//! A matcher written for one constant pattern: the deterministic automaton of its program (see
//! regexp_program.rs) as a loop with one branch per state, which answers `test` without building
//! state lists or reading the program.

use crate::regexp_program::{
    ANY, ANY_ALL, BOL, CHAR, CLASS, CLEAR, EOL, JMP, MATCH, PROGRESS, Plain, SAVE, SPLIT,
};
use oxc_ast::ast::RegExpLiteral;
use oxc_ast_visit::Visit;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write as _;

/// The states and branches a written matcher may have; a pattern that needs more keeps the
/// interpreter, whose size does not grow with the pattern.
const MAX_STATES: usize = 32;
const MAX_BRANCHES: usize = 128;
const LAST_UNIT: u32 = 0xffff;
/// The words after the program's last instruction (its identity, `first_units` and the anchor).
pub(crate) const TRAILER: usize = 5;

/// The name of the matcher written for the literal `raw`, which the lowering computes again.
pub fn name(prefix: &str, raw: &str) -> String {
    let mut name = format!("{prefix}_dfa_");
    for byte in raw.bytes() {
        let _ = write!(name, "{byte:02x}");
    }
    name
}

/// What a set of program positions reaches without reading a unit.
struct Closure {
    accepts: bool,
    /// The instructions that read a unit: their position, the units they take, and where they go.
    reads: Vec<(Vec<(u32, u32)>, usize)>,
}

pub(crate) fn word(program: &[i32], at: usize) -> Option<usize> {
    usize::try_from(*program.get(at)?).ok()
}

/// `None` for an instruction this automaton does not model.
fn closure(program: &[i32], seeds: &BTreeSet<usize>, start: bool, end: bool) -> Option<Closure> {
    let mut found = Closure {
        accepts: false,
        reads: Vec::new(),
    };
    let mut seen = BTreeSet::new();
    let mut pending: Vec<usize> = std::iter::once(0).chain(seeds.iter().copied()).collect();
    while let Some(pc) = pending.pop() {
        if !seen.insert(pc) {
            continue;
        }
        match *program.get(pc)? {
            MATCH => found.accepts = true,
            CHAR | ANY | ANY_ALL | CLASS => found.reads.push(consumed(program, pc)?),
            SPLIT => pending.extend([word(program, pc + 1)?, word(program, pc + 2)?]),
            JMP => pending.push(word(program, pc + 1)?),
            // Captures and the progress check of a repetition are the backtracking matcher's.
            SAVE | PROGRESS => pending.push(pc + 2),
            CLEAR => pending.push(pc + 3),
            BOL => pending.extend(start.then_some(pc + 1)),
            EOL => pending.extend(end.then_some(pc + 1)),
            _ => return None,
        }
    }
    Some(found)
}

/// The units the instruction at `pc` takes, and where it goes; `None` for one that takes none.
pub(crate) fn consumed(program: &[i32], pc: usize) -> Option<(Vec<(u32, u32)>, usize)> {
    Some(match *program.get(pc)? {
        CHAR => {
            let unit = u32::try_from(*program.get(pc + 1)?).ok()?;
            (vec![(unit, unit)], pc + 2)
        }
        ANY => (
            vec![(0, 9), (11, 12), (14, 0x2027), (0x202a, LAST_UNIT)],
            pc + 1,
        ),
        ANY_ALL => (vec![(0, LAST_UNIT)], pc + 1),
        CLASS => {
            let negated = *program.get(pc + 1)? != 0;
            let count = word(program, pc + 2)?;
            let mut ranges = Vec::with_capacity(count);
            for range in 0..count {
                let low = u32::try_from(*program.get(pc + 3 + 2 * range)?).ok()?;
                let high = u32::try_from(*program.get(pc + 4 + 2 * range)?).ok()?;
                ranges.push((low, high));
            }
            if negated {
                ranges = complement(ranges);
            }
            (ranges, pc + 3 + 2 * count)
        }
        _ => return None,
    })
}

/// The test that `unit` is in one of `ranges`.
pub(crate) fn condition(ranges: &[(u32, u32)]) -> String {
    let tests: Vec<String> = ranges
        .iter()
        .map(|&(low, high)| {
            if low == high {
                format!("unit === {low}")
            } else if low == 0 {
                format!("unit <= {high}")
            } else if high == LAST_UNIT {
                format!("unit >= {low}")
            } else {
                format!("(unit >= {low} && unit <= {high})")
            }
        })
        .collect();
    if tests.is_empty() {
        "unit < 0".to_owned()
    } else {
        tests.join(" || ")
    }
}

fn complement(mut ranges: Vec<(u32, u32)>) -> Vec<(u32, u32)> {
    ranges.sort_unstable();
    let mut left = Vec::new();
    let mut next = 0;
    for (low, high) in ranges {
        if low > next {
            left.push((next, low - 1));
        }
        next = next.max(high + 1);
    }
    if next <= LAST_UNIT {
        left.push((next, LAST_UNIT));
    }
    left
}

/// Where a unit leads.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Next {
    /// A match has been read.
    Found,
    /// No match can follow.
    Never,
    State(usize),
}

struct State {
    /// The units that lead to each place but `otherwise`, as sorted ranges.
    branches: Vec<(Next, Vec<(u32, u32)>)>,
    otherwise: Next,
    /// Whether the text may end here.
    ends: bool,
}

/// The places the units lead to, each with its sorted ranges, but the one with the most ranges,
/// which is reached without a test and is the second value. `place` is asked once for each
/// interval no class of `classes` divides, with which of them hold it.
#[allow(clippy::type_complexity)]
pub(crate) fn partition<T: Clone + Ord>(
    classes: &[&[(u32, u32)]],
    mut place: impl FnMut(&[bool]) -> Option<T>,
) -> Option<(Vec<(T, Vec<(u32, u32)>)>, T)> {
    let mut edges = BTreeSet::from([0]);
    for &(low, high) in classes.iter().copied().flatten() {
        edges.insert(low.min(LAST_UNIT));
        if high < LAST_UNIT {
            edges.insert(high + 1);
        }
    }
    let edges: Vec<u32> = edges.into_iter().collect();
    let mut targets: BTreeMap<T, Vec<(u32, u32)>> = BTreeMap::new();
    for (index, &low) in edges.iter().enumerate() {
        let high = edges.get(index + 1).map_or(LAST_UNIT, |next| next - 1);
        let taken: Vec<bool> = classes
            .iter()
            .map(|ranges| ranges.iter().any(|&(a, b)| a <= low && low <= b))
            .collect();
        let ranges = targets.entry(place(&taken)?).or_default();
        match ranges.last_mut() {
            Some(last) if last.1 + 1 == low => last.1 = high,
            _ => ranges.push((low, high)),
        }
    }
    let otherwise = targets
        .iter()
        .max_by_key(|(_, ranges)| ranges.len())
        .map(|(place, _)| place.clone())?;
    targets.remove(&otherwise);
    Some((targets.into_iter().collect(), otherwise))
}

/// The states reachable from the start of a text, or `None` when the program is not modelled or
/// its automaton is too large. An empty list is a pattern that matches every text.
fn automaton(program: &[i32]) -> Option<Vec<State>> {
    let program = program.get(..program.len().checked_sub(TRAILER)?)?;
    let start = (BTreeSet::new(), true);
    if closure(program, &start.0, true, false)?.accepts {
        return Some(Vec::new());
    }
    let mut numbers = BTreeMap::from([(start.clone(), 0)]);
    let mut pending = VecDeque::from([start]);
    let mut states = Vec::new();
    let mut branches_left = MAX_BRANCHES;
    while let Some((seeds, at_start)) = pending.pop_front() {
        let reached = closure(program, &seeds, at_start, false)?;
        let classes: Vec<&[(u32, u32)]> = reached
            .reads
            .iter()
            .map(|(ranges, _)| ranges.as_slice())
            .collect();
        let (branches, otherwise) = partition(&classes, |taken| {
            let after: BTreeSet<usize> = reached
                .reads
                .iter()
                .zip(taken)
                .filter(|(_, taken)| **taken)
                .map(|((_, after), _)| *after)
                .collect();
            let inside = closure(program, &after, false, false)?;
            Some(if inside.accepts {
                Next::Found
            } else if inside.reads.is_empty() && !closure(program, &after, false, true)?.accepts {
                Next::Never
            } else {
                let key = (after, false);
                let count = numbers.len();
                let number = *numbers.entry(key.clone()).or_insert(count);
                if number == count {
                    if count >= MAX_STATES {
                        return None;
                    }
                    pending.push_back(key);
                }
                Next::State(number)
            })
        })?;
        branches_left =
            branches_left.checked_sub(branches.iter().map(|(_, ranges)| ranges.len()).sum())?;
        states.push(State {
            branches,
            otherwise,
            ends: closure(program, &seeds, at_start, true)?.accepts,
        });
    }
    Some(states)
}

fn action(next: Next) -> String {
    match next {
        Next::Found => "return true;".to_owned(),
        Next::Never => "return false;".to_owned(),
        Next::State(number) => format!("state = {number};"),
    }
}

fn write_state(out: &mut String, state: &State) {
    for (next, ranges) in &state.branches {
        let _ = write!(
            out,
            "if ({}) {{ {} }} else ",
            condition(ranges),
            action(*next)
        );
    }
    let _ = write!(out, "{{ {} }}", action(state.otherwise));
}

/// The branch on the state number, halving so that a unit takes few comparisons.
fn write_dispatch(out: &mut String, states: &[State], first: usize) {
    match states {
        [only] => write_state(out, only),
        _ => {
            let half = states.len() / 2;
            let _ = write!(out, "if (state < {}) {{ ", first + half);
            write_dispatch(out, &states[..half], first);
            out.push_str(" } else { ");
            write_dispatch(out, &states[half..], first + half);
            out.push_str(" }");
        }
    }
}

/// The regular expression literals of `source`, as written.
pub(crate) fn literals(source: &str) -> BTreeSet<String> {
    #[derive(Default)]
    struct Literals(BTreeSet<String>);
    impl<'a> Visit<'a> for Literals {
        fn visit_reg_exp_literal(&mut self, literal: &RegExpLiteral<'a>) {
            self.0
                .extend(literal.raw.as_ref().map(|raw| raw.as_str().to_owned()));
        }
    }
    crate::shared_parse::with_recovered(source, |syntax| {
        let mut literals = Literals::default();
        literals.visit_program(&syntax.program);
        literals.0
    })
}

/// What answers `test` of the programs of constant patterns: the functions written for the
/// literals, their names, and the lookups by program identity through which `test` of a held
/// value reaches the same answer.
pub(crate) struct Tests {
    pub source: String,
    pub names: Vec<String>,
    pub lookups: String,
}

pub(crate) fn tests(literals: &BTreeSet<String>, prefix: &str) -> Tests {
    let mut out = String::new();
    let mut names = Vec::new();
    let mut answers = BTreeMap::new();
    for raw in literals {
        // The flags and patterns that `test` hands to the automaton: a `y` literal has none of
        // its own, since a sticky search tries its start only.
        let Some((compiled, _)) = crate::regexp_test::compile_raw(raw, true, false, false) else {
            continue;
        };
        if compiled.backtracks {
            continue;
        }
        let Some(end) = compiled.program.len().checked_sub(TRAILER) else {
            continue;
        };
        let identity = [compiled.program[end], compiled.program[end + 1]];
        if let Some(plain) = &compiled.plain {
            answers.insert(identity, plain_test(plain));
            continue;
        }
        let name = name(prefix, raw);
        if let Some(matcher) = self::source(&compiled.program, &name) {
            out.push_str(&matcher);
            answers.insert(identity, format!("{name}(text)"));
            names.push(name);
        }
    }
    let mut lookups = String::new();
    for ([high, low], answer) in answers {
        let _ = write!(
            lookups,
            "if (program[program.length - 5] === {high} && \
             program[program.length - 4] === {low}) {{ return {answer}; }}\n  "
        );
    }
    Tests {
        source: out,
        names,
        lookups,
    }
}

/// The string test of a pattern that matches one text only. Why every unit escaped: the text is
/// any string, and the result is source.
fn plain_test(plain: &Plain) -> String {
    let mut text = String::from("\"");
    for unit in plain.text.encode_utf16() {
        let _ = write!(text, "\\u{unit:04x}");
    }
    text.push('"');
    match (plain.at_start, plain.at_end) {
        (true, true) => format!("text === {text}"),
        (true, false) => format!("text.startsWith({text})"),
        (false, true) => format!("text.endsWith({text})"),
        (false, false) => format!("text.includes({text})"),
    }
}

/// The source of the function `name` that answers whether `program` matches somewhere in a text,
/// or `None` when the interpreter has to run it.
pub fn source(program: &[i32], name: &str) -> Option<String> {
    let states = automaton(program)?;
    let mut out = format!("function {name}(text: string): boolean {{\n");
    if states.is_empty() {
        out.push_str("return text.length >= 0;\n}\n");
        return Some(out);
    }
    out.push_str(
        "let state = 0;\nconst length = text.length;\n\
         for (let position = 0; position < length; position++) {\n\
         const unit = text.charCodeAt(position);\n",
    );
    write_dispatch(&mut out, &states, 0);
    out.push_str("\n}\n");
    let ends: Vec<String> = states
        .iter()
        .enumerate()
        .filter(|(_, state)| state.ends)
        .map(|(number, _)| format!("state === {number}"))
        .collect();
    let ends = if ends.is_empty() {
        "state < 0".to_owned()
    } else {
        ends.join(" || ")
    };
    let _ = write!(out, "return {ends};\n}}\n");
    Some(out)
}
