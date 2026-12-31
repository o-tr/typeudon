//! The matcher that records groups, written for one constant pattern: each instruction of its
//! program (see regexp_program.rs) as code, so that a match reads no program. It backtracks in
//! the order `__typeudon_regex_capture_at` does, which looks it up by the program's identity and
//! keeps the programs this does not write (backreferences, lookarounds, code point classes).

use crate::regexp_dfa::{self, TRAILER, condition, consumed, literals, word};
use crate::regexp_program::{
    ANY, ANY_ALL, BOL, CHAR, CLASS, CLEAR, EOL, JMP, MATCH, PROGRESS, SAVE, SPLIT,
};
use crate::regexp_search;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

/// The instructions and class ranges a written matcher may have; a longer pattern keeps the
/// interpreter, whose size does not grow with the pattern.
const MAX_INSTRUCTIONS: usize = 96;
const MAX_RANGES: usize = 128;
/// Where the marker of `capture_at` is replaced by the lookups.
const MARKER: &str = "// [written matchers]";
/// Where the lookups that answer `test` go: in `__typeudon_regex_test`.
const TEST_MARKER: &str = "// [written tests]";
/// Where the lookups of the written searches go: in `find`, and in `find_memo` for the searches
/// that read a bounded distance past their match, which the memo has nothing to save.
const SEARCH_MARKER: &str = "// [written searches]";
const MEMO_MARKER: &str = "// [written bounded searches]";

/// The matcher's source for the program `source`, with the functions written for its regular
/// expression literals, and the names of those that answer `test` of a text alone.
pub fn automaton(source: &str, prefix: &str) -> (String, Vec<String>) {
    let mut written = BTreeMap::new();
    let mut searches = BTreeMap::new();
    let literals = literals(source);
    // Why the unprefixed name: the whole text is renamed to `prefix` at the end, once, since a
    // prefix that had to grow still starts with the unprefixed one.
    let tests = regexp_dfa::tests(&literals, "__typeudon_regex");
    for raw in literals {
        let Some((compiled, _)) = crate::regexp_test::compile_raw(&raw, true, false, true) else {
            continue;
        };
        let Some(end) = compiled.program.len().checked_sub(TRAILER) else {
            continue;
        };
        let identity = [compiled.program[end], compiled.program[end + 1]];
        let search = format!("{prefix}_search_{}_{}", identity[0], identity[1]);
        if let Some(function) = regexp_search::function(&compiled.program[..end], &search) {
            searches.insert(identity, (search, function));
        }
        // Why the slots too: a group under `{0}` has no instruction, yet is in the result.
        let slots = 2 * compiled.groups + 2;
        let name = format!("{prefix}_code_{}_{}_{slots}", identity[0], identity[1]);
        if let Some(function) = function(&compiled.program[..end], slots, &name) {
            written.insert((identity, slots), (name, function));
        }
    }
    let mut lookups = String::new();
    let mut functions = String::new();
    for (([high, low], slots), (name, function)) in written {
        let _ = write!(
            lookups,
            "if (!pruning && program[program.length - 5] === {high} && \
             program[program.length - 4] === {low} && slots === {slots}) {{ \
             return {name}(text, start); }}\n  "
        );
        functions.push_str(&function);
    }
    let mut found = String::new();
    let mut bounded = String::new();
    for ([high, low], (name, search)) in searches {
        let lookup = format!(
            "if (program[program.length - 5] === {high} && \
             program[program.length - 4] === {low}) {{ return {name}(text, from); }}\n  "
        );
        found.push_str(&lookup);
        if search.bounded {
            bounded.push_str(&lookup);
        }
        functions.push_str(&search.source);
    }
    let mut runtime = crate::regexp_test::AUTOMATON
        .replace(MARKER, lookups.trim_end())
        .replace(SEARCH_MARKER, found.trim_end())
        .replace(MEMO_MARKER, bounded.trim_end())
        .replace(TEST_MARKER, tests.lookups.trim_end());
    runtime.push_str(&functions);
    runtime.push_str(&tests.source);
    let renamed = |text: &str| text.replace("__typeudon_regex", prefix);
    (
        renamed(&runtime),
        tests.names.iter().map(|name| renamed(name)).collect(),
    )
}

#[derive(Clone)]
enum Instruction {
    /// Takes one unit of these.
    Take(Vec<(u32, u32)>),
    Split(usize, usize),
    Jump(usize),
    Save(usize),
    Clear(usize, usize),
    Progress(usize),
    /// An assertion that reads no unit, by its operation.
    Assert(i32),
    Match,
}

/// The instructions of `program` by position, each with the position after it.
fn decode(program: &[i32]) -> Option<BTreeMap<usize, (Instruction, usize)>> {
    let mut found = BTreeMap::new();
    let mut ranges_left = MAX_RANGES;
    let mut pc = 0;
    while pc < program.len() {
        let op = program[pc];
        let (instruction, next) = match op {
            CHAR | ANY | ANY_ALL | CLASS => {
                let (ranges, next) = consumed(program, pc)?;
                if op == CLASS {
                    ranges_left = ranges_left.checked_sub(ranges.len())?;
                }
                (Instruction::Take(ranges), next)
            }
            SPLIT => (
                Instruction::Split(word(program, pc + 1)?, word(program, pc + 2)?),
                pc + 3,
            ),
            JMP => (Instruction::Jump(word(program, pc + 1)?), pc + 2),
            SAVE => (Instruction::Save(word(program, pc + 1)?), pc + 2),
            CLEAR => (
                Instruction::Clear(word(program, pc + 1)?, word(program, pc + 2)?),
                pc + 3,
            ),
            PROGRESS => (Instruction::Progress(word(program, pc + 1)?), pc + 2),
            MATCH => (Instruction::Match, pc + 1),
            BOL | EOL | 8..=11 | 19 | 22 | 23 => (Instruction::Assert(op), pc + 1),
            _ => return None,
        };
        found.insert(pc, (instruction, next));
        pc = next;
    }
    // A `MATCH` before the end ends the body of a lookahead.
    (found.len() <= MAX_INSTRUCTIONS).then_some(found)
}

/// The greedy repetition of one unit at `pc`, as the units it takes and where it goes on.
fn run(
    instructions: &BTreeMap<usize, (Instruction, usize)>,
    pc: usize,
) -> Option<(&[(u32, u32)], usize)> {
    let (Instruction::Split(body, exit), next) = instructions.get(&pc)? else {
        return None;
    };
    let (Instruction::Take(ranges), back) = instructions.get(body)? else {
        return None;
    };
    let (Instruction::Jump(target), after) = instructions.get(back)? else {
        return None;
    };
    (body == next && *target == pc && exit == after).then_some((ranges.as_slice(), *exit))
}

/// The name of the local that holds the capture slot `slot`: the group positions of the result,
/// and the marks of repetitions above them.
fn local(slot: usize) -> String {
    format!("slot{slot}")
}

/// Writes `value` to `slot`, and keeps the old value where a choice may come back to it.
fn write_slot(out: &mut String, slots: &[usize], slot: usize, value: &str) -> Option<()> {
    let number = slots.binary_search(&slot).ok()?;
    let name = local(slot);
    let _ = write!(
        out,
        "if (stack.length > 0) {{ stack.push({name}, {}); }}\n{name} = {value};\n",
        -1 - i64::try_from(number).ok()?
    );
    Some(())
}

const FAIL: &str = "block = -1; continue;";

/// The code from the instruction at `leader` to the next branch or block.
fn block(
    instructions: &BTreeMap<usize, (Instruction, usize)>,
    leaders: &BTreeMap<usize, usize>,
    slots: &[usize],
    result: usize,
    leader: usize,
) -> Option<String> {
    let number = |pc: usize| leaders.get(&pc).copied();
    let mut out = String::new();
    let mut pc = leader;
    loop {
        if let Some((ranges, exit)) = run(instructions, pc) {
            // One choice stands for every count of the repetition: the position it gave back to,
            // down to where it started.
            let _ = write!(
                out,
                "const from = position;\n\
                 while (position < length) {{ const unit = text.charCodeAt(position); \
                 if (!({})) {{ break; }} position++; }}\n\
                 if (position > from) {{ stack.push(from, position, {}); }}\n\
                 block = {}; continue;",
                condition(ranges),
                2 * number(exit)? + 1,
                number(exit)?
            );
            return Some(out);
        }
        let (instruction, next) = instructions.get(&pc)?;
        match instruction {
            Instruction::Take(ranges) => {
                let _ = write!(
                    out,
                    "if (position >= length) {{ {FAIL} }}\n\
                     {{ const unit = text.charCodeAt(position); if (!({})) {{ {FAIL} }} }}\n\
                     position++;\n",
                    condition(ranges)
                );
            }
            Instruction::Split(first, second) => {
                let _ = write!(
                    out,
                    "stack.push(position, {});\nblock = {}; continue;",
                    2 * number(*second)?,
                    number(*first)?
                );
                return Some(out);
            }
            Instruction::Jump(target) => {
                let _ = write!(out, "block = {}; continue;", number(*target)?);
                return Some(out);
            }
            Instruction::Save(slot) => write_slot(&mut out, slots, *slot, "position")?,
            Instruction::Clear(first, last) => {
                for slot in *first..=*last {
                    write_slot(&mut out, slots, slot, "-1")?;
                }
            }
            Instruction::Progress(mark) => {
                let _ = writeln!(out, "if ({} === position) {{ {FAIL} }}", local(*mark));
            }
            Instruction::Assert(op) => {
                let test = match *op {
                    BOL => "position !== 0".to_owned(),
                    EOL => "position !== length".to_owned(),
                    _ => format!("!__typeudon_regex_holds({op}, text, position)"),
                };
                let _ = writeln!(out, "if ({test}) {{ {FAIL} }}");
            }
            Instruction::Match => {
                let values: Vec<String> = ["start".to_owned(), "position".to_owned()]
                    .into_iter()
                    .chain((2..result).map(|slot| {
                        if slots.binary_search(&slot).is_ok() {
                            local(slot)
                        } else {
                            "-1".to_owned()
                        }
                    }))
                    .collect();
                let _ = write!(out, "return [{}];", values.join(", "));
                return Some(out);
            }
        }
        pc = *next;
        if let Some(following) = number(pc) {
            let _ = write!(out, "block = {following}; continue;");
            return Some(out);
        }
    }
}

/// The branch on the block number, halving so that each takes few comparisons.
pub(crate) fn dispatch(out: &mut String, variable: &str, arms: &[String], first: usize) {
    match arms {
        [only] => out.push_str(only),
        _ => {
            let half = arms.len() / 2;
            let _ = writeln!(out, "if ({variable} < {}) {{", first + half);
            dispatch(out, variable, &arms[..half], first);
            out.push_str("\n} else {\n");
            dispatch(out, variable, &arms[half..], first + half);
            out.push_str("\n}");
        }
    }
}

/// The source of the function `name` that does what `capture_at` does for `program`, or `None`
/// when the interpreter has to run it.
fn function(program: &[i32], result: usize, name: &str) -> Option<String> {
    let instructions = decode(program)?;
    if instructions
        .iter()
        .any(|(_, (op, next))| matches!(op, Instruction::Match) && *next != program.len())
    {
        return None;
    }
    let mut starts = BTreeSet::from([0]);
    let mut slots = BTreeSet::new();
    for (&pc, (instruction, _)) in &instructions {
        if let Some((_, exit)) = run(&instructions, pc) {
            starts.extend([pc, exit]);
            continue;
        }
        match instruction {
            Instruction::Split(first, second) => starts.extend([*first, *second]),
            Instruction::Jump(target) => {
                starts.insert(*target);
            }
            Instruction::Save(slot) => {
                slots.insert(*slot);
            }
            Instruction::Clear(first, last) => slots.extend(*first..=*last),
            Instruction::Progress(mark) => {
                slots.insert(*mark);
            }
            _ => {}
        }
    }
    // The body and the jump of a run are only reached through it.
    for pc in instructions.keys().copied().collect::<Vec<_>>() {
        if run(&instructions, pc).is_some()
            && let Some((Instruction::Split(body, _), _)) = instructions.get(&pc)
        {
            starts.remove(body);
        }
    }
    let leaders: BTreeMap<usize, usize> = starts.iter().copied().zip(0..).collect();
    let slots: Vec<usize> = slots.into_iter().filter(|&slot| slot >= 2).collect();
    let arms = leaders
        .keys()
        .map(|&leader| block(&instructions, &leaders, &slots, result, leader))
        .collect::<Option<Vec<_>>>()?;
    let mut out = format!(
        "function {name}(text: string, start: number): number[] {{\n\
         const length = text.length;\nconst stack: number[] = [];\n"
    );
    for &slot in &slots {
        let _ = writeln!(out, "let {} = -1;", local(slot));
    }
    out.push_str(
        "let position = start;\nlet block = 0;\nwhile (true) {\nif (block < 0) {\n\
         if (stack.length === 0) { return []; }\nconst tag = stack.pop() ?? 0;\n",
    );
    if !slots.is_empty() {
        let restores: Vec<String> = slots
            .iter()
            .map(|&slot| format!("{} = stack.pop() ?? -1;", local(slot)))
            .collect();
        out.push_str("if (tag < 0) {\nconst restored = -1 - tag;\n");
        dispatch(&mut out, "restored", &restores, 0);
        out.push_str("\ncontinue;\n}\n");
    }
    out.push_str(
        "block = tag >> 1;\nposition = stack.pop() ?? 0;\n\
         if ((tag & 1) === 1) {\nconst from = stack.pop() ?? 0;\nposition--;\n\
         if (position > from) { stack.push(from, position, tag); }\n}\ncontinue;\n}\n",
    );
    dispatch(&mut out, "block", &arms, 0);
    out.push_str("\n}\n}\n");
    Some(out)
}
