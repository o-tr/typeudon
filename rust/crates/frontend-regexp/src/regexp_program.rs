//! A regular expression pattern compiled to the program of a Thompson automaton, which
//! `regexp_test.ts` runs.
//!
//! Why only a subset: `test` asks whether some match exists, which does not depend on the order a
//! backtracking matcher tries its alternatives or on whether a quantifier is greedy, so an
//! automaton answers exactly as ECMAScript does, in time linear in the subject. `replace`,
//! `search` and `split` need the match found first, which the automaton gives when its states keep
//! the order of the matcher, except where a loop has a body that can match nothing
//! (`Compiled::empty_loop`): ECMAScript drops an iteration that consumed nothing, which an
//! automaton that visits a state once does not model; the backtracking matcher does, by the
//! `PROGRESS` check the program carries, so those callers give such a pattern to it. A group that captures is written as a pair
//! of `SAVE` instructions, which the automaton passes over and `replace` reads through a
//! backtracking run of the same program (`regexp_test.ts`). A form whose answer depends on a
//! backreference, a look-around or a flag is left out and compiles to `None`, so the source keeps
//! its old diagnostic. The pattern is read as UTF-16 code units, as ECMAScript reads it without
//! the `u` flag; with it, the pattern is read as code points and each character or class becomes
//! the sequences of units that encode it (`code_units`), so the matcher still reads units.
//!
//! The program is a list of numbers; an instruction is its opcode followed by its operands.

pub(crate) const MATCH: i32 = 0;
pub(crate) const CHAR: i32 = 1;
pub(crate) const ANY: i32 = 2;
pub(crate) const CLASS: i32 = 3;
pub(crate) const SPLIT: i32 = 4;
pub(crate) const JMP: i32 = 5;
pub(crate) const BOL: i32 = 6;
pub(crate) const EOL: i32 = 7;
const WORD_BOUNDARY: i32 = 8;
const NOT_WORD_BOUNDARY: i32 = 9;
const BOL_LINES: i32 = 10;
const EOL_LINES: i32 = 11;
pub(crate) const ANY_ALL: i32 = 12;
// Records the position in a capture slot, and clears a range of slots to undefined.
pub(crate) const SAVE: i32 = 13;
pub(crate) const CLEAR: i32 = 14;
// Matches the text a group captured, or nothing when it captured none. Its operands are the group
// and where a copy of the group's body starts (0 for none): the automaton reads that copy in its
// place, and the copy goes on to the instruction after the reference.
const BACKREF: i32 = 15;
// The same with `i`: its operands are the group, the ranges of the units the group can hold and
// of those that fold as one of them, and the pairs of such a unit and its `Canonicalize` where the
// two differ.
const BACKREF_FOLDED: i32 = 20;
// The same under `iu`, over code points: its ranges and pairs are of code points, and a pair maps
// one to the least code point of its simple case folding. Why not `BACKREF_FOLDED`: a captured
// code point may be a surrogate pair, which a comparison of units cannot fold as one.
const BACKREF_FOLDED_POINTS: i32 = 24;
// Fails when the position is the one the slot saved, which ends an iteration of a repetition that
// consumed nothing. The slot number is far above those of the groups, so a result never has it.
pub(crate) const PROGRESS: i32 = 18;
const LOOP_SLOTS: i32 = 1 << 20;
// Matches the sub-program that follows against the text from the position, as an assertion that
// consumes nothing: its operands are whether the assertion is negated and where the program goes on.
// Its first operand is `UNDECIDED` more than the flag when the body needs the captures of the
// match (a backreference, or a body matched backwards): the automaton cannot run it, and lets it
// hold.
const LOOKAHEAD: i32 = 16;
const UNDECIDED: i32 = 2;
// The same for the text before the position: its operands are whether it is negated, where the
// program goes on, and the fewest and most units its body matches (-1 for no bound), which are
// where the body may start.
const LOOKBEHIND: i32 = 17;
// Fails between the two units of a surrogate pair, where no code point starts.
const NOT_IN_PAIR: i32 = 19;
// Matches a code point in its ranges, which are sorted and apart: its operands are their count
// and the ranges. It reads the unit at the position, and the next one when the two are a pair;
// it is always followed by `ANY_ALL`, which a pair goes on to for its second unit and a single
// unit skips.
const CODE_POINT_CLASS: i32 = 21;
// `\b` and `\B` under `iu`. Why not `WORD_BOUNDARY`: its word test holds only the units of `\w`,
// while under `iu` the word characters also hold `ſ` and the Kelvin sign, which fold to one
// (`WordCharacters`, 22.2.2.9.4).
const FOLDED_WORD_BOUNDARY: i32 = 22;
const FOLDED_NOT_WORD_BOUNDARY: i32 = 23;
// Writes a slot the newest value of another slot: its operands are the slot written and the slot
// read. A group matched backwards closes at its start, and only then holds both ends.
const SAVE_FROM: i32 = 25;
// An instruction that reads the text before the position, and moves back over it, is its forward
// opcode plus this: the body of a lookbehind that holds a group or a backreference is emitted
// backwards, so that what it captures is what a backward match captures.
const BACKWARD: i32 = 32;

/// The longest program, and the most a counted repetition may repeat.
const MAX_PROGRAM: usize = 4096;
/// How deep groups, lookarounds and nested classes may nest. Why not only `MAX_PROGRAM`: it bounds
/// the output, while the parser, `emit` and the node drop recurse once per level of the input, so
/// a pattern of a few hundred thousand levels that compiles to three instructions overflowed the
/// stack, which `catch_unwind` cannot recover.
const MAX_NESTING: usize = 64;
const MAX_REPEAT: u32 = 256;

#[derive(Clone, Copy, Default)]
pub struct Flags {
    pub multiline: bool,
    pub dot_all: bool,
    pub ignore_case: bool,
    /// The `u` flag: the pattern and the subject are read as code points.
    pub unicode: bool,
    /// The `v` flag, which `unicode` comes with: a class is a set expression.
    pub unicode_sets: bool,
}

/// The program of a pattern, and how many groups of it capture.
pub struct Compiled {
    /// UTF-16 positions of unescaped slashes parsed as ordinary terms outside classes.
    pub(crate) source_slashes: Vec<usize>,
    /// Set when the pattern matches one fixed text and nothing else, which a string search
    /// finds without the matcher.
    pub plain: Option<Plain>,
    pub program: Vec<i32>,
    pub groups: usize,
    /// The `g` flag was present.
    pub global: bool,
    /// The `y` flag was present.
    pub sticky: bool,
    /// For each group in the order of its number, whether it may take no part in a match (inside
    /// an alternative or a repeat that may run no iteration), which leaves it undefined.
    pub optional_groups: Vec<bool>,
    /// Whether a group is named, which a replacement may refer to as `$<name>`.
    pub named: bool,
    /// The named groups and their numbers.
    pub names: Vec<(String, usize)>,
    /// Whether only the backtracking matcher runs the pattern: it has a backreference or a
    /// lookaround.
    pub backtracks: bool,
    /// Whether a backreference has no copy of its group for the automaton to read (it is a folded
    /// one, or its group holds a backreference, or the copies do not fit): the states a search
    /// proved dead are then not kept for this pattern, which is searched one start at a time.
    pub memo_blocked: bool,
    /// Whether a repetition has a body that can match nothing.
    pub empty_loop: bool,
}

/// The text a pattern of literal characters matches, and the anchors around it.
pub struct Plain {
    pub text: String,
    pub at_start: bool,
    pub at_end: bool,
}

fn plain(node: &Node, flags: Flags) -> Option<Plain> {
    let mut parts = match node {
        Node::Concat(parts) => parts.as_slice(),
        single => std::slice::from_ref(single),
    };
    let at_start = matches!(parts.first(), Some(Node::Start));
    if at_start {
        parts = &parts[1..];
    }
    let at_end = matches!(parts.last(), Some(Node::End));
    if at_end {
        parts = &parts[..parts.len() - 1];
    }
    // With `m` an anchor is a line's, and with `i` a character stands for its other cases.
    if flags.ignore_case || flags.multiline && (at_start || at_end) {
        return None;
    }
    let mut units = Vec::new();
    for part in parts {
        literal_units(part, &mut units)?;
    }
    Some(Plain {
        text: String::from_utf16(&units).ok()?,
        at_start,
        at_end,
    })
}

/// Appends the code units `node` matches, when it matches those only.
fn literal_units(node: &Node, units: &mut Vec<u16>) -> Option<()> {
    match node {
        Node::Empty => {}
        Node::Char(unit) => units.push(u16::try_from(*unit).ok()?),
        Node::Class(ranges, false) => match ranges.as_slice() {
            [(from, to)] if from == to => units.push(u16::try_from(*from).ok()?),
            _ => return None,
        },
        Node::Concat(parts) => {
            for part in parts {
                literal_units(part, units)?;
            }
        }
        _ => return None,
    }
    Some(())
}

thread_local! {
    /// The references `emit` wrote that wait for a copy of their group: where each is, and its group.
    static LOOSE_COPIES: std::cell::RefCell<Vec<(usize, usize)>> = const { std::cell::RefCell::new(Vec::new()) };
    /// Whether the last `compile` on this thread reached a set that `fold_ascii` refused. Why not
    /// a result type: `compile` is `None` for every pattern outside the subset, and only this
    /// refusal has a diagnostic of its own, which a size limit must not borrow.
    static FOLDING_REFUSED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

pub fn clear_folding_refusal() {
    FOLDING_REFUSED.with(|refused| refused.set(false));
}

/// Whether the last `compile` on this thread gave `None` because a set needs a case folding table.
pub fn refused_for_folding() -> bool {
    FOLDING_REFUSED.with(std::cell::Cell::get)
}

/// The programs named so far, by the words that name each.
type Named = std::collections::HashMap<[i32; 2], Vec<i32>>;

thread_local! {
    /// The programs of the compile that runs on this thread (`Scope`).
    static NAMED: std::cell::RefCell<Named> = std::cell::RefCell::default();
}

/// The programs that the attempts at one source have named. Why kept from one attempt to the next:
/// a later attempt may use the matcher functions an earlier one wrote.
#[derive(Default)]
pub struct Programs(Named);

/// While it lives, `compile` on this thread names programs among those of `programs`. Why not one
/// table for the process: only the programs of one source meet in a matcher, and a compiler that
/// runs for long would keep every program it has seen.
pub struct Scope<'a>(&'a mut Programs);

impl<'a> Scope<'a> {
    pub fn enter(programs: &'a mut Programs) -> Self {
        NAMED.with_borrow_mut(|named| std::mem::swap(named, &mut programs.0));
        Self(programs)
    }
}

impl Drop for Scope<'_> {
    fn drop(&mut self) {
        NAMED.with_borrow_mut(|named| std::mem::swap(named, &mut self.0.0));
    }
}

/// Whether `identity` names `program` alone among the programs of the compile. The matcher takes the
/// function written for a program by these words only, so a second program with the same ones
/// would run the first one's: its pattern is refused.
fn names_alone(named: &mut Named, identity: [i32; 2], program: &[i32]) -> bool {
    named
        .entry(identity)
        .or_insert_with(|| program.to_vec())
        .as_slice()
        == program
}

/// The words that name a program by its instructions, which the matcher looks up to run the
/// function written for them (regexp_code.rs): FNV-1a of 64 bits, as two words below 2^31.
pub(crate) fn identity(program: &[i32]) -> [i32; 2] {
    let hash = program
        .iter()
        .flat_map(|word| word.to_le_bytes())
        .fold(0xcbf2_9ce4_8422_2325_u64, |hash, byte| {
            (hash ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3)
        });
    let word = |shift: u32| i32::try_from((hash >> shift) & 0x7fff_ffff).expect("31 bits");
    [word(33), word(0)]
}

pub fn compile(pattern: &str, flags: Flags) -> Option<Compiled> {
    FOLDING_REFUSED.with(|refused| refused.set(false));
    let units: Vec<u16> = pattern.encode_utf16().collect();
    let declared = named_groups(&units);
    let mut parser = Parser {
        units: &units,
        at: 0,
        source_slashes: Vec::new(),
        groups: 0,
        total_groups: count_groups(&units),
        has_names: !declared.is_empty(),
        declared,
        backrefs: false,
        lookaheads: false,
        lookarounds: 0,
        unicode: flags.unicode,
        sets: flags.unicode_sets,
        ignore_case: flags.ignore_case,
        alternative_names: Vec::new(),
        depth: 0,
    };
    let node = parser.disjunction()?;
    if parser.at != units.len() {
        return None;
    }
    let mut program = Vec::new();
    let node = if flags.ignore_case && parser.backrefs {
        let mut held = vec![Vec::new(); parser.groups];
        group_units(&node, flags, &mut held);
        fold_backrefs(node, &held, flags.unicode)?
    } else {
        node
    };
    let node = if flags.unicode {
        // A match starts only where a code point does (`AdvanceStringIndex` moves past a whole
        // pair), so a search that moves on by one unit never starts one in the middle of a pair.
        program.push(NOT_IN_PAIR);
        code_units(node, flags)?
    } else {
        node
    };
    // Under `u` the folding of `i` is already in the code point sets `code_units` wrote.
    let emitted = Flags {
        ignore_case: flags.ignore_case && !flags.unicode,
        ..flags
    };
    LOOSE_COPIES.with(|copies| copies.borrow_mut().clear());
    emit(&node, emitted, false, &mut program)?;
    let memo_blocked = write_loose_copies(&node, emitted, &mut program)?;
    program.push(MATCH);
    let mut optional_groups = vec![false; parser.groups];
    mark_optional_groups(&node, false, &mut optional_groups);
    let fits = program.len() <= MAX_PROGRAM;
    // Read by the search loops from the end, where no instruction runs into it. The matcher
    // knows the program's own end by it: `TRAILER` words before the length.
    let [first, second] = first_units(&node, flags).map_or([-1, -1], |units| {
        let at = |index: usize| units.get(index).map_or(-1, |&unit| i32::from(unit));
        [at(0), at(1)]
    });
    let [high, low] = identity(&program);
    if !fits || !NAMED.with_borrow_mut(|named| names_alone(named, [high, low], &program)) {
        return None;
    }
    program.extend([high, low, first, second, i32::from(anchored(&node, flags))]);
    Some(Compiled {
        source_slashes: parser.source_slashes,
        plain: plain(&node, flags),
        program,
        global: false,
        sticky: false,
        groups: parser.groups,
        optional_groups,
        named: !parser.declared.is_empty(),
        names: parser.declared.clone(),
        backtracks: parser.backrefs || parser.lookaheads,
        memo_blocked,
        empty_loop: has_empty_loop(&node),
    })
}

/// The one or two code units that every match of `node` starts with, when it cannot be empty and
/// there are no more than two: a search then tries only the positions that hold one.
fn first_units(node: &Node, flags: Flags) -> Option<Vec<u16>> {
    let units = |ranges: &[(u32, u32)]| {
        let mut units = Vec::new();
        for &(from, to) in ranges {
            for point in from..=to.min(from.saturating_add(2)) {
                let unit = u16::try_from(point).ok()?;
                // A surrogate is half of a code point, which a search by text need not find.
                if (0xd800..=0xdfff).contains(&unit) {
                    return None;
                }
                units.push(unit);
                // With `i` a letter stands for both its cases. Without `u`, no unit above ASCII
                // folds to one in it; which units fold to another above it is not listed here.
                // With `u` the case variants are already in the set.
                if flags.ignore_case && !flags.unicode {
                    let byte = u8::try_from(unit).ok().filter(u8::is_ascii)?;
                    if byte.is_ascii_alphabetic() {
                        units.push(u16::from(byte ^ 0x20));
                    }
                }
            }
        }
        units.sort_unstable();
        units.dedup();
        (units.len() <= 2).then_some(units)
    };
    match node {
        Node::Char(point) => units(&[(*point, *point)]),
        Node::Class(ranges, false) => units(ranges),
        Node::Group(inner, _) => first_units(inner, flags),
        Node::Repeat(inner, min, _, _) if *min > 0 => first_units(inner, flags),
        Node::Concat(parts) => {
            let part = parts.iter().find(|part| {
                !matches!(
                    part,
                    Node::Empty
                        | Node::Start
                        | Node::End
                        | Node::WordBoundary(_)
                        | Node::FoldedWordBoundary(_)
                        | Node::NotInPair
                        | Node::Look(..)
                        | Node::LookBehind(..)
                )
            })?;
            first_units(part, flags)
        }
        Node::Alternation(choices) => {
            let mut all = Vec::new();
            for choice in choices {
                all.extend(first_units(choice, flags)?);
            }
            all.sort_unstable();
            all.dedup();
            (all.len() <= 2).then_some(all)
        }
        _ => None,
    }
}

/// Whether every match of `node` starts at the start of the text.
fn anchored(node: &Node, flags: Flags) -> bool {
    match node {
        Node::Start => !flags.multiline,
        Node::Group(inner, _) => anchored(inner, flags),
        Node::Repeat(inner, min, _, _) if *min > 0 => anchored(inner, flags),
        Node::Concat(parts) => parts
            .iter()
            .find(|part| !matches!(part, Node::Empty | Node::NotInPair))
            .is_some_and(|part| anchored(part, flags)),
        Node::Alternation(choices) => choices.iter().all(|choice| anchored(choice, flags)),
        _ => false,
    }
}

/// Whether the node can match the empty string.
fn nullable(node: &Node) -> bool {
    match node {
        Node::Empty
        | Node::Start
        | Node::End
        | Node::WordBoundary(_)
        | Node::FoldedWordBoundary(_)
        | Node::NotInPair
        | Node::BackRef(_)
        | Node::FoldedBackRef(..)
        | Node::Look(..)
        | Node::LookBehind(..) => true,
        Node::Char(_) | Node::Any | Node::Class(..) | Node::CodePointClass(_) => false,
        Node::Group(inner, _) => nullable(inner),
        Node::Concat(parts) => parts.iter().all(nullable),
        Node::Alternation(alternatives) => alternatives.iter().any(nullable),
        Node::Repeat(inner, min, _, _) => *min == 0 || nullable(inner),
    }
}

/// How many groups the pattern has that capture: a `(` that is not escaped, not in a class and
/// not followed by `?`.
fn count_groups(units: &[u16]) -> usize {
    let mut count = 0;
    let mut in_class = false;
    let mut at = 0;
    while at < units.len() {
        match char::from_u32(u32::from(units[at])) {
            Some('\\') => at += 1,
            Some('[') => in_class = true,
            Some(']') => in_class = false,
            Some('(') if !in_class && units.get(at + 1) != Some(&u16::from(b'?')) => count += 1,
            // A named group captures like a numbered one; a lookbehind does not.
            Some('(')
                if !in_class
                    && units.get(at + 1) == Some(&u16::from(b'?'))
                    && units.get(at + 2) == Some(&u16::from(b'<'))
                    && !matches!(units.get(at + 3), Some(&unit) if unit == u16::from(b'=') || unit == u16::from(b'!')) =>
            {
                count += 1;
            }
            _ => {}
        }
        at += 1;
    }
    count
}

/// The named groups of a pattern with their numbers, counted as `count_groups` counts.
fn named_groups(units: &[u16]) -> Vec<(String, usize)> {
    let (mut found, mut count, mut in_class, mut at) = (Vec::new(), 0, false, 0);
    while at < units.len() {
        match char::from_u32(u32::from(units[at])) {
            Some('\\') => at += 1,
            Some('[') => in_class = true,
            Some(']') => in_class = false,
            Some('(') if !in_class => match (units.get(at + 1), units.get(at + 2)) {
                (Some(&question), Some(&angle))
                    if question == u16::from(b'?')
                        && angle == u16::from(b'<')
                        && !matches!(units.get(at + 3), Some(&unit) if unit == u16::from(b'=') || unit == u16::from(b'!')) =>
                {
                    count += 1;
                    let name: String = units[at + 3..]
                        .iter()
                        .map_while(|&unit| char::from_u32(u32::from(unit)))
                        .take_while(|&c| c != '>')
                        .collect();
                    found.push((name, count));
                }
                (Some(&question), _) if question != u16::from(b'?') => count += 1,
                (None, _) => count += 1,
                _ => {}
            },
            _ => {}
        }
        at += 1;
    }
    found
}

/// The fewest units `node` matches and the most, `None` when a repetition has no bound.
fn lengths(node: &Node) -> Option<(usize, Option<usize>)> {
    match node {
        Node::Empty
        | Node::Start
        | Node::End
        | Node::WordBoundary(_)
        | Node::FoldedWordBoundary(_)
        | Node::NotInPair
        | Node::Look(..)
        | Node::LookBehind(..) => Some((0, Some(0))),
        Node::Char(_) | Node::Any | Node::Class(..) => Some((1, Some(1))),
        // A code point above U+FFFF is a pair of units.
        Node::CodePointClass(ranges) => {
            let astral = ranges.iter().any(|&(_, high)| high > 0xffff);
            Some((1, Some(if astral { 2 } else { 1 })))
        }
        Node::Concat(parts) => {
            let (mut fewest, mut most) = (0usize, Some(0usize));
            for part in parts {
                let (low, high) = lengths(part)?;
                fewest = fewest.checked_add(low)?;
                most = match (most, high) {
                    (Some(most), Some(high)) => Some(most.checked_add(high)?),
                    _ => None,
                };
            }
            Some((fewest, most))
        }
        Node::Alternation(alternatives) => {
            let mut all = alternatives.iter().map(lengths);
            let (mut fewest, mut most) = all.next()??;
            for each in all {
                let (low, high) = each?;
                fewest = fewest.min(low);
                most = most.zip(high).map(|(most, high)| most.max(high));
            }
            Some((fewest, most))
        }
        Node::Repeat(inner, min, max, _) => {
            let (low, high) = lengths(inner)?;
            let fewest = low.checked_mul(usize::try_from(*min).ok()?)?;
            let most = match (high, max) {
                (Some(0), _) => Some(0),
                (Some(high), Some(max)) => Some(high.checked_mul(usize::try_from(*max).ok()?)?),
                _ => None,
            };
            Some((fewest, most))
        }
        _ => None,
    }
}

/// Marks in `marks` (by group number less one) each group of `node` that may take no part in a
/// match: it is in an alternative, or in the body of a repetition that takes no iteration.
fn mark_optional_groups(node: &Node, optional: bool, marks: &mut [bool]) {
    match node {
        Node::Group(inner, number) => {
            marks[number - 1] = optional;
            mark_optional_groups(inner, optional, marks);
        }
        Node::Concat(parts) => {
            for part in parts {
                mark_optional_groups(part, optional, marks);
            }
        }
        Node::Alternation(alternatives) => {
            for alternative in alternatives {
                mark_optional_groups(alternative, true, marks);
            }
        }
        Node::Repeat(inner, min, _, _) => mark_optional_groups(inner, optional || *min == 0, marks),
        // Why a negative lookahead counts as optional: its body has failed when it succeeds, so
        // what it captured is discarded.
        Node::Look(inner, negated) | Node::LookBehind(inner, negated, _) => {
            mark_optional_groups(inner, optional || *negated, marks);
        }
        _ => {}
    }
}

/// Whether the node holds a backreference or a lookbehind matched backwards, which the automaton
/// that finds where a match may start cannot decide: a backreference matches whatever its group
/// captured, and a body matched backwards is run by the matcher that keeps captures.
fn needs_captures(node: &Node) -> bool {
    match node {
        Node::BackRef(..) | Node::FoldedBackRef(..) | Node::LookBehind(_, _, None) => true,
        Node::Concat(parts) | Node::Alternation(parts) => parts.iter().any(needs_captures),
        Node::Repeat(inner, ..)
        | Node::Group(inner, _)
        | Node::Look(inner, _)
        | Node::LookBehind(inner, ..) => needs_captures(inner),
        _ => false,
    }
}

/// After the program, behind a jump over them, a copy of the group of each backreference that
/// `emit` wrote, ending in a jump back to the instruction after the reference. Why a copy in the
/// program and not a second program: the states a search proved dead are numbered by instruction,
/// and the matcher reads them in this one. Tells whether some reference has none.
fn write_loose_copies(node: &Node, flags: Flags, program: &mut Vec<i32>) -> Option<bool> {
    let references = LOOSE_COPIES.with(|copies| copies.take());
    let folded = has_folded_backref(node);
    if references.is_empty() {
        return Some(folded);
    }
    let main = program.len();
    // Why the room is checked here: the copies only add to a program that fits, and a pattern
    // that compiled before must not be refused for them (the jump over them and the match come
    // after).
    if main + 3 > MAX_PROGRAM {
        return Some(true);
    }
    program.extend([JMP, 0]);
    let mut blocked = folded;
    for &(at, group) in &references {
        let start = program.len();
        let written = group_node(node, group)
            .and_then(loose_body)
            .is_some_and(|copy| emit(&copy, flags, false, program).is_some());
        if written && program.len() + 3 <= MAX_PROGRAM {
            program.extend([JMP, i32::try_from(at + 3).ok()?]);
            program[at + 2] = i32::try_from(start).ok()?;
        } else {
            program.truncate(start);
            blocked = true;
        }
    }
    program[main + 1] = i32::try_from(program.len()).ok()?;
    Some(blocked)
}

fn has_folded_backref(node: &Node) -> bool {
    match node {
        Node::FoldedBackRef(..) => true,
        Node::Concat(parts) | Node::Alternation(parts) => parts.iter().any(has_folded_backref),
        Node::Repeat(inner, ..)
        | Node::Group(inner, _)
        | Node::Look(inner, _)
        | Node::LookBehind(inner, ..) => has_folded_backref(inner),
        _ => false,
    }
}

/// The body of the group, with what the automaton cannot tell left out: a backreference matches
/// text its group captured, which is a text the group's body matches, so a copy of the body
/// stands for the reference (with the position it is read at, and the text around it, not
/// known: an assertion holds, a lookaround holds). `None` when the body holds a backreference
/// itself.
fn loose_body(node: &Node) -> Option<Node> {
    let all = |parts: &[Node]| parts.iter().map(loose_body).collect::<Option<Vec<_>>>();
    Some(match node {
        Node::BackRef(..) | Node::FoldedBackRef(..) => return None,
        Node::Start
        | Node::End
        | Node::WordBoundary(_)
        | Node::FoldedWordBoundary(_)
        | Node::NotInPair
        | Node::Look(..)
        | Node::LookBehind(..) => Node::Empty,
        Node::Group(inner, _) => loose_body(inner)?,
        Node::Concat(parts) => Node::Concat(all(parts)?),
        Node::Alternation(parts) => Node::Alternation(all(parts)?),
        Node::Repeat(inner, min, max, greedy) => {
            Node::Repeat(Box::new(loose_body(inner)?), *min, *max, *greedy)
        }
        leaf => leaf.clone(),
    })
}

fn group_node(node: &Node, number: usize) -> Option<&Node> {
    match node {
        Node::Group(inner, index) if *index == number => Some(inner),
        Node::Group(inner, _)
        | Node::Repeat(inner, ..)
        | Node::Look(inner, _)
        | Node::LookBehind(inner, ..) => group_node(inner, number),
        Node::Concat(parts) | Node::Alternation(parts) => {
            parts.iter().find_map(|part| group_node(part, number))
        }
        _ => None,
    }
}

/// Whether a repetition has a body that can match nothing.
fn has_empty_loop(node: &Node) -> bool {
    match node {
        Node::Concat(parts) | Node::Alternation(parts) => parts.iter().any(has_empty_loop),
        Node::Repeat(inner, _, _, _) => nullable(inner) || has_empty_loop(inner),
        Node::Group(inner, _) | Node::Look(inner, _) | Node::LookBehind(inner, ..) => {
            has_empty_loop(inner)
        }
        _ => false,
    }
}

#[derive(Clone)]
enum Node {
    Empty,
    /// A code unit, or with `u` a code point until `code_units` lowers it.
    Char(u32),
    Any,
    /// The ranges of the characters it holds, inclusive, and whether it matches the others instead.
    Class(Vec<(u32, u32)>, bool),
    Start,
    End,
    WordBoundary(bool),
    /// `\b` or `\B` under `iu`.
    FoldedWordBoundary(bool),
    /// The position is not between the two units of a surrogate pair.
    NotInPair,
    /// With `u`, a code point in the ranges, which are sorted and apart: `CODE_POINT_CLASS`.
    CodePointClass(Vec<(u32, u32)>),
    /// The text that the group of that number captured.
    BackRef(usize),
    /// A backreference with `i`: the group, the units that fold as one the group can hold, and
    /// each of those whose `Canonicalize` is another unit, with that unit.
    FoldedBackRef(usize, Vec<(u32, u32)>, Vec<(u32, u32)>),
    /// A lookahead, and whether it is negated.
    Look(Box<Node>, bool),
    /// A lookbehind, whether it is negated, and the fewest and most units its body matches; `None`
    /// when the body has a group or a backreference, which is then matched backwards.
    LookBehind(Box<Node>, bool, Option<(usize, Option<usize>)>),
    /// A group that captures, and its number counted from 1 by the opening parenthesis.
    Group(Box<Node>, usize),
    Concat(Vec<Node>),
    Alternation(Vec<Node>),
    /// The node, the fewest and most repeats, and whether it takes as many as it can first.
    Repeat(Box<Node>, u32, Option<u32>, bool),
}

/// The grammar tokens that open a repeat quantifier. Neither a leading term nor an
/// assertion may be followed by one without a repeatable atom.
fn starts_quantifier(c: char) -> bool {
    matches!(c, '*' | '+' | '?' | '{')
}

struct Parser<'a> {
    units: &'a [u16],
    at: usize,
    source_slashes: Vec<usize>,
    /// How many groups capture, which `split` would put in its result.
    groups: usize,
    /// How many groups the whole pattern has, which a backreference to a group that comes later
    /// needs.
    total_groups: usize,
    /// Whether the pattern has a named group, judged by its text: `\\k` then names one.
    has_names: bool,
    /// The named groups of the whole pattern and their numbers, which `\\k<name>` may name before
    /// the group is parsed.
    declared: Vec<(String, usize)>,
    backrefs: bool,
    lookaheads: bool,
    lookarounds: usize,
    /// The `u` flag, which makes `\\-` outside a class a syntax error.
    unicode: bool,
    /// The `v` flag: a class is a set expression, and a set and its complement are taken after
    /// case folding.
    sets: bool,
    /// The `i` flag, which under `u` changes what a negated shorthand in a class holds.
    ignore_case: bool,
    /// The names of the named groups of the alternative being parsed, with those of the
    /// disjunctions closed inside it. Why per alternative: a name may be declared again only in
    /// another alternative of a disjunction, where at most one of the groups takes part.
    alternative_names: Vec<String>,
    /// How many disjunctions and classes are open, against `MAX_NESTING`.
    depth: usize,
}

impl Parser<'_> {
    fn peek(&self) -> Option<u16> {
        self.units.get(self.at).copied()
    }

    /// The next character, which with `u` is a surrogate pair taken whole.
    fn take(&mut self) -> Option<u32> {
        let unit = self.peek()?;
        self.at += 1;
        if self.unicode
            && (0xd800..=0xdbff).contains(&unit)
            && let Some(low) = self.peek().filter(|low| (0xdc00..=0xdfff).contains(low))
        {
            self.at += 1;
            return Some(pair(unit, low));
        }
        Some(u32::from(unit))
    }

    fn eat(&mut self, unit: char) -> bool {
        if self.peek() == Some(unit as u16) {
            self.at += 1;
            true
        } else {
            false
        }
    }

    fn disjunction(&mut self) -> Option<Node> {
        self.nested(Self::disjunction_body)
    }

    /// Runs one level of nesting of `parse`, and refuses the pattern past `MAX_NESTING`.
    fn nested<T>(&mut self, parse: fn(&mut Self) -> Option<T>) -> Option<T> {
        if self.depth >= MAX_NESTING {
            return None;
        }
        self.depth += 1;
        let parsed = parse(self);
        self.depth -= 1;
        parsed
    }

    fn disjunction_body(&mut self) -> Option<Node> {
        let outer = std::mem::take(&mut self.alternative_names);
        let mut declared = Vec::new();
        let mut alternatives = vec![self.alternative()?];
        loop {
            for name in std::mem::take(&mut self.alternative_names) {
                if !declared.contains(&name) {
                    declared.push(name);
                }
            }
            if !self.eat('|') {
                break;
            }
            alternatives.push(self.alternative()?);
        }
        self.alternative_names = outer;
        for name in declared {
            if self.alternative_names.contains(&name) {
                return None;
            }
            self.alternative_names.push(name);
        }
        Some(if alternatives.len() == 1 {
            alternatives.pop()?
        } else {
            Node::Alternation(alternatives)
        })
    }

    fn alternative(&mut self) -> Option<Node> {
        let mut terms = Vec::new();
        while let Some(unit) = self.peek() {
            if unit == '|' as u16 || unit == ')' as u16 {
                break;
            }
            terms.push(self.term()?);
        }
        Some(match terms.len() {
            0 => Node::Empty,
            1 => terms.pop()?,
            _ => Node::Concat(terms),
        })
    }

    fn term(&mut self) -> Option<Node> {
        let atom = match char::from_u32(u32::from(self.peek()?)) {
            Some('^') => {
                self.at += 1;
                return self.no_quantifier(Node::Start);
            }
            Some('$') => {
                self.at += 1;
                return self.no_quantifier(Node::End);
            }
            Some('.') => {
                self.at += 1;
                Node::Any
            }
            Some('(') => {
                self.at += 1;
                let index = if self.eat('?') {
                    // A lookahead or a lookbehind, a named group, or a group that does not capture.
                    let behind = self.peek() == Some('<' as u16)
                        && matches!(self.units.get(self.at + 1), Some(&unit) if unit == u16::from(b'=') || unit == u16::from(b'!'));
                    if behind {
                        self.at += 1;
                    }
                    if self.peek() == Some('=' as u16) || self.peek() == Some('!' as u16) {
                        let negated = self.peek() == Some('!' as u16);
                        self.at += 1;
                        let (groups, earlier, nested) =
                            (self.groups, self.backrefs, self.lookarounds);
                        self.lookarounds += 1;
                        // Why not compare the flag before and after: a backreference before the
                        // lookaround has set it already.
                        self.backrefs = false;
                        let inner = self.disjunction()?;
                        let inside = self.backrefs;
                        self.backrefs = earlier || inside;
                        if !self.eat(')') {
                            return None;
                        }
                        self.lookaheads = true;
                        if behind {
                            // Why not the body run forwards from a start its lengths allow, when
                            // it has a group or a backreference: it would capture forwards, where
                            // a lookbehind captures backwards (the last iteration of a repeat to
                            // run is the leftmost, the one a group holds, and a backreference sees
                            // only the groups at its right). Without them a backward match is one that ends here;
                            // a lookaround in the body tests the text at one position, whichever
                            // direction the body is matched in.
                            let length = if self.groups != groups || inside {
                                // Why not under `u`: a code point class reads forwards.
                                if self.unicode {
                                    return None;
                                }
                                // Why not a lookaround in it: the backward match runs in the
                                // matcher that keeps captures, which does not run a lookaround
                                // placed in a body matched backwards.
                                if self.lookarounds != nested + 1 {
                                    return None;
                                }
                                None
                            } else {
                                Some(lengths(&inner)?)
                            };
                            return self.no_quantifier(Node::LookBehind(
                                Box::new(inner),
                                negated,
                                length,
                            ));
                        }
                        return self.no_quantifier(Node::Look(Box::new(inner), negated));
                    }
                    if self.peek() == Some('<' as u16) {
                        // A named group captures as a numbered one does: its name is only read by
                        // `$<name>` of a replacement, `\k<name>` and `groups`.
                        self.at += 1;
                        let name = self.group_name()?;
                        if self.alternative_names.contains(&name) {
                            return None;
                        }
                        self.alternative_names.push(name);
                        self.groups += 1;
                        Some(self.groups)
                    } else {
                        if !self.eat(':') {
                            return None;
                        }
                        None
                    }
                } else {
                    self.groups += 1;
                    Some(self.groups)
                };
                let inner = self.disjunction()?;
                if !self.eat(')') {
                    return None;
                }
                match index {
                    Some(index) => Node::Group(Box::new(inner), index),
                    None => inner,
                }
            }
            Some('[') if self.sets => {
                self.at += 1;
                Node::Class(self.class_set()?, false)
            }
            Some('[') => {
                self.at += 1;
                self.class()?
            }
            Some('\\') => {
                self.at += 1;
                let escaped = self.escape()?;
                if let Node::WordBoundary(_) = escaped {
                    return self.no_quantifier(escaped);
                }
                escaped
            }
            // A quantifier with nothing to repeat, and the characters that only close a
            // construct, are errors or Annex B forms the subset leaves out.
            Some(c) if starts_quantifier(c) => return None,
            Some('}' | ']') => return None,
            Some('/') => {
                self.source_slashes.push(self.at);
                Node::Char(self.take()?)
            }
            // A character, or without `u` half of a surrogate pair, which is a unit of its own.
            Some(_) | None => Node::Char(self.take()?),
        };
        self.quantifier(atom)
    }

    /// An assertion cannot be repeated; the quantifier after it would be a syntax error.
    fn no_quantifier(&mut self, node: Node) -> Option<Node> {
        match self.peek().and_then(|unit| char::from_u32(u32::from(unit))) {
            Some(c) if starts_quantifier(c) => None,
            _ => Some(node),
        }
    }

    fn quantifier(&mut self, atom: Node) -> Option<Node> {
        let (min, max) = match self.peek().and_then(|unit| char::from_u32(u32::from(unit))) {
            Some('*') => (0, None),
            Some('+') => (1, None),
            Some('?') => (0, Some(1)),
            Some('{') => {
                self.at += 1;
                let min = self.number()?;
                let max = if self.eat(',') {
                    if self.peek() == Some('}' as u16) {
                        None
                    } else {
                        Some(self.number()?)
                    }
                } else {
                    Some(min)
                };
                if self.peek() != Some('}' as u16) || max.is_some_and(|max| max < min) {
                    return None;
                }
                (min, max)
            }
            _ => return Some(atom),
        };
        self.at += 1;
        let greedy = !self.eat('?');
        if min > MAX_REPEAT || max.is_some_and(|max| max > MAX_REPEAT) {
            return None;
        }
        Some(Node::Repeat(Box::new(atom), min, max, greedy))
    }

    fn number(&mut self) -> Option<u32> {
        let start = self.at;
        let mut value: u32 = 0;
        while let Some(digit) = self
            .peek()
            .and_then(|unit| char::from_u32(u32::from(unit)))
            .and_then(|c| c.to_digit(10))
        {
            value = value.checked_mul(10)?.checked_add(digit)?;
            self.at += 1;
        }
        (self.at > start).then_some(value)
    }

    /// The escape after a backslash outside a class.
    /// The name of a group up to the `>` that ends it: an identifier of ASCII letters, digits, `_`
    /// and `$`, which does not start with a digit. Why only ASCII: the names of the other
    /// ID_Start characters are not given to this check.
    fn group_name(&mut self) -> Option<String> {
        let mut name = String::new();
        while let Some(c) = self.peek().and_then(|unit| char::from_u32(u32::from(unit))) {
            self.at += 1;
            if c == '>' {
                return (!name.is_empty()).then_some(name);
            }
            let first = name.is_empty();
            if !(c.is_ascii_alphabetic() || c == '_' || c == '$' || (!first && c.is_ascii_digit()))
            {
                return None;
            }
            name.push(c);
        }
        None
    }

    fn escape(&mut self) -> Option<Node> {
        let unit = self.peek()?;
        self.at += 1;
        match char::from_u32(u32::from(unit))? {
            // A decimal escape that names a group is a backreference. Why not one that names none:
            // without the `u` flag it is a legacy octal escape or the digit itself, which the
            // subset leaves out.
            '1'..='9' => {
                let mut number = (unit - u16::from(b'0')) as usize;
                while let Some(digit) = self
                    .peek()
                    .and_then(|unit| char::from_u32(u32::from(unit)))
                    .and_then(|c| c.to_digit(10))
                {
                    number = number.checked_mul(10)?.checked_add(digit as usize)?;
                    self.at += 1;
                }
                if number > self.total_groups {
                    return None;
                }
                self.backrefs = true;
                Some(Node::BackRef(number))
            }
            // Why not `\k` without a named group: it is then an identity escape without `u`, which
            // the subset leaves out.
            'k' if self.has_names => {
                if !self.eat('<') {
                    return None;
                }
                let name = self.group_name()?;
                // Groups of one name are in different alternatives, so at most one of them holds a
                // capture, and one that holds none matches the empty text: the backreferences in
                // sequence match what the one that took part captured.
                let mut references: Vec<Node> = self
                    .declared
                    .iter()
                    .filter(|(declared, _)| *declared == name)
                    .map(|(_, index)| Node::BackRef(*index))
                    .collect();
                if references.is_empty() {
                    return None;
                }
                self.backrefs = true;
                Some(if references.len() == 1 {
                    references.remove(0)
                } else {
                    Node::Concat(references)
                })
            }
            'b' => Some(Node::WordBoundary(true)),
            'B' => Some(Node::WordBoundary(false)),
            c @ ('d' | 'D' | 'w' | 'W' | 's' | 'S') => {
                let (ranges, negated) = shorthand(c);
                Some(Node::Class(ranges, negated))
            }
            // With `u`, `\-` is valid in a class only.
            '-' if self.unicode => None,
            // `\P` is the complement of the property's code points, which `i` then folds
            // (`CharacterComplement` before `CharacterSetMatcher`), unlike a negated class.
            c @ ('p' | 'P') if self.unicode => {
                let ranges = self.property()?;
                Some(Node::Class(
                    if c == 'P' {
                        complement(self.folded(ranges)?, 0x10ffff)
                    } else {
                        ranges
                    },
                    false,
                ))
            }
            _ => Some(Node::Char(self.character_escape(unit)?)),
        }
    }

    /// The character an escape other than a shorthand stands for: a control letter, `\0`, `\xHH`,
    /// `\uHHHH` (with `u`, two that are a surrogate pair stand for its code point), `\u{...}` or
    /// a syntax character.
    fn character_escape(&mut self, unit: u16) -> Option<u32> {
        match char::from_u32(u32::from(unit))? {
            't' => Some(9),
            'n' => Some(10),
            'v' => Some(11),
            'f' => Some(12),
            'r' => Some(13),
            '0' if !self
                .peek()
                .is_some_and(|next| (0x30..=0x39).contains(&next)) =>
            {
                Some(0)
            }
            'x' => self.hex(2),
            'u' if self.unicode && self.peek() == Some('{' as u16) => {
                self.at += 1;
                self.code_point_escape()
            }
            'u' => {
                let high = self.hex(4)?;
                let after = self.at;
                if self.unicode
                    && (0xd800..=0xdbff).contains(&high)
                    && self.eat('\\')
                    && self.eat('u')
                    && let Some(low) = self.hex(4).filter(|low| (0xdc00..=0xdfff).contains(low))
                {
                    return Some(pair(high as u16, low as u16));
                }
                // Not the second half of a pair: what follows is read as written.
                self.at = after;
                Some(high)
            }
            c if "^$\\.*+?()[]{}|/-".contains(c) => Some(u32::from(unit)),
            _ => None,
        }
    }

    /// The digits and the `}` of `\u{...}` after its `{`.
    fn code_point_escape(&mut self) -> Option<u32> {
        let mut value: u32 = 0;
        let mut digits = 0;
        loop {
            let unit = self.peek()?;
            self.at += 1;
            if unit == '}' as u16 {
                break;
            }
            value = value
                .checked_mul(16)?
                .checked_add(char::from_u32(u32::from(unit))?.to_digit(16)?)?;
            digits += 1;
        }
        (digits > 0 && value <= 0x10ffff).then_some(value)
    }

    /// The code points of the property named in the `{...}` after `\p` or `\P` (which the caller
    /// has read), when the specification alone defines them: `Any`, `ASCII` and `ASCII_Hex_Digit`.
    /// Any other property has no program, so the pattern is refused.
    fn property(&mut self) -> Option<Vec<(u32, u32)>> {
        if !self.eat('{') {
            return None;
        }
        let mut name = String::new();
        loop {
            let c = char::from_u32(u32::from(self.peek()?))?;
            self.at += 1;
            if c == '}' {
                break;
            }
            if !(c.is_ascii_alphanumeric() || c == '_' || c == '=') {
                return None;
            }
            name.push(c);
        }
        // Why only these: every other property is a set that ECMAScript defines by the Unicode
        // Character Database, which would have to be written into the program as a table of the
        // database's data, and a compiled program must need no third-party notice. The
        // three below follow from the text of the specification alone.
        match name.as_str() {
            "Any" => Some(vec![(0, 0x10ffff)]),
            "ASCII" => Some(vec![(0, 0x7f)]),
            "ASCII_Hex_Digit" | "AHex" => Some(vec![(0x30, 0x39), (0x41, 0x46), (0x61, 0x66)]),
            _ => None,
        }
    }

    fn hex(&mut self, digits: usize) -> Option<u32> {
        let mut value: u32 = 0;
        for _ in 0..digits {
            let digit = char::from_u32(u32::from(self.peek()?))?.to_digit(16)?;
            value = value * 16 + digit;
            self.at += 1;
        }
        Some(value)
    }

    fn class(&mut self) -> Option<Node> {
        let negated = self.eat('^');
        let mut ranges: Vec<(u32, u32)> = Vec::new();
        loop {
            let character = self.take()?;
            if character == u32::from(']') {
                return Some(Node::Class(ranges, negated));
            }
            let low = match self.class_atom(character)? {
                ClassAtom::Set(set) => {
                    ranges.extend(set);
                    // With `u`, a set is not the end of a range (`[\w-a]` is a syntax error).
                    if self.unicode
                        && self.peek() == Some('-' as u16)
                        && self.units.get(self.at + 1) != Some(&(']' as u16))
                    {
                        return None;
                    }
                    continue;
                }
                ClassAtom::Char(low) => low,
            };
            // `a-z`; a `-` that ends the class or follows a set is a literal.
            if self.peek() == Some('-' as u16)
                && self
                    .units
                    .get(self.at + 1)
                    .is_some_and(|next| *next != ']' as u16)
            {
                self.at += 1;
                let next = self.take()?;
                let ClassAtom::Char(high) = self.class_atom(next)? else {
                    return None;
                };
                if high < low {
                    return None;
                }
                ranges.push((low, high));
            } else {
                ranges.push((low, low));
            }
        }
    }

    /// Under `v` with `i`, the set with every code point that folds as one of it, the form in
    /// which `v` takes a set (`MaybeSimpleCaseFolding`): a union, an intersection, a difference or
    /// a complement of such sets is one too, and `code_units` folding it again changes nothing.
    /// Without `v`, `\\P` is the complement of the property as written, which `i` folds after.
    fn folded(&self, ranges: Vec<(u32, u32)>) -> Option<Vec<(u32, u32)>> {
        if self.sets && self.ignore_case {
            fold_ascii(&ranges, true, false)
        } else {
            Some(merged(ranges))
        }
    }

    /// The code points of a class under `v` (`ClassSetExpression`), after its `[`: a union of
    /// characters, ranges and operands, or operands joined by `&&` or by `--`, with nested classes.
    /// Why `\\q{...}` is refused: a string in a class matches more than one character, which the
    /// set of code points this returns does not hold.
    fn class_set(&mut self) -> Option<Vec<(u32, u32)>> {
        self.nested(Self::class_set_body)
    }

    fn class_set_body(&mut self) -> Option<Vec<(u32, u32)>> {
        let negated = self.eat('^');
        let mut set = Vec::new();
        if !self.eat(']') {
            let (first, range) = self.class_set_operand()?;
            set = first;
            let operator = ['&', '-'].into_iter().find(|unit| self.peek_pair(*unit));
            match operator {
                // An operand of `&&` or `--` is not a range, and the operator is the same
                // throughout (TS1519 reports the others).
                Some(operator) => {
                    if range {
                        return None;
                    }
                    while !self.eat(']') {
                        if !self.peek_pair(operator) {
                            return None;
                        }
                        self.at += 2;
                        let (operand, range) = self.class_set_operand()?;
                        if range {
                            return None;
                        }
                        set = if operator == '&' {
                            intersection(&set, &operand)
                        } else {
                            intersection(&set, &complement(operand, 0x10ffff))
                        };
                    }
                }
                None => {
                    while !self.eat(']') {
                        if self.peek_pair('&') || self.peek_pair('-') {
                            return None;
                        }
                        set.extend(self.class_set_operand()?.0);
                    }
                }
            }
        }
        let set = merged(set);
        Some(if negated {
            complement(set, 0x10ffff)
        } else {
            set
        })
    }

    fn peek_pair(&self, unit: char) -> bool {
        self.peek() == Some(unit as u16) && self.units.get(self.at + 1) == Some(&(unit as u16))
    }

    /// A nested class, an escape, a character or a range of two characters, folded as `folded`
    /// says, and whether it is a range.
    fn class_set_operand(&mut self) -> Option<(Vec<(u32, u32)>, bool)> {
        if self.eat('[') {
            return Some((self.class_set()?, false));
        }
        let low = match self.class_set_character()? {
            ClassAtom::Set(set) => return Some((self.folded(set)?, false)),
            ClassAtom::Char(low) => low,
        };
        if self.peek() == Some('-' as u16) && !self.peek_pair('-') {
            self.at += 1;
            let ClassAtom::Char(high) = self.class_set_character()? else {
                return None;
            };
            if high < low {
                return None;
            }
            return Some((self.folded(vec![(low, high)])?, true));
        }
        Some((self.folded(vec![(low, low)])?, false))
    }

    /// `ClassSetCharacter` or a class escape. A syntax character must be escaped, and a doubled
    /// punctuator is reserved.
    fn class_set_character(&mut self) -> Option<ClassAtom> {
        let character = self.take()?;
        if character == u32::from('\\') {
            let escaped = self.peek()?;
            match char::from_u32(u32::from(escaped))? {
                'q' => return None,
                c if "&-!#%,:;<=>@`~".contains(c) => {
                    self.at += 1;
                    return Some(ClassAtom::Char(u32::from(escaped)));
                }
                _ => return self.class_atom(character),
            }
        }
        let c = char::from_u32(character)?;
        if "()[]{}/-|".contains(c) {
            return None;
        }
        if "&!#$%*+,.:;<=>?@^`~".contains(c) && self.peek() == Some(character as u16) {
            return None;
        }
        Some(ClassAtom::Char(character))
    }

    fn class_atom(&mut self, character: u32) -> Option<ClassAtom> {
        if character != u32::from('\\') {
            return Some(ClassAtom::Char(character));
        }
        let escaped = self.peek()?;
        self.at += 1;
        match char::from_u32(u32::from(escaped))? {
            'b' => Some(ClassAtom::Char(8)),
            c @ ('p' | 'P') if self.unicode => {
                let ranges = self.property()?;
                Some(ClassAtom::Set(if c == 'P' {
                    complement(self.folded(ranges)?, 0x10ffff)
                } else {
                    ranges
                }))
            }
            c @ ('d' | 'D' | 'w' | 'W' | 's' | 'S') => {
                let (ranges, negated) = shorthand(c);
                let last = if self.unicode { 0x10ffff } else { 0xffff };
                // Under `iu`, `\W` is the complement of the word characters with their folds
                // (`WordCharacters` holds `ſ` and the Kelvin sign), which the class then folds.
                let ranges = if negated && self.unicode && self.ignore_case {
                    fold_ascii(&ranges, true, false)?
                } else {
                    ranges
                };
                Some(ClassAtom::Set(if negated {
                    complement(ranges, last)
                } else {
                    ranges
                }))
            }
            _ => Some(ClassAtom::Char(self.character_escape(escaped)?)),
        }
    }
}

enum ClassAtom {
    Char(u32),
    Set(Vec<(u32, u32)>),
}

/// The code point of a surrogate pair.
fn pair(high: u16, low: u16) -> u32 {
    0x10000 + ((u32::from(high) - 0xd800) << 10) + (u32::from(low) - 0xdc00)
}

/// The ranges of `\d`, `\w` or `\s`, and whether the escape names the others.
fn shorthand(letter: char) -> (Vec<(u32, u32)>, bool) {
    let digits = vec![(0x30, 0x39)];
    let words = vec![(0x30, 0x39), (0x41, 0x5a), (0x5f, 0x5f), (0x61, 0x7a)];
    // WhiteSpace and LineTerminator of ECMAScript.
    let spaces = vec![
        (0x09, 0x0d),
        (0x20, 0x20),
        (0xa0, 0xa0),
        (0x1680, 0x1680),
        (0x2000, 0x200a),
        (0x2028, 0x2029),
        (0x202f, 0x202f),
        (0x205f, 0x205f),
        (0x3000, 0x3000),
        (0xfeff, 0xfeff),
    ];
    match letter {
        'd' => (digits, false),
        'D' => (digits, true),
        'w' => (words, false),
        'W' => (words, true),
        's' => (spaces, false),
        _ => (spaces, true),
    }
}

/// The characters up to `last` that the ranges leave out.
fn complement(mut ranges: Vec<(u32, u32)>, last: u32) -> Vec<(u32, u32)> {
    ranges.sort_unstable();
    let mut out = Vec::new();
    let mut next: u32 = 0;
    for (low, high) in ranges {
        if low > next {
            out.push((next, low - 1));
        }
        next = next.max(high + 1);
    }
    if next <= last {
        out.push((next, last));
    }
    out
}

/// The ranges sorted, with those that overlap or touch joined.
fn merged(mut ranges: Vec<(u32, u32)>) -> Vec<(u32, u32)> {
    ranges.sort_unstable();
    let mut out: Vec<(u32, u32)> = Vec::new();
    for (low, high) in ranges {
        match out.last_mut() {
            Some((_, end)) if low <= *end + 1 => *end = (*end).max(high),
            _ => out.push((low, high)),
        }
    }
    out
}

/// The parts of `ranges` within `low..=high`.
/// The code points in both sets.
fn intersection(left: &[(u32, u32)], right: &[(u32, u32)]) -> Vec<(u32, u32)> {
    merged(left.to_vec())
        .into_iter()
        .flat_map(|(low, high)| within(&merged(right.to_vec()), low, high))
        .collect()
}

fn within(ranges: &[(u32, u32)], low: u32, high: u32) -> Vec<(u32, u32)> {
    ranges
        .iter()
        .filter(|(from, to)| *from <= high && *to >= low)
        .map(|(from, to)| ((*from).max(low), (*to).min(high)))
        .collect()
}

/// The node with `u` lowered to code units: a code point above `U+FFFF` is its pair, a lone
/// surrogate matches only where it is not half of a pair, and `.` or a class is the choice of
/// the unit sequences its code points are. Why a choice is safe in any order: at a position where
/// a code point starts, each sequence matches a different code point, so at most one matches.
///
/// With `i`, a character or a class is the set of the code points whose simple case folding is
/// that of one it holds (`Canonicalize` under `u`, `CharacterSetMatcher`), and a negated class is
/// the complement of that set. `.` holds every fold of what it holds already.
fn code_units(node: Node, flags: Flags) -> Option<Node> {
    let dot_all = flags.dot_all;
    let fold = |ranges: Vec<(u32, u32)>| {
        if flags.ignore_case {
            fold_ascii(&ranges, true, false)
        } else {
            Some(merged(ranges))
        }
    };
    Some(match node {
        Node::Char(character) if flags.ignore_case => {
            code_point_set(fold_ascii(&[(character, character)], true, false)?)
        }
        Node::Char(character) => class_units(&[(character, character)]),
        Node::Any if dot_all => code_point_set(vec![(0, 0x10ffff)]),
        Node::Any => code_point_set(complement(
            vec![(0x0a, 0x0a), (0x0d, 0x0d), (0x2028, 0x2029)],
            0x10ffff,
        )),
        Node::Class(ranges, true) => code_point_set(complement(fold(ranges)?, 0x10ffff)),
        Node::Class(ranges, false) => code_point_set(fold(ranges)?),
        Node::WordBoundary(boundary) if flags.ignore_case => Node::FoldedWordBoundary(boundary),
        // A group that captured a lone high surrogate does not match the first half of a pair.
        Node::BackRef(index) => Node::Concat(vec![Node::BackRef(index), Node::NotInPair]),
        folded @ Node::FoldedBackRef(..) => Node::Concat(vec![folded, Node::NotInPair]),
        Node::Look(inner, negated) => Node::Look(Box::new(code_units(*inner, flags)?), negated),
        Node::LookBehind(inner, negated, length) => {
            let inner = code_units(*inner, flags)?;
            // Why not a body that captures: the parser refuses it under `u`.
            length?;
            let length = lengths(&inner)?;
            Node::LookBehind(Box::new(inner), negated, Some(length))
        }
        Node::Group(inner, index) => Node::Group(Box::new(code_units(*inner, flags)?), index),
        Node::Repeat(inner, min, max, greedy) => {
            Node::Repeat(Box::new(code_units(*inner, flags)?), min, max, greedy)
        }
        Node::Concat(parts) => Node::Concat(
            parts
                .into_iter()
                .map(|part| code_units(part, flags))
                .collect::<Option<_>>()?,
        ),
        Node::Alternation(parts) => Node::Alternation(
            parts
                .into_iter()
                .map(|part| code_units(part, flags))
                .collect::<Option<_>>()?,
        ),
        other => other,
    })
}

/// Blocks of scripts and symbols without upper and lower case. Why blocks and not a lookup of
/// each code point: the Unicode version of Rust's case mapping may be older than the one that
/// ECMAScript engines fold with, so a code point it does not know could have a case, while no
/// letter of these blocks gained one in a later version.
const CASELESS_BLOCKS: &[(u32, u32)] = &[
    (0xa0, 0xa0),
    (0x591, 0x5f4),
    (0x600, 0x6ff),
    (0x900, 0x97f),
    (0xe00, 0xe7f),
    (0x1100, 0x11ff),
    (0x1680, 0x1680),
    (0x2000, 0x206f),
    (0x20a0, 0x20cf),
    (0x2190, 0x23ff),
    (0x2500, 0x2775),
    (0x2794, 0x28ff),
    (0x2e80, 0x2fdf),
    (0x3000, 0x3000),
    (0x3001, 0x303f),
    (0x3041, 0x3096),
    (0x309b, 0x30ff),
    (0x3300, 0x33ff),
    (0x3400, 0x4dbf),
    (0x4e00, 0x9fff),
    (0xac00, 0xd7a3),
    (0xd800, 0xdfff),
    (0xf900, 0xfaff),
    (0xfeff, 0xfeff),
    (0xff61, 0xff9f),
    (0x1d400, 0x1d7ff),
    (0x1f000, 0x1f1ff),
    (0x1f300, 0x1faff),
    (0x20000, 0x2fa1f),
    (0x30000, 0x3134f),
    // Not blocks: the rest of ECMAScript's WhiteSpace and LineTerminator, and the two code points
    // that fold only as ASCII letters.
    (0x202f, 0x202f),
    (0x205f, 0x205f),
    (0x2028, 0x2029),
    (0x17f, 0x17f),
    (0x212a, 0x212a),
];

/// The code points of `CASELESS_BLOCKS` that Rust's case mapping also leaves as they are, so that
/// neither source alone admits a code point. `ſ` and the Kelvin sign stay because they fold only
/// as ASCII letters, which `fold_ascii` adds under `u`.
fn caseless_points() -> &'static [(u32, u32)] {
    static POINTS: std::sync::OnceLock<Vec<(u32, u32)>> = std::sync::OnceLock::new();
    POINTS.get_or_init(|| {
        let mut out: Vec<(u32, u32)> = Vec::new();
        for &(low, high) in CASELESS_BLOCKS {
            for point in low..=high {
                let uncased = match char::from_u32(point) {
                    None => true,
                    Some(c) => {
                        point == 0x17f
                            || point == 0x212a
                            || (c.to_lowercase().eq(std::iter::once(c))
                                && c.to_uppercase().eq(std::iter::once(c)))
                    }
                };
                if !uncased {
                    continue;
                }
                match out.last_mut() {
                    Some((_, end)) if *end + 1 == point => *end = point,
                    _ => out.push((point, point)),
                }
            }
        }
        merged(out)
    })
}

fn holds(ranges: &[(u32, u32)], point: u32) -> bool {
    ranges
        .iter()
        .any(|&(low, high)| low <= point && point <= high)
}

/// The code points that `i` makes a set of `ranges` match: the set with the other case of each
/// ASCII letter in it, and under `u` the two non-ASCII code points whose simple case folding is
/// an ASCII letter's (`ſ` with `s`, the Kelvin sign with `k`). `None` when the set could hold a
/// non-ASCII code point that has a case of its own. Why not a table of those: the compiled
/// program would carry third-party data, so a set is folded only when its non-ASCII part is
/// closed under folding without one (`comparing`: a backreference compares by the fold, so the
/// non-ASCII part must be caseless, not merely closed): empty, every non-ASCII code point up to `last` less some
/// that have no case, or only such code points (`ſ` and the Kelvin sign count as caseless here,
/// since they fold only as the ASCII letters).
fn fold_ascii(ranges: &[(u32, u32)], unicode: bool, comparing: bool) -> Option<Vec<(u32, u32)>> {
    let last = if unicode { 0x10ffff } else { 0xffff };
    let ranges = merged(
        ranges
            .iter()
            .filter(|&&(low, _)| low <= last)
            .map(|&(low, high)| (low, high.min(last)))
            .collect(),
    );
    let ascii = within(&ranges, 0, 0x7f);
    let other = within(&ranges, 0x80, 0x10ffff);
    // `ſ` and the Kelvin sign fold only as `s` and `k`, which is handled below under `u` and does
    // not happen without it (a non-ASCII unit never becomes ASCII); a surrogate has no folding.
    let caseless = caseless_points();
    let left_out = merged(complement(other.clone(), last))
        .into_iter()
        .filter_map(|(low, high)| (high >= 0x80).then_some((low.max(0x80), high)))
        .collect::<Vec<_>>();
    let closed = |set: &[(u32, u32)]| {
        set.iter()
            .all(|&(low, high)| caseless.iter().any(|&(from, to)| from <= low && high <= to))
    };
    if !other.is_empty() && !closed(&other) && (comparing || !closed(&left_out)) {
        FOLDING_REFUSED.with(|refused| refused.set(true));
        return None;
    }
    let mut out = ascii.clone();
    // The non-ASCII part holds `ſ` and the Kelvin sign: `s`, `S`, `k` and `K` match them.
    if unicode && holds(&other, 0x17f) {
        out.extend([(0x53, 0x53), (0x73, 0x73)]);
    }
    if unicode && holds(&other, 0x212a) {
        out.extend([(0x4b, 0x4b), (0x6b, 0x6b)]);
    }
    let mut folded = merged(out);
    let upper = within(&folded, 0x41, 0x5a);
    let lower = within(&folded, 0x61, 0x7a);
    folded.extend(upper.iter().map(|&(low, high)| (low + 0x20, high + 0x20)));
    folded.extend(lower.iter().map(|&(low, high)| (low - 0x20, high - 0x20)));
    if unicode && (holds(&folded, 0x53) || holds(&other, 0x17f)) {
        folded.push((0x17f, 0x17f));
    }
    if unicode && (holds(&folded, 0x4b) || holds(&other, 0x212a)) {
        folded.push((0x212a, 0x212a));
    }
    folded.extend(other);
    Some(merged(folded))
}

/// The shorter of the two programs of a set of code points: the choice of its unit sequences, or
/// one `CODE_POINT_CLASS`. Why both: a few ranges in the BMP are a plain class of units, which
/// the matcher reads without looking ahead, while a large set (a property, a negated class) has
/// many pairs, which as choices would pass the program's limit.
fn code_point_set(ranges: Vec<(u32, u32)>) -> Node {
    let units = class_units(&ranges);
    let mut program = Vec::new();
    let compact = 3 + 2 * ranges.len();
    if emit(&units, Flags::default(), false, &mut program).is_some() && program.len() <= compact {
        units
    } else {
        Node::CodePointClass(ranges)
    }
}

/// The unit sequences of the code points in `ranges`, which are sorted and apart.
fn class_units(ranges: &[(u32, u32)]) -> Node {
    let mut choices = Vec::new();
    let mut bmp = within(ranges, 0, 0xd7ff);
    bmp.extend(within(ranges, 0xe000, 0xffff));
    match bmp[..] {
        [] => {}
        [(low, high)] if low == high => choices.push(Node::Char(low)),
        _ => choices.push(Node::Class(bmp, false)),
    }
    let high = within(ranges, 0xd800, 0xdbff);
    if !high.is_empty() {
        choices.push(Node::Concat(vec![
            Node::Class(high, false),
            Node::NotInPair,
        ]));
    }
    let low = within(ranges, 0xdc00, 0xdfff);
    if !low.is_empty() {
        choices.push(Node::Concat(vec![Node::NotInPair, Node::Class(low, false)]));
    }
    let units = |point: u32| (0xd800 + ((point - 0x10000) >> 10), 0xdc00 + (point & 0x3ff));
    let mut pairs = |first: u32, last: u32, low_first: u32, low_last: u32| {
        let lead = if first == last {
            Node::Char(first)
        } else {
            Node::Class(vec![(first, last)], false)
        };
        let trail = if low_first == low_last {
            Node::Char(low_first)
        } else {
            Node::Class(vec![(low_first, low_last)], false)
        };
        choices.push(Node::Concat(vec![lead, trail]));
    };
    for (from, to) in within(ranges, 0x10000, 0x10ffff) {
        let ((high_from, low_from), (high_to, low_to)) = (units(from), units(to));
        if high_from == high_to {
            pairs(high_from, high_from, low_from, low_to);
            continue;
        }
        // The pairs of the first and the last lead unit that do not take every trail unit, and
        // the lead units between, which do.
        let first = if low_from == 0xdc00 {
            high_from
        } else {
            pairs(high_from, high_from, low_from, 0xdfff);
            high_from + 1
        };
        let last = if low_to == 0xdfff {
            high_to
        } else {
            high_to - 1
        };
        if first <= last {
            pairs(first, last, 0xdc00, 0xdfff);
        }
        if low_to != 0xdfff {
            pairs(high_to, high_to, 0xdc00, low_to);
        }
    }
    match choices.len() {
        // A class of no character, which matches nothing.
        0 => Node::Class(Vec::new(), false),
        1 => choices.pop().expect("one choice"),
        _ => Node::Alternation(choices),
    }
}

fn push_class(ranges: &[(u32, u32)], negated: bool, program: &mut Vec<i32>) {
    program.push(CLASS);
    program.push(i32::from(negated));
    program.push(i32::try_from(ranges.len()).expect("few ranges"));
    for (low, high) in ranges {
        program.push(i32::try_from(*low).expect("a code unit"));
        program.push(i32::try_from(*high).expect("a code unit"));
    }
}

/// The units `node` can consume, without `i`. Why every unit for a backreference: the text it
/// matches is another group's, which this does not follow.
fn consumed_units(node: &Node, flags: Flags) -> Vec<(u32, u32)> {
    // Under `u` the nodes are still of code points (`code_units` comes after).
    let last = if flags.unicode { 0x10ffff } else { 0xffff };
    match node {
        Node::Char(unit) => vec![(*unit, *unit)],
        Node::Any if flags.dot_all => vec![(0, last)],
        Node::Any => complement(vec![(0x0a, 0x0a), (0x0d, 0x0d), (0x2028, 0x2029)], last),
        Node::Class(ranges, true) => complement(ranges.clone(), last),
        Node::Class(ranges, false) => ranges.clone(),
        Node::BackRef(_) | Node::FoldedBackRef(..) | Node::CodePointClass(_) => {
            vec![(0, last)]
        }
        Node::Group(inner, _) | Node::Repeat(inner, ..) => consumed_units(inner, flags),
        Node::Concat(parts) | Node::Alternation(parts) => parts
            .iter()
            .flat_map(|part| consumed_units(part, flags))
            .collect(),
        Node::Empty
        | Node::Start
        | Node::End
        | Node::WordBoundary(_)
        | Node::FoldedWordBoundary(_)
        | Node::NotInPair
        | Node::Look(..)
        | Node::LookBehind(..) => Vec::new(),
    }
}

/// Records in `held` (by group number less one) the units each group of `node` can capture.
fn group_units(node: &Node, flags: Flags, held: &mut [Vec<(u32, u32)>]) {
    match node {
        Node::Group(inner, index) => {
            held[index - 1] = consumed_units(inner, flags);
            group_units(inner, flags, held);
        }
        Node::Repeat(inner, ..) | Node::Look(inner, _) | Node::LookBehind(inner, ..) => {
            group_units(inner, flags, held);
        }
        Node::Concat(parts) | Node::Alternation(parts) => {
            for part in parts {
                group_units(part, flags, held);
            }
        }
        _ => {}
    }
}

/// Each backreference of `node` with what `i` compares it by: a unit of the subject matches one
/// the group captured when the two have one `Canonicalize`, so only the units that fold as one
/// the group can hold are wanted, with their folds.
fn fold_backrefs(node: Node, held: &[Vec<(u32, u32)>], unicode: bool) -> Option<Node> {
    let fold = |node: Node| fold_backrefs(node, held, unicode);
    Some(match node {
        Node::BackRef(index) => {
            let closure = fold_ascii(&held[index - 1], unicode, true)?;
            // Each unit that folds to another, with the least one it folds as: the other case of
            // an ASCII letter is the upper one, and the two non-ASCII code points that fold as
            // a letter (under `u`) are the upper case of it.
            let mut pairs: Vec<(u32, u32)> = within(&closure, 0x61, 0x7a)
                .into_iter()
                .flat_map(|(low, high)| low..=high)
                .map(|unit| (unit, unit - 0x20))
                .collect();
            for (point, least) in [(0x17f, 0x53), (0x212a, 0x4b)] {
                if unicode && holds(&closure, point) {
                    pairs.push((point, least));
                }
            }
            Node::FoldedBackRef(index, closure, pairs)
        }
        Node::Group(inner, index) => Node::Group(Box::new(fold(*inner)?), index),
        Node::Repeat(inner, min, max, greedy) => {
            Node::Repeat(Box::new(fold(*inner)?), min, max, greedy)
        }
        Node::Look(inner, negated) => Node::Look(Box::new(fold(*inner)?), negated),
        Node::LookBehind(inner, negated, length) => {
            Node::LookBehind(Box::new(fold(*inner)?), negated, length)
        }
        Node::Concat(parts) => Node::Concat(parts.into_iter().map(fold).collect::<Option<_>>()?),
        Node::Alternation(parts) => {
            Node::Alternation(parts.into_iter().map(fold).collect::<Option<_>>()?)
        }
        other => other,
    })
}

/// The first and the last group that `node` holds.
fn group_range(node: &Node) -> Option<(usize, usize)> {
    match node {
        Node::Group(inner, index) => {
            let (first, last) = group_range(inner).unwrap_or((*index, *index));
            Some((first.min(*index), last.max(*index)))
        }
        Node::Concat(parts) | Node::Alternation(parts) => parts
            .iter()
            .filter_map(group_range)
            .reduce(|(first, last), (low, high)| (first.min(low), last.max(high))),
        Node::Repeat(inner, ..) | Node::Look(inner, _) | Node::LookBehind(inner, ..) => {
            group_range(inner)
        }
        _ => None,
    }
}

/// Appends the instructions of `node`; `None` when the program grows past its limit.
fn assertion(negated: bool, undecided: bool) -> i32 {
    i32::from(negated) + if undecided { UNDECIDED } else { 0 }
}

fn emit(node: &Node, flags: Flags, back: bool, program: &mut Vec<i32>) -> Option<()> {
    if program.len() > MAX_PROGRAM {
        return None;
    }
    let first = program.len();
    // Why not the units that a code point class or a folded backreference reads backwards: they
    // read the pair or the folds from the first unit on, which a backward read does not model.
    if back
        && matches!(
            node,
            Node::CodePointClass(_) | Node::FoldedBackRef(..) | Node::NotInPair
        )
    {
        return None;
    }
    match node {
        Node::Empty => {}
        Node::Char(unit) if flags.ignore_case => {
            let same = fold_ascii(&[(*unit, *unit)], false, false)?;
            if let [(low, high)] = same[..]
                && low == high
            {
                program.extend([CHAR, i32::try_from(low).ok()?]);
            } else {
                push_class(&same, false, program);
            }
        }
        Node::Char(unit) => program.extend([CHAR, i32::try_from(*unit).ok()?]),
        Node::NotInPair => program.push(NOT_IN_PAIR),
        Node::CodePointClass(ranges) => {
            program.push(CODE_POINT_CLASS);
            program.push(i32::try_from(ranges.len()).ok()?);
            for (low, high) in ranges {
                program.extend([i32::try_from(*low).ok()?, i32::try_from(*high).ok()?]);
            }
            program.push(ANY_ALL);
        }
        Node::Any => program.push(if flags.dot_all { ANY_ALL } else { ANY }),
        Node::Class(ranges, negated) if flags.ignore_case => {
            push_class(&fold_ascii(ranges, false, false)?, *negated, program);
        }
        Node::Class(ranges, negated) => push_class(ranges, *negated, program),
        Node::Start => program.push(if flags.multiline { BOL_LINES } else { BOL }),
        Node::End => program.push(if flags.multiline { EOL_LINES } else { EOL }),
        Node::WordBoundary(boundary) => program.push(if *boundary {
            WORD_BOUNDARY
        } else {
            NOT_WORD_BOUNDARY
        }),
        Node::FoldedWordBoundary(boundary) => program.push(if *boundary {
            FOLDED_WORD_BOUNDARY
        } else {
            FOLDED_NOT_WORD_BOUNDARY
        }),
        Node::BackRef(index) => {
            if !back {
                LOOSE_COPIES.with(|copies| copies.borrow_mut().push((program.len(), *index)));
            }
            program.extend([
                BACKREF + if back { BACKWARD } else { 0 },
                i32::try_from(*index).ok()?,
                0,
            ]);
        }
        Node::FoldedBackRef(index, closure, pairs) => {
            let op = if flags.unicode {
                BACKREF_FOLDED_POINTS
            } else {
                BACKREF_FOLDED
            };
            program.extend([op, i32::try_from(*index).ok()?]);
            for list in [closure, pairs] {
                program.push(i32::try_from(list.len()).ok()?);
                for (first, second) in list {
                    program.extend([i32::try_from(*first).ok()?, i32::try_from(*second).ok()?]);
                }
            }
        }
        Node::Look(..) | Node::LookBehind(_, _, None) if back => return None,
        Node::Look(inner, negated) => {
            program.extend([LOOKAHEAD, assertion(*negated, needs_captures(inner)), 0]);
            let patch = program.len() - 1;
            emit(inner, flags, back, program)?;
            program.push(MATCH);
            program[patch] = i32::try_from(program.len()).ok()?;
        }
        // The body is emitted backwards and run as a lookahead is: it is atomic, and what it
        // captured stays.
        Node::LookBehind(inner, negated, None) => {
            program.extend([LOOKAHEAD, assertion(*negated, true), 0]);
            let patch = program.len() - 1;
            emit(inner, flags, true, program)?;
            program.push(MATCH);
            program[patch] = i32::try_from(program.len()).ok()?;
        }
        Node::LookBehind(inner, negated, Some((fewest, most))) => {
            let most = match most {
                Some(most) => i32::try_from(*most).ok()?,
                None => -1,
            };
            program.extend([
                LOOKBEHIND,
                i32::from(*negated),
                0,
                i32::try_from(*fewest).ok()?,
                most,
            ]);
            let patch = program.len() - 3;
            emit(inner, flags, back, program)?;
            program.push(MATCH);
            program[patch] = i32::try_from(program.len()).ok()?;
        }
        Node::Group(inner, index) if back => {
            // The group is defined once its body has matched, at its start; until then a
            // backreference to it sees the group as it was.
            let slot = i32::try_from(2 * index).ok()?;
            let end = LOOP_SLOTS + i32::try_from(program.len()).ok()?;
            program.extend([SAVE, end]);
            emit(inner, flags, back, program)?;
            program.extend([SAVE, slot, SAVE_FROM, slot + 1, end]);
        }
        Node::Group(inner, index) => {
            let slot = i32::try_from(2 * index).ok()?;
            program.extend([SAVE, slot]);
            emit(inner, flags, back, program)?;
            program.extend([SAVE, slot + 1]);
        }
        Node::Concat(parts) if back => {
            for part in parts.iter().rev() {
                emit(part, flags, back, program)?;
            }
        }
        Node::Concat(parts) => {
            for part in parts {
                emit(part, flags, back, program)?;
            }
        }
        Node::Alternation(alternatives) => {
            // split first, second; first; jmp end; second ... the last has no jump.
            let mut jumps = Vec::new();
            for (index, alternative) in alternatives.iter().enumerate() {
                if index + 1 < alternatives.len() {
                    let split = program.len();
                    program.extend([SPLIT, 0, 0]);
                    program[split + 1] = i32::try_from(program.len()).ok()?;
                    emit(alternative, flags, back, program)?;
                    jumps.push(program.len());
                    program.extend([JMP, 0]);
                    program[split + 2] = i32::try_from(program.len()).ok()?;
                } else {
                    emit(alternative, flags, back, program)?;
                }
            }
            let end = i32::try_from(program.len()).ok()?;
            for jump in jumps {
                program[jump + 1] = end;
            }
        }
        Node::Repeat(inner, min, max, greedy) => {
            // Each iteration starts with the groups of the body undefined (`RepeatMatcher`,
            // 22.2.2.3.1, step 4), so a group that did not take part in the last iteration holds
            // nothing from an earlier one.
            let body = |program: &mut Vec<i32>| -> Option<()> {
                if let Some((first, last)) = group_range(inner) {
                    program.extend([
                        CLEAR,
                        i32::try_from(2 * first).ok()?,
                        i32::try_from(2 * last + 1).ok()?,
                    ]);
                }
                emit(inner, flags, back, program)
            };
            // An iteration after the minimum that consumes nothing is dropped (step 2.b), which only
            // a body that can match nothing needs to check.
            let guarded = |program: &mut Vec<i32>,
                           slot: i32,
                           body: &dyn Fn(&mut Vec<i32>) -> Option<()>|
             -> Option<()> {
                if !nullable(inner) {
                    return body(program);
                }
                program.extend([SAVE, slot]);
                body(program)?;
                program.extend([PROGRESS, slot]);
                Some(())
            };
            for _ in 0..*min {
                body(program)?;
            }
            // The first operand of a split is the branch tried first: the copy when greedy, the
            // way out when lazy.
            let order = |copy: usize, out: usize| {
                if *greedy { [copy, out] } else { [out, copy] }
            };
            match max {
                // `x*` after the required copies.
                None => {
                    let split = program.len();
                    program.extend([SPLIT, 0, 0]);
                    let slot = LOOP_SLOTS + i32::try_from(split).ok()?;
                    guarded(program, slot, &body)?;
                    program.extend([JMP, i32::try_from(split).ok()?]);
                    let [first, second] = order(split + 3, program.len());
                    program[split + 1] = i32::try_from(first).ok()?;
                    program[split + 2] = i32::try_from(second).ok()?;
                }
                // Each optional copy is entered only after the one before it matched.
                Some(max) => {
                    let mut splits = Vec::new();
                    for _ in *min..*max {
                        let split = program.len();
                        splits.push(split);
                        program.extend([SPLIT, 0, 0]);
                        let slot = LOOP_SLOTS + i32::try_from(split).ok()?;
                        guarded(program, slot, &body)?;
                    }
                    let end = program.len();
                    for split in splits {
                        let [first, second] = order(split + 3, end);
                        program[split + 1] = i32::try_from(first).ok()?;
                        program[split + 2] = i32::try_from(second).ok()?;
                    }
                }
            }
        }
    }
    if back && matches!(node, Node::Char(_) | Node::Any | Node::Class(..)) {
        program[first] += BACKWARD;
    }
    Some(())
}
