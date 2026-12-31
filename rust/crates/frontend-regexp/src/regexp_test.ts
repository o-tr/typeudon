// A regular expression program (see regexp_program.rs) run over a string: whether the program
// matches somewhere in it. The automaton keeps every state the input can be in, so the time is
// linear in the string, and a state added twice for one position is dropped because it can
// only reach what the first copy reaches. Program operands are written whole by the encoder,
// and state lists contain only appended program positions. Use the same scalar read default
// for these bounded reads as elsewhere in this helper: the absent arm is unreachable.
// Why a list of the states seen rather than a mark per
// state: the compiler admits an array write only at an index it can prove is in range.
// The integer below `value`, without a global `Math` the author's program could shadow.
function __typeudon_regex_floor(value: number): number {
  const whole = value - (value % 1);
  return value < 0 && value % 1 !== 0 ? whole - 1 : whole;
}

function __typeudon_regex_word(text: string, index: number): boolean {
  if (index < 0 || index >= text.length) {
    return false;
  }
  const unit = text.charCodeAt(index);
  return (
    (unit >= 48 && unit <= 57) ||
    (unit >= 65 && unit <= 90) ||
    unit === 95 ||
    (unit >= 97 && unit <= 122)
  );
}

// The word test of `\\b` under `iu`. Why not `__typeudon_regex_word` with the two code points
// added: without `i` they are not word characters, and that test is the one `\\w`'s boundary reads.
function __typeudon_regex_word_folded(text: string, index: number): boolean {
  if (__typeudon_regex_word(text, index)) {
    return true;
  }
  const unit = index < 0 || index >= text.length ? -1 : text.charCodeAt(index);
  return unit === 0x17f || unit === 0x212a;
}

function __typeudon_regex_line(unit: number): boolean {
  return unit === 10 || unit === 13 || unit === 0x2028 || unit === 0x2029;
}

// Whether the assertion `op` (`^`, `$`, `\\b`, `\\B`, the multiline forms of the first two, that
// the position is not inside a surrogate pair, and `\\b`, `\\B` under `iu`) holds at `position`.
function __typeudon_regex_holds(
  op: number,
  text: string,
  position: number,
): boolean {
  if (op === 19) {
    if (position === 0 || position >= text.length) {
      return true;
    }
    const before = text.charCodeAt(position - 1);
    const after = text.charCodeAt(position);
    return !(
      before >= 0xd800 &&
      before <= 0xdbff &&
      after >= 0xdc00 &&
      after <= 0xdfff
    );
  }
  if (op === 6) {
    return position === 0;
  }
  if (op === 7) {
    return position === text.length;
  }
  if (op === 10) {
    return (
      position === 0 || __typeudon_regex_line(text.charCodeAt(position - 1))
    );
  }
  if (op === 11) {
    return (
      position === text.length ||
      __typeudon_regex_line(text.charCodeAt(position))
    );
  }
  if (op === 22 || op === 23) {
    const folded =
      __typeudon_regex_word_folded(text, position - 1) !==
      __typeudon_regex_word_folded(text, position);
    return folded === (op === 22);
  }
  const boundary =
    __typeudon_regex_word(text, position - 1) !==
    __typeudon_regex_word(text, position);
  return boundary === (op === 8);
}

// Whether the lookahead or lookbehind at `pc` (instruction 16 or 17) holds at `position`, for a
// caller that has no stack of its own to run the body on: the automaton, which meets one inside
// the body of a lookbehind. A lookbehind body has no group, so it is a test of the text at one
// position, and running its body forwards from each start its lengths allow finds what matching it
// backwards finds. Under `u` (a program that starts with instruction 19) no start between the
// units of a pair is tried: backwards the pair is one code point.
function __typeudon_regex_look(
  program: number[],
  text: string,
  pc: number,
  position: number,
): boolean {
  let inside = false;
  if ((program[pc] ?? 0) === 16) {
    // A body that needs the captures of the match is not decided here: it holds, which is the
    // answer that keeps every start a match may have.
    if ((program[pc + 1] ?? 0) >= 2) {
      return true;
    }
    inside = __typeudon_regex_match_at(program, text, position, pc + 3) >= 0;
  } else {
    const fewest = program[pc + 3] ?? 0;
    const most = program[pc + 4] ?? 0;
    const unicode = (program[0] ?? 0) === 19;
    for (
      let from = position - fewest;
      from >= 0 && (most < 0 || from >= position - most) && !inside;
      from--
    ) {
      const split =
        unicode &&
        from > 0 &&
        from < text.length &&
        text.charCodeAt(from - 1) >= 0xd800 &&
        text.charCodeAt(from - 1) <= 0xdbff &&
        text.charCodeAt(from) >= 0xdc00 &&
        text.charCodeAt(from) <= 0xdfff;
      inside =
        !split && __typeudon_regex_ends_at(program, text, from, pc + 5, position);
    }
  }
  return inside === ((program[pc + 1] ?? 0) === 0);
}

// `?? 0` on a number read from an array: the compiler admits a push only of a value it knows is
// present, and the fallback turns an absent one into a number.
// Adds the states reachable from `start` without reading a unit to `list`, and tells whether one
// of them is the end of the program. With `stop` false the end is kept in `list` and the rest are
// still added, for a caller that asks where a match ends rather than whether one does.
function __typeudon_regex_add(
  program: number[],
  text: string,
  seen: number[],
  list: number[],
  start: number,
  position: number,
  stop: boolean,
): boolean {
  const pending: number[] = [start];
  while (pending.length > 0) {
    const pc = pending.pop() as number;
    if (seen.indexOf(pc) !== -1) {
      continue;
    }
    seen.push(pc);
    const op = program[pc] ?? 0;
    if (op === 0) {
      if (stop) {
        return true;
      }
      list.push(pc);
    } else if (op === 5) {
      pending.push(program[pc + 1] ?? 0);
    } else if (op === 4) {
      pending.push(program[pc + 2] ?? 0);
      pending.push(program[pc + 1] ?? 0);
    } else if (op === 13) {
      // The capture slots matter to the matcher that records them, not to this one.
      pending.push(pc + 2);
    } else if (op === 14) {
      pending.push(pc + 3);
    } else if (op === 18) {
      // The progress check belongs to the matcher that backtracks, which this one is not.
      pending.push(pc + 2);
    } else if ((op >= 6 && op <= 11) || op === 19 || op === 22 || op === 23) {
      if (__typeudon_regex_holds(op, text, position)) {
        pending.push(pc + 1);
      }
    } else if (op === 16 || op === 17) {
      // A lookaround in the body of a lookbehind: the body is jumped over, not entered.
      if (__typeudon_regex_look(program, text, pc, position)) {
        pending.push(program[pc + 2] ?? 0);
      }
    } else {
      list.push(pc);
    }
  }
  return false;
}

// `__typeudon_regex_add` that leaves out a state that reads a unit and is in `dead`, the ones known
// at this position to reach no match, when `prune`. Why a copy and not two more parameters of that
// one: every call of it passes its arguments, which cost steps on the searches that have no use for
// them.
function __typeudon_regex_add_pruned(
  program: number[],
  text: string,
  seen: number[],
  list: number[],
  dead: number[],
  prune: boolean,
  start: number,
  position: number,
  stop: boolean,
): boolean {
  const pending: number[] = [start];
  while (pending.length > 0) {
    const pc = pending.pop() as number;
    if (seen.indexOf(pc) !== -1) {
      continue;
    }
    seen.push(pc);
    const op = program[pc] ?? 0;
    if (op === 0) {
      if (stop) {
        return true;
      }
      list.push(pc);
    } else if (op === 5) {
      pending.push(program[pc + 1] ?? 0);
    } else if (op === 4) {
      pending.push(program[pc + 2] ?? 0);
      pending.push(program[pc + 1] ?? 0);
    } else if (op === 13) {
      // The capture slots matter to the matcher that records them, not to this one.
      pending.push(pc + 2);
    } else if (op === 14) {
      pending.push(pc + 3);
    } else if (op === 18) {
      // The progress check belongs to the matcher that backtracks, which this one is not.
      pending.push(pc + 2);
    } else if ((op >= 6 && op <= 11) || op === 19 || op === 22 || op === 23) {
      if (__typeudon_regex_holds(op, text, position)) {
        pending.push(pc + 1);
      }
    } else if (op === 16 || op === 17) {
      // A lookaround in the body of a lookbehind: the body is jumped over, not entered.
      if (__typeudon_regex_look(program, text, pc, position)) {
        pending.push(program[pc + 2] ?? 0);
      }
    } else if (op === 15) {
      // A backreference matches no text when its group captured none, and otherwise a text the
      // group's body matches: the automaton goes on past it, or through a copy of that body
      // (see `__typeudon_regex_find_groups_memo`).
      pending.push(pc + 3);
      pending.push(program[pc + 2] ?? 0);
    } else if (!prune || dead.indexOf(pc) === -1) {
      list.push(pc);
    }
  }
  return false;
}

// `ahead` is the unit after `unit`, or -1 at the end of the text: a code point class reads a
// surrogate pair whole. An instruction 32 above one of these reads the unit before the position
// (a lookbehind's body, matched backwards), and is the one it is above.
function __typeudon_regex_step(
  program: number[],
  pc: number,
  unit: number,
  ahead: number,
): number {
  const op = (program[pc] ?? 0) % 32;
  if (op === 21) {
    const count = program[pc + 1] ?? 0;
    const pair =
      unit >= 0xd800 && unit <= 0xdbff && ahead >= 0xdc00 && ahead <= 0xdfff;
    const point = pair
      ? 0x10000 + (unit - 0xd800) * 0x400 + (ahead - 0xdc00)
      : unit;
    // The ranges are sorted and apart, so the one that may hold the code point is found by
    // halving.
    let low = 0;
    let high = count - 1;
    let inside = false;
    while (low <= high && !inside) {
      const middle = __typeudon_regex_floor((low + high) / 2);
      if (point < (program[pc + 2 + 2 * middle] ?? 0)) {
        high = middle - 1;
      } else if (point > (program[pc + 3 + 2 * middle] ?? 0)) {
        low = middle + 1;
      } else {
        inside = true;
      }
    }
    if (!inside) {
      return -1;
    }
    // A pair goes on to the `ANY_ALL` after the ranges for its second unit; one unit skips it.
    return pair ? pc + 2 + 2 * count : pc + 3 + 2 * count;
  }
  if (op === 1) {
    return unit === program[pc + 1] ? pc + 2 : -1;
  }
  if (op === 2) {
    return __typeudon_regex_line(unit) ? -1 : pc + 1;
  }
  if (op === 12) {
    return pc + 1;
  }
  const count = program[pc + 2] ?? 0;
  let inside = false;
  for (let r = 0; r < count; r++) {
    if (unit >= (program[pc + 3 + 2 * r] ?? 0) && unit <= (program[pc + 4 + 2 * r] ?? 0)) {
      inside = true;
    }
  }
  return inside !== (program[pc + 1] === 1) ? pc + 3 + 2 * count : -1;
}

// The first position at or after `from` where a match may start, or one past the end of the text
// when there is none. The program ends with the units a match starts with, -1 for none, and whether
// it starts at position 0 only.
function __typeudon_regex_start(
  program: number[],
  text: string,
  from: number,
): number {
  if ((program[program.length - 1] ?? 0) === 1) {
    return from === 0 ? 0 : text.length + 1;
  }
  const first = program[program.length - 3] ?? -1;
  if (first < 0) {
    return from;
  }
  // Why a scan and not `indexOf`: the unit is a number, and naming `String` to turn it into text
  // would read a declaration of that name in the author's program.
  const second = program[program.length - 2] ?? -1;
  for (let at = from; at < text.length; at++) {
    const unit = text.charCodeAt(at);
    if (unit === first || unit === second) {
      return at;
    }
  }
  return text.length + 1;
}

function __typeudon_regex_test(program: number[], text: string): boolean {
  // [written tests]
  let current: number[] = [];
  let seen: number[] = [];
  for (let position = 0; position <= text.length; position++) {
    // With no state running, only a position where a match may start matters.
    if (current.length === 0) {
      const next = __typeudon_regex_start(program, text, position);
      if (next > text.length) {
        break;
      }
      if (next !== position) {
        position = next;
        seen = [];
      }
    }
    // A match may start here.
    if (__typeudon_regex_add(program, text, seen, current, 0, position, true)) {
      return true;
    }
    if (position === text.length) {
      break;
    }
    const unit = text.charCodeAt(position);
    const ahead =
      position + 1 < text.length ? text.charCodeAt(position + 1) : -1;
    const next: number[] = [];
    const nextSeen: number[] = [];
    for (let k = 0; k < current.length; k++) {
      const after = __typeudon_regex_step(program, current[k] ?? 0, unit, ahead);
      if (
        after >= 0 &&
        __typeudon_regex_add(
          program,
          text,
          nextSeen,
          next,
          after,
          position + 1,
          true,
        )
      ) {
        return true;
      }
    }
    current = next;
    seen = nextSeen;
  }
  return false;
}

// Why the states stay in the order a backtracking matcher tries them: a state that reaches the
// end of the program cuts off the ones after it, and only then is the end it found the one
// ECMAScript finds first. A search tries each start in turn, as a backtracking engine does, so a
// long unmatched suffix costs a pass per start.
function __typeudon_regex_match_at(
  program: number[],
  text: string,
  start: number,
  entry: number,
): number {
  let current: number[] = [];
  let seen: number[] = [];
  let end = -1;
  if (__typeudon_regex_add(program, text, seen, current, entry, start, true)) {
    end = start;
  }
  let position = start;
  while (current.length > 0 && position < text.length) {
    const unit = text.charCodeAt(position);
    const ahead =
      position + 1 < text.length ? text.charCodeAt(position + 1) : -1;
    const next: number[] = [];
    const nextSeen: number[] = [];
    for (let k = 0; k < current.length; k++) {
      const after = __typeudon_regex_step(program, current[k] ?? 0, unit, ahead);
      if (
        after >= 0 &&
        __typeudon_regex_add(
          program,
          text,
          nextSeen,
          next,
          after,
          position + 1,
          true,
        )
      ) {
        end = position + 1;
        break;
      }
    }
    current = next;
    seen = nextSeen;
    position++;
  }
  return end;
}

// Whether the program from `entry`, started at `start`, has a match that ends at `end`.
function __typeudon_regex_ends_at(
  program: number[],
  text: string,
  start: number,
  entry: number,
  end: number,
): boolean {
  let current: number[] = [];
  let seen: number[] = [];
  __typeudon_regex_add(program, text, seen, current, entry, start, false);
  for (let position = start; position < end && current.length > 0; position++) {
    const unit = text.charCodeAt(position);
    const ahead =
      position + 1 < text.length ? text.charCodeAt(position + 1) : -1;
    const next: number[] = [];
    const nextSeen: number[] = [];
    for (let k = 0; k < current.length; k++) {
      if ((program[current[k] ?? 0] ?? 0) !== 0) {
        const after = __typeudon_regex_step(program, current[k] ?? 0, unit, ahead);
        if (after >= 0) {
          __typeudon_regex_add(
            program,
            text,
            nextSeen,
            next,
            after,
            position + 1,
            false,
          );
        }
      }
    }
    current = next;
    seen = nextSeen;
  }
  for (let k = 0; k < current.length; k++) {
    if ((program[current[k] ?? 0] ?? 0) === 0) {
      return true;
    }
  }
  return false;
}

// The first match at or after `from`, as its start and end, or an empty list. One pass over the
// text: the states of every start tried so far run together, in the order a search that tries the
// starts one after another would try them (an earlier start before a later one, and within a
// start the order of the program), and each state remembers the start it came from. A state
// that reaches the end of the program cuts off the ones after it, the lower priority ones, and
// ends the starts tried; the ones before it go on and may still match, which is what an earlier
// start or a higher priority alternative does. So a long text with no match costs one pass, not
// a pass per start.
function __typeudon_regex_find(
  program: number[],
  text: string,
  from: number,
): number[] {
  // [written searches]
  let current: number[] = [];
  let origins: number[] = [];
  let seen: number[] = [];
  let foundStart = -1;
  let foundEnd = -1;
  for (let position = from; position <= text.length; position++) {
    if (foundStart < 0 && current.length === 0) {
      const next = __typeudon_regex_start(program, text, position);
      if (next > text.length) {
        break;
      }
      if (next !== position) {
        position = next;
        seen = [];
      }
    }
    if (foundStart < 0) {
      // A match may start here, after (below in priority) every start already running.
      const known = current.length;
      if (__typeudon_regex_add(program, text, seen, current, 0, position, true)) {
        foundStart = position;
        foundEnd = position;
      }
      for (let k = known; k < current.length; k++) {
        origins.push(position);
      }
    }
    if (position === text.length || current.length === 0) {
      if (foundStart >= 0 || position === text.length) {
        break;
      }
      seen = [];
      continue;
    }
    const unit = text.charCodeAt(position);
    const ahead =
      position + 1 < text.length ? text.charCodeAt(position + 1) : -1;
    const next: number[] = [];
    const nextOrigins: number[] = [];
    const nextSeen: number[] = [];
    for (let k = 0; k < current.length; k++) {
      const after = __typeudon_regex_step(program, current[k] ?? 0, unit, ahead);
      if (after >= 0) {
        const known = next.length;
        const hit = __typeudon_regex_add(
          program,
          text,
          nextSeen,
          next,
          after,
          position + 1,
          true,
        );
        for (let n = known; n < next.length; n++) {
          nextOrigins.push(origins[k] ?? 0);
        }
        if (hit) {
          foundStart = origins[k] ?? 0;
          foundEnd = position + 1;
          break;
        }
      }
    }
    current = next;
    origins = nextOrigins;
    seen = nextSeen;
  }
  const found: number[] = [];
  if (foundStart >= 0) {
    found.push(foundStart);
    found.push(foundEnd);
  }
  return found;
}

// `__typeudon_regex_find` for a caller that finds one match after another in one text. `dead` row
// `p` holds the states that read a unit at position `p` and are known to reach no match, and a pass that
// ends adds its own. Why those are exactly the states alive once the match is found: every state
// before the one that matched has a higher priority, and one that reached a match would have
// replaced it. Why that bounds the whole call: the next search starts where this match ends, at
// or after the first row it may read, and a state it shares with these ones dies there rather
// than being run to the end of the text again, which for `/a*b|a/g` is what each match cost.
// Why the rows below the end of the match are not kept: they hold the states of the match
// itself, which do reach one, and so the record starts over at each match found. Why the callers
// use it from the fourth search of a call on: a call that finds a few matches gains nothing from
// it, and pays the second pass for nothing; a plain search costs at most the length of the text,
// so three of them keep the total linear.
function __typeudon_regex_find_memo(
  program: number[],
  text: string,
  from: number,
  dead: number[][],
): number[] {
  // [written bounded searches]
  const none: number[] = [];
  // Why a flag: nothing is known dead until an earlier search of the call has found a match.
  const warm = dead.length > 0;
  let trailAt: number[] = [];
  let trailPc: number[] = [];
  let current: number[] = [];
  let origins: number[] = [];
  let seen: number[] = [];
  let foundStart = -1;
  let foundEnd = -1;
  for (let position = from; position <= text.length; position++) {
    if (foundStart < 0) {
      // A match may start here, after (below in priority) every start already running.
      const known = current.length;
      const startRow = warm ? (dead[position] ?? none) : none;
      if (
        __typeudon_regex_add_pruned(
          program,
          text,
          seen,
          current,
          startRow,
          warm && startRow.length > 0,
          0,
          position,
          true,
        )
      ) {
        foundStart = position;
        foundEnd = position;
        trailAt = [];
        trailPc = [];
      }
      for (let k = known; k < current.length; k++) {
        origins.push(position);
      }
    }
    // Why only once a match is found: what is alive before it is not known to be dead, and the
    // record starts over at the match.
    if (foundStart >= 0) {
      for (let k = 0; k < current.length; k++) {
        trailAt.push(position);
        trailPc.push(current[k] ?? 0);
      }
    }
    if (position === text.length || current.length === 0) {
      if (foundStart >= 0 || position === text.length) {
        break;
      }
      seen = [];
      continue;
    }
    const unit = text.charCodeAt(position);
    const ahead =
      position + 1 < text.length ? text.charCodeAt(position + 1) : -1;
    const next: number[] = [];
    const nextOrigins: number[] = [];
    const nextSeen: number[] = [];
    const row = warm ? (dead[position + 1] ?? none) : none;
    const prune = warm && row.length > 0;
    for (let k = 0; k < current.length; k++) {
      const after = __typeudon_regex_step(program, current[k] ?? 0, unit, ahead);
      if (after >= 0) {
        const known = next.length;
        const hit = __typeudon_regex_add_pruned(
          program,
          text,
          nextSeen,
          next,
          row,
          prune,
          after,
          position + 1,
          true,
        );
        for (let n = known; n < next.length; n++) {
          nextOrigins.push(origins[k] ?? 0);
        }
        if (hit) {
          foundStart = origins[k] ?? 0;
          foundEnd = position + 1;
          trailAt = [];
          trailPc = [];
          break;
        }
      }
    }
    current = next;
    origins = nextOrigins;
    seen = nextSeen;
  }
  if (foundStart >= 0) {
    for (let t = 0; t < trailAt.length; t++) {
      const at = trailAt[t] ?? 0;
      if (at >= foundEnd) {
        while (dead.length <= at) {
          dead.push([]);
        }
        // The row exists, made just above.
        (dead[at] ?? none).push(trailPc[t] ?? 0);
      }
    }
  }
  const found: number[] = [];
  if (foundStart >= 0) {
    found.push(foundStart);
    found.push(foundEnd);
  }
  return found;
}

// GetSubstitution of ECMAScript: `$$`, `$&`, `` $` `` and `$'` stand for a dollar sign, the match,
// and the text before and after it, and `$n` or `$nn` for the text of group n when the pattern has
// that many groups (undefined is the empty text). `found` holds the start and end of the match
// and then of each group, and a group that took no part has both at -1. Any other `$` is kept as
// written, which includes `$0`, a number above the count of groups, and `$<name>`, since a
// pattern here has no named group.
function __typeudon_regex_substitute(
  replacement: string,
  text: string,
  found: number[],
): string {
  if (replacement.indexOf("$") < 0) {
    return replacement;
  }
  const start = found[0] ?? 0;
  const end = found[1] ?? 0;
  const groups = found.length / 2 - 1;
  let result = "";
  for (let i = 0; i < replacement.length; i++) {
    const ch = replacement.charAt(i);
    const next = i + 1 < replacement.length ? replacement.charAt(i + 1) : "";
    const digit = next.length === 1 ? next.charCodeAt(0) - 48 : -1;
    if (ch === "$" && next === "$") {
      result += "$";
      i++;
    } else if (ch === "$" && next === "&") {
      result += text.slice(start, end);
      i++;
    } else if (ch === "$" && next === "`") {
      result += text.slice(0, start);
      i++;
    } else if (ch === "$" && next === "'") {
      result += text.slice(end);
      i++;
    } else if (ch === "$" && digit >= 0 && digit <= 9) {
      let index = digit;
      let used = 1;
      if (i + 2 < replacement.length) {
        const second = replacement.charCodeAt(i + 2) - 48;
        if (second >= 0 && second <= 9) {
          const both = digit * 10 + second;
          if (both >= 1 && both <= groups) {
            index = both;
            used = 2;
          }
        }
      }
      if (index >= 1 && index <= groups) {
        const from = found[2 * index] ?? -1;
        const to = found[2 * index + 1] ?? -1;
        if (from >= 0 && to >= 0) {
          result += text.slice(from, to);
        }
        i += used;
      } else {
        result += ch;
      }
    } else {
      result += ch;
    }
  }
  return result;
}

function __typeudon_regex_replace(
  program: number[],
  text: string,
  replacement: string,
  all: boolean,
): string {
  let result = "";
  let next = 0;
  let from = 0;
  const dead: number[][] = [];
  let searches = 0;
  while (from <= text.length) {
    const found = searches > 3
      ? __typeudon_regex_find_memo(program, text, from, dead)
      : __typeudon_regex_find(program, text, from);
    if (found.length === 0) {
      break;
    }
    searches++;
    const start = found[0] ?? 0;
    const end = found[1] ?? 0;
    result +=
      text.slice(next, start) +
      __typeudon_regex_substitute(replacement, text, found);
    next = end;
    if (!all) {
      break;
    }
    from = end === start ? end + 1 : end;
  }
  return result + text.slice(next);
}

function __typeudon_regex_search(program: number[], text: string): number {
  const found = __typeudon_regex_find(program, text, 0);
  return found.length === 0 ? -1 : (found[0] ?? -1);
}

function __typeudon_regex_split(
  program: number[],
  text: string,
  limit: number | undefined,
): string[] {
  const parts: string[] = [];
  const most = limit === (void 0) ? 4294967295 : limit >>> 0;
  if (most === 0) {
    return parts;
  }
  const size = text.length;
  if (size === 0) {
    if (__typeudon_regex_match_at(program, text, 0, 0) < 0) {
      parts.push(text);
    }
    return parts;
  }
  let piece = 0;
  let at = 0;
  const dead: number[][] = [];
  let searches = 0;
  while (at < size) {
    const match = searches > 3
      ? __typeudon_regex_find_memo(program, text, at, dead)
      : __typeudon_regex_find(program, text, at);
    searches++;
    if (match.length === 0 || (match[0] ?? 0) >= size) {
      break;
    }
    at = match[0] ?? 0;
    const end = match[1] ?? 0;
    const stop = end < size ? end : size;
    if (stop === piece) {
      at++;
      continue;
    }
    parts.push(text.slice(piece, at));
    if (parts.length === most) {
      return parts;
    }
    piece = stop;
    at = piece;
  }
  parts.push(text.slice(piece, size));
  return parts;
}

// What a write of a match keeps beside its variable is stored by the other arguments.
function __typeudon_regex_held(
  _subject: string,
  _result: boolean,
  _input: string,
  _present: boolean,
  _index: number,
  _groups: boolean,
): boolean {
  return true;
}

// `String.prototype.match` of a pattern with no group: the text of the first match, or with `g` of
// every match, and null when there is none. A match of nothing moves the search on by one unit, as
// `RegExp.prototype[@@match]` advances `lastIndex`.
function __typeudon_regex_match(
  program: number[],
  text: string,
  all: boolean,
): string[] | null {
  const matches: string[] = [];
  let from = 0;
  const dead: number[][] = [];
  let searches = 0;
  while (from <= text.length) {
    const found = searches > 3
      ? __typeudon_regex_find_memo(program, text, from, dead)
      : __typeudon_regex_find(program, text, from);
    if (found.length === 0) {
      break;
    }
    searches++;
    const start = found[0] ?? 0;
    const end = found[1] ?? 0;
    matches.push(text.slice(start, end));
    if (!all) {
      break;
    }
    from = end === start ? end + 1 : end;
  }
  return matches.length === 0 ? null : matches;
}

// The `Canonicalize` of `unit` read from the operands at `at` (the ranges of the units whose fold
// is wanted, then the pairs of a unit and its fold where they differ), or -1 for a unit outside
// the ranges, whose fold is none of those.
function __typeudon_regex_fold(
  program: number[],
  at: number,
  unit: number,
): number {
  const ranges = program[at] ?? 0;
  let inside = false;
  for (let r = 0; r < ranges; r++) {
    if (
      unit >= (program[at + 1 + 2 * r] ?? 0) &&
      unit <= (program[at + 2 + 2 * r] ?? 0)
    ) {
      inside = true;
    }
  }
  if (!inside) {
    return -1;
  }
  const pairs = at + 1 + 2 * ranges;
  const count = program[pairs] ?? 0;
  for (let k = 0; k < count; k++) {
    if ((program[pairs + 1 + 2 * k] ?? 0) === unit) {
      return program[pairs + 2 + 2 * k] ?? unit;
    }
  }
  return unit;
}

// Whether the text at `position` is the text from `from` to `to` compared unit by unit through
// `Canonicalize` (`BackreferenceMatcher` with `i`, 22.2.2.7.2).
function __typeudon_regex_same_folded(
  program: number[],
  at: number,
  text: string,
  from: number,
  to: number,
  position: number,
): boolean {
  for (let k = 0; k < to - from; k++) {
    const captured = text.charCodeAt(from + k);
    const unit = text.charCodeAt(position + k);
    if (
      unit !== captured &&
      __typeudon_regex_fold(program, at, unit) !==
        __typeudon_regex_fold(program, at, captured)
    ) {
      return false;
    }
  }
  return true;
}

// Why `end` and not the length of the text: a captured text that ends in a high surrogate holds
// that surrogate alone, even when the subject goes on with a low one.
function __typeudon_regex_point(text: string, index: number, end: number): number {
  const unit = text.charCodeAt(index);
  if (unit >= 0xd800 && unit <= 0xdbff && index + 1 < end) {
    const low = text.charCodeAt(index + 1);
    if (low >= 0xdc00 && low <= 0xdfff) {
      return 0x10000 + (unit - 0xd800) * 0x400 + (low - 0xdc00);
    }
  }
  return unit;
}

// `BackreferenceMatcher` under `u` and `i`. Why the end it reached and not `to - from` more
// units: two code points that fold alike may be of different widths, so the subject moves by its
// own code points.
function __typeudon_regex_same_folded_points(
  program: number[],
  at: number,
  text: string,
  from: number,
  to: number,
  position: number,
): number {
  let i = from;
  let j = position;
  while (i < to) {
    if (j >= text.length) {
      return -1;
    }
    const captured = __typeudon_regex_point(text, i, to);
    const point = __typeudon_regex_point(text, j, text.length);
    if (
      point !== captured &&
      __typeudon_regex_fold(program, at, point) !==
        __typeudon_regex_fold(program, at, captured)
    ) {
      return -1;
    }
    i += captured > 0xffff ? 2 : 1;
    j += point > 0xffff ? 2 : 1;
  }
  return j;
}

// The program run as a backtracking matcher from `start`, which records the groups: the capture
// slots (the start and end of the match, then of each group, -1 when a group took no part), or an
// empty list when there is no match at `start`. Why not the automaton: it keeps one state per
// position of the program and so cannot carry what each path captured. The alternatives are
// tried in the order the program lists them, as ECMAScript tries them, so the first match is the
// one it finds; a repetition whose body can match nothing is not given to it, which is what keeps
// it from looping. Why a log of writes with a mark to cut back to rather than an array of slots:
// the compiler admits an array write only at an index it can prove is in range, and a push and a
// pop are always admitted.
function __typeudon_regex_capture_at(
  program: number[],
  text: string,
  start: number,
  slots: number,
  dead: number[][],
  pruning: boolean,
): number[] {
  // [written matchers]
  const log: number[] = [];
  const stack: number[] = [];
  let pc = 0;
  let position = start;
  while (true) {
    const op = program[pc] ?? 0;
    let failed = false;
    // The last instruction, before the five words that name the program and that the search loops read.
    if (op === 0 && pc + 6 === program.length) {
      const result: number[] = [];
      for (let slot = 0; slot < slots; slot++) {
        let value = -1;
        if (slot === 0) {
          value = start;
        } else if (slot === 1) {
          value = position;
        } else {
          for (let i = log.length - 2; i >= 0; i -= 2) {
            if (log[i] === slot) {
              value = log[i + 1] ?? -1;
              break;
            }
          }
        }
        result.push(value);
      }
      return result;
    }
    if (op === 0) {
      // The end of a lookahead's body, which is the only match that is not the last instruction.
      // The newest barrier on the stack is the lookahead's: what the body tried after it is given
      // up (a lookahead is not backtracked into), and the captures it made stay.
      let at = stack.length - 3;
      while (at >= 0 && (stack[at] ?? 0) >= 0) {
        at -= 3;
      }
      const look = -1 - (stack[at] ?? -1);
      const resume = stack[at + 1] ?? 0;
      while (stack.length > at) {
        stack.pop();
      }
      if ((program[look + 1] ?? 0) % 2 === 0) {
        position = resume;
        pc = program[look + 2] ?? 0;
      } else {
        failed = true;
      }
    } else if (op === 4) {
      stack.push(program[pc + 2] ?? 0, position, log.length);
      pc = program[pc + 1] ?? 0;
    } else if (op === 5) {
      pc = program[pc + 1] ?? 0;
    } else if (op === 13) {
      log.push(program[pc + 1] ?? 0, position);
      pc += 2;
    } else if (op === 25) {
      // A group matched backwards takes its end from the slot that held it, at its start.
      const source = program[pc + 2] ?? 0;
      let held = -1;
      for (let i = log.length - 2; i >= 0; i -= 2) {
        if (log[i] === source) {
          held = log[i + 1] ?? -1;
          break;
        }
      }
      log.push(program[pc + 1] ?? 0, held);
      pc += 3;
    } else if (op === 14) {
      const first = program[pc + 1] ?? 0;
      const last = program[pc + 2] ?? 0;
      for (let k = 0; k <= last - first; k++) {
        log.push(first + k, -1);
      }
      pc += 3;
    } else if (op === 18) {
      // An iteration of a repetition that consumed nothing fails once the repetition has its
      // minimum (`RepeatMatcher`, 22.2.2.3.1, step 2.b); the mark is the position the iteration
      // began at, the newest write of its slot.
      const mark = program[pc + 1] ?? 0;
      let began = -1;
      for (let i = log.length - 2; i >= 0; i -= 2) {
        if (log[i] === mark) {
          began = log[i + 1] ?? -1;
          break;
        }
      }
      if (began === position) {
        failed = true;
      } else {
        pc += 2;
      }
    } else if (op === 15 || op === 47 || op === 20 || op === 24) {
      // A backreference matches the text its group captured, and nothing when the group has
      // captured none (it is undefined, or not yet closed). With `i` (20) each unit is compared
      // by its `Canonicalize`, which the operands give for the units the group can hold.
      const group = program[pc + 1] ?? 0;
      let after = pc + 3;
      if (op === 20 || op === 24) {
        const ranges = program[pc + 2] ?? 0;
        after = pc + 4 + 2 * ranges + 2 * (program[pc + 3 + 2 * ranges] ?? 0);
      }
      // The newest write of a slot is the one that counts, also when it is -1 (the group was
      // cleared at the start of an iteration), so whether a slot was met is kept apart from its
      // value.
      let from = -1;
      let to = -1;
      let metFrom = false;
      let metTo = false;
      for (let i = log.length - 2; i >= 0 && !(metFrom && metTo); i -= 2) {
        const slot = log[i] ?? 0;
        if (slot === 2 * group && !metFrom) {
          metFrom = true;
          from = log[i + 1] ?? -1;
        } else if (slot === 2 * group + 1 && !metTo) {
          metTo = true;
          to = log[i + 1] ?? -1;
        }
      }
      const reached =
        op === 24 && from >= 0 && to >= 0
          ? __typeudon_regex_same_folded_points(
              program,
              pc + 2,
              text,
              from,
              to,
              position,
            )
          : -1;
      if (from < 0 || to < 0) {
        pc = after;
      } else if (op === 47) {
        // Backwards: the text that ends at the position is the captured one.
        if (
          position - (to - from) >= 0 &&
          text.slice(position - (to - from), position) === text.slice(from, to)
        ) {
          position -= to - from;
          pc = after;
        } else {
          failed = true;
        }
      } else if (op === 24) {
        if (reached >= 0) {
          position = reached;
          pc = after;
        } else {
          failed = true;
        }
      } else if (
        position + (to - from) <= text.length &&
        (op === 15
          ? text.slice(position, position + (to - from)) ===
            text.slice(from, to)
          : __typeudon_regex_same_folded(program, pc + 2, text, from, to, position))
      ) {
        position += to - from;
        pc = after;
      } else {
        failed = true;
      }
    } else if (op === 16) {
      // A lookahead runs its body here, behind a barrier on the stack: a body that matches ends at
      // the match above, and one that fails every way back reaches the barrier below. Why not a
      // recursive call of this matcher: the compiler does not admit the arrays of a recursive
      // frame here.
      stack.push(-1 - pc, position, log.length);
      pc += 3;
    } else if (op === 17) {
      // A lookbehind holds when its body, run by the automaton from a start its lengths allow,
      // has a match that ends at this position.
      if (__typeudon_regex_look(program, text, pc, position)) {
        pc = program[pc + 2] ?? 0;
      } else {
        failed = true;
      }
    } else if ((op >= 6 && op <= 11) || op === 19 || op === 22 || op === 23) {
      if (__typeudon_regex_holds(op, text, position)) {
        pc += 1;
      } else {
        failed = true;
      }
    } else if (op > 32) {
      const after =
        position > 0
          ? __typeudon_regex_step(program, pc, text.charCodeAt(position - 1), -1)
          : -1;
      if (after >= 0) {
        pc = after;
        position--;
      } else {
        failed = true;
      }
    } else if (position < text.length) {
      // A state known to reach no match fails without reading a unit (the rows are the ones
      // `__typeudon_regex_find_memo` records, for a program without a backreference).
      const after =
        pruning && (dead[position] ?? []).indexOf(pc) !== -1
          ? -1
          : __typeudon_regex_step(
              program,
              pc,
              text.charCodeAt(position),
              position + 1 < text.length ? text.charCodeAt(position + 1) : -1,
            );
      if (after >= 0) {
        pc = after;
        position++;
      } else {
        failed = true;
      }
    } else {
      failed = true;
    }
    while (failed) {
      if (stack.length === 0) {
        return [];
      }
      const mark = stack.pop() ?? 0;
      const resume = stack.pop() ?? 0;
      const target = stack.pop() ?? 0;
      while (log.length > mark) {
        log.pop();
      }
      if (target >= 0) {
        position = resume;
        pc = target;
        failed = false;
      } else if ((program[-1 - target + 1] ?? 0) % 2 !== 0) {
        // The body of a negative lookahead failed every way, which is what it asserts.
        position = resume;
        pc = program[-1 - target + 2] ?? 0;
        failed = false;
      }
    }
  }
}

// `RegExp.prototype.test` of a `g` expression that a variable holds, from `lastIndex`: the end of
// the first match at or after `from`, which is the new `lastIndex`, or -1 when there is none or
// `from` is past the end of the text (the caller then sets `lastIndex` to 0).
// Where a search from `lastIndex` starts: under `u` (whose program starts with instruction 19)
// a `lastIndex` between the two units of a pair names the code point the pair is, so the search
// starts at its first unit (`RegExpBuiltinExec`, step 13.b: "the character that was obtained
// from element lastIndex"). Why not a start between the units: no code point starts there, and
// the program's first instruction would refuse it.
function __typeudon_regex_point_start(
  program: number[],
  text: string,
  from: number,
): number {
  if ((program[0] ?? 0) !== 19 || from <= 0 || from >= text.length) {
    return from;
  }
  const before = text.charCodeAt(from - 1);
  const after = text.charCodeAt(from);
  return before >= 0xd800 &&
    before <= 0xdbff &&
    after >= 0xdc00 &&
    after <= 0xdfff
    ? from - 1
    : from;
}

function __typeudon_regex_test_from(
  program: number[],
  text: string,
  from: number,
): number {
  if (from > text.length) {
    return -1;
  }
  const found = __typeudon_regex_find(
    program,
    text,
    __typeudon_regex_point_start(program, text, from),
  );
  return found.length === 0 ? -1 : (found[1] ?? -1);
}

// The same for a program that only the backtracking matcher runs.
function __typeudon_regex_test_from_groups(
  program: number[],
  text: string,
  from: number,
  slots: number,
): number {
  if (from > text.length) {
    return -1;
  }
  const found = __typeudon_regex_find_groups(
    program,
    text,
    __typeudon_regex_point_start(program, text, from),
    slots,
  );
  return found.length === 0 ? -1 : (found[1] ?? -1);
}

function __typeudon_regex_find_groups(
  program: number[],
  text: string,
  from: number,
  slots: number,
): number[] {
  const none: number[][] = [];
  for (
    let start = __typeudon_regex_start(program, text, from);
    start <= text.length;
    start = __typeudon_regex_start(program, text, start + 1)
  ) {
    const found = __typeudon_regex_capture_at(program, text, start, slots, none, false);
    if (found.length > 0) {
      return found;
    }
  }
  return [];
}

// `__typeudon_regex_find_groups` for the search after the first of a call: the automaton finds
// where the match starts, which it proves without trying each start, and leaves the states it
// proved dead, and the matcher that records the groups then fails at those at once instead of
// running the higher priority alternatives to the end of the text. Why the automaton's start is
// only where the matcher begins: it accepts a superset of what the matcher accepts (a
// repetition that matches nothing, a backreference that is taken to match any text its group's
// body matches, a lookaround that needs the captures and is taken to hold), so the matcher goes on to later starts when it
// fails there. Why that superset keeps the dead states valid: a state that reaches no match
// when more is allowed reaches none when less is, whatever the groups captured.
function __typeudon_regex_find_groups_memo(
  program: number[],
  text: string,
  from: number,
  slots: number,
  dead: number[][],
): number[] {
  const span = __typeudon_regex_find_memo(program, text, from, dead);
  if (span.length === 0) {
    return [];
  }
  for (let start = span[0] ?? 0; start <= text.length; start++) {
    const found = __typeudon_regex_capture_at(program, text, start, slots, dead, true);
    if (found.length > 0) {
      return found;
    }
  }
  return [];
}

function __typeudon_regex_replace_groups(
  program: number[],
  text: string,
  replacement: string,
  all: boolean,
  slots: number,
  memo: boolean,
): string {
  let result = "";
  let next = 0;
  let from = 0;
  const dead: number[][] = [];
  let searches = 0;
  while (from <= text.length) {
    const found =
      memo && searches > 3
        ? __typeudon_regex_find_groups_memo(program, text, from, slots, dead)
        : __typeudon_regex_find_groups(program, text, from, slots);
    searches++;
    if (found.length === 0) {
      break;
    }
    const start = found[0] ?? 0;
    const end = found[1] ?? 0;
    result +=
      text.slice(next, start) +
      __typeudon_regex_substitute(replacement, text, found);
    next = end;
    if (!all) {
      break;
    }
    from = end === start ? end + 1 : end;
  }
  return result + text.slice(next);
}

// `RegExp.prototype[@@split]` of a pattern with groups that all take part in a match: the text
// between matches, with the text of each group after each separator. The caller refuses a group
// that may take no part, whose text would be undefined.
function __typeudon_regex_split_groups(
  program: number[],
  text: string,
  limit: number | undefined,
  slots: number,
  memo: boolean,
): string[] {
  const parts: string[] = [];
  const most = limit === (void 0) ? 4294967295 : limit >>> 0;
  if (most === 0) {
    return parts;
  }
  const size = text.length;
  if (size === 0) {
    if (__typeudon_regex_capture_at(program, text, 0, slots, [], false).length === 0) {
      parts.push(text);
    }
    return parts;
  }
  let piece = 0;
  let at = 0;
  const dead: number[][] = [];
  let searches = 0;
  while (at < size) {
    const found =
      memo && searches > 3
        ? __typeudon_regex_find_groups_memo(program, text, at, slots, dead)
        : __typeudon_regex_find_groups(program, text, at, slots);
    searches++;
    if (found.length === 0 || (found[0] ?? 0) >= size) {
      break;
    }
    at = found[0] ?? 0;
    const end = found[1] ?? 0;
    const stop = end < size ? end : size;
    if (stop === piece) {
      at++;
      continue;
    }
    parts.push(text.slice(piece, at));
    if (parts.length === most) {
      return parts;
    }
    piece = stop;
    for (let group = 1; group * 2 < slots; group++) {
      const from = found[2 * group] ?? 0;
      const to = found[2 * group + 1] ?? 0;
      parts.push(text.slice(from, to));
      if (parts.length === most) {
        return parts;
      }
    }
    at = piece;
  }
  parts.push(text.slice(piece, size));
  return parts;
}

// `RegExp.prototype[@@split]` of a pattern with a group that may take no part in a match: that
// group's entry is undefined, which only an array that can hold undefined elements represents.
// Why a copy of `__typeudon_regex_split_groups` and not one function: the result type differs, and
// a program whose groups all take part must keep the `string[]` it is declared with.
function __typeudon_regex_split_optional(
  program: number[],
  text: string,
  limit: number | undefined,
  slots: number,
  memo: boolean,
): (string | undefined)[] {
  const parts: (string | undefined)[] = [];
  const most = limit === (void 0) ? 4294967295 : limit >>> 0;
  if (most === 0) {
    return parts;
  }
  const size = text.length;
  if (size === 0) {
    if (__typeudon_regex_capture_at(program, text, 0, slots, [], false).length === 0) {
      parts.push(text);
    }
    return parts;
  }
  let piece = 0;
  let at = 0;
  const dead: number[][] = [];
  let searches = 0;
  while (at < size) {
    const found =
      memo && searches > 3
        ? __typeudon_regex_find_groups_memo(program, text, at, slots, dead)
        : __typeudon_regex_find_groups(program, text, at, slots);
    searches++;
    if (found.length === 0 || (found[0] ?? 0) >= size) {
      break;
    }
    at = found[0] ?? 0;
    const end = found[1] ?? 0;
    const stop = end < size ? end : size;
    if (stop === piece) {
      at++;
      continue;
    }
    parts.push(text.slice(piece, at));
    if (parts.length === most) {
      return parts;
    }
    piece = stop;
    for (let group = 1; group * 2 < slots; group++) {
      const from = found[2 * group] ?? -1;
      const to = found[2 * group + 1] ?? -1;
      parts.push(from < 0 || to < 0 ? (void 0) : text.slice(from, to));
      if (parts.length === most) {
        return parts;
      }
    }
    at = piece;
  }
  parts.push(text.slice(piece, size));
  return parts;
}

// `test`, `search` and `match` of a pattern that has a backreference, which only the backtracking
// matcher runs.
function __typeudon_regex_test_groups(
  program: number[],
  text: string,
  slots: number,
): boolean {
  return __typeudon_regex_find_groups(program, text, 0, slots).length > 0;
}

function __typeudon_regex_search_groups(
  program: number[],
  text: string,
  slots: number,
): number {
  const found = __typeudon_regex_find_groups(program, text, 0, slots);
  return found.length === 0 ? -1 : (found[0] ?? -1);
}

function __typeudon_regex_match_groups(
  program: number[],
  text: string,
  all: boolean,
  slots: number,
  memo: boolean,
): string[] | null {
  const matches: string[] = [];
  let from = 0;
  const dead: number[][] = [];
  let searches = 0;
  while (from <= text.length) {
    const found =
      memo && searches > 3
        ? __typeudon_regex_find_groups_memo(program, text, from, slots, dead)
        : __typeudon_regex_find_groups(program, text, from, slots);
    searches++;
    if (found.length === 0) {
      break;
    }
    const start = found[0] ?? 0;
    const end = found[1] ?? 0;
    matches.push(text.slice(start, end));
    if (!all) {
      break;
    }
    from = end === start ? end + 1 : end;
  }
  return matches.length === 0 ? null : matches;
}

// The first match with the text of each group after the whole match, which is what `match` without
// `g` returns once every group takes part in a match.
// `matchAll` of a `g` expression new at the call (`RegExpStringIterator`, 22.2.9): each match and
// its groups in turn, from `lastIndex` 0, moving on by one unit after an empty match (under `u`
// the program refuses a start inside a pair, as `AdvanceStringIndex` moves past it). The
// iterator is read as the array of what it yields, which `for...of` and a spread read alike.
function __typeudon_regex_match_all(
  program: number[],
  text: string,
  slots: number,
  memo: boolean,
): string[][] {
  const matches: string[][] = [];
  let from = 0;
  const dead: number[][] = [];
  let searches = 0;
  while (from <= text.length) {
    const found =
      memo && searches > 3
        ? __typeudon_regex_find_groups_memo(program, text, from, slots, dead)
        : __typeudon_regex_find_groups(program, text, from, slots);
    searches++;
    if (found.length === 0) {
      break;
    }
    const match: string[] = [];
    for (let k = 0; k + 1 < found.length; k += 2) {
      match.push(text.slice(found[k] ?? 0, found[k + 1] ?? 0));
    }
    matches.push(match);
    const start = found[0] ?? 0;
    const end = found[1] ?? 0;
    from = end === start ? end + 1 : end;
  }
  return matches;
}

// The same for a pattern with a group that may take no part, whose entry is then `undefined`.
function __typeudon_regex_match_all_optional(
  program: number[],
  text: string,
  slots: number,
  memo: boolean,
): (string | undefined)[][] {
  const matches: (string | undefined)[][] = [];
  let from = 0;
  const dead: number[][] = [];
  let searches = 0;
  while (from <= text.length) {
    const found =
      memo && searches > 3
        ? __typeudon_regex_find_groups_memo(program, text, from, slots, dead)
        : __typeudon_regex_find_groups(program, text, from, slots);
    searches++;
    if (found.length === 0) {
      break;
    }
    const match: (string | undefined)[] = [];
    for (let k = 0; k + 1 < found.length; k += 2) {
      const start = found[k] ?? -1;
      const end = found[k + 1] ?? -1;
      match.push(start < 0 || end < 0 ? (void 0) : text.slice(start, end));
    }
    matches.push(match);
    const start = found[0] ?? 0;
    const end = found[1] ?? 0;
    from = end === start ? end + 1 : end;
  }
  return matches;
}

// The index of each match `__typeudon_regex_match_all` gives, walked the same way: the entries
// are arrays of texts, which have no place for the `index` a `matchAll` entry carries.
function __typeudon_regex_match_all_starts(
  program: number[],
  text: string,
  slots: number,
  memo: boolean,
): number[] {
  const starts: number[] = [];
  let from = 0;
  const dead: number[][] = [];
  let searches = 0;
  while (from <= text.length) {
    const found =
      memo && searches > 3
        ? __typeudon_regex_find_groups_memo(program, text, from, slots, dead)
        : __typeudon_regex_find_groups(program, text, from, slots);
    searches++;
    if (found.length === 0) {
      break;
    }
    const start = found[0] ?? 0;
    const end = found[1] ?? 0;
    starts.push(start);
    from = end === start ? end + 1 : end;
  }
  return starts;
}

// The capture positions of every match a function replacer is called for, `slots` numbers per
// match, -1 for a group that took no part. Why all of them before the first call, as
// `RegExp.prototype[@@replace]` collects them: the searches of one call share the states proved
// dead, so the whole call costs time linear in the text.
function __typeudon_regex_find_all(
  program: number[],
  text: string,
  slots: number,
  all: boolean,
  memo: boolean,
  backtracks: boolean,
): number[] {
  const spans: number[] = [];
  let from = 0;
  const dead: number[][] = [];
  let searches = 0;
  // Why not by the slots alone: only the matcher that backtracks drops a repetition that
  // matched nothing, whether or not the pattern has a group.
  const spansOnly = slots === 2 && !backtracks;
  while (from <= text.length) {
    const reuse = memo && searches > 3;
    const found =
      spansOnly
        ? reuse
          ? __typeudon_regex_find_memo(program, text, from, dead)
          : __typeudon_regex_find(program, text, from)
        : reuse
          ? __typeudon_regex_find_groups_memo(program, text, from, slots, dead)
          : __typeudon_regex_find_groups(program, text, from, slots);
    searches++;
    if (found.length === 0) {
      break;
    }
    for (let k = 0; k < slots; k++) {
      spans.push(found[k] ?? -1);
    }
    if (!all) {
      break;
    }
    const start = found[0] ?? 0;
    const end = found[1] ?? 0;
    from = end === start ? end + 1 : end;
  }
  return spans;
}

function __typeudon_regex_match_first(
  program: number[],
  text: string,
  slots: number,
): string[] | null {
  const found = __typeudon_regex_find_groups(program, text, 0, slots);
  if (found.length === 0) {
    return null;
  }
  const result: string[] = [];
  for (let k = 0; k + 1 < found.length; k += 2) {
    const start = found[k] ?? 0;
    const end = found[k + 1] ?? 0;
    result.push(text.slice(start, end));
  }
  return result;
}

// `match_first` of a pattern with a group that may take no part in the match: that group's entry is
// undefined, as in `RegExp.prototype[@@match]`. Why a copy and not one function: the result type
// differs, and a program whose groups all take part must keep the `string[]` it is declared with.
function __typeudon_regex_match_first_optional(
  program: number[],
  text: string,
  slots: number,
): (string | undefined)[] | null {
  const found = __typeudon_regex_find_groups(program, text, 0, slots);
  if (found.length === 0) {
    return null;
  }
  const result: (string | undefined)[] = [];
  for (let k = 0; k + 1 < found.length; k += 2) {
    const start = found[k] ?? -1;
    const end = found[k + 1] ?? -1;
    result.push(start < 0 || end < 0 ? (void 0) : text.slice(start, end));
  }
  return result;
}

// `RegExp.prototype.exec` of a `g` expression that a variable holds, from `lastIndex`: the texts of
// the first match at or after `from`, the whole match first and then each group, or null when there
// is none or `from` is past the end of the text (the caller then sets `lastIndex` to 0).
function __typeudon_regex_exec_from(
  program: number[],
  text: string,
  from: number,
  slots: number,
): string[] | null {
  if (from > text.length) {
    return null;
  }
  const found = __typeudon_regex_find_groups(
    program,
    text,
    __typeudon_regex_point_start(program, text, from),
    slots,
  );
  if (found.length === 0) {
    return null;
  }
  const result: string[] = [];
  for (let k = 0; k + 1 < found.length; k += 2) {
    const start = found[k] ?? 0;
    const end = found[k + 1] ?? 0;
    result.push(text.slice(start, end));
  }
  return result;
}

// `exec_from` of a pattern with a group that may take no part in the match: that group's entry is
// undefined. Why a copy and not one function: the result type differs, and a program whose groups
// all take part must keep the `string[]` it is declared with.
function __typeudon_regex_exec_from_optional(
  program: number[],
  text: string,
  from: number,
  slots: number,
): (string | undefined)[] | null {
  if (from > text.length) {
    return null;
  }
  const found = __typeudon_regex_find_groups(
    program,
    text,
    __typeudon_regex_point_start(program, text, from),
    slots,
  );
  if (found.length === 0) {
    return null;
  }
  const result: (string | undefined)[] = [];
  for (let k = 0; k + 1 < found.length; k += 2) {
    const start = found[k] ?? -1;
    const end = found[k + 1] ?? -1;
    result.push(start < 0 || end < 0 ? (void 0) : text.slice(start, end));
  }
  return result;
}

// Whether the program matches at the start of the text, which is what a sticky expression whose
// `lastIndex` is 0 asks.
function __typeudon_regex_at_start(program: number[], text: string): boolean {
  return __typeudon_regex_match_at(program, text, 0, 0) >= 0;
}

// The text with the match at its start, if there is one, replaced: what `replace` of a sticky
// expression whose `lastIndex` is 0 does.
function __typeudon_regex_replace_at_start(
  program: number[],
  text: string,
  replacement: string,
): string {
  const end = __typeudon_regex_match_at(program, text, 0, 0);
  if (end < 0) {
    return text;
  }
  return __typeudon_regex_substitute(replacement, text, [0, end]) + text.slice(end);
}

// The array of the match at the start of the text, or null: what `match` of a sticky expression
// without `g` whose `lastIndex` is 0 returns.
function __typeudon_regex_match_at_start(
  program: number[],
  text: string,
): string[] | null {
  const end = __typeudon_regex_match_at(program, text, 0, 0);
  return end < 0 ? null : [text.slice(0, end)];
}

// The `lastIndex` a `test` of a held `g` or `y` expression leaves: the end of the match that
// starts at `last` (a sticky expression) or at the first position from `last` (`g`), or -1 when
// there is none, which sets `lastIndex` back to 0. `last` is read as ToLength reads it: NaN and a
// negative number are 0, a fraction is cut, and a position past the end fails.
function __typeudon_regex_next(
  program: number[],
  text: string,
  last: number,
  sticky: boolean,
): number {
  const read = last !== last || last < 0 ? 0 : __typeudon_regex_floor(last);
  if (read > text.length) {
    return -1;
  }
  const from = __typeudon_regex_point_start(program, text, read);
  if (sticky) {
    return __typeudon_regex_match_at(program, text, from, 0);
  }
  const found = __typeudon_regex_find(program, text, from);
  return found.length === 0 ? -1 : (found[1] ?? -1);
}
