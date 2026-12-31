// A regular expression held as a value: its program (see regexp_program.rs), its source and
// flags, and the `lastIndex` that `g` and `y` read and write. `slots` is twice the count of groups
// plus two, the positions the matcher that records the groups writes, `backtracks` whether only
// that matcher runs the program, and `names` the name of each group (empty for one without). Why `#` fields and accessors: a RegExp has no own enumerable property (`lastIndex` is not
// enumerable, the flags are accessors of the prototype), so `Object.keys` and `JSON.stringify`
// list none, which public fields would change. Each evaluation of a literal makes a new instance,
// as it makes a new RegExp.
class __typeudon_regex_RegExp {
  readonly #program: number[];
  readonly #source: string;
  readonly #flags: string;
  readonly #slots: number;
  readonly #backtracks: boolean;
  readonly #names: string[];
  #lastIndex: number;
  #lastMatchIndex: number;

  constructor(
    program: number[],
    source: string,
    flags: string,
    slots: number,
    backtracks: boolean,
    names: string[],
  ) {
    this.#program = program;
    this.#source = source;
    this.#flags = flags;
    this.#slots = slots;
    this.#backtracks = backtracks;
    this.#names = names;
    this.#lastIndex = 0;
    this.#lastMatchIndex = -1;
  }

  get source(): string {
    return this.#source;
  }

  get flags(): string {
    return this.#flags;
  }

  toString(): string {
    return `/${this.#source}/${this.#flags}`;
  }

  get global(): boolean {
    return this.#flags.indexOf("g") !== -1;
  }

  get ignoreCase(): boolean {
    return this.#flags.indexOf("i") !== -1;
  }

  get multiline(): boolean {
    return this.#flags.indexOf("m") !== -1;
  }

  get dotAll(): boolean {
    return this.#flags.indexOf("s") !== -1;
  }

  get unicode(): boolean {
    return this.#flags.indexOf("u") !== -1;
  }

  get unicodeSets(): boolean {
    return this.#flags.indexOf("v") !== -1;
  }

  get sticky(): boolean {
    return this.#flags.indexOf("y") !== -1;
  }

  get lastIndex(): number {
    return this.#lastIndex;
  }

  set lastIndex(value: number) {
    this.#lastIndex = value;
  }

  // An assignment to `lastIndex` evaluates to the value it stores; the accessor setter is void,
  // so the lowered write calls this method and keeps that value.
  setLastIndexValue(value: number): number {
    this.#lastIndex = value;
    return value;
  }

  // The start of the match the last `exec` found (`-1` when it found none), for the checked
  // lowering's match-array metadata.
  execIndex(): number {
    return this.#lastMatchIndex;
  }

  // Where a search with `g` or `y` starts: `lastIndex` read as ToLength reads it, or -1 when it is
  // past the end of the text. Without them it is 0, whatever `lastIndex` holds.
  #from(text: string, stateful: boolean): number {
    const last = this.#lastIndex;
    const read = !stateful || last !== last || last < 0 ? 0 : Math.floor(last);
    return read > text.length
      ? -1
      : __typeudon_regex_point_start(this.#program, text, read);
  }

  // RegExpBuiltinExec without the captures: with `g` or `y` the search starts at `lastIndex` and
  // leaves the end of the match there (0 when there is none); without them it starts at 0 and
  // leaves `lastIndex` as it is. A sticky search tries only its start.
  test(text: string): boolean {
    const sticky = this.sticky;
    const stateful = sticky || this.global;
    const program = this.#program;
    if (!stateful && !this.#backtracks) {
      return __typeudon_regex_test(program, text);
    }
    const from = this.#from(text, stateful);
    let end = -1;
    if (from >= 0) {
      if (this.#backtracks) {
        const found = sticky
          ? __typeudon_regex_capture_at(program, text, from, this.#slots, [], false)
          : __typeudon_regex_find_groups(program, text, from, this.#slots);
        end = found.length === 0 ? -1 : (found[1] ?? -1);
      } else if (sticky) {
        end = __typeudon_regex_match_at(program, text, from, 0);
      } else {
        const found = __typeudon_regex_find(program, text, from);
        end = found.length === 0 ? -1 : (found[1] ?? -1);
      }
    }
    if (stateful) {
      this.#lastIndex = end < 0 ? 0 : end;
    }
    return end >= 0;
  }

  // RegExpBuiltinExec: the match and then each group, `undefined` for a group that took no part,
  // with `lastIndex` read and written as `test` does. Why an array without `index`, `input` and
  // `groups`: the type says so, so reading them is a type error rather than a wrong answer, and
  // `Object.keys` and `for...in`, which would list them, are refused on an array.
  exec(text: string): (string | undefined)[] | null {
    const found = this.#match(text);
    if (found.length === 0) {
      return null;
    }
    const result: (string | undefined)[] = [];
    for (let k = 0; k + 1 < found.length; k += 2) {
      const start = found[k] ?? -1;
      const end = found[k + 1] ?? -1;
      result.push(start < 0 || end < 0 ? void 0 : text.slice(start, end));
    }
    return result;
  }

  // RegExpBuiltinExec as positions: the start and end of the match and of each group (-1 for a
  // group that took no part), none when there is no match, with `lastIndex` read and written as
  // `test` does.
  #match(text: string): number[] {
    const sticky = this.sticky;
    const stateful = sticky || this.global;
    const program = this.#program;
    const from = this.#from(text, stateful);
    let found: number[] = [];
    if (from >= 0) {
      found = sticky
        ? __typeudon_regex_capture_at(program, text, from, this.#slots, [], false)
        : __typeudon_regex_find_groups(program, text, from, this.#slots);
    }
    if (stateful) {
      this.#lastIndex = found.length === 0 ? 0 : (found[1] ?? 0);
    }
    this.#lastMatchIndex = found.length === 0 ? -1 : (found[0] ?? -1);
    return found;
  }

  // AdvanceStringIndex: one unit on, or a whole pair under `u` or `v`.
  #advance(text: string, index: number): number {
    if (
      (this.#flags.indexOf("u") === -1 && this.#flags.indexOf("v") === -1) ||
      index + 1 >= text.length
    ) {
      return index + 1;
    }
    const first = text.charCodeAt(index);
    const second = text.charCodeAt(index + 1);
    const pair =
      first >= 0xd800 &&
      first <= 0xdbff &&
      second >= 0xdc00 &&
      second <= 0xdfff;
    return pair ? index + 2 : index + 1;
  }

  // ToLength of `lastIndex`, which an empty match of a `g` search moves on from.
  #lastLength(): number {
    const last = this.#lastIndex;
    return last !== last || last <= 0
      ? 0
      : Math.min(Math.floor(last), 9007199254740991);
  }

  // GetSubstitution of the match at `found`: `$<name>` reads a named group (nothing for a name
  // no group has), or stays as written when the pattern names none.
  #substitute(replacement: string, text: string, found: number[]): string {
    let named = false;
    for (let k = 0; k < this.#names.length; k++) {
      named = named || this.#names[k] !== "";
    }
    let result = "";
    let rest = replacement;
    let at = rest.indexOf("$<");
    while (named && at >= 0) {
      const close = rest.indexOf(">", at + 2);
      if (close < 0) {
        break;
      }
      // A `$` before it may be the first of `$$`, which the substitution below reads.
      let dollars = 0;
      while (at - dollars - 1 >= 0 && rest.charAt(at - dollars - 1) === "$") {
        dollars++;
      }
      if (dollars % 2 === 1) {
        result += __typeudon_regex_substitute(
          rest.slice(0, at + 2),
          text,
          found,
        );
        rest = rest.slice(at + 2);
      } else {
        const name = rest.slice(at + 2, close);
        let value = "";
        for (let k = 0; k < this.#names.length; k++) {
          const start = found[2 * k + 2] ?? -1;
          const end = found[2 * k + 3] ?? -1;
          // An empty name is that of a group without one, which `$<>` does not read.
          if (
            name !== "" &&
            this.#names[k] === name &&
            start >= 0 &&
            end >= 0
          ) {
            value = text.slice(start, end);
          }
        }
        result +=
          __typeudon_regex_substitute(rest.slice(0, at), text, found) + value;
        rest = rest.slice(close + 1);
      }
      at = rest.indexOf("$<");
    }
    return result + __typeudon_regex_substitute(rest, text, found);
  }

  // RegExp.prototype[@@replace] with a replacement text: every match from `lastIndex` 0 with `g`
  // (an empty one moving it on), else the one `exec` finds. Why each match is substituted as it
  // is found rather than after the last: a text replacement has no effect a later match sees.
  __typeudon_regex_symbol_replace(text: string, replacement: string): string {
    const global = this.global;
    if (global) {
      this.#lastIndex = 0;
    }
    let result = "";
    let next = 0;
    let more = true;
    while (more) {
      const found = this.#match(text);
      if (found.length === 0) {
        more = false;
      } else {
        const start = found[0] ?? 0;
        const end = found[1] ?? 0;
        if (start >= next) {
          result +=
            text.slice(next, start) +
            this.#substitute(replacement, text, found);
          next = end;
        }
        if (!global) {
          more = false;
        } else if (end === start) {
          this.#lastIndex = this.#advance(text, this.#lastLength());
        }
      }
    }
    return next >= text.length ? result : result + text.slice(next);
  }

  // The matches RegExp.prototype[@@replace] replaces, as start and end pairs: every match from
  // `lastIndex` 0 with `g` (an empty one moving it on), else the one `exec` finds. They are all
  // found before a replacement function is called, as the steps do, so a function that reads or
  // writes `lastIndex` does not change which matches are replaced.
  __typeudon_regex_symbol_replace_spans(text: string): number[] {
    const global = this.global;
    if (global) {
      this.#lastIndex = 0;
    }
    const spans: number[] = [];
    let more = true;
    while (more) {
      const found = this.#match(text);
      if (found.length === 0) {
        more = false;
      } else {
        const start = found[0] ?? 0;
        const end = found[1] ?? 0;
        spans.push(start);
        spans.push(end);
        if (!global) {
          more = false;
        } else if (end === start) {
          this.#lastIndex = this.#advance(text, this.#lastLength());
        }
      }
    }
    return spans;
  }

  // RegExp.prototype[@@split]: the splitter is a sticky copy (so `lastIndex` of this one is left
  // as it is) tried at each position, and a match that ends where the last piece ended moves on.
  __typeudon_regex_symbol_split(
    text: string,
    limit: number | undefined,
  ): (string | undefined)[] {
    const result: (string | undefined)[] = [];
    const most = limit === (void 0) ? 4294967295 : limit >>> 0;
    if (most === 0) {
      return result;
    }
    const size = text.length;
    const program = this.#program;
    if (size === 0) {
      if (
        __typeudon_regex_capture_at(program, text, 0, this.#slots, [], false).length === 0
      ) {
        result.push(text);
      }
      return result;
    }
    let last = 0;
    let at = 0;
    while (at < size) {
      const found = __typeudon_regex_capture_at(program, text, at, this.#slots, [], false);
      const end = found.length === 0 ? -1 : Math.min(found[1] ?? 0, size);
      if (end < 0 || end === last) {
        at = this.#advance(text, at);
      } else {
        result.push(text.slice(last, at));
        if (result.length === most) {
          return result;
        }
        last = end;
        for (let k = 2; k + 1 < found.length; k += 2) {
          const start = found[k] ?? -1;
          const stop = found[k + 1] ?? -1;
          result.push(start < 0 || stop < 0 ? void 0 : text.slice(start, stop));
          if (result.length === most) {
            return result;
          }
        }
        at = last;
      }
    }
    result.push(text.slice(last, size));
    return result;
  }

  // RegExp.prototype[@@match]: `exec` without `g`; with it, the text of each match from
  // `lastIndex` 0, or null when there is none.
  __typeudon_regex_symbol_match(text: string): (string | undefined)[] | null {
    if (!this.global) {
      return this.exec(text);
    }
    return this.__typeudon_regex_symbol_match_global(text);
  }

  // Checked global dispatch uses the same held object and the same cursor.
  // Global match yields only whole matches, never optional capture entries.
  __typeudon_regex_symbol_match_global(text: string): string[] | null {
    this.#lastIndex = 0;
    const result: string[] = [];
    let found = this.#match(text);
    while (found.length > 0) {
      const start = found[0] ?? 0;
      const end = found[1] ?? 0;
      result.push(text.slice(start, end));
      if (end === start) {
        this.#lastIndex = this.#advance(text, this.#lastLength());
      }
      found = this.#match(text);
    }
    return result.length === 0 ? null : result;
  }

  // RegExp.prototype[@@matchAll]: every match from `lastIndex`, as the array of what the iterator
  // yields.
  __typeudon_regex_symbol_match_all(text: string): (string | undefined)[][] {
    if (!this.global) {
      throw new TypeError("matchAll must be called with a global RegExp");
    }
    // The iterator walks a copy made at the call, which starts at this `lastIndex` and keeps its
    // own, so this one is left as it is.
    const sticky = this.sticky;
    const program = this.#program;
    const matches: (string | undefined)[][] = [];
    // A `lastIndex` inside a surrogate pair matches from the start of the pair under `u`.
    let from = __typeudon_regex_point_start(program, text, this.#lastLength());
    while (from <= text.length) {
      const found = sticky
        ? __typeudon_regex_capture_at(program, text, from, this.#slots, [], false)
        : __typeudon_regex_find_groups(program, text, from, this.#slots);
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
      from = end === start ? this.#advance(text, end) : end;
    }
    return matches;
  }

  // RegExp.prototype[@@search]: the start of the match from 0, with `lastIndex` as it was before
  // (SameValue tells 0 from -0).
  __typeudon_regex_symbol_search(text: string): number {
    const previous = this.#lastIndex;
    const zero = previous === 0 && 1 / previous > 0;
    if (!zero) {
      this.#lastIndex = 0;
    }
    const found = this.#match(text);
    const current = this.#lastIndex;
    const same =
      current === previous
        ? current !== 0 || 1 / current === 1 / previous
        : current !== current && previous !== previous;
    if (!same) {
      this.#lastIndex = previous;
    }
    return found.length === 0 ? -1 : (found[0] ?? -1);
  }
}

// `text.replace(pattern, replacement)` and the other string methods with a held value as the
// pattern. Why functions with the text first: the call keeps the order the receiver, the pattern
// and the other arguments are evaluated in, and the text's type `string` is what the type check
// asks of the receiver, so a call on anything else is a type error.
function __typeudon_regex_value_replace(
  text: string,
  pattern: __typeudon_regex_RegExp,
  replacement: string,
): string {
  return pattern.__typeudon_regex_symbol_replace(text, replacement);
}

// String.prototype.replaceAll throws a TypeError for a pattern without `g`.
function __typeudon_regex_value_replace_all(
  text: string,
  pattern: __typeudon_regex_RegExp,
  replacement: string,
): string {
  if (!pattern.global) {
    throw new TypeError("replaceAll must be called with a global RegExp");
  }
  return pattern.__typeudon_regex_symbol_replace(text, replacement);
}

function __typeudon_regex_value_split(
  text: string,
  pattern: __typeudon_regex_RegExp,
  limit: number | undefined,
): (string | undefined)[] {
  return pattern.__typeudon_regex_symbol_split(text, limit);
}

function __typeudon_regex_value_match(
  text: string,
  pattern: __typeudon_regex_RegExp,
): (string | undefined)[] | null {
  return pattern.__typeudon_regex_symbol_match(text);
}

function __typeudon_regex_value_match_global(
  text: string,
  pattern: __typeudon_regex_RegExp,
): string[] | null {
  return pattern.__typeudon_regex_symbol_match_global(text);
}

function __typeudon_regex_value_match_all(
  text: string,
  pattern: __typeudon_regex_RegExp,
): (string | undefined)[][] {
  return pattern.__typeudon_regex_symbol_match_all(text);
}

function __typeudon_regex_value_search(
  text: string,
  pattern: __typeudon_regex_RegExp,
): number {
  return pattern.__typeudon_regex_symbol_search(text);
}
