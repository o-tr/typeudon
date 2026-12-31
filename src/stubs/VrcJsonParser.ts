/**
 * Reader for the text accepted by `VRCJson.TryDeserializeFromJson`. The public documentation
 * (https://creators.vrchat.com/worlds/udon/data-containers/vrcjson) says JSON is "a small, simple,
 * and strict specification" (json.org) whose numbers are all read as `Double`, and nothing more.
 * Strict JSON with a list or dictionary root and measured root-object truncation are read;
 * any other input, including an unmeasured failure, is not guessed at: it raises
 * `UnmeasuredBehaviorError`.
 */

export class UnmeasuredBehaviorError extends Error {
  constructor(what: string) {
    super(`unmeasured behavior: ${what}`);
    this.name = "UnmeasuredBehaviorError";
  }
}

// Only SDK-measured root-object structural end-of-input failures carry this result.
class MeasuredObjectEof extends Error {}
const OBJECT_EOF = "Found end of string before finishing object";

/** The builder the reader drives; the containers and error tokens are made by the caller. */
export interface JsonBuilder<V> {
  readonly unableToParse: (message: string) => V;
  readonly nullValue: () => V;
  readonly boolean: (value: boolean) => V;
  readonly number: (value: number) => V;
  readonly string: (value: string) => V;
  readonly list: (items: V[]) => V;
  readonly dictionary: (entries: [string, V][]) => V;
}

// The stub's own bounds; no public document gives the limits of the SDK parser.
const MAX_DEPTH = 2000;
const MAX_LENGTH = 1_000_000;
// The native measured truncation grammar also refuses containers above this count.
// Do not change the existing public valid-JSON policy for those containers.
const MAX_MEASURED_ELEMENTS = 100_000;

function isWhitespace(code: number): boolean {
  return code === 0x20 || code === 0x09 || code === 0x0a || code === 0x0d;
}

function isAscii(text: string, end = text.length): boolean {
  for (let i = 0; i < end; i++) {
    if (text.charCodeAt(i) > 0x7f) return false;
  }
  return true;
}

function isDigit(code: number): boolean {
  return code >= 0x30 && code <= 0x39;
}

const SIMPLE_ESCAPES: Readonly<Record<string, string>> = {
  '"': '"',
  "\\": "\\",
  "/": "/",
  b: "\b",
  f: "\f",
  n: "\n",
  r: "\r",
  t: "\t",
};

class Reader<V> {
  pos = 0;

  constructor(
    readonly text: string,
    readonly build: JsonBuilder<V>,
  ) {}

  skipWhitespace(): void {
    while (
      this.pos < this.text.length &&
      isWhitespace(this.text.charCodeAt(this.pos))
    ) {
      this.pos++;
    }
  }

  unsupported(what: string): never {
    throw new UnmeasuredBehaviorError(`VRCJson input ${what}`);
  }

  // Root-object EOF is known at structural token boundaries. Whitespace
  // offsets are specified only for ASCII input; nested failures are not covered.
  requireRootObjectToken(): void {
    if (this.pos !== this.text.length) return;
    const last = this.text.charCodeAt(this.pos - 1);
    if (isWhitespace(last)) {
      if (!isAscii(this.text)) return;
      throw new MeasuredObjectEof(
        `Unable to identify type at character ${this.pos - 1}`,
      );
    }
    throw new MeasuredObjectEof(OBJECT_EOF);
  }

  /** Reads the string whose opening quote is at `pos`. */
  readString(rootMember = false): string {
    const text = this.text;
    let out = "";
    const start = this.pos;
    let from = ++this.pos;
    for (;;) {
      if (this.pos >= text.length) {
        // Only plain unfinished keys with ASCII offsets are measured.
        if (
          rootMember &&
          isAscii(text, start) &&
          /^[\x20-\x7e]*$/.test(text.slice(start + 1)) &&
          !text.slice(start + 1).includes("\\")
        ) {
          throw new MeasuredObjectEof(
            `Failed to parse string at character ${this.pos}`,
          );
        }
        this.unsupported("has an unterminated string");
      }
      const code = text.charCodeAt(this.pos);
      if (code === 0x22) {
        out += text.slice(from, this.pos);
        this.pos++;
        return out;
      }
      if (code === 0x5c) {
        out += text.slice(from, this.pos);
        this.pos++;
        const marker = text[this.pos];
        if (marker === "u") {
          const digits = text.slice(this.pos + 1, this.pos + 5);
          if (!/^[0-9a-fA-F]{4}$/.test(digits)) {
            this.unsupported("has a malformed \\u escape");
          }
          const unit = Number.parseInt(digits, 16);
          if (unit >= 0xd800 && unit <= 0xdfff) {
            this.unsupported("has a surrogate \\u escape");
          }
          out += String.fromCharCode(unit);
          this.pos += 5;
        } else if (
          marker !== undefined &&
          Object.hasOwn(SIMPLE_ESCAPES, marker)
        ) {
          out += SIMPLE_ESCAPES[marker];
          this.pos++;
        } else {
          this.unsupported("has an unknown escape");
        }
        from = this.pos;
        continue;
      }
      if (code < 0x20) {
        this.unsupported("has a raw control character in a string");
      }
      this.pos++;
    }
  }

  /**
   * Reads a number in RFC 8259 form. Only a literal that every IEEE 754 double parser rounds
   * identically is read: at most 15 significant digits and a decimal scale (exponent minus
   * fraction digits) in -4..5.
   */
  readNumber(): number {
    const match =
      /^-?(?:0|[1-9][0-9]*)(?:\.([0-9]+))?(?:[eE]([+-]?[0-9]+))?/.exec(
        this.text.slice(this.pos, this.pos + 64),
      );
    if (!match) this.unsupported("has a malformed number");
    const literal = match[0];
    if (this.pos + literal.length >= this.pos + 64) {
      this.unsupported("has a number that is too long");
    }
    const fraction = match[1] ?? "";
    const integer = literal.replace(/^-/, "").split(/[.eE]/)[0];
    const significant = (integer + fraction).replace(/^0+/, "").length;
    const exponent = match[2] === undefined ? 0 : Number(match[2]);
    const scale = exponent - fraction.length;
    if (significant > 15 || scale < -4 || scale > 5) {
      this.unsupported("has a number outside the exactly rounded range");
    }
    this.pos += literal.length;
    const value = Number(literal);
    return value === 0 ? 0 : value;
  }

  readLiteral(word: string, make: () => V): V {
    if (!this.text.startsWith(word, this.pos)) {
      this.unsupported("has a malformed literal");
    }
    this.pos += word.length;
    return make();
  }

  /** Reads a scalar value at `pos`. */
  readScalar(): V {
    const code = this.text.charCodeAt(this.pos);
    if (code === 0x22) return this.build.string(this.readString());
    if (code === 0x2d || isDigit(code))
      return this.build.number(this.readNumber());
    if (code === 0x74)
      return this.readLiteral("true", () => this.build.boolean(true));
    if (code === 0x66)
      return this.readLiteral("false", () => this.build.boolean(false));
    if (code === 0x6e)
      return this.readLiteral("null", () => this.build.nullValue());
    return this.unsupported("has a malformed value");
  }

  expect(code: number): void {
    if (this.text.charCodeAt(this.pos) !== code) {
      this.unsupported("is not well formed");
    }
    this.pos++;
  }

  /** Reads one container at `pos` without recursion, so the depth limit is a rule and not the stack. */
  readContainer(): V {
    type Frame =
      | { items: V[] }
      | { entries: [string, V][]; names: Set<string>; name: string };
    const stack: Frame[] = [];
    let measuredRootObject = this.pos === 0 && this.text[0] === "{";
    const atRootObject = (): boolean => {
      const root = stack[0];
      return (
        measuredRootObject &&
        stack.length === 1 &&
        root !== undefined &&
        "entries" in root
      );
    };
    const open = (): V | undefined => {
      // Opens a container, or returns a value that needs no frame.
      this.skipWhitespace();
      if (atRootObject()) this.requireRootObjectToken();
      const code = this.text.charCodeAt(this.pos);
      if ((code === 0x5b || code === 0x7b) && stack.length >= MAX_DEPTH) {
        this.unsupported("is nested too deeply");
      }
      if (code === 0x5b) {
        this.pos++;
        this.skipWhitespace();
        if (this.text.charCodeAt(this.pos) === 0x5d) {
          this.pos++;
          return this.build.list([]);
        }
        stack.push({ items: [] });
        return undefined;
      }
      if (code === 0x7b) {
        this.pos++;
        this.skipWhitespace();
        if (this.text.charCodeAt(this.pos) === 0x7d) {
          this.pos++;
          return this.build.dictionary([]);
        }
        const frame = { entries: [], names: new Set<string>(), name: "" };
        stack.push(frame);
        this.readMemberName(frame, atRootObject());
        return undefined;
      }
      return this.readScalar();
    };
    let finished: V | undefined = open();
    for (;;) {
      if (finished === undefined) {
        // A frame was just opened: read its first value.
        finished = open();
        continue;
      }
      const top = stack[stack.length - 1];
      if (top === undefined) return finished;
      if ("items" in top) top.items.push(finished);
      else top.entries.push([top.name, finished]);
      if (
        measuredRootObject &&
        ("items" in top ? top.items.length : top.entries.length) >
          MAX_MEASURED_ELEMENTS
      )
        measuredRootObject = false;
      // EOF directly after a complete value is measured; whitespace after a
      // value, unlike whitespace before the next token, remains refused.
      if (atRootObject() && this.pos === this.text.length)
        throw new MeasuredObjectEof(OBJECT_EOF);
      this.skipWhitespace();
      const code = this.text.charCodeAt(this.pos);
      if (code === 0x2c) {
        this.pos++;
        if ("entries" in top) this.readMemberName(top, atRootObject());
        finished = open();
        continue;
      }
      if ("items" in top ? code === 0x5d : code === 0x7d) {
        this.pos++;
        stack.pop();
        finished =
          "items" in top
            ? this.build.list(top.items)
            : this.build.dictionary(top.entries);
        continue;
      }
      this.unsupported("is not well formed");
    }
  }

  readMemberName(
    frame: { names: Set<string>; name: string },
    root: boolean,
  ): void {
    this.skipWhitespace();
    if (root) this.requireRootObjectToken();
    if (this.text.charCodeAt(this.pos) !== 0x22) {
      this.unsupported("has a member without a quoted name");
    }
    const name = this.readString(root);
    if (frame.names.has(name)) this.unsupported("has a duplicate member name");
    frame.names.add(name);
    frame.name = name;
    if (root && this.pos === this.text.length)
      throw new MeasuredObjectEof(OBJECT_EOF);
    this.skipWhitespace();
    this.expect(0x3a);
  }
}

/**
 * Parses `text` as strict JSON with a list or dictionary root. Text with no JSON value at all
 * (null, empty or only white space) is the documented "source Json is invalid" failure and gives
 * `null`; measured root-object EOF returns an Error token; all other unsupported input raises
 * `UnmeasuredBehaviorError`.
 */
export function readJson<V>(
  text: string | null | undefined,
  build: JsonBuilder<V>,
): V | null {
  if (text === null || text === undefined) return null;
  if (typeof text !== "string" || text.length > MAX_LENGTH) {
    throw new UnmeasuredBehaviorError(
      "VRCJson input is not a string or too long",
    );
  }
  const reader = new Reader(text, build);
  reader.skipWhitespace();
  if (reader.pos === text.length) return null;
  const first = text[reader.pos];
  if (first !== "{" && first !== "[") {
    throw new UnmeasuredBehaviorError("VRCJson input without a container root");
  }
  let root: V;
  try {
    root = reader.readContainer();
  } catch (error) {
    if (error instanceof MeasuredObjectEof) {
      return build.unableToParse(
        `Unable to Deserialize from Json: ${error.message}`,
      );
    }
    throw error;
  }
  reader.skipWhitespace();
  if (reader.pos !== text.length) {
    throw new UnmeasuredBehaviorError("VRCJson input is not well formed");
  }
  return root;
}
