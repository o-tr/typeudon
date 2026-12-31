import { UdonTypeConverters } from "@ootr/typeudon/stubs/UdonTypes";
import type { UdonInt } from "@ootr/typeudon/stubs/UdonTypes";
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
const LOOKUP = ["first", "second"];
const ALPHABET = "xyz";
@UdonBehaviour()
class ParseGuardFacts extends TypeUdonBehaviour {
  private bounded(code: UdonInt): number {
    const result = Number(code);
    if (result < 0 || result > 26) { throw new Error("outside range"); }
    return result;
  }
  private decode(text: string): number {
    const suffix = text.slice(-1);
    const position = ALPHABET.indexOf(suffix);
    if (position < 0) { throw new Error("unknown suffix"); }
    const rank = parseInt(text.slice(0, -1), 10);
    if (!(rank >= 1 && rank <= 9)) { throw new Error("invalid rank"); }
    return this.bounded(UdonTypeConverters.toUdonInt(position * 9 + rank - 1));
  }
  Start(): void {
    Debug.Log(LOOKUP[0]);
    Debug.Log(this.decode("1x"));
    Debug.Log(this.decode("9x"));
    Debug.Log(this.decode("4y"));
    Debug.Log(this.decode("7z"));
  }
}
