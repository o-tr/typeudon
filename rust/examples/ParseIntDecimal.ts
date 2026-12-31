import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class ParseIntDecimal extends TypeUdonBehaviour {
  private read(text: string): number { return parseInt(text, 10); }
  private rank(text: string): number { return this.read(text.slice(0, -1)); }
  private observed(text: string): string { Debug.Log("input"); return text; }
  Start(): void {
    Debug.Log(this.rank("1m"));
    Debug.Log(this.rank("9s"));
    Debug.Log(this.rank("7z"));
    Debug.Log(this.read(" \t+12tail"));
    Debug.Log(this.read("-0012.5"));
    Debug.Log(this.read("0x10"));
    Debug.Log(this.read("1e5"));
    Debug.Log(this.read("\uFEFF\u00A07"));
    Debug.Log(this.read("9007199254740993"));
    const absent = this.read("no digits");
    Debug.Log(absent !== absent);
    const negativeZero = this.read("-000end");
    Debug.Log(1 / negativeZero === -1 / 0);
    Debug.Log(this.read(this.observed("42end")));
  }
}
