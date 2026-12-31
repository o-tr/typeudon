import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class Truthiness extends TypeUdonBehaviour {
  Start() {
    this.Check(0); this.Check(-0); this.Check(0 / 0); this.Check(3); this.Check(-4);
    this.Text(""); this.Text("hello");
    let zero = 0; let nan = 0 / 0; let positive = 5;
    Debug.Log(zero && this.Mark(9));
    Debug.Log(positive || this.Mark(10));
    Debug.Log(zero || this.Mark(11));
    Debug.Log(positive && this.Mark(12));
    Debug.Log(!(nan && this.Mark(13)));
    Debug.Log(nan || this.Mark(14));
    let empty = ""; let full = "first";
    Debug.Log(empty && this.Word("wrong"));
    Debug.Log(full || this.Word("wrong"));
    Debug.Log(empty || this.Word("fallback"));
    Debug.Log(full && this.Word("second"));
    let n = 2; while (n) { Debug.Log(n); n--; }
    do { n++; } while (empty); Debug.Log(n);
    for (let i = 2; i; i--) { Debug.Log(i); }
    Debug.Log(empty ? "wrong" : "empty branch");
    Debug.Log(positive ? "number branch" : "wrong");
    if (full && positive && !empty) Debug.Log("mixed condition");
  }
  Check(value: number) { Debug.Log(!value); Debug.Log(!!value); if (value) Debug.Log("truthy"); else Debug.Log("falsy"); }
  Text(value: string) { Debug.Log(!value); if (value) Debug.Log("text"); else Debug.Log("empty"); }
  Mark(value: number): number { Debug.Log("number evaluated"); return value; }
  Word(value: string): string { Debug.Log("string evaluated"); return value; }
}
