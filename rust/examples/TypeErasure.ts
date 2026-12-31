import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
interface CounterContract { Pair(left: number, right: number): number; }
type ScalarCount = number;
type Label = "one" | "two";
@UdonBehaviour()
class TypeErasure extends TypeUdonBehaviour implements CounterContract {
  value = 1;
  Start() {
    let n: ScalarCount = 3;
    Debug.Log(this.Pair((n++ as number) satisfies number, n = 8));
    Debug.Log(n);
    Debug.Log(((this.value++ as number)) + this.Replace(9));
    Debug.Log(this.value);
    const text: Label = "one";
    Debug.Log((text as string) satisfies string);
    Debug.Log("still text" as string);
    Debug.Log((false as boolean) ? "wrong" : "selected");
    let missing: string | null = null;
    Debug.Log(missing ?? "fallback");
    Debug.Log(missing ? "present" : "absent");
    missing = "set";
    Debug.Log(missing);
  }
  Pair(left: number, right: number): number { return left * 10 + right; }
  Replace(value: number): number { this.value = value; return value; }
}
