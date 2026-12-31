import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class LogicalAssignment extends TypeUdonBehaviour {
  value = 0;
  Start() {
    let n = 0; Debug.Log(n ||= this.Mark(2)); Debug.Log(n ||= this.Mark(9));
    Debug.Log(n &&= this.Mark(3)); n = 0; Debug.Log(n &&= this.Mark(9));
    let nullable: number | null | undefined = null;
    Debug.Log(nullable ??= this.Mark(4)); nullable = 0;
    Debug.Log(nullable ??= this.Mark(9)); nullable = undefined;
    Debug.Log(nullable ??= this.Mark(5));
    let flag = false; Debug.Log(flag ??= true); Debug.Log(flag ||= true); Debug.Log(flag &&= false);
    let text = ''; Debug.Log(text ??= 'wrong'); Debug.Log(text ||= 'filled'); Debug.Log(text &&= 'next');
    this.value ||= this.Mark(6); Debug.Log(this.value); this.value &&= this.Mark(7); Debug.Log(this.value);
    let a = 0; let b = 0; Debug.Log(a ||= b ||= 8); Debug.Log(a); Debug.Log(b);
    n = 0; Debug.Log(this.Pair(n ||= 2, n = 7)); Debug.Log(n);
    const original = [1]; let values = original; values ||= [2]; Debug.Log(values === original);
    values &&= [3]; Debug.Log(values[0] ?? 0);
  }
  Mark(n: number): number { Debug.Log('rhs'); return n; }
  Pair(a: number, b: number): number { return a * 10 + b; }
}
