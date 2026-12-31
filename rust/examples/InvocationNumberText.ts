import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class InvocationNumberText extends TypeUdonBehaviour {
  flag = true;
  Start() {
    let joined = 0; if (this.flag) joined = 4; else joined = 4; Debug.Log(`${joined}`);
    Debug.Log(this.Default(1, undefined)); Debug.Log(this.Default(1, 7));
    Debug.Log(this.Format(this.Mark(3))); Debug.Log(this.Format(8));
    Debug.Log(this.Choose(true, 4)); Debug.Log(this.Choose(false, 9));
    let value = 2; Debug.Log(this.Pair(value, value = 7)); Debug.Log(value);
  }
  Default(a: number = 1, b: number = (a = 2)): string { return `${a}`; }
  Mark(value: number): number { Debug.Log('argument effect'); return value; }
  Format(value: number): string { Debug.Log('formatter effect'); value += 2; let local = value * 3; return `value=${local}`; }
  Choose(flag: boolean, value: number): string { if (flag) { value += 1; return `${value}`; } value -= 2; return `other=${value}`; }
  Pair(left: number, right: number): string { return `${left}/${right}`; }
}
