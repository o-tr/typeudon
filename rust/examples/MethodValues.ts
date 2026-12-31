import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class MethodValues extends TypeUdonBehaviour {
  Start() {
    let x = 1;
    Debug.Log(this.Combine(x, x = 2));
    Debug.Log(x);
    Debug.Log(this.Combine(this.Mark("left", 3), this.Mark("right", 4)));
    Debug.Log(this.Change(x));
    Debug.Log(x);
    Debug.Log(this.Choose(true));
    Debug.Log(this.Choose(false));
    Debug.Log(this.Invert(true));
    Debug.Log(this.Invert(false));
    Debug.Log(this.Find(true));
    Debug.Log(this.Find(false));
    this.Mark("discarded result", 9);
    this.Noop();
    Debug.Log("done");
  }
  Combine(left: number, right: number): number { return left * 10 + right; }
  Mark(label: string, value: number): number { Debug.Log(label); return value; }
  Change(value: number): number { value = value + 10; return value; }
  Choose(flag: boolean) { if (flag) return "yes"; else return "no"; }
  Invert(flag: boolean) { return !flag; }
  Find(flag: boolean): number {
    for (let i = 0; i < 4; i = i + 1) {
      if (flag && i === 2) return i;
    }
    return -1;
  }
  Noop(): void { Debug.Log("void call"); }
}
