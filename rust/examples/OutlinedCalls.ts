import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Box { value = 2; Add(n: number): number { this.value += n; return this.value; } }
@UdonBehaviour()
class OutlinedCalls extends TypeUdonBehaviour {
  Start() {
    Debug.Log(this.F(this.F(1))); Debug.Log(this.F(1) + this.F(2));
    const values = [1, 2]; const box = new Box();
    Debug.Log(this.Change(values, box)); Debug.Log(values[0]); Debug.Log(box.value);
    Debug.Log(this.Optional(true)); Debug.Log(this.Optional(false)); Debug.Log(this.Optional(true, 7));
  }
  F(n: number): number { Debug.Log(n); return n + 1; }
  Change(values: number[], box: Box): number { values[0] = (values[0] ?? 0) + box.Add(3); return values[0] ?? 0; }
  Optional(flag: boolean, n: number = 3): number | undefined { if (flag) return n; }
}
