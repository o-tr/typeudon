import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class NullableFields extends TypeUdonBehaviour {
  value: number | null | undefined = null;
  label?: string;
  flag: boolean | null = null;
  readonly option?: string;
  Start() {
    this.Step(); this.Step(); Debug.Log(this.value ?? 90);
    this.value = undefined; Debug.Log(this.value ??= this.Mark(7));
    this.value = 0; Debug.Log(this.value ??= this.Mark(9));
    Debug.Log(this.label ?? 'missing'); this.label = ''; Debug.Log(this.label ?? 'wrong');
    this.flag = false; Debug.Log(this.flag ?? true);
    Debug.Log(this.option ?? 'readonly absent');
    Debug.Log(this.Default()); this.value = 12; Debug.Log(this.Default());
  }
  Step() { this.value = (this.value ?? 0) + 1; }
  Mark(n: number): number { Debug.Log('rhs'); return n; }
  Default(n: number = this.value ?? 5): number { return n; }
}
