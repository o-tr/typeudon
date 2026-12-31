import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Counter { value = 3; Read(): number { return this.value; } }
@UdonBehaviour()
class InstanceFields extends TypeUdonBehaviour {
  first = new Counter(); second = new Counter();
  Start() {
    Debug.Log(this.first.value); this.first.value = 7; Debug.Log(this.first.Read());
    Debug.Log(this.second.value);
    Debug.Log(this.first.value += this.Replace(2)); Debug.Log(this.first.value);
  }
  Replace(value: number): number { this.first.value = value; Debug.Log('rhs'); return value; }
}
