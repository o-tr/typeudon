import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Counter {
  value = 3;
  Add(n: number) { this.value = this.value + n; }
  Read(): number { return this.value; }
  Nested(n: number): number { this.Add(n); return this.Read(); }
}
@UdonBehaviour()
class InstanceHelpers extends TypeUdonBehaviour {
  first = new Counter(); second = new Counter();
  Start() {
    Debug.Log(this.first.Read()); Debug.Log(this.first.Nested(2));
    Debug.Log(this.second.Read()); this.second.Add(7); Debug.Log(this.second.Read());
    Debug.Log(this.first.Read());
    this.first.Add(this.Effect()); Debug.Log(this.first.Read());
  }
  Effect(): number { Debug.Log('argument'); this.second.Add(1); return 4; }
}
