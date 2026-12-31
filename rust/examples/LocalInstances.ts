import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Counter {
  value = 3;
  Add(n: number): number { this.value += n; return this.value; }
}
@UdonBehaviour()
class LocalInstances extends TypeUdonBehaviour {
  Start() {
    const first = new Counter(); const alias = first; alias.value = 8; Debug.Log(first.value);
    let selected = first; const other = new Counter(); other.value = 20;
    Debug.Log(selected.Add((selected = other).value)); Debug.Log(first.value); Debug.Log(selected.value);
    selected = new Counter(); Debug.Log(selected.value);
    for (let i = 0; i < 2; i++) { const fresh = new Counter(); Debug.Log(fresh.Add(i)); }
  }
}
