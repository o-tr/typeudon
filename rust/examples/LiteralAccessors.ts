import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class LiteralAccessors extends TypeUdonBehaviour {
  Start() {
    const original = {
      backing: 1, trace: 0,
      get value(): number { this.trace = this.trace * 10 + 1; return this.backing; },
      set value(v: number) { this.trace = this.trace * 10 + 3; this.backing = v; },
    };
    const alias = original;
    alias.value += (original.trace = original.trace * 10 + 2);
    Debug.Log(original.trace * 100 + original.backing);
    const changed = {
      backing: 9, trace: 0,
      get value(): number { this.trace += 4; return this.backing * 2; },
      set value(v: number) { this.trace += 8; this.backing = v - 3; },
    };
    changed.value *= 2;
    Debug.Log(changed.backing);
    Debug.Log(changed.trace);
    const pool = [original];
    let visits = 0;
    const visited = pool[visits++];
    if (visited === undefined) throw new Error("missing element");
    visited.value = 7;
    Debug.Log(visits);
    Debug.Log(original.backing);
    const renamed = {
      data: 5, _accessor: 99,
      get item(): number { Debug.Log("getter"); return this.data; },
      set item(next: number) { Debug.Log("setter"); this.data = next; },
    };
    renamed.item -= 2;
    Debug.Log(renamed.item);
    Debug.Log(renamed._accessor);
    const badRead = {
      get value(): number { Debug.Log("read"); throw new Error("get"); },
      set value(v: number) { Debug.Log("unexpected setter"); },
    };
    try { Debug.Log(badRead.value); } catch { Debug.Log("getter caught"); }
    const badWrite = {
      get value(): number { return 1; },
      set value(v: number) { Debug.Log("write"); throw new Error("set"); },
      rhs(): number { Debug.Log("rhs"); throw new Error("rhs"); },
    };
    try { badWrite.value = badWrite.rhs(); } catch { Debug.Log("rhs caught"); }
    try { badWrite.value = 2; } catch { Debug.Log("setter caught"); }
  }
}
