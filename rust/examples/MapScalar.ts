import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class MapScalar extends TypeUdonBehaviour {
  Read(m: Map<string, number>, key: string): number | undefined { return m.get(key); }
  ReturnMap(m: Map<string, number>): Map<string, number> { return m; }
  Key(m: Map<string, number>): string { m.set("effect", 10); return "ordered"; }
  Value(m: Map<string, number>): number { return m.get("effect") ?? 0; }
  Fresh(): Map<string, number> { return new Map<string, number>(); }
  Start() {
    const m = new Map<string, number>();
    const alias = this.ReturnMap(m);
    Debug.Log(this.Fresh() === this.Fresh());
    m.set(this.Key(m), this.Value(m));
    Debug.Log(m.get("ordered")); m.clear();
    const record = { entries: m }; record.entries.set("record", 12);
    Debug.Log(m.get("record")); m.clear();
    Debug.Log(m.size);
    Debug.Log(m.set("a", 3) === m);
    Debug.Log(this.Read(m, "a"));
    Debug.Log(this.Read(m, "missing"));
    alias.set("a", 4).set("b", 5);
    Debug.Log(m.size); Debug.Log(m.has("a")); Debug.Log(m.delete("a"));
    Debug.Log(m.delete("a")); Debug.Log(this.Read(m, "a"));
    Debug.Log(m === alias); Debug.Log(m === new Map<string, number>());
    m.clear(); Debug.Log(m.size); Debug.Log(m.has("b")); Debug.Log(this.Read(m, "b"));
    const numbers = new Map<number, number>();
    numbers.set((0 / 0), 3); numbers.set((0 / 0), 4);
    numbers.set(-0, 5); numbers.set(0, 6);
    Debug.Log(numbers.size); Debug.Log(numbers.get((0 / 0))); Debug.Log(numbers.get(-0));
    Debug.Log(numbers.delete((0 / 0))); Debug.Log(numbers.has((0 / 0)));
    const strings = new Map<string, string>();
    strings.set("", ""); strings.set("日本語", "value");
    Debug.Log(strings.get("")); Debug.Log(strings.get("日本語"));
    Debug.Log(strings.get("missing"));
    const flags = new Map<boolean, boolean>();
    flags.set(false, true); flags.set(true, false);
    Debug.Log(flags.get(false)); Debug.Log(flags.get(true)); Debug.Log(flags.size);
  }
}
