import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
let serial = 0;
function next(): number { serial += 1; Debug.Log(serial); return serial; }
class Discarded {
  values: number[] = [next()];
}
class Registry {
  before = next();
  private entries: Map<string, number> = new Map<string, number>();
  values: number[] = [next(), next()];
  after = next();
  add(key: string, n: number): void { this.entries.set(key, n); }
  get(key: string): number { return this.entries.get(key) ?? 0; }
  count(): number { return this.entries.size; }
  reset(): void { this.entries = new Map<string, number>(); }
}
class Explicit {
  readonly entries: Map<number, string> = new Map<number, string>();
  constructor(n: number) { this.entries.set(n, "ready"); }
  get(n: number): string { return this.entries.get(n) ?? "missing"; }
}
class Assigned {
  entries: Map<string, number>;
  constructor(flag: boolean) {
    if (flag) { this.entries = new Map<string, number>(); }
    else { this.entries = new Map<string, number>(); }
    this.entries.set("key", 7);
  }
  read(): number { return this.entries.get("key") ?? 0; }
}
@UdonBehaviour()
class DefaultCollectionFields extends TypeUdonBehaviour {
  Make(): Registry { return new Registry(); }
  Start() {
    new Discarded();
    const first = this.Make(); const second = this.Make();
    first.add("a", 1); second.add("a", 2);
    Debug.Log(first.get("a")); Debug.Log(second.get("a"));
    Debug.Log(first.before); Debug.Log(first.after);
    Debug.Log(second.before); Debug.Log(second.after);
    Debug.Log(first.values[0]); Debug.Log(second.values[0]);
    Debug.Log(first.values === second.values);
    const alias = first; alias.add("b", 3); Debug.Log(first.count());
    alias.reset(); Debug.Log(first.count()); Debug.Log(second.count());
    const yes = new Assigned(true); const no = new Assigned(false);
    Debug.Log(yes.read()); Debug.Log(no.read());
    const explicit = new Explicit(3); Debug.Log(explicit.get(3)); Debug.Log(explicit.get(4));
  }
}
