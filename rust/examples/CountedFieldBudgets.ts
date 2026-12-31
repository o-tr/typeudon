import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Counter {
  used = 0;
  data: Uint8Array;
  constructor() { this.data = new Uint8Array(8); }
  reserve(n: number): void {
    if (n > this.data.length - this.used) return;
    for (let i = 0; i < n; i++) {
      if (i === 1) continue;
      this.used++;
    }
  }
  fill(n: number): number {
    if (n > this.data.length - this.used) return -1;
    for (let i = 0; i < n; i++) {
      this.used++;
      if (this.used === this.data.length) return 1;
    }
    return 0;
  }
  finish(): Uint8Array { return new Uint8Array(this.used); }
}
@UdonBehaviour()
class CountedFieldBudgets extends TypeUdonBehaviour {
  Start(): void {
    const c = new Counter();
    c.reserve(0); Debug.Log(c.finish().length);
    c.reserve(4); Debug.Log(c.finish().length);
    c.reserve(7); Debug.Log(c.finish().length);
    c.reserve(5); Debug.Log(c.finish().length);
    c.reserve(1); Debug.Log(c.finish().length);
    const full = new Counter();
    Debug.Log(full.fill(0));
    Debug.Log(full.fill(8));
    Debug.Log(full.finish().length);
  }
}
