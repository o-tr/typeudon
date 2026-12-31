import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Counter {
  used = 0;
  position = 0;
  data: Uint8Array;
  constructor() { this.data = new Uint8Array(8); }
  read(): number | undefined { return this.data[this.position++]; }
  relay(): number | undefined { return this.read(); }
  reserve(n: number): void {
    if (n > this.data.length - this.used) return;
    for (let i = 0; i < n; i++) {
      const value = this.relay();
      if (value === undefined) return;
      this.used++;
    }
  }
  finish(): Uint8Array { return new Uint8Array(this.used); }
}
@UdonBehaviour()
class ProjectWriteFootprints extends TypeUdonBehaviour {
  Start(): void {
    const c = new Counter();
    c.reserve(4); Debug.Log(c.finish().length); Debug.Log(c.position);
    c.reserve(7); Debug.Log(c.finish().length); Debug.Log(c.position);
    c.reserve(4); Debug.Log(c.finish().length); Debug.Log(c.position);
    c.reserve(1); Debug.Log(c.finish().length); Debug.Log(c.position);
  }
}
