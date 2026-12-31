import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Counter {
  used = 0;
  constructor() {}
  set(n: number): void { this.used = n; }
  forward(n: number): Uint8Array {
    if (n > 2147483647 - this.used) return new Uint8Array(0);
    return new Uint8Array(n + this.used);
  }
  reverse(n: number): Uint8Array {
    if (2147483647 - this.used < n) return new Uint8Array(0);
    return new Uint8Array(this.used + n);
  }
}
@UdonBehaviour()
class GuardedFieldSums extends TypeUdonBehaviour {
  Start(): void {
    const c = new Counter();
    c.set(2147483647);
    Debug.Log(c.forward(1).length);
    Debug.Log(c.reverse(1).length);
    c.set(2);
    Debug.Log(c.forward(1).length);
    Debug.Log(c.reverse(1).length);
  }
}
