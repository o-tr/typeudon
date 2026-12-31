import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class NumberBitwiseRanges extends TypeUdonBehaviour {
  calls = 0;
  value(x: number): number { this.calls++; Debug.Log(x); return x; }
  masked(x: number): Uint8Array { return new Uint8Array(x & 31); }
  Start(): void {
    Debug.Log(this.masked(63.9).length);
    Debug.Log(this.masked(-1).length);
    Debug.Log(this.masked(1 / 0).length);
    Debug.Log(this.masked(0 / 0).length);
    Debug.Log(this.masked(-0).length);
    Debug.Log(this.value(63.9) & this.value(31.9));
    Debug.Log(this.calls);
    Debug.Log(this.value(-1) >>> 33);
    Debug.Log(this.value(-1) >>> -1);
    Debug.Log(this.value(-1) & 4294967327);
    Debug.Log(this.calls);
  }
}
