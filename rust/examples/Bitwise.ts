import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class Bitwise extends TypeUdonBehaviour {
  value = 5;
  Start() {
    this.Convert(0); this.Convert(-0); this.Convert(0 / 0); this.Convert(1 / 0); this.Convert(-1 / 0);
    this.Convert(5.9); this.Convert(-5.9); this.Convert(2147483648); this.Convert(-2147483648);
    this.Convert(4294967296); this.Convert(-4294967296);
    this.Convert(9007199254740992); this.Convert(-9007199254740992); this.Convert(1.7976931348623157e308);
    this.Shift(-1); this.Shift(31); this.Shift(32); this.Shift(33);
    Debug.Log(12 & 10); Debug.Log(12 | 10); Debug.Log(12 ^ 10); Debug.Log(~12);
    let x = 5; Debug.Log(x |= (x = 2));
    x = 5; Debug.Log(x &= (x = 2)); x = 5; Debug.Log(x ^= (x = 2));
    x = 5; Debug.Log(x <<= (x = 2)); x = 20; Debug.Log(x >>= (x = 2));
    x = -1; Debug.Log((x >>>= (x = 30)) === 3);
    this.value = 5; Debug.Log(this.value |= this.Replace(2));
    this.value = 5; Debug.Log(this.value <<= this.Replace(2));
    this.value = -1; Debug.Log(this.value >>>= this.Replace(30)); Debug.Log(this.value);
  }
  Convert(value: number) { Debug.Log(value | 0); Debug.Log(value >>> 0); Debug.Log(~value); }
  Shift(count: number) { Debug.Log(1 << count); Debug.Log(-8 >> count); Debug.Log(-1 >>> count); }
  Replace(value: number): number { Debug.Log('rhs'); this.value = value; return value; }
}
