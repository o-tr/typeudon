import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class Pow extends TypeUdonBehaviour {
  value = 3;
  Start() {
    const nan = 0 / 0; const inf = 1 / 0;
    this.Check(1, nan); this.Check(1, inf); this.Check(1, -inf); this.Check(-1, inf); this.Check(-1, -inf);
    this.Check(nan, 0); this.Check(-0, 3); this.Check(-0, 2); this.Check(-0, -3); this.Check(-0, -2);
    this.Check(0, -3); this.Check(-2, 0.5); this.Check(-inf, 3); this.Check(-inf, -3);
    this.Check(0, 3); this.Check(0, 0); this.Check(-0, 0);
    this.Check(inf, 2); this.Check(inf, -2); this.Check(-inf, 2); this.Check(-inf, -2);
    this.Check(2, 1024); this.Check(2, -1075);
    Debug.Log(2 ** 3 ** 2 === 512);
    let n = 3; Debug.Log(n ** (n = 2)); Debug.Log(n);
    n = 3; Debug.Log(n **= (n = 2)); Debug.Log(n);
    Debug.Log(this.value **= this.Replace(2)); Debug.Log(this.value);
    Debug.Log(Math.pow(this.Mark(2), this.Mark(3)));
  }
  Check(base: number, exponent: number) {
    const value = base ** exponent; const math = Math.pow(base, exponent);
    Debug.Log(value !== value); Debug.Log(value === math || (value !== value && math !== math));
    Debug.Log(value === 0); Debug.Log(value === 1); Debug.Log(value === 1 / 0); Debug.Log(value === -1 / 0);
    Debug.Log(1 / value === -1 / 0);
  }
  Replace(n: number): number { this.value = n; return n; }
  Mark(n: number): number { Debug.Log(n); return n; }
}
