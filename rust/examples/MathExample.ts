import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class MathExample extends TypeUdonBehaviour {
  Start() {
    let n = 2; Debug.Log(Math.abs(n++)); Debug.Log(n);
    Debug.Log(Math.floor(++n)); Debug.Log(n); Math.round(n++); Debug.Log(n);
    this.Check(0); this.Check(-0); this.Check(0 / 0);
    this.Check(1 / 0); this.Check(-1 / 0);
    this.Check(0.49999999999999994); this.Check(0.5); this.Check(-0.5);
    this.Check(-0.5000000000000001); this.Check(-0.49999999999999994);
    this.Check(1.5); this.Check(-1.5); this.Check(4503599627370496);
    Debug.Log(Math.round(0.49999999999999994) === 0);
    Debug.Log(1 / Math.round(-0.5) === -1 / 0);
    Debug.Log(1 / Math.round(-0) === -1 / 0);
    Debug.Log(1 / Math.floor(-0) === -1 / 0);
    Debug.Log(1 / Math.abs(-0) === 1 / 0);
  }
  Check(value: number) {
    let rounded = Math.round(value); let floored = Math.floor(value); let absolute = Math.abs(value);
    Debug.Log(rounded === rounded); Debug.Log(floored === floored); Debug.Log(absolute === absolute);
    Debug.Log(rounded === 0); Debug.Log(floored === 0); Debug.Log(absolute >= 0);
    Debug.Log(rounded === value); Debug.Log(floored === value);
  }
}
