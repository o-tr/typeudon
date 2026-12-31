import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class MathFround extends TypeUdonBehaviour {
  Start() {
    Debug.Log(Math.fround(16777217) === 16777216);
    Debug.Log(Math.fround(16777219) === 16777220);
    Debug.Log(Math.fround(0.1) === 0.10000000149011612);
    Debug.Log(Math.fround(3.4028234663852886e38) === 3.4028234663852886e38);
    Debug.Log(Math.fround(3.4028236e38) === 1 / 0);
    Debug.Log(Math.fround(-3.4028236e38) === -1 / 0);
    let tiny = 1.401298464324817e-45;
    Debug.Log(Math.fround(tiny) === tiny);
    Debug.Log(1 / Math.fround(tiny / 2) === 1 / 0);
    Debug.Log(1 / Math.fround(-tiny / 2) === -1 / 0);
    Debug.Log(Math.fround(tiny * 1.5) === tiny * 2);
    let nan = Math.fround(0 / 0); Debug.Log(nan !== nan);
    Debug.Log(Math.fround(1 / 0) === 1 / 0);
    Debug.Log(Math.fround(-1 / 0) === -1 / 0);
    Debug.Log(1 / Math.fround(0) === 1 / 0);
    Debug.Log(1 / Math.fround(-0) === -1 / 0);
    let n = 16777217;
    Debug.Log(Math.fround(n++) === 16777216); Debug.Log(n === 16777218);
    Debug.Log(Math.fround(++n) === 16777220); Debug.Log(n === 16777219);
    Math.fround(n++); Debug.Log(n === 16777220);
    Debug.Log(Math.fround(Math.fround(this.Value())) === 0.10000000149011612);
  }
  Value(): number { Debug.Log('once'); return 0.1; }
}
