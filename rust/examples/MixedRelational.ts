import type { UdonInt as I } from '@ootr/typeudon/stubs/UdonTypes';
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class MixedRelational extends TypeUdonBehaviour {
  Start() {
    this.Compare(3n as I, 3.5); this.Compare(-3n as I, -3.5);
    this.Compare(2147483647n as I, 2147483647.5); this.Compare(-2147483648n as I, -2147483648.5);
    this.Compare(0n as I, -0); this.Compare(1n as I, 0 / 0);
    this.Compare(1n as I, 1 / 0); this.Compare(-1n as I, -1 / 0);
    let integer: I = 2n as I; Debug.Log(integer < Number(integer = 4n as I)); Debug.Log(integer);
    let value = 3; Debug.Log((2n as I) < (value = 4)); Debug.Log(value);
    Debug.Log(this.Integer() < this.Number());
  }
  Compare(left: I, right: number) {
    Debug.Log(left < right); Debug.Log(left <= right); Debug.Log(left > right); Debug.Log(left >= right);
    Debug.Log(right < left); Debug.Log(right <= left); Debug.Log(right > left); Debug.Log(right >= left);
  }
  Integer(): I { Debug.Log('int first'); return 2n as I; }
  Number(): number { Debug.Log('number second'); return 2.5; }
}
