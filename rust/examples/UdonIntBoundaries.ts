import type { UdonInt as I } from '@ootr/typeudon/stubs/UdonTypes';
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
export class UdonIntBoundaries extends TypeUdonBehaviour {
  Start() {
    const max: I = 2147483647n as I; const min: I = -2147483648n as I;
    const one: I = 1n as I;
    Debug.Log(max + one); Debug.Log(min - one); Debug.Log(-min); Debug.Log(max * max);
    Debug.Log((-7n as I) / (3n as I)); Debug.Log((-7n as I) % (3n as I));
    this.Shift(-1n as I); this.Shift(31n as I); this.Shift(32n as I); this.Shift(33n as I);
    let value: I = max; Debug.Log(value + (value = one)); Debug.Log(value);
    Debug.Log(this.Mark(max) * this.Mark(2n as I));
  }
  Shift(count: I) { Debug.Log((1n as I) << count); Debug.Log((-8n as I) >> count); }
  Mark(value: I): I { Debug.Log(value); return value; }
}
