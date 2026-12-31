import type { UdonInt as I } from '@ootr/typeudon/stubs/UdonTypes';
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class ScalarText extends TypeUdonBehaviour {
  Start() {
    const min: I = -2147483648n as I; const max: I = 2147483647n as I;
    Debug.Log(`min=${min};max=${max};flags=${true}/${false}`);
    Debug.Log('negative=' + (-7n as I)); Debug.Log((3n as I) + ' suffix');
    Debug.Log(true + ' boolean'); Debug.Log('boolean ' + false);
    let value: I = 1n as I; Debug.Log(`${value}/${value = 2n as I}/${value}`);
    Debug.Log('calls:' + this.Mark(4n as I) + this.Mark(5n as I));
    Debug.Log(`nested ${'inner ' + this.Mark(6n as I)}`);
    let text = 'prefix'; Debug.Log(text += 7n as I); Debug.Log(text += false);
  }
  Mark(value: I): I { Debug.Log(value); return value; }
}
