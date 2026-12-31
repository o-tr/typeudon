import type { UdonInt as I } from '@ootr/typeudon/stubs/UdonTypes';
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class UdonIntArithmetic extends TypeUdonBehaviour {
  Start() {
    let left: I = 7n as I; const right: I = 3n as I;
    Debug.Log(left + right); Debug.Log(left - right); Debug.Log(left * right);
    Debug.Log(left / right); Debug.Log(left % right); Debug.Log(-left);
    Debug.Log(left < right); Debug.Log(left <= right); Debug.Log(left > right); Debug.Log(left >= right);
    Debug.Log(left << right); Debug.Log(left >> right);
    Debug.Log(left + (left = right)); Debug.Log(left);
    Debug.Log(this.Mark(8n as I) - this.Mark(2n as I));
  }
  Mark(value: I): I { Debug.Log(value); return value; }
}
