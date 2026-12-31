import { UdonBehaviour } from '@ootr/typeudon/stubs/UdonDecorators';
import { TypeUdonBehaviour } from '@ootr/typeudon/stubs/TypeUdonBehaviour';
import { Debug } from '@ootr/typeudon/stubs/UnityTypes';
let tally = 0;
@UdonBehaviour()
export class RepeatScalar extends TypeUdonBehaviour {
  Start(): void {
    for (let i = 0; i < 20; i++) tally++;
    Debug.Log(tally);
  }
}
