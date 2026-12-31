import { UdonBehaviour } from '@ootr/typeudon/stubs/UdonDecorators';
import { TypeUdonBehaviour } from '@ootr/typeudon/stubs/TypeUdonBehaviour';
import { Debug } from '@ootr/typeudon/stubs/UnityTypes';
@UdonBehaviour()
export class RepeatPrefix extends TypeUdonBehaviour {
  private tally = 0;
  private seed = 2;
  private root = 0;
  Start(): void {
    for (let i = 0; i < 20; i++) this.tally++;
    Debug.Log(this.tally);
    this.root = Math.pow(this.seed, 0.5);
    Debug.Log('after');
  }
}
