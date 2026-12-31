import { UdonBehaviour } from '@ootr/typeudon/stubs/UdonDecorators';
import { TypeUdonBehaviour } from '@ootr/typeudon/stubs/TypeUdonBehaviour';
import { Debug } from '@ootr/typeudon/stubs/UnityTypes';
@UdonBehaviour()
export class RepeatGuard extends TypeUdonBehaviour {
  private ready = false;
  private tally = 0;
  Start(): void {
    if (!this.ready) {
      this.ready = true;
      this.tally += 5;
    }
    this.tally += 1;
    Debug.Log(this.tally);
  }
}
