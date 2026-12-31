import { UdonBehaviour } from '@ootr/typeudon/stubs/UdonDecorators';
import { TypeUdonBehaviour } from '@ootr/typeudon/stubs/TypeUdonBehaviour';
import { Debug } from '@ootr/typeudon/stubs/UnityTypes';
@UdonBehaviour()
export class RepeatBox extends TypeUdonBehaviour {
  private box: { v: number } | null = null;
  Start(): void {
    if (this.box === null) this.box = { v: 3 };
    this.box.v += 4;
    Debug.Log(this.box.v);
  }
}
