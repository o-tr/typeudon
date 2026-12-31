import { SerializeField, UdonBehaviour } from '@ootr/typeudon/stubs/UdonDecorators';
import { TypeUdonBehaviour } from '@ootr/typeudon/stubs/TypeUdonBehaviour';
type Choice = 'default' | 'chosen';
@UdonBehaviour()
export class SerializedStringUnion extends TypeUdonBehaviour {
  @SerializeField private mode: Choice = 'default';
  Start(): void { Debug.Log(this.mode); }
}
