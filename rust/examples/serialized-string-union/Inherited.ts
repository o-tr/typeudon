import { SerializeField, UdonBehaviour } from '@ootr/typeudon/stubs/UdonDecorators';
import { TypeUdonBehaviour } from '@ootr/typeudon/stubs/TypeUdonBehaviour';
type Choice = 'default' | 'chosen';
class Base extends TypeUdonBehaviour {
  @SerializeField protected mode: Choice = 'default';
}
@UdonBehaviour()
export class Inherited extends Base {
  Start(): void { Debug.Log(this.mode); }
}
