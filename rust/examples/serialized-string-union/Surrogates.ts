import { SerializeField, UdonBehaviour } from '@ootr/typeudon/stubs/UdonDecorators';
import { TypeUdonBehaviour } from '@ootr/typeudon/stubs/TypeUdonBehaviour';
// Each choice is a distinct sequence of UTF-16 code units; a lossy path would merge them.
type Choice = 'default' | '\uD800' | '\uDC00' | '\uFFFD' | '\uDC00\uD800' | '\uD83D\uDE00' | '' | '赤' | '"\\';
@UdonBehaviour()
export class Surrogates extends TypeUdonBehaviour {
  @SerializeField private mode: Choice = 'default';
  Start(): void { Debug.Log(this.mode); }
}
