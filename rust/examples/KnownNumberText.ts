import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class KnownNumberText extends TypeUdonBehaviour {
  Start() {
    const negativeZero = -0; const nan = 0 / 0; const inf = 1 / 0;
    const small = 1e-7; const threshold = 1e-6; const big = 1e20; const exponent = 1e21;
    const fraction = 1 / 3;
    Debug.Log(`${negativeZero}|${nan}|${inf}|${-inf}`);
    Debug.Log(`${small}|${threshold}|${big}|${exponent}|${fraction}`);
    Debug.Log('sum=' + (2 + 3)); Debug.Log((8 % 3) + '=remainder');
    Debug.Log(`${this.Word('left')}:${fraction}:${this.Word('right')}`);
    let text = 'value='; Debug.Log(text += 2.5);
  }
  Word(value: string): string { Debug.Log(value); return value; }
}
