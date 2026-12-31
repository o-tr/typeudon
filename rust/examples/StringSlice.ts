import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class StringSlice extends TypeUdonBehaviour {
  Start() {
    let text = 'A😀BC';
    Debug.Log(text.length); Debug.Log(text.slice());
    Debug.Log(text.slice(1, 3)); Debug.Log(text.slice(1, 2).length);
    Debug.Log(text.slice(2, 3).length); Debug.Log(text.slice(-2));
    Debug.Log(text.slice(-99, 1)); Debug.Log(text.slice(99));
    Debug.Log(text.slice(4, 1)); Debug.Log(''.slice());
    Debug.Log(text.slice(0 / 0, 1)); Debug.Log(text.slice(-1 / 0, 1));
    Debug.Log(text.slice(1 / 0)); Debug.Log(text.slice(0, 1 / 0));
    Debug.Log(text.slice(-0, 1)); Debug.Log(text.slice(3.9, 4.9));
    Debug.Log(text.slice(-2.9, -1.1)); Debug.Log(text.slice(-1e20, 1e20));
    text = 'abcdef'; let start = 1;
    Debug.Log(text.slice(start, start = 4)); Debug.Log(start);
    Debug.Log(text.slice((text = 'xy').length)); Debug.Log(text);
    Debug.Log(this.Word().slice(this.Index(1), this.Index(4)).length);
  }
  Word(): string { Debug.Log('receiver'); return 'uvwxy'; }
  Index(n: number): number { Debug.Log(n); return n; }
}
