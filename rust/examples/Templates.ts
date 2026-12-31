import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class Templates extends TypeUdonBehaviour {
  Start() {
    let text = "old";
    Debug.Log(`${text}:${text = "new"}:${text}`);
    Debug.Log(`${this.Word("first")}/${this.Word("second")}`);
    Debug.Log(`${true}/${false}`);
    Debug.Log(``); Debug.Log(`${""}`); Debug.Log(`outer ${`inner ${"x"}`}`);
    Debug.Log(`line\nnext\t\`literal\` \${escaped} 日本語😀`);
    this.Lazy(true); this.Lazy(false);
  }
  Word(value: string): string { Debug.Log(value); return value; }
  Lazy(flag: boolean) { Debug.Log(`${flag ? this.Word("left") : this.Word("right")}`); }
}
