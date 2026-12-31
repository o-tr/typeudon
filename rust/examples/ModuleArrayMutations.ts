import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
const words: string[] = ["first", "second"];
const alias = words;
let mutable: string[] = ["old"];
@UdonBehaviour()
class ModuleArrayMutations extends TypeUdonBehaviour {
  Start(): void {
    alias[0] = words[99] ?? "missing";
    Debug.Log(words[0] ?? "missing");
    alias.pop();
    Debug.Log(words[1] ?? "removed");
    mutable = [];
    Debug.Log(mutable[0] ?? "replaced");
  }
}
