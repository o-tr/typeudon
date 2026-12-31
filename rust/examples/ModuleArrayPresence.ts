import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
const words: string[] = ["red", "green", "blue"];
const alias = words;
@UdonBehaviour()
class ModuleArrayPresence extends TypeUdonBehaviour {
  private Read(index: number): string { return alias[index] ?? ""; }
  Start(): void {
    for (let i = 0; i < 3; i++) Debug.Log(this.Read(i));
    words[1] = "changed";
    Debug.Log(this.Read(1));
    const local = words;
    local.push("tail");
    Debug.Log(this.Read(2));
    Debug.Log(words[99] ?? "missing");
  }
}
