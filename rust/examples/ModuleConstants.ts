import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
const seed = 3;
const doubled = seed * 2;
const label = 'module' + ' value';
const enabled = true;
function read(): number { return doubled; }
class Helper { static Read(): string { return label; } }
@UdonBehaviour()
class ModuleConstants extends TypeUdonBehaviour {
  Start() {
    Debug.Log(seed); Debug.Log(doubled); Debug.Log(label); Debug.Log(enabled);
    { const seed = 11; Debug.Log(seed); } Debug.Log(this.Read(8));
    Debug.Log(read()); Debug.Log(Helper.Read());
  }
  Read(seed: number): number { return seed + doubled; }
}
