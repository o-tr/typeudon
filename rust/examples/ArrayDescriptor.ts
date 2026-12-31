import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class ArrayDescriptor extends TypeUdonBehaviour {
  Start() {
    const source = [5, 8]; const original = source; let selected = source;
    Debug.Log(source[0] = (source[0] ?? 0) + ((selected = [2])[0] ?? 0));
    Debug.Log(original[0]); Debug.Log(selected[0]);
    source[1] = ((selected = [11])[0] ?? 0); Debug.Log(source[1]);
    const copied = [...source, source[0] = 20]; Debug.Log(copied[0]); Debug.Log(source[0]);
    let iterated = source;
    for (const value of iterated) { Debug.Log(value); iterated = [99]; }
    Debug.Log(iterated[0]);
    const first = this.Fresh(); const second = this.Fresh(); first[0] = 7;
    Debug.Log(first[0]); Debug.Log(second[0]); Debug.Log(first !== second);
  }
  Fresh(): number[] { return [1, 2]; }
}
