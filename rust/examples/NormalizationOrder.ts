import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Box { value: number; constructor(n: number) { Debug.Log(n); this.value = n; } Read(): number { return this.value; } }
@UdonBehaviour()
class NormalizationOrder extends TypeUdonBehaviour {
  Start() {
    const __normalized_0 = 9; const __typeudon_tmp_0 = 8;
    Debug.Log(__normalized_0); Debug.Log(__typeudon_tmp_0);
    Debug.Log(new Box(1).Read()); Debug.Log(this.Read());
    if (false) Debug.Log(new Box(99).value);
    for (let i = 0; i < 2; i++) Debug.Log(new Box(i).Read());
  }
  Read(): number { return new Box(4).value; }
}
