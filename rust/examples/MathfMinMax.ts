import { Debug, Mathf as F } from '@ootr/typeudon/stubs/UnityTypes';
import type { UdonFloat } from '@ootr/typeudon/stubs/UdonTypes';
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
export class MathfMinMax extends TypeUdonBehaviour {
  Start() {
    this.Check(0 / 0, 2); this.Check(2, 0 / 0);
    this.Check(-0, 0); this.Check(0, -0); this.Check(3, 3);
    this.Check(1 / 0, -1 / 0); this.Check(16777217, 16777216);
    const result = F.Min(this.Mark(0.1) as UdonFloat, this.Mark(0.2) as UdonFloat);
    const alias = result; Debug.Log(result); Debug.Log(alias);
  }
  Check(left: number, right: number) {
    const min = F.Min(left as UdonFloat, right as UdonFloat);
    const max = F.Max(left as UdonFloat, right as UdonFloat);
    Debug.Log(min !== min); Debug.Log(max !== max);
    Debug.Log(1 / min === -1 / 0); Debug.Log(1 / max === -1 / 0);
    Debug.Log(min); Debug.Log(max);
  }
  Mark(value: number): number { Debug.Log('argument'); Debug.Log(value + 0); return value; }
}
