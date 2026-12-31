import { Debug, Mathf as FloatMath } from '@ootr/typeudon/stubs/UnityTypes';
import type { UdonFloat as F } from '@ootr/typeudon/stubs/UdonTypes';
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
export class MathfExample extends TypeUdonBehaviour {
  Start() {
    const asserted = 1.2345678806304932 as F; Debug.Log(asserted);
    const annotated: number = FloatMath.Abs(-1.2345678806304932 as F); Debug.Log(annotated);
    Debug.Log(FloatMath.Floor(3.75 as F)); Debug.Log(FloatMath.Ceil(-2.25 as F));
    Debug.Log(FloatMath.Abs(-16777217 as F) === 16777216);
    const single = FloatMath.Abs(-0.1 as F); const alias = single;
    Debug.Log(single); Debug.Log(alias); Debug.Log(single + 0);
    const ordinary = 0.10000000149011612; Debug.Log(ordinary);
    Debug.Log(FloatMath.Abs(-0.1 as F)); Debug.Log(ordinary);
    Debug.Log(FloatMath.Floor((0 / 0) as F)); Debug.Log(FloatMath.Ceil((1 / 0) as F));
    Debug.Log(FloatMath.Abs((-1 / 0) as F));
    Debug.Log(1 / FloatMath.Floor(-0 as F) === -1 / 0);
    Debug.Log(1 / FloatMath.Ceil(-0 as F) === -1 / 0);
    Debug.Log(1 / FloatMath.Abs(-0 as F) === 1 / 0);
  }
}
