import { Debug, Mathf as M } from '@ootr/typeudon/stubs/UnityTypes';
import type { UdonFloat as F, UdonInt } from '@ootr/typeudon/stubs/UdonTypes';
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
export class MathfClampInt extends TypeUdonBehaviour {
  Start() {
    Debug.Log(this.Round(2.5) === 2n); Debug.Log(this.Round(-3.5) === -4n);
    Debug.Log(M.CeilToInt(this.KnownEffect() as F));
    Debug.Log(M.Clamp(this.Mark(4) as F, this.Mark(1) as F, this.Mark(3) as F));
    Debug.Log(M.Clamp(2 as F, 5 as F, 1 as F));
    const nan = M.Clamp((0 / 0) as F, 0 as F, 1 as F); Debug.Log(nan !== nan);
    Debug.Log(1 / M.Clamp(-0 as F, -1 as F, 1 as F) === -1 / 0);
    Debug.Log(M.CeilToInt(2.1 as F)); Debug.Log(M.FloorToInt(-2.1 as F));
    Debug.Log(M.RoundToInt(0.5 as F)); Debug.Log(M.RoundToInt(-0.5 as F));
    Debug.Log(M.RoundToInt(1.5 as F)); Debug.Log(M.RoundToInt(-1.5 as F));
    Debug.Log(M.RoundToInt(2.5 as F)); Debug.Log(M.RoundToInt(-2.5 as F));
    Debug.Log(M.CeilToInt(1.00000001 as F));
    Debug.Log(M.FloorToInt(-2147483648 as F)); Debug.Log(M.CeilToInt(2147483520 as F));
  }
  private Round(value: number): UdonInt { return M.RoundToInt(value as F); }
  private KnownEffect(): number { Debug.Log('integer argument once'); return 4.25; }
  private Mark(value: number): number { Debug.Log('argument'); Debug.Log(value + 0); return value; }
}
