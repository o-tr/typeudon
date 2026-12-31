import { Debug, Mathf } from '@ootr/typeudon/stubs/UnityTypes';
import type { UdonFloat as F } from '@ootr/typeudon/stubs/UdonTypes';
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
export class MathfSqrtRound extends TypeUdonBehaviour {
  Start() {
    this.Sqrt(0); this.Sqrt(-0); this.Sqrt(1.401298464324817e-45);
    this.Sqrt(-1); this.Sqrt(0 / 0); this.Sqrt(1 / 0);
    this.Round(0.5); this.Round(-0.5); this.Round(1.5); this.Round(-1.5); this.Round(2.5); this.Round(-2.5);
    this.Round(0.4999999701976776); this.Round(0.5000000596046448);
    this.Round(16777217); this.Round(-0); this.Round(0 / 0); this.Round(1 / 0);
    const root = Mathf.Sqrt(2 as F); const alias = root;
    Debug.Log(root); Debug.Log(alias); Debug.Log(root + 0);
  }
  Sqrt(value: number) {
    const result = Mathf.Sqrt(value as F); Debug.Log(result);
    Debug.Log(result !== result); Debug.Log(1 / result === -1 / 0);
  }
  Round(value: number) {
    const result = Mathf.Round(value as F); Debug.Log(result);
    Debug.Log(result !== result); Debug.Log(1 / result === -1 / 0);
  }
}
