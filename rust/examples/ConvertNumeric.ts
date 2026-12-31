import { Convert as C } from '@ootr/typeudon/stubs/SystemTypes';
import type { UdonFloat as F, UdonDouble as D, UdonInt as I } from '@ootr/typeudon/stubs/UdonTypes';
import { Debug, Mathf } from '@ootr/typeudon/stubs/UnityTypes';
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
export class ConvertNumeric extends TypeUdonBehaviour {
  Start() {
    Debug.Log(C.ToInt32(1.49999999 as F)); Debug.Log(C.ToInt32(1.49999999 as D));
    Debug.Log(C.ToInt32(2.50000001 as F)); Debug.Log(C.ToInt32(2.50000001 as D));
    Debug.Log(C.ToInt32(Mathf.Abs(-3.75 as F))); Debug.Log(C.ToInt32(42n as I));
    const single = C.ToSingle(16777217n as I); Debug.Log(single); Debug.Log(single === 16777216);
    Debug.Log(C.ToSingle(0.1 as D));
    Debug.Log(C.ToSingle(Mathf.Abs(-0.1 as F)));
    Debug.Log(C.ToInt32((Mathf.Abs(-1.49999999 as F) as number) as D));
    let value = 1.49999999; Debug.Log(C.ToInt32(value++ as F)); Debug.Log(value + 0);
    Debug.Log(C.ToInt32(this.Mark() as F));
    Debug.Log((1.49999999 as F) + 0);
  }
  Mark(): number { Debug.Log('argument'); return 2.50000001; }
}
