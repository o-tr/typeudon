import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class RangeBitwiseInputs extends TypeUdonBehaviour {
  mask(value: number): number { return value & 255; }
  branch(flag: boolean): number {
    let value = 7;
    if (flag) value = 1.5;
    return value | 0;
  }
  Start() {
    for (let i = 0; i < 4; i += 1) {
      Debug.Log(i & 255);
      Debug.Log(i << 33);
      Debug.Log(i ^ -1);
    }
    Debug.Log(4294967295 >>> 0);
    Debug.Log(2147483648 >>> 1);
    Debug.Log(-2147483648 >> 31);
    Debug.Log(2147483647 << 1);
    Debug.Log(1 / (-0 | 0));
    Debug.Log(this.mask(257.5));
    Debug.Log(this.mask(1 / 0));
    Debug.Log(this.mask(0 / 0));
    Debug.Log(this.mask(4294967297));
    Debug.Log(this.branch(true));
    Debug.Log(this.branch(false));
    let changed = 7;
    Debug.Log(changed & (changed = 1.5));
    Debug.Log(changed | 0);
    // Ordinary Number arithmetic must retain its own signed-zero semantics.
    Debug.Log(1 / (-0 - 0));
    Debug.Log(2147483647 + 1);
  }
}
