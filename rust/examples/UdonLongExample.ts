import type { UdonLong as Long } from "@ootr/typeudon/stubs/UdonTypes";
import { Convert as C } from "@ootr/typeudon/stubs/SystemTypes";
import { Debug } from "@ootr/typeudon/stubs/UnityTypes";
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
interface Row { value: Long; }
@UdonBehaviour()
class UdonLongExample extends TypeUdonBehaviour {
  minimum: Long = -9223372036854775808n as Long;
  maximum: Long = 9223372036854775807n as Long;
  exact: Long = 9007199254740993n as Long;
  zero: Long = 0n as Long;
  Keep(value: Long): Long { return value; }
  Text(value: Long): string { return `long=${value}`; }
  Maybe(flag: boolean): Long | undefined { if (flag) return this.maximum; }
  Start(): void {
    Debug.Log(`${this.Text(this.minimum)}`);
    Debug.Log(`${this.Text(this.maximum)}`);
    Debug.Log(`${this.Text(this.exact)}`);
    Debug.Log(this.Keep(this.exact) === this.exact);
    const row: Row = { value: this.exact };
    Debug.Log(`row=${row.value}`);
    Debug.Log(`${this.Text(this.Maybe(false) ?? (0n as Long))}`);
    Debug.Log(`${this.Text(this.Maybe(true) ?? (0n as Long))}`);
    if (this.zero) Debug.Log("bad zero"); else Debug.Log("zero");
    if (this.minimum) Debug.Log("nonzero");
    Debug.Log(C.ToInt32(2147483647n as Long));
    Debug.Log(C.ToInt32(-2147483648n as Long));
    Debug.Log(C.ToInt32(0n as Long));
    Debug.Log(C.ToInt32(this.Keep(42n as Long)));
  }
}
