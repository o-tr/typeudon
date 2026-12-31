import { UdonTypeConverters as Convert, type UdonInt, type UdonLong } from '@ootr/typeudon/stubs/UdonTypes';
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class BigintClamp extends TypeUdonBehaviour {
  private Clamp(value: bigint): UdonInt { return Convert.toUdonInt(value); }
  private FromNumber(value: number): UdonInt { return Convert.toUdonInt(BigInt(value)); }
  private Trace(): bigint { Debug.Log('input'); return 23n; }
  Start(): void {
    Debug.Log(Number(this.Clamp(-999999999999999999999999999999n)));
    Debug.Log(Number(this.Clamp(-2147483649n)));
    Debug.Log(Number(this.Clamp(-2147483648n)));
    Debug.Log(Number(this.Clamp(-2147483647n)));
    Debug.Log(Number(this.Clamp(-1n)));
    Debug.Log(Number(this.Clamp(0n)));
    Debug.Log(Number(this.Clamp(1n)));
    Debug.Log(Number(this.Clamp(2147483646n)));
    Debug.Log(Number(this.Clamp(2147483647n)));
    Debug.Log(Number(this.Clamp(2147483648n)));
    Debug.Log(Number(this.Clamp(999999999999999999999999999999n)));
    Debug.Log(Number(Convert.toUdonInt(this.Trace())));
    Debug.Log(Number(this.FromNumber(37)));
    Debug.Log(Number(this.FromNumber(9007199254740991)));
    Debug.Log(Number(this.FromNumber(-9007199254740991)));
    const high = 9223372036854775807n as UdonLong;
    const low = -9223372036854775808n as UdonLong;
    Debug.Log(Number(Convert.toUdonInt(high)));
    Debug.Log(Number(Convert.toUdonInt(low)));
  }
}
