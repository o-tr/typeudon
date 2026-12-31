import type { UdonInt as Count } from '@ootr/typeudon/stubs/UdonTypes';
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class UdonIntExample extends TypeUdonBehaviour {
  value: Count = 3n as Count;
  Start() {
    const min: Count = -2147483648n as Count;
    const max: Count = 2147483647n as Count;
    Debug.Log(min); Debug.Log(max); Debug.Log(Number(max) === 2147483647);
    const bits: Count = 5n as Count; const other: Count = 2n as Count;
    Debug.Log(bits & other); Debug.Log(bits | other); Debug.Log(bits ^ other);
    Debug.Log(this.Copy(null) ?? bits); Debug.Log(this.Copy(other) ?? bits);
    this.value = other; Debug.Log(this.value); if (this.value) Debug.Log('truthy');
    Debug.Log(3.25 as number);
    const values: Count[] = [1n as Count, -2n as Count]; const alias = values;
    Debug.Log(alias === values); Debug.Log(values[0] ?? (0n as Count));
    Debug.Log(values[9] ?? (0n as Count));
    for (const value of values) Debug.Log(value);
    const zero: Count = 0n as Count; if (zero) Debug.Log('wrong'); else Debug.Log('zero');
  }
  Copy(value: Count | null): Count | null { const copy: Count | null = value; value = null; return copy; }
}
