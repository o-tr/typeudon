import type { UdonInt, UdonLong } from '@ootr/typeudon/stubs/UdonTypes';
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class BigintComparison extends TypeUdonBehaviour {
  Compare(a: bigint, b: bigint) {
    Debug.Log(a === b);
    Debug.Log(a !== b);
    Debug.Log(a == b);
    Debug.Log(a != b);
    Debug.Log(a < b);
    Debug.Log(a <= b);
    Debug.Log(a > b);
    Debug.Log(a >= b);
  }
  Native(a: bigint, b: UdonInt) {
    Debug.Log(a === b); Debug.Log(b !== a);
    Debug.Log(a < b); Debug.Log(b <= a); Debug.Log(a > b); Debug.Log(b >= a);
  }
  Long(a: bigint, b: UdonLong) {
    Debug.Log(a === b); Debug.Log(b !== a); Debug.Log(a < b); Debug.Log(b > a);
  }
  Start() {
    const map = new Map<string, string>();
    Debug.Log(BigInt(map.size) === (0n as UdonInt));
    map.set('a', 'first');
    Debug.Log(BigInt(map.size) > (0n as UdonInt));
    map.delete('a');
    Debug.Log(BigInt(map.size) === 0n);

    this.Compare(0n, 0n);
    this.Compare(-0n, 0n);
    this.Compare(1n, 2n);
    this.Compare(9n, 10n);
    this.Compare(10n, 9n);
    this.Compare(-1n, 0n);
    this.Compare(0n, -1n);
    this.Compare(-9n, -10n);
    this.Compare(-10n, -9n);
    this.Compare(123456789012345678901234567890n, 123456789012345678901234567891n);
    this.Compare(-123456789012345678901234567890n, -123456789012345678901234567891n);
    this.Compare(0xFFn, 255n);
    this.Native(0n, 0n as UdonInt);
    this.Native(-2147483648n, -2147483648n as UdonInt);
    this.Native(2147483648n, 2147483647n as UdonInt);
    this.Native(-2147483649n, -2147483648n as UdonInt);
    this.Long(9223372036854775807n, 9223372036854775807n as UdonLong);
    this.Long(-9223372036854775809n, -9223372036854775808n as UdonLong);
    this.Long(9223372036854775808n, 9223372036854775807n as UdonLong);
  }
}
