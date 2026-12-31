import { UdonArray } from "@ootr/typeudon/stubs/ArrayTypes";
import { SystemArray } from "@ootr/typeudon/stubs/SystemTypes";
import type { UdonInt } from "@ootr/typeudon/stubs/UdonTypes";
import { Debug } from "@ootr/typeudon/stubs/UnityTypes";
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";

@UdonBehaviour()
export class UdonArrayExample extends TypeUdonBehaviour {
  private identity(values: UdonArray<number, 4>): UdonArray<number, 4> { return values; }
  private read(values: UdonArray<number, 4>): number { return values[3] ?? 0; }
  Start(): void {
    const numbers = UdonArray.createNumber(4);
    Debug.Log(numbers.length);
    Debug.Log(numbers[0]);
    Debug.Log(numbers[3]);
    for (let i = 0; i < numbers.length; i += 1) numbers[i] = i + 0.5;
    const alias = this.identity(numbers);
    Debug.Log(alias === numbers);
    alias[3] = 9.5;
    Debug.Log(this.read(numbers));
    SystemArray.Copy(numbers, 0n as UdonInt, alias, 1n as UdonInt, 3n as UdonInt);
    for (let i = 0; i < numbers.length; i += 1) Debug.Log(numbers[i]);
    SystemArray.Clear(alias, 1n as UdonInt, 2n as UdonInt);
    SystemArray.Reverse(numbers);
    for (let i = 0; i < numbers.length; i += 1) Debug.Log(numbers[i]);

    const flags = UdonArray.createBoolean(4);
    Debug.Log(flags[0]);
    Debug.Log(flags[3]);
    flags[0] = true;
    flags[2] = true;
    const flagAlias = flags;
    SystemArray.Copy(flags, 0n as UdonInt, flagAlias, 1n as UdonInt, 3n as UdonInt);
    for (let i = 0; i < flags.length; i += 1) Debug.Log(flags[i]);
    SystemArray.Clear(flagAlias, 0n as UdonInt, 1n as UdonInt);
    SystemArray.Reverse(flags, 1n as UdonInt, 3n as UdonInt);
    for (let i = 0; i < flags.length; i += 1) Debug.Log(flags[i]);

    const integers = UdonArray.createInt32(4);
    Debug.Log(integers[0]);
    Debug.Log(integers[3]);
    integers[0] = -2147483648n as UdonInt;
    integers[1] = 2147483647n as UdonInt;
    integers[2] = 5n as UdonInt;
    integers[3] = -7n as UdonInt;
    const integerAlias = integers;
    SystemArray.Copy(integerAlias, 1n as UdonInt, integers, 0n as UdonInt, 3n as UdonInt);
    for (let i = 0; i < integers.length; i += 1) Debug.Log(integers[i]);
    SystemArray.Clear(integerAlias, 1n as UdonInt, 2n as UdonInt);
    SystemArray.Reverse(integers);
    for (let i = 0; i < integers.length; i += 1) Debug.Log(integers[i]);

    const copied = UdonArray.createInt32(2);
    SystemArray.Copy(integers, copied, 2n as UdonInt);
    Debug.Log(copied[0]);
    Debug.Log(copied[1]);
    Debug.Log(copied.length);
  }
}
