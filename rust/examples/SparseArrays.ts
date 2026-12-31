import type { UdonInt as I } from '@ootr/typeudon/stubs/UdonTypes';
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class SparseArrays extends TypeUdonBehaviour {
  Start() {
    const numbers = new Array<number | undefined>(3); const alias = numbers;
    Debug.Log(numbers.length); Debug.Log(numbers[0] === undefined);
    numbers[1] = 0; Debug.Log(numbers[1] === 0); numbers[5] = 7;
    Debug.Log(alias.length); Debug.Log(alias[4] === undefined);
    numbers[1] = [1][9]; Debug.Log(numbers[1] === undefined);
    alias.push(8); Debug.Log(numbers[6]);
    for (const value of numbers) Debug.Log(value);
    const copy = numbers.slice(); Debug.Log(copy.length); Debug.Log(copy[0] === undefined);
    const flags = new Array<boolean>(2); flags[1] = false as boolean;
    Debug.Log(flags[0] === undefined); Debug.Log(flags[1] ?? true);
    const words = new Array<string>(2); words[1] = '';
    Debug.Log(words[0] === undefined); Debug.Log(words[1] ?? 'wrong');
    const ints = new Array<I>(2); ints[1] = 0n as I;
    Debug.Log(ints[0] === undefined); Debug.Log(Number(ints[1]) === 0);
    const returned = this.Identity(numbers); Debug.Log(returned[4] === undefined);
    numbers[0] = this.Mark(9); Debug.Log(alias[0]);
  }
  Identity(values: (number | undefined)[]): (number | undefined)[] { return values; }
  Mark(value: number): number { Debug.Log('rhs once'); return value; }
}
