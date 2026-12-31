import type { UdonInt as I } from '@ootr/typeudon/stubs/UdonTypes';
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
type Counts = number[];
@UdonBehaviour()
class ContextualArrays extends TypeUdonBehaviour {
  Start() {
    const numbers: Counts = new Array(3); numbers[1] = 0;
    Debug.Log(numbers[0] === undefined); Debug.Log(numbers[1]);
    const words: string[] = new Array(2); words[1] = '';
    Debug.Log(words[0] === undefined); Debug.Log(words[1] ?? 'wrong');
    const flags: boolean[] = new Array(2); flags[1] = false as boolean;
    Debug.Log(flags[0] === undefined); Debug.Log(flags[1] ?? true);
    const ints: I[] = new Array(2); ints[1] = 4n as I;
    Debug.Log(ints[0] === undefined); Debug.Log(Number(ints[1]));
    for (const value of numbers) Debug.Log(value);
    const explicit = new Array<number>(1); Debug.Log(explicit[0] === undefined);
  }
}
