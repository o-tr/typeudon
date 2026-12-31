import type { UdonInt as I } from '@ootr/typeudon/stubs/UdonTypes';
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class ArrayPresence extends TypeUdonBehaviour {
  Start() {
    const numbers = [0]; const alias = numbers;
    numbers.push(2, 3, 4, 5, 6, 7, 8);
    Debug.Log(alias[0] === 0); Debug.Log(alias[8] === undefined);
    const copied = [...this.Numbers(numbers)];
    Debug.Log(copied[0] ?? 99); Debug.Log(copied[99] ?? 99);
    for (const value of copied) Debug.Log(value);
    const flags = [false]; flags.push(true, false, true, false);
    const flagCopy = [...this.Flags(flags)];
    for (const flag of flagCopy) Debug.Log(flag);
    Debug.Log(flagCopy[0] ?? true); Debug.Log(flagCopy[99] === undefined);
    const words = ['']; words.push('a', '', 'b', '');
    const wordCopy = [...this.Words(words)];
    for (const word of wordCopy) Debug.Log(word);
    Debug.Log(wordCopy[0] ?? 'wrong'); Debug.Log(wordCopy[99] === undefined);
    const ints: I[] = [0n as I]; ints.push(1n as I, 0n as I, -1n as I);
    const intCopy = [...this.Ints(ints)];
    for (const value of intCopy) Debug.Log(Number(value));
    Debug.Log(Number(intCopy[0]) === 0); Debug.Log(intCopy[99] === undefined);
  }
  Numbers(values: number[]): number[] { return values; }
  Flags(values: boolean[]): boolean[] { return values; }
  Words(values: string[]): string[] { return values; }
  Ints(values: I[]): I[] { return values; }
}
