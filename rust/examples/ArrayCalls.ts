import type { UdonInt as I } from '@ootr/typeudon/stubs/UdonTypes';
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
function alias(values: number[]): number[] { return values; }
class Helper { static Fresh(): number[] { return [7, 8]; } }
@UdonBehaviour()
class ArrayCalls extends TypeUdonBehaviour {
  flag = true;
  Start() {
    const words = this.Words(['', '文字']); Debug.Log(words[0] ?? 'wrong');
    const flags = this.Flags([false, true]); Debug.Log(flags[0] ?? true);
    const ints = this.Ints([3n as I]); Debug.Log(Number(ints[0] ?? (0n as I)) === 3);
    const source = [1, 2]; const copy = alias(source); copy[0] = 9;
    Debug.Log(source[0]); Debug.Log(copy === source);
    const first = Helper.Fresh(); const second = Helper.Fresh(); Debug.Log(first !== second);
    this.Write(source); Debug.Log(source[1]);
    let current = source; Debug.Log(this.Pair(current, current = [4])); Debug.Log(current[0]);
    const chosen = this.Choose(this.flag); chosen[0] = 11; Debug.Log(chosen[0]);
    const rebound = this.Rebind(source); Debug.Log(rebound[0]);
  }
  private Words(values: string[]): string[] { return values; }
  private Flags(values: boolean[]): boolean[] { return values; }
  private Ints(values: I[]): I[] { return values; }
  private Write(values: number[]) { values[1] = 6; }
  private Pair(first: number[], second: number[]): number { return (first[0] ?? 0) * 10 + (second[0] ?? 0); }
  private Choose(flag: boolean): number[] { if (flag) return [3, 4]; return [5, 6]; }
  private Rebind(values: number[]): number[] { values = [12]; return values; }
}
