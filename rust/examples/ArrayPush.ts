import type { UdonInt as I } from '@ootr/typeudon/stubs/UdonTypes';
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class ArrayPush extends TypeUdonBehaviour {
  Start() {
    const values = [1]; const alias = values;
    Debug.Log(values.push()); Debug.Log(values.push(2)); Debug.Log(values.push(3, 4)); Debug.Log(alias.length);
    Debug.Log(values.push(values.push(5), 6)); Debug.Log(values[5]);
    let selected = values; Debug.Log(selected.push((selected = [20])[0] ?? 0)); Debug.Log(values.length); Debug.Log(selected.length);
    const old = [3]; Debug.Log(old[0] = (old[0] ?? 0) + old.push(8, 9, 10)); Debug.Log(old[0]);
    const copied = [...old, old.push(11)]; Debug.Log(copied.length); Debug.Log(old.length);
    const before = [old.push(12), ...old]; Debug.Log(before.length);
    let mutable = old; const mutableCopy = [...mutable]; Debug.Log(mutableCopy.length);
    const live = [1]; for (const value of live) { Debug.Log(value); if (value === 1) live.push(2); }
    const fresh = this.Fresh(); fresh.push(2); Debug.Log(fresh.length);
    const words = ['']; words.push('text'); Debug.Log(words[1]);
    const flags = [false]; flags.push(true); Debug.Log(flags[1]);
    const ints: I[] = [1n as I]; ints.push(2n as I); Debug.Log(Number(ints[1] ?? (0n as I)) === 2);
  }
  Fresh(): number[] { return [1]; }
}
