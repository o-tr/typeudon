import type { UdonInt as I } from '@ootr/typeudon/stubs/UdonTypes';
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class ArrayWrites extends TypeUdonBehaviour {
  Start() {
    const values = [5, 8]; const alias = values; const index = 1 - 1;
    Debug.Log(values[index] = (values[index] ?? 0) + (alias[-0] = 2)); Debug.Log(alias[0]);
    Debug.Log(values === alias); alias[1] = 11; Debug.Log(values[1]);
    values[0] = 8; Debug.Log(values[0] -= 3); Debug.Log(values[0] *= 2);
    Debug.Log(values[0] /= 2); Debug.Log(values[0] %= 3); Debug.Log(values[0] **= 3);
    Debug.Log(values[0] |= 3); Debug.Log(values[0] &= 7); Debug.Log(values[0] ^= 2);
    Debug.Log(values[0] <<= 1); Debug.Log(values[0] >>= 1); Debug.Log(values[0] >>>= 1);
    const words = ['old']; words[0] += 'new'; Debug.Log(words[0]);
    const flags = [false]; flags[0] = true as boolean; Debug.Log(flags[0]);
    const ints: I[] = [1n as I]; ints[0] = -2n as I; Debug.Log(ints[0]);
  }
}
