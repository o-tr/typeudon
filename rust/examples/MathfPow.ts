import { Mathf as M, Debug } from "@ootr/typeudon/stubs/UnityTypes";
import type { UdonFloat as F } from "@ootr/typeudon/stubs/UdonTypes";
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
function power(base: number, exponent: number): F { return M.Pow(base as F, exponent as F); }
function mark(label: string, value: number): number { Debug.Log(label); return value; }
@UdonBehaviour()
class MathfPow extends TypeUdonBehaviour {
  Start(): void {
    Debug.Log(power(mark("base", 2), mark("exponent", 10)));
    Debug.Log(power(2, 1 / 0) === 1 / 0);
    Debug.Log(power(2, -1 / 0) === 0);
    Debug.Log(1 / power(-0, 3) === -1 / 0);
    Debug.Log(power(-0, -3) === -1 / 0);
    Debug.Log(1 / power(-0, 2) === 1 / 0);
    Debug.Log(power(16777217, 1) === 16777216);
    Debug.Log(power(-1, 16777217) === 1);
    Debug.Log(power(2, 128) === 1 / 0);
    Debug.Log(power(2, -149) === 2 ** -149);
    Debug.Log(power(2, -150) === 0);
    Debug.Log(power(-2, -149) === -(2 ** -149));
    Debug.Log(power(4, 0.5) === 2);
    const negativeFraction = power(-2, 0.5);
    Debug.Log(negativeFraction !== negativeFraction);
    const js = Math.pow(1, 1 / 0);
    Debug.Log(js !== js);
    const before = power(2, 3);
    const after = power(3, 2);
    Debug.Log(before === 8);
    Debug.Log(after === 9);
  }
}
