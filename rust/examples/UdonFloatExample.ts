import { UdonTypeConverters as C, type UdonFloat } from "@ootr/typeudon/stubs/UdonTypes";
import { Debug, Mathf } from "@ootr/typeudon/stubs/UnityTypes";
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
function round(value: number): UdonFloat { return C.toUdonFloat(value); }
function pass(value: UdonFloat): UdonFloat { return value; }
function argument(): number { Debug.Log("argument"); return 16777217; }
@UdonBehaviour()
class UdonFloatExample extends TypeUdonBehaviour {
  Start(): void {
    Debug.Log(C.toUdonFloat(0.1));
    const narrow = C.toUdonFloat(0.1);
    Debug.Log(narrow);
    Debug.Log(narrow + 0);
    Debug.Log(C.toUdonFloat(argument()) === 16777216);
    Debug.Log(C.toUdonFloat(0.1) === 0.10000000149011612);
    Debug.Log(C.toUdonFloat(0 / 0) === 0);
    Debug.Log(C.toUdonFloat(1 / 0) === 0);
    Debug.Log(C.toUdonFloat(-1 / 0) === 0);
    Debug.Log(C.toUdonFloat(1e39) === 1 / 0);
    Debug.Log(C.toUdonFloat(-1e39) === -1 / 0);
    Debug.Log(1 / C.toUdonFloat(-0) === -1 / 0);
    Debug.Log(1 / C.toUdonFloat(-1e-50) === -1 / 0);
    Debug.Log(C.toUdonFloat(C.toUdonFloat(1e39)) === 0);
    const before = round(3.5);
    const missing = round(0 / 0);
    const after = round(7.25);
    Debug.Log(before === 3.5);
    Debug.Log(missing === 0);
    Debug.Log(after === 7.25);
    const first = pass(C.toUdonFloat(3.75));
    const second = pass(C.toUdonFloat(7.25));
    Debug.Log(first === 3.75);
    Debug.Log(second === 7.25);
    const record = { value: C.toUdonFloat(16777217) };
    const alias = record;
    Debug.Log(Mathf.Floor(record.value ?? C.toUdonFloat(0)) === 16777216);
    alias.value = C.toUdonFloat(2.75);
    Debug.Log(record.value === 2.75);
    const copy = { ...record };
    record.value = C.toUdonFloat(3.5);
    Debug.Log(copy.value === 2.75);
  }
}
