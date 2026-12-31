import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Box { constructor() { Debug.Log("construct"); } get value(): number { Debug.Log("get"); return 1; } }
function effect(): number { Debug.Log("effect"); return 7; }
function nothing(): void { Debug.Log("nothing"); }
function pass(value: number | undefined): number | undefined { return value; }
@UdonBehaviour()
class VoidEffects extends TypeUdonBehaviour {
  Start(): void {
    let value: number | undefined = 3;
    const saved = value;
    value = void effect();
    Debug.Log(value === undefined);
    Debug.Log(saved === 3);
    Debug.Log((void nothing()) === undefined);
    Debug.Log((void new Box()) === undefined);
    const box = new Box();
    Debug.Log((void box.value) === undefined);
    let count = 0;
    Debug.Log((void count++) === undefined);
    Debug.Log(count === 1);
    Debug.Log((void (void effect())) === undefined);
    Debug.Log(pass(void nothing()) === undefined);
    if (pass(void effect())) Debug.Log("wrong"); else Debug.Log("false branch");
    Debug.Log((pass(void effect()) ?? 99) === 99);
    Debug.Log(false && void nothing());
    Debug.Log(true || void nothing());
    const object = { n: 1 };
    Debug.Log((void object) === undefined);
    let maybe: number | null = null;
    { let maybe: number | undefined = void 0; object.n += maybe ?? 2; }
    object.n += maybe ?? 3;
    Debug.Log(object.n === 6);
  }
}
