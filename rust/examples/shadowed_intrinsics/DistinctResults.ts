import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class DistinctResults extends TypeUdonBehaviour {
  Start() {
    const Math = { abs(n: number) { return n + 11; }, pow(a: number, b: number) { return a + b; } };
    const Mathf = { Min(a: number, b: number) { return a + b; } };
    const Convert = { ToInt32(n: number) { return n + 20; } };
    const UdonTypeConverters = { toUdonInt(n: number) { return n + 30; } };
    Debug.Log(Math.abs(-2));
    Debug.Log(Math.pow(2, 3));
    Debug.Log(Mathf.Min(1, 2));
    Debug.Log(Convert.ToInt32(2));
    Debug.Log(UdonTypeConverters.toUdonInt(2));
    const object = { slice(n: number) { return [9, 8]; }, toString() { return "custom"; } };
    Debug.Log(object.slice(0).length);
    Debug.Log(object.toString());
  }
}
