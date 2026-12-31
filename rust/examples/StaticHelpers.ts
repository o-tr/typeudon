import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Helpers {
  static Pair(left: number, right: number): number { return left * 10 + right; }
  static Next(value: number): number { return Other.Add(value); }
}
class Other { static Add(value: number): number { Debug.Log('helper'); return extra(value); } }
function extra(value: number): number { return value + 3; }
@UdonBehaviour()
class StaticHelpers extends TypeUdonBehaviour {
  Start() {
    let value = 5; Debug.Log(Helpers.Pair(value, value = 2)); Debug.Log(value);
    Debug.Log(Helpers.Next(4)); Debug.Log(Helpers.Next(8));
    Debug.Log(Helpers.Pair(Helpers.Next(1), Helpers.Next(2)));
  }
}
