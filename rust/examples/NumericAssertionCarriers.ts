import { UdonTypeConverters as C, type UdonFloat } from "@ootr/typeudon/stubs/UdonTypes";
import { Debug } from "@ootr/typeudon/stubs/UnityTypes";
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class NumericAssertionCarriers extends TypeUdonBehaviour {
  Start() {
    const positive = C.truncToUdonInt(3.75);
    const negative = C.truncToUdonInt(-7.75);
    const double = 16777217 as UdonFloat;
    Debug.Log(double);
    Debug.Log(C.toUdonFloat(16777217));
  }
}
