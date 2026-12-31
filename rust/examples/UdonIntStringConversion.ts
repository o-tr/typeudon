import type { UdonInt as Count } from "@ootr/typeudon/stubs/UdonTypes";
import { UdonTypeConverters as Convert } from "@ootr/typeudon/stubs/UdonTypes";
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class UdonIntStringConversion extends TypeUdonBehaviour {
  calls = 0;
  Next(): Count { this.calls += 1; return -123n as Count; }
  Describe(value: Count | null | undefined): void { Debug.Log(String(value)); }
  Start(): void {
    Debug.Log(String(2147483647n as Count));
    Debug.Log(String(-2147483648n as Count));
    Debug.Log(String(0n as Count));
    Debug.Log(String(Convert.toUdonInt(-0)));
    Debug.Log(String(this.Next()));
    Debug.Log(this.calls);
    this.Describe(19n as Count);
    this.Describe(null);
    this.Describe(undefined);
  }
}
