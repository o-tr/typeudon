import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class DefinedNumericRanges extends TypeUdonBehaviour {
  read(a: Uint8Array, at: number): number | undefined { return a[at]; }
  relay(a: Uint8Array, at: number): number | undefined { return this.read(a, at); }
  change(a: Uint8Array): void { a[0] = 255; }
  Start(): void {
    const a = new Uint8Array(1);
    a[0] = 7;
    const value = this.relay(a, 0);
    this.change(a);
    if (value !== undefined) Debug.Log(new Uint8Array(value).length);
    const missing = this.read(a, 2);
    if (missing === undefined) Debug.Log("absent");
    else Debug.Log(new Uint8Array(missing).length);
    const after = this.read(a, 0);
    if (undefined !== after) Debug.Log(new Uint8Array(after).length);
  }
}
