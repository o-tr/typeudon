import type { UdonInt } from "@ootr/typeudon/stubs/UdonTypes";
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Cell {
  constructor(public readonly value: UdonInt) {}
}
@UdonBehaviour()
class NumericCarrierRange extends TypeUdonBehaviour {
  input: UdonInt = 2147483647n as UdonInt;
  Echo(value: UdonInt): UdonInt { return value; }
  Describe(value: UdonInt): void {
    const after = Number(value) + 1;
    const before = Number(value) - 1;
    Debug.Log(`${after}/${before}`);
  }
  Start(): void {
    Debug.Log(`${Number(this.input) + 1}`);
    const upper = new Cell(2147483647n as UdonInt);
    const lower = new Cell(-2147483648n as UdonInt);
    Debug.Log(`${Number(upper.value) + 1}`);
    Debug.Log(`${Number(lower.value) - 1}`);
    this.Describe(this.input);
    this.input = -2147483648n as UdonInt;
    this.Describe(this.input);
    Debug.Log(`${Number(this.Echo(this.input)) * 2}`);
    const zero = new Cell(0n as UdonInt);
    Debug.Log(`${Number(zero.value) + 1}`);
  }
}
