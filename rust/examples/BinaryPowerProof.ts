import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class BinaryPowerProof extends TypeUdonBehaviour {
  check(base: number, exponent: number, expected: number): void {
    const value = base ** exponent;
    Debug.Log(`${value}`);
    Debug.Log(value === expected);
    Debug.Log(1 / value === 1 / expected);
  }
  Start(): void {
    this.check(2, 10, 1024);
    this.check(4, -2, 0.0625);
    this.check(-0.5, 3, -0.125);
    this.check(2, -1074, 5e-324);
    this.check(2, -1075, 0);
    this.check(-2, -1075, -0);
    this.check(2, 1024, 1 / 0);
    this.check(5e-324, -1, 1 / 0);
  }
}
