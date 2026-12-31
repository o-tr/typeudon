import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
import { UdonTypeConverters, type UdonInt } from "@ootr/typeudon/stubs/UdonTypes";
import { Debug } from "@ootr/typeudon/stubs/UnityTypes";

class ArrayWriter {
  private update(values: UdonInt[]): void {
    for (let i = 0; i < 2; i += 1) {
      values[i] = UdonTypeConverters.toUdonInt(7);
    }
  }

  unused(values: UdonInt[]): void {
    values[33] = UdonTypeConverters.toUdonInt(9);
  }

  run(values: UdonInt[]): void {
    this.update(values);
  }
}

@UdonBehaviour()
export class ReachableArrayStore extends TypeUdonBehaviour {
  Start(): void {
    const values: UdonInt[] = [
      UdonTypeConverters.toUdonInt(1),
      UdonTypeConverters.toUdonInt(2),
    ];
    new ArrayWriter().run(values);
    Debug.Log(values[0]);
    Debug.Log(values[1]);
  }
}
