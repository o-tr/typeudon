import type { UdonInt } from "@ootr/typeudon/stubs/UdonTypes";
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Group {
  readonly values: number[];
  constructor(values: number[]) { this.values = values; }
  Report(): void {
    Debug.Log(BigInt(this.values.length * 1000000) as UdonInt);
    for (let index = 0; index < this.values.length; index += 1) {
      Debug.Log(BigInt(index * 1000000) as UdonInt);
    }
  }
}
@UdonBehaviour()
class ReadonlyArrayLengths extends TypeUdonBehaviour {
  Start(): void {
    // An unrelated growing array does not invalidate this fresh field's length.
    const unrelated: number[] = [];
    unrelated.push(9);
    new Group([1, 2]).Report();
    new Group([3, 4, 5]).Report();
  }
}
