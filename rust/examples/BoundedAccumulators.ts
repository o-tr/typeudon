import type { UdonInt } from "@ootr/typeudon/stubs/UdonTypes";
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class BoundedAccumulators extends TypeUdonBehaviour {
  private Sum(step: number): UdonInt {
    let total = 0;
    for (let index = 0; index < 4; index += 1) {
      if (index === 1) continue;
      total += step;
      if (index === 2) break;
    }
    return BigInt(total) as UdonInt;
  }
  Start(): void {
    Debug.Log(this.Sum(3));
    Debug.Log(this.Sum(-2));
    let triangular = 0;
    for (let index = 0; index < 5; index += 1) triangular += index;
    Debug.Log(BigInt(triangular) as UdonInt);
    let difference = 20;
    const step = 3;
    for (let index = 0; index < 4; index += 1) difference -= step;
    Debug.Log(BigInt(difference) as UdonInt);
    let untouched = 7;
    for (let index = 0; index < 0; index += 1) untouched += 3;
    Debug.Log(BigInt(untouched) as UdonInt);
  }
}
