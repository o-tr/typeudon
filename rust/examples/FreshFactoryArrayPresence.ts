import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class FreshFactoryArrayPresence extends TypeUdonBehaviour {
  make(): number[] {
    const values: number[] = [];
    for (let index = 0; index < 4; index += 1) {
      values[index] = 0;
    }
    return values;
  }
  wrap(): number[] {
    const values = this.make();
    return values;
  }
  clear(target: number[], source: number[]): void { target[0] = source[0] ?? NaN; }
  Start(): void {
    const first = this.wrap();
    const second = this.make();
    for (let index = 0; index < 4; index += 1) {
      first[index] = (first[index] ?? 0) + index + 1;
    }
    Debug.Log(first[3]);
    Debug.Log(second[3]);
    Debug.Log(first === second);
    const escaped = this.make();
    this.clear(escaped, []);
    Debug.Log((escaped[0] ?? NaN) + 1);
  }
}
