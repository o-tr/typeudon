import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class RecursiveSparseSearch extends TypeUdonBehaviour {
  private Consume(values: number[]): number {
    let found = -1;
    for (let index = 0; index < 4; index += 1) {
      if ((values[index] ?? 0) > 0) { found = index; break; }
    }
    if (found === -1) return 0;
    values[found] = (values[found] ?? 0) - 1;
    return 1 + this.Consume(values);
  }
  Start(): void {
    const values: number[] = [];
    for (let index = 0; index < 4; index += 1) values[index] = 0;
    values[1] = 2;
    values[3] = 1;
    Debug.Log(this.Consume(values));
    Debug.Log(values[1]);
    Debug.Log(values[3]);
    Debug.Log(this.Consume(values));
  }
}
