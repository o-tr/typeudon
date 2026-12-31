import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class ReferenceArrayGap extends TypeUdonBehaviour {
  Start(): void {
    const rows: number[][] = [[1]];
    const at: number[] = [0, 3, 1];
    let n = 10;
    for (const x of at) {
      rows[x] = [n];
      n += 1;
    }
    Debug.Log(rows.length);
    const kept: number[][] = [[1], [2], [3]];
    kept.pop();
    kept.pop();
    const where: number[] = [3];
    for (const x of where) {
      kept[x] = [9];
    }
    Debug.Log(kept.length);
  }
}
