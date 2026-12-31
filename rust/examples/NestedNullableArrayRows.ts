import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class NestedNullableArrayRows extends TypeUdonBehaviour {
  Start(): void {
    const g: (number | null)[][] = [[1, null], [null, 2], [3, 4]];
    for (let i = 0; i < g.length; i++) {
      for (let j = 0; j < (g[i] ?? []).length; j++) {
        Debug.Log((g[i] ?? [])[j] === null ? -1 : (g[i] ?? [])[j]);
      }
    }
    const t: (number | null)[][] = [[1, null], [null, 2]];
    let nulls = 0;
    for (let i = 0; i < t.length; i++) {
      const row = t[i] ?? [];
      if (row[0] === null) nulls++;
      if (row[1] === null) nulls++;
    }
    Debug.Log(nulls);
  }
}
