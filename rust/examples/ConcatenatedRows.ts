import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class ConcatenatedRows extends TypeUdonBehaviour {
  Start(): void {
    const rows: number[][] = [[1, 2], [], [3]];
    const alias = rows[0] ?? [];
    alias.push(8);
    rows.push(alias);
    const empty = new Array<number[]>(0);
    empty.push([23]);
    const combined = rows.concat(empty);
    for (const row of combined.slice(1, 5)) Debug.Log(row.length);
    alias.push(9);
    for (const row of combined.slice(3)) Debug.Log(row.length);
  }
}
