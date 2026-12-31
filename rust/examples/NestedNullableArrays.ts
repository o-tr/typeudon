import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class NestedNullableArrays extends TypeUdonBehaviour {
  Echo(grid: (number | null)[][]): (number | null)[][] { return grid; }
  Start(): void {
    const grid: (number | null)[][] = [[1, null], [null], [4, 5, null]];
    Debug.Log(grid.length);
    for (const row of grid) {
      Debug.Log(row.length);
      for (const cell of row) Debug.Log(cell === null ? -1 : cell);
    }
    Debug.Log((grid[0] ?? [])[1] === null);
    Debug.Log((grid[0] ?? [])[0] === 1);
    const alias = this.Echo(grid);
    Debug.Log(alias === grid);
    Debug.Log((grid[2] ?? [])[1]);
    const names: (string | null)[][] = [["a", null], [null, "b"]];
    for (const r of names) for (const n of r) Debug.Log(n === null ? "none" : n);
    const flags: (boolean | null)[][][] = [[[true, null]], [[null]]];
    Debug.Log(((flags[0] ?? [])[0] ?? [])[0] === true);
    Debug.Log(((flags[1] ?? [])[0] ?? [])[0] === null);
  }
}
