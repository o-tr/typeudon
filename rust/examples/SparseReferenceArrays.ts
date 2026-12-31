import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
interface Row { value: number; }
interface Reader { read(): number; }
class Entry implements Reader { read(): number { return 13; } }
@UdonBehaviour()
class SparseReferenceArrays extends TypeUdonBehaviour {
  count(rows: Row[]): number {
    let total = 0;
    for (let i = 0; i < rows.length; i++) {
      const row = rows[i];
      if (row !== undefined) total += row.value;
    }
    return total;
  }
  Start() {
    const views = new Array<Reader>(2);
    views[1] = new Entry();
    const view = views.pop();
    if (view !== undefined) Debug.Log(view.read());
    Debug.Log(views.pop() === undefined);
    const grids: number[][] = new Array(2);
    Debug.Log(grids[0] === undefined);
    grids[1] = [4, 5];
    const grid = grids[1];
    if (grid !== undefined) Debug.Log(grid[0] ?? -1);
    const rows = new Array<Row>(3);
    Debug.Log(rows[0] === undefined);
    Debug.Log(rows[0] === null);
    rows[1] = { value: 7 };
    const alias = rows;
    rows[5] = { value: 9 };
    Debug.Log(alias.length);
    Debug.Log(this.count(rows));
    const item = alias[1];
    if (item !== undefined) Debug.Log(item.value);
    const missing = rows[0] ?? { value: -1 };
    Debug.Log(missing.value);
    const copy = rows.slice(0, 3);
    Debug.Log(copy[0] === undefined);
    const spread = copy.slice();
    Debug.Log(spread[2] === undefined);
    const joined = copy.concat([{ value: 11 }]);
    const last = joined[3];
    if (last !== undefined) Debug.Log(last.value);
    const removed = rows.splice(0, 2);
    Debug.Log(removed[0] === undefined);
    const removedItem = removed[1];
    if (removedItem !== undefined) Debug.Log(removedItem.value);
    const holes = new Array<Row>(1);
    Debug.Log(holes.pop() === undefined);
    Debug.Log(holes.pop() === undefined);
    Debug.Log(rows[99] === undefined);
  }
}
