import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class NestedNullableArrayRowOps extends TypeUdonBehaviour {
  Start(): void {
    const g: [(string | null)[], (string | null)[], (string | null)[]] = [["a", null, "c"], [null], []];
    const row = g[0];
    Debug.Log(row.indexOf(null));
    Debug.Log(row.indexOf("c"));
    Debug.Log(row.join(","));
    Debug.Log(row.slice(1).length);
    Debug.Log([...row].length);
    Debug.Log(row.concat(g[1]).length);
    row.forEach((x, i) => Debug.Log(i + (x === null ? "N" : x)));
    Debug.Log(row.map((x) => x === null).length);
    Debug.Log(row.filter((x) => x === null).length);
    Debug.Log(row.some((x) => x === null));
    Debug.Log(row.every((x) => x !== null));
    Debug.Log(g[1][0] === null);
    Debug.Log(g[2][0] === undefined);
    Debug.Log(g[0][5] === undefined);
    const copy = g.map((r) => [...r]);
    for (const r of copy) Debug.Log(r.length);
    const n: (number | null)[][] = [[1, null], [3]];
    let total = 0;
    for (const r of n) for (const x of r) total += x === null ? 100 : x;
    Debug.Log(total);
  }
}
