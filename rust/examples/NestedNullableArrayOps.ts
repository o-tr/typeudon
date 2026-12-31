import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class NestedNullableArrayOps extends TypeUdonBehaviour {
  Start(): void {
    const g: (number | null)[][] = [[1, null], [null]];
    g.push([null, 2]);
    const c = g.concat([[7]]);
    const s = [...g];
    const sl = g.slice(1);
    const f = g.map((r) => r.length);
    const h = g.filter((r) => r.length > 1);
    Debug.Log(g.length + c.length + s.length + sl.length + f.length + h.length);
    const e: (number | null)[][] = [];
    e.push([null]);
    Debug.Log((e[0] ?? [])[0] === null);
  }
}
