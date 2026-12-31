import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class NestedNullableRowPush extends TypeUdonBehaviour {
  Start(): void {
    const g: (number | null)[][] = [[1, null]];
    (g[0] ?? []).push(null);
    (g[0] ?? []).push(7);
    const r = g[0] ?? [];
    r.push(null);
    r.unshift(null);
    r.splice(1, 0, null);
    Debug.Log(r.length);
    Debug.Log((g[0] ?? []).length);
    for (let i = 0; i < r.length; i++) { const x = r[i]; Debug.Log(x === null ? -1 : x); }
  }
}
