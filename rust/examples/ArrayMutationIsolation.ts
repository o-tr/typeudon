import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
interface Row { n: number; }
@UdonBehaviour()
class ArrayMutationIsolation extends TypeUdonBehaviour {
  First(rows: Row[]): Row { const row = rows[0]; if (row === undefined) throw new Error("missing element"); return row; }
  Start() {
    const other = [1, 2];
    other.splice(0, 1);
    const rows: Row[] = [];
    rows.push({ n: 7 });
    Debug.Log(this.First(rows).n);
    const alias = rows;
    Debug.Log(alias[0]?.n ?? 0);
    other.pop();
    Debug.Log(rows[0]?.n ?? 0);
    for (let i = 0; i < rows.length; i++) Debug.Log(rows[i]?.n ?? 0);
  }
}
