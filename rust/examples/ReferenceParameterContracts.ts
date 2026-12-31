import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
interface Row { n: number; }
@UdonBehaviour()
class ReferenceParameterContracts extends TypeUdonBehaviour {
  reorder(rows: Row[]): Row[] {
    const first = rows[0];
    const second = rows[1];
    const third = rows[2];
    if (first === undefined || second === undefined || third === undefined) throw new Error("missing element");
    if (first.n > third.n) {
      rows[0] = third;
      rows[2] = first;
    }
    rows[1] = second;
    return rows;
  }
  dormant(rows: Row[]): Row {
    const first = rows[0];
    const third = rows[2];
    if (first === undefined || third === undefined) throw new Error("missing element");
    if (first.n > third.n) return third;
    return first;
  }
  Start(): void {
    const rows: Row[] = [{n:3}, {n:2}, {n:1}];
    const result = this.reorder(rows);
    Debug.Log(result === rows);
    Debug.Log(rows[0]?.n ?? 0);
    Debug.Log(rows[1]?.n ?? 0);
    Debug.Log(rows[2]?.n ?? 0);
  }
}
