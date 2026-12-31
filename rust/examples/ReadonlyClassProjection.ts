import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { Debug } from "@ootr/typeudon/stubs/UnityTypes";

class Row {
  constructor(public extra: number, public id: number, public label: string) {}
}

type Entry = { readonly label: string; readonly id: number };

@UdonBehaviour()
export class ReadonlyClassProjection extends TypeUdonBehaviour {
  inspect(rows: ReadonlyArray<Entry>, alias: Row[]): void {
    for (const row of rows) {
      if (row === undefined) continue;
      Debug.Log(row.label);
      Debug.Log(row.id);
      const first = alias[0];
      if (first !== undefined) {
        Debug.Log(row === first);
        first.id = 9;
        Debug.Log(row.id);
      }
    }
    alias[0] = new Row(78, 11, "second");
    const current = rows[0];
    if (current !== undefined) {
      Debug.Log(current.id);
      Debug.Log(current.label);
    }
  }
  Start(): void {
    const rows = [new Row(77, 3, "first")];
    this.inspect(rows, rows);
  }
}
