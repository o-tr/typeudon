import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { Debug } from "@ootr/typeudon/stubs/UnityTypes";
class Row {
  constructor(public extra: number, public id: number) {}
}
type Data = { id: number; other: boolean };
type Entry = { readonly id: number };
function inspect(rows: ReadonlyArray<Entry>, alias: Row): void {
  const first = rows[0];
  if (first === undefined) return;
  Debug.Log(first === rows[0]);
  Debug.Log(first.id);
  alias.id = 9;
  Debug.Log(first.id);
}
@UdonBehaviour()
export class ReadonlyProjectionCalls extends TypeUdonBehaviour {
  Start(): void {
    const one = new Row(77, 3);
    const rows: readonly Row[] = [one];
    const decoded: Data[] = [{ id: 8, other: true }];
    inspect(rows, one);
    inspect(decoded, one);
  }
}
