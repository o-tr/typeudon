import { DataList, DataToken, TokenType } from '@ootr/typeudon/stubs/DataContainerTypes';
import type { UdonInt as I } from '@ootr/typeudon/stubs/UdonTypes';
import { Debug } from '@ootr/typeudon/stubs/UnityTypes';
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
function numberOf(token: DataToken): number { return token.TokenType === TokenType.Double ? token.Double : -1; }
@UdonBehaviour()
export class DataListForOf extends TypeUdonBehaviour {
  Start() {
    let list = new DataList(); list.Add(new DataToken(1)); list.Add(new DataToken(2));
    const original = list; let once = false;
    for (const token of list) {
      Debug.Log(numberOf(token)); list = new DataList();
      if (!once) { original.Add(new DataToken(3)); once = true; }
    }
    Debug.Log(list.Count);
    const shifted = new DataList(); shifted.Add(new DataToken(4)); shifted.Add(new DataToken(5)); shifted.Add(new DataToken(6));
    for (const token of shifted) { Debug.Log(numberOf(token)); shifted.RemoveAt(0n as I); Debug.Log(numberOf(token)); }
    const inserted = new DataList(); inserted.Add(new DataToken(7)); once = false;
    for (const token of inserted) { Debug.Log(numberOf(token)); if (!once) { inserted.Insert(1n as I, new DataToken(8)); once = true; } }
    for (const outer of original) {
      if (numberOf(outer) === 1) continue;
      for (const inner of inserted) { Debug.Log(numberOf(inner)); break; }
      break;
    }
    const empty = new DataList(); for (const unused of empty) Debug.Log('wrong');
  }
}
