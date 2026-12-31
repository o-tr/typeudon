import { DataList, DataToken, TokenType } from '@ootr/typeudon/stubs/DataContainerTypes';
import type { UdonInt as I } from '@ootr/typeudon/stubs/UdonTypes';
import { Debug } from '@ootr/typeudon/stubs/UnityTypes';
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
function numberOf(token: DataToken): number { return token.TokenType === TokenType.Double ? token.Double : -1; }
@UdonBehaviour()
export class DataListMutations extends TypeUdonBehaviour {
  Start() {
    const list = new DataList(); const alias = list;
    list.Add(new DataToken(1)); list.Add(new DataToken(2)); list.Add(new DataToken(1));
    Debug.Log(list.Remove(new DataToken(1))); Debug.Log(numberOf(alias.get_Item(0n as I)));
    Debug.Log(list.Remove(new DataToken(9))); Debug.Log(list.Count);
    alias.Insert(1n as I, new DataToken(this.Mark(7))); Debug.Log(numberOf(list.get_Item(1n as I)));
    list.Insert(list.Count, new DataToken(8)); Debug.Log(alias.Count);
    list.RemoveAt(0n as I); Debug.Log(numberOf(list.get_Item(0n as I)));
    list.Add(new DataToken(0 / 0)); Debug.Log(list.Remove(new DataToken(0 / 0)));
    list.Add(new DataToken(-0)); Debug.Log(list.Remove(new DataToken(0)));
    Debug.Log(list.Count);
  }
  Mark(value: number): number { Debug.Log('argument'); return value; }
}
