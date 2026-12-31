import { DataList, DataToken, TokenType } from '@ootr/typeudon/stubs/DataContainerTypes';
import type { UdonInt as I } from '@ootr/typeudon/stubs/UdonTypes';
import { Debug } from '@ootr/typeudon/stubs/UnityTypes';
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
function numberOf(token: DataToken): number { return token.TokenType === TokenType.Double ? token.Double : -1; }
@UdonBehaviour()
export class DataListExample extends TypeUdonBehaviour {
  Start() {
    const list = new DataList(); const alias = list;
    list.Add(new DataToken(3)); list.Add(new DataToken(7)); Debug.Log(alias.Count);
    const old = list.get_Item(0n as I); alias.set_Item(0n as I, new DataToken(9));
    Debug.Log(numberOf(old)); Debug.Log(numberOf(list.get_Item(0n as I)));
    const inferred = numberOf(old); const explicit: number = numberOf(old); Debug.Log(inferred + explicit);
    let value = 4; const token = new DataToken(value); value = 8; Debug.Log(numberOf(token));
    list.Add(new DataToken(this.Mark(11))); Debug.Log(numberOf(list.get_Item(2n as I)));
    for (let i = 0; i < 2; i++) { const fresh = new DataList(); fresh.Add(new DataToken(i)); Debug.Log(fresh.Count); }
  }
  Mark(value: number): number { Debug.Log('argument'); return value; }
}
