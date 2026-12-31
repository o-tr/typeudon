import { DataDictionary, DataToken, TokenType } from '@ootr/typeudon/stubs/DataContainerTypes';
import type { UdonDouble as D } from '@ootr/typeudon/stubs/UdonTypes';
import { Debug } from '@ootr/typeudon/stubs/UnityTypes';
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
function numberOf(token: DataToken): number { return token.TokenType === TokenType.Double ? token.Double : -1; }
@UdonBehaviour()
export class UdonDoubleUnion extends TypeUdonBehaviour {
  Start() {
    const dict = new DataDictionary(); dict.SetValue(new DataToken('value'), new DataToken(37.5));
    const selected = dict.ContainsKey(new DataToken('value')) ? numberOf(dict.get_Item(new DataToken('value'))) : 2;
    Debug.Log(selected);
    let value: D | number | null | undefined = numberOf(dict.get_Item(new DataToken('value')));
    Debug.Log(value); value = null; Debug.Log(value ?? 8); value = undefined; Debug.Log(value ?? 9);
    value = 4.25; Debug.Log(value);
    const fallback = dict.ContainsKey(new DataToken('missing')) ? numberOf(dict.get_Item(new DataToken('missing'))) : 11;
    Debug.Log(fallback);
  }
}
