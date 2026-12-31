import { DataDictionary, DataToken, TokenType } from '@ootr/typeudon/stubs/DataContainerTypes';
import { Debug } from '@ootr/typeudon/stubs/UnityTypes';
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
function numberOf(token: DataToken): number { return token.TokenType === TokenType.Double ? token.Double : -1; }
@UdonBehaviour()
export class DataDictionaryExample extends TypeUdonBehaviour {
  Start() {
    const dict = new DataDictionary(); const alias = dict;
    const key = new DataToken('日本語😀'); dict.SetValue(key, new DataToken(3));
    const old = dict.get_Item(key); const keys = dict.GetKeys(); const values = dict.GetValues();
    alias.SetValue(key, new DataToken(7)); Debug.Log(numberOf(old)); Debug.Log(numberOf(dict.get_Item(key)));
    dict.SetValue(new DataToken('second'), new DataToken(9));
    Debug.Log(keys.Count); Debug.Log(values.Count); Debug.Log(dict.GetKeys().Count);
    keys.Add(new DataToken('local only')); Debug.Log(dict.ContainsKey(new DataToken('local only')));
    Debug.Log(alias.ContainsKey(key)); Debug.Log(alias.Remove(key)); Debug.Log(dict.Count);
    Debug.Log(dict.ContainsKey(key)); Debug.Log(dict.Remove(key));
    dict.SetValue(key, new DataToken(11)); Debug.Log(numberOf(dict.get_Item(key)));
  }
}
