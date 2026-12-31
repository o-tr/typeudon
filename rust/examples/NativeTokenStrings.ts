import { DataDictionary, DataList, DataToken, TokenType } from '@ootr/typeudon/stubs/DataContainerTypes';
import type { UdonInt as I } from '@ootr/typeudon/stubs/UdonTypes';
import { Debug } from '@ootr/typeudon/stubs/UnityTypes';
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
function textOf(token: DataToken): string | null { return token.TokenType === TokenType.String || token.TokenType === TokenType.Null || token.TokenType === TokenType.Error ? token.String : null; }
function lengthOf(token: DataToken): number { const text = textOf(token); return text === null ? -1 : text.length; }
@UdonBehaviour()
export class NativeTokenStrings extends TypeUdonBehaviour {
  Start() {
    Debug.Log(new DataToken('direct').String?.length ?? -1);
    const token = new DataToken('alias');
    const alias = token;
    Debug.Log(lengthOf(alias));
    const list = new DataList();
    list.Add(new DataToken(''));
    list.Add(new DataToken('ab'));
    list.Insert(1n as I, new DataToken('xyz'));
    list.set_Item(2n as I, new DataToken('日本'));
    Debug.Log(list.Count);
    for (const value of list) Debug.Log(lengthOf(value));
    Debug.Log(list.Remove(new DataToken('xyz')));
    for (const value of list) Debug.Log(lengthOf(value));
    const dict = new DataDictionary();
    const dictAlias = dict;
    for (let i = 0; i < 2; i++) {
      dictAlias.SetValue(new DataToken('a'), new DataToken(i));
      dict.SetValue(new DataToken('long'), new DataToken(i + 1));
    }
    Debug.Log(dict.Count);
    Debug.Log(dict.ContainsKey(new DataToken('a')));
    const keys = dict.GetKeys();
    for (const key of keys) Debug.Log(lengthOf(key));
    Debug.Log(dict.Remove(new DataToken('a')));
    for (const key of dict.GetKeys()) Debug.Log(lengthOf(key));
    const empty = new DataDictionary();
    for (const key of empty.GetKeys()) Debug.Log(lengthOf(key));
    Debug.Log('done');
  }
}
