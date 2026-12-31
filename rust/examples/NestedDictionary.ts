import { DataDictionary, DataToken, TokenType } from '@ootr/typeudon/stubs/DataContainerTypes';
import { Debug } from '@ootr/typeudon/stubs/UnityTypes';
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
function dictionaryOf(token: DataToken): DataDictionary | null { return token.TokenType === TokenType.DataDictionary || token.TokenType === TokenType.Null ? token.DataDictionary : null; }
function numberOf(token: DataToken): number { return token.TokenType === TokenType.Double ? token.Double : -1; }
function countOf(token: DataToken): number { const dictionary = dictionaryOf(token); return dictionary === null ? -1 : Number(dictionary.Count); }
@UdonBehaviour()
export class NestedDictionary extends TypeUdonBehaviour {
  Start() {
    const inner = new DataDictionary(); inner.SetValue(new DataToken('value'), new DataToken(1));
    let wrapper = new DataToken(inner); const saved = wrapper;
    wrapper = new DataToken(new DataDictionary());
    const extracted = dictionaryOf(saved); if (extracted === null) return; extracted.SetValue(new DataToken('value'), new DataToken(7));
    Debug.Log(numberOf(inner.get_Item(new DataToken('value')))); Debug.Log(countOf(wrapper));
    const outer = new DataDictionary(); outer.SetValue(new DataToken('nested'), saved);
    const clone = outer.ShallowClone();
    const nested = dictionaryOf(clone.get_Item(new DataToken('nested'))); if (nested !== null) nested.SetValue(new DataToken('second'), new DataToken(9));
    Debug.Log(inner.Count); Debug.Log(countOf(outer.get_Item(new DataToken('nested'))));
    clone.SetValue(new DataToken('nested'), new DataToken(new DataDictionary()));
    Debug.Log(countOf(clone.get_Item(new DataToken('nested'))));
    Debug.Log(countOf(outer.get_Item(new DataToken('nested'))));
    inner.Remove(new DataToken('value')); Debug.Log(extracted.Count);
  }
}
