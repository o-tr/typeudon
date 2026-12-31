import { DataDictionary, DataToken, TokenType } from '@ootr/typeudon/stubs/DataContainerTypes';
import type { UdonInt as I } from '@ootr/typeudon/stubs/UdonTypes';
import { Debug } from '@ootr/typeudon/stubs/UnityTypes';
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
function numberOf(token: DataToken): number { return token.TokenType === TokenType.Double ? token.Double : -1; }
function textOf(token: DataToken): string | null { return token.TokenType === TokenType.String || token.TokenType === TokenType.Null || token.TokenType === TokenType.Error ? token.String : null; }
@UdonBehaviour()
export class DictionaryClone extends TypeUdonBehaviour {
  Start() {
    const source = new DataDictionary();
    source.SetValue(new DataToken('first'), new DataToken(1));
    source.SetValue(new DataToken('hole'), new DataToken(2));
    source.SetValue(new DataToken('last'), new DataToken(3)); source.Remove(new DataToken('hole'));
    const saved = source.get_Item(new DataToken('first')); const copy = source.ShallowClone();
    copy.SetValue(new DataToken('first'), new DataToken(9)); copy.SetValue(new DataToken('extra'), new DataToken(4));
    Debug.Log(numberOf(source.get_Item(new DataToken('first')))); Debug.Log(numberOf(saved));
    Debug.Log(source.ContainsKey(new DataToken('extra'))); Debug.Log(copy.Count);
    source.Remove(new DataToken('last')); Debug.Log(copy.ContainsKey(new DataToken('last')));
    const keys = copy.GetKeys(); Debug.Log(textOf(keys.get_Item(0n as I))); Debug.Log(textOf(keys.get_Item(1n as I))); Debug.Log(textOf(keys.get_Item(2n as I)));
    const fresh = source.ShallowClone(); fresh.Remove(new DataToken('first')); Debug.Log(source.Count); Debug.Log(fresh.Count);
  }
}
