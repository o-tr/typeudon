import { DataDictionary, DataToken, TokenType } from '@ootr/typeudon/stubs/DataContainerTypes';
import type { UdonInt } from '@ootr/typeudon/stubs/UdonTypes';
import { Debug } from '@ootr/typeudon/stubs/UnityTypes';
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
function textOf(token: DataToken): string | null { return token.TokenType === TokenType.String || token.TokenType === TokenType.Null || token.TokenType === TokenType.Error ? token.String : null; }
@UdonBehaviour()
export class TokenString extends TypeUdonBehaviour {
  Start() {
    const token = new DataToken('日本語'); Debug.Log(textOf(token));
    const empty = new DataToken(''); Debug.Log(textOf(empty) ?? 'wrong');
    const dict = new DataDictionary(); const missing = dict.get_Item(new DataToken('missing'));
    Debug.Log(textOf(missing)); Debug.Log(textOf(missing) ?? 'fallback');
    this.Integer(7n as UdonInt); this.Integer(null);
    this.Number(null); this.Number(undefined); this.Number(0); this.Number(7);
    this.Text(null); this.Text(undefined); this.Text(''); this.Text('present');
    Debug.Log(null); Debug.Log(undefined); Debug.Log(this.Mark());
    let value: boolean | null | undefined = null; Debug.Log(value); value = false; Debug.Log(value); value = undefined; Debug.Log(value);
  }
  Integer(value: UdonInt | null) { Debug.Log(value); }
  Number(value: number | null | undefined) { Debug.Log(value); }
  Text(value: string | null | undefined) { Debug.Log(value); }
  Mark(): string | null { Debug.Log('effect'); return null; }
}
