import { DataDictionary as Dictionary, DataToken as Token } from "@ootr/typeudon/stubs/DataContainerTypes";
import { Debug } from "@ootr/typeudon/stubs/UnityTypes";
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
export class DictionaryIteration extends TypeUdonBehaviour {
  Start(): void {
    const dictionary = new Dictionary();
    dictionary.SetValue(new Token("first"), new Token(3));
    dictionary.SetValue(new Token("second"), new Token(7));
    dictionary.SetValue(new Token("third"), new Token(11));
    const fallback = new Dictionary();
    let evaluations = 0;
    let sum = 0;
    let count = 0;
    const key = "outer";
    const value = 40;
    for (const [key, value] of (evaluations++ === 0 ? dictionary : fallback)) {
      const number = value.IsNumber ? value.Double : -1;
      if (number === 7) continue;
      sum = sum + number;
      count = count + 1;
    }
    Debug.Log(evaluations);
    Debug.Log(key); Debug.Log(value); Debug.Log(sum); Debug.Log(count);
    let first = 0;
    for (let [ignored, amount] of dictionary) { first = amount.IsNumber ? amount.Double : -1; break; }
    Debug.Log(first);
    const empty = new Dictionary();
    for (const [unused, token] of empty) count = count + 1;
    Debug.Log(count);
  }
}
// 1, outer, 40, 14, 2, 3, 2
