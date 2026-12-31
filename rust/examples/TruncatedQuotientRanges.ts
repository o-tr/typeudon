import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
interface Item { value: number; }
@UdonBehaviour()
class TruncatedQuotientRanges extends TypeUdonBehaviour {
  Start(): void {
    const items: Item[] = [{value:11}, {value:22}, {value:33}];
    for (let n=0; n<9; n+=1) {
      Debug.Log(items[(n / 3) | 0]?.value ?? 0);
      Debug.Log(items[2 + (0 | (n / -3))]?.value ?? 0);
    }
  }
}
