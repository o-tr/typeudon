import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Item { value = 17; }
@UdonBehaviour()
class ProvenLocalInitialization extends TypeUdonBehaviour {
  classify(idx: number, rank: bigint): string {
    let result: "middle" | "edge" | "open";
    if (idx === 1) {
      result = "middle";
    } else if (idx === 0) {
      result = rank === 7n ? "edge" : "open";
    } else {
      result = rank === 3n ? "edge" : "open";
    }
    return result;
  }
  Start(): void {
    let first: number;
    first = 9;
    Debug.Log(first);
    let object: Item;
    object = new Item();
    const alias = object;
    object.value = 23;
    Debug.Log(alias.value);
    for (let index = 0; index < 3; index += 1) {
      let perIteration: number;
      if (index === 1) { perIteration = 41; } else { perIteration = index + 5; }
      Debug.Log(perIteration);
    }
    Debug.Log(this.classify(1, 2n));
    Debug.Log(this.classify(0, 7n));
    Debug.Log(this.classify(2, 4n));
  }
}
