import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
interface Item { value: number; }
@UdonBehaviour()
class AppendLoopPrefix extends TypeUdonBehaviour {
  First(items: Item[]): Item { const item = items[0]; if (item === undefined) throw new Error("missing element"); return item; }
  Build(): Item[] {
    const items: Item[] = [];
    for (let cursor = 0; cursor < 2; cursor++) items.push({ value: cursor });
    for (let cursor = 0; cursor < 3; cursor++) {
      const scaled = cursor * 4;
      let adjusted = scaled + 2;
      {
        const entry: Item = { value: adjusted };
        items.push(entry);
      }
    }
    return items;
  }
  Start(): void {
    const items = this.Build();
    Debug.Log(items.length);
    Debug.Log(this.First(items).value);
    Debug.Log(items[2]?.value ?? 0);
    Debug.Log(items[4]?.value ?? 0);
  }
}
