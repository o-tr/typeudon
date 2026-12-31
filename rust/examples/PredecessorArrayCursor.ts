import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Entry {
  constructor(public value: number) {}
}
@UdonBehaviour()
class PredecessorArrayCursor extends TypeUdonBehaviour {
  Arrange(values: Entry[]): Entry[] {
    const result = [...values];
    for (let outer = 1; outer < result.length; outer += 1) {
      const item = result[outer];
      if (item === undefined) continue;
      let cursor = outer - 1;
      while (cursor >= 0 && (result[cursor] ?? item).value > item.value) {
        result[cursor + 1] = result[cursor] ?? item;
        cursor--;
      }
      result[cursor + 1] = item;
    }
    return result;
  }
  Start(): void {
    const values = this.Arrange([new Entry(17), new Entry(4), new Entry(17), new Entry(9)]);
    for (const item of values) Debug.Log(item.value);
    const reversed = this.Arrange([new Entry(8), new Entry(5), new Entry(2)]);
    for (const item of reversed) Debug.Log(item.value);
  }
}
