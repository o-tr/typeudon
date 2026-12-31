import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Item { value: number; constructor(value: number) { this.value = value; } }
@UdonBehaviour()
class ArrayLoopBounds extends TypeUdonBehaviour {
  Sum(items: Item[]): number {
    let sum = 0;
    for (let i = 0; i < items.length; i++) sum += (items[i]?.value ?? 0);
    return sum;
  }
  Fill(items: number[]): void {
    for (let i = 0; i < items.length; ++i) items[i] = i + 10;
    for (let i = 0; i < items.length; i += 1) Debug.Log(items[i]);
  }
  Start(): void {
    Debug.Log(this.Sum([]));
    Debug.Log(this.Sum([new Item(2), new Item(3)]));
    this.Fill([1, 2]);
    this.Fill(new Array<number>(3));
    const sparse = new Array<number>(2);
    for (let i = 0; i < sparse.length; i++) Debug.Log(sparse[i] === undefined);
    const items = [new Item(1)];
    for (let i = 0; i < items.length; i++) {
      Debug.Log(items[i]?.value ?? 0);
      if (i < 2) items.push(new Item(i + 2));
    }
    let sum = 0;
    for (let i = 1; i < items.length; i++) {
      for (let j = 0; j < items.length; j++) sum += (items[i]?.value ?? 0) * (items[j]?.value ?? 0);
    }
    Debug.Log(sum);
    for (let i = 0; i < items.length; i++) {
      if (i === 0) continue;
      Debug.Log(items[i]?.value ?? 0);
      break;
    }
  }
}
