import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Container {
  private items: number[];
  count = 0;
  constructor(items: number[]) { this.items = items; }
  get values(): number[] { this.count += 1; return this.items; }
  get next(): number { this.count += 1; return this.count; }
  replace(items: number[]): void { this.items = items; }
}
class Fresh {
  items: number[] = [4];
  constructor() {}
}
@UdonBehaviour()
class GetterArrayFields extends TypeUdonBehaviour {
  get status(): string { return "ok"; }
  Start(): void {
    const source = [1, 2];
    const container = new Container(source);
    const alias = container.values;
    Debug.Log(container.count);
    container.values.push(3);
    Debug.Log(source.length);
    Debug.Log(alias[2]);
    container.replace([9]);
    Debug.Log(alias.length);
    Debug.Log(container.values[0]);
    Debug.Log(container.next + container.next);
    Debug.Log(container.count);
    let total = 0;
    for (const value of container.values) total += value ?? 0;
    Debug.Log(total);
    const copy = [...container.values];
    Debug.Log(copy[0]);
    container.values.pop();
    Debug.Log(container.values.length);
    Debug.Log(alias.length);
    if (false) Debug.Log(container.next);
    Debug.Log(container.count);
    Debug.Log(this.status);
    const first = new Fresh();
    const second = new Fresh();
    first.items.push(5);
    Debug.Log(first.items.length);
    Debug.Log(second.items.length);
    Debug.Log(second.items[0]);
  }
}
