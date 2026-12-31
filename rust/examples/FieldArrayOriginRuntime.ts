import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class FieldArrayOriginRuntime extends TypeUdonBehaviour {
  items: number[] = [];
  Store(values: number[]): void { this.items = values; }
  Start(): void {
    const holes = new Array<number>(1);
    this.Store(holes);
    Debug.Log(this.items[0] ?? -1);
    const values = [2];
    this.Store(values);
    this.items[2] = 7;
    Debug.Log(values.length);
    Debug.Log(values[1] ?? -1);
    Debug.Log(values[2] ?? -1);
    Debug.Log(holes.length);
    this.Store(new Array<number>(2));
    Debug.Log(this.items[0] ?? -1);
    Debug.Log(this.items.length);
    Debug.Log(values[2] ?? -1);
  }
}
