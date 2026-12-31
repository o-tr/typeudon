import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class ArrayPop extends TypeUdonBehaviour {
  remove(items: number[]): number | undefined { return items.pop(); }
  Start(): void {
    const items: number[] = [10, 20];
    const alias = items;
    const first = this.remove(alias);
    const second = this.remove(items);
    Debug.Log(first);
    Debug.Log(second);
    Debug.Log(this.remove(alias));
    Debug.Log(items[0]);
    const annotated = items[0];
    Debug.Log((annotated ?? NaN) + 1);
    items.push(7);
    Debug.Log(alias[0]);
    Debug.Log(alias.length);
    const sparse = new Array<number>(3);
    sparse[1] = 4;
    Debug.Log(sparse.pop());
    Debug.Log(sparse.pop());
    sparse[3] = 8;
    Debug.Log(sparse[1]);
    Debug.Log(sparse.pop());
    const strings: string[] = ["last"];
    Debug.Log(strings.pop());
    Debug.Log(strings.pop());
    const flags: boolean[] = [false, true];
    Debug.Log(flags.pop());
    Debug.Log(flags.pop());
    Debug.Log(flags.pop());
  }
}
