import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class ScalarArrayGap extends TypeUdonBehaviour {
  private put(items: number[], key: number, value: number): void {
    items.pop();
    const i = key | 0;
    items[i] = value;
  }
  private report(items: number[]): void {
    Debug.Log(items.length);
    Debug.Log(items[3] === undefined ? 1 : 0);
    Debug.Log(items[0] ?? -1);
  }
  private putText(items: string[], key: number): string[] {
    items[key] = "z";
    return items;
  }
  Start(): void {
    const pieces = this.putText("a,b".split(","), 5);
    Debug.Log(pieces.length);
    Debug.Log(pieces[3] === undefined ? 1 : 0);
    Debug.Log(pieces[5] ?? "none");

    const a: number[] = [1, 2, 3];
    for (let i = a.length - 1; i >= 0; i--) {
      a.pop();
      a[i + 2] = 1;
    }
    this.report(a);
    const b: number[] = [4, 5, 6];
    this.put(b, 6, 9);
    this.report(b);
    const c: number[] = [3, 1, 2, 5, 4];
    c.shift();
    for (let i = 1; i < c.length; i++) {
      let j = i - 1;
      while (j >= 0) {
        c.pop();
        c[j + 1] = c[j] ?? 0;
        j--;
      }
    }
    this.report(c);
  }
}
