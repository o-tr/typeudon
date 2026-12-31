import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class CountdownArrayBounds extends TypeUdonBehaviour {
  Compare(a: number, b: number): number { return a - b; }
  Sort(): number {
    const values = [4, 1, 3, 2];
    for (let i = 1; i < values.length; i++) {
      const current = values[i] ?? 0;
      let j = i - 1;
      while (j >= 0 && this.Compare(values[j] ?? 0, current) > 0) {
        values[j + 1] = values[j] ?? 0;
        j--;
      }
      values[j + 1] = current;
    }
    Debug.Log(values[0]); Debug.Log(values[1]); Debug.Log(values[2]);
    return values[3] ?? 0;
  }
  Start() {
    Debug.Log(this.Sort());
    const a = [1, 2, 3, 4, 5];
    let j = 4;
    while (j >= 0) { a[j] = j * 10; j--; }
    a[j + 1] = 9;
    Debug.Log(a.length); Debug.Log(a[0]); Debug.Log(a[4]);
    const b = [1, 2, 3, 4];
    let k = 3;
    while (k >= 0) {
      b[k] = 8;
      if (k === 2) { k--; continue; }
      if (k === 1) break;
      k--;
    }
    Debug.Log(k); Debug.Log(b[1]); Debug.Log(b[2]); Debug.Log(b[3]);
    const c = [1, 2, 3];
    let n = 2;
    while (n >= 0) { c[n] = 0; n -= 2; }
    Debug.Log(n); Debug.Log(c[0]); Debug.Log(c[1]); Debug.Log(c[2]);
    const d = [1, 2, 3];
    let m = -1;
    while (m >= 0) { m--; }
    d[m + 1] = 7;
    Debug.Log(d[0]);
    const out: number[] = new Array(a.length + 1);
    Debug.Log(out.length);
  }
}
