import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class ForOf extends TypeUdonBehaviour {
  Start() {
    let values = [1, 2, 3];
    for (const value of values) { Debug.Log(value); values = [9]; }
    Debug.Log(values[0] ?? 0);
    let outer = 20;
    for (let outer of [3, 4]) { outer += 10; Debug.Log(outer); }
    Debug.Log(outer);
    const empty: number[] = []; for (const item of empty) Debug.Log('wrong');
    for (const text of ['', '日本語']) Debug.Log(text);
    for (const flag of [false, true]) Debug.Log(flag);
    for (const n of [this.Mark(1), this.Mark(2)]) Debug.Log(n);
    for (const left of [1, 2]) {
      for (const right of [3, 4, 5]) { if (right === 4) continue; if (right === 5) break; Debug.Log(left + right); }
      switch (left) { case 1: continue; default: Debug.Log(this.Early()); }
      Debug.Log('after switch');
    }
  }
  Mark(n: number): number { Debug.Log('element'); return n; }
  Early(): number { for (const n of [7, 8]) return n; return 0; }
}
