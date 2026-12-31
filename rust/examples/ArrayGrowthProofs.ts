import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
interface Row { n: number; }
@UdonBehaviour()
class ArrayGrowthProofs extends TypeUdonBehaviour {
  First(rows: Row[]): Row { const row = rows[0]; if (row === undefined) throw new Error("missing element"); return row; }
  Branch(flag: boolean): void {
    const rows: Row[] = [];
    const alias = rows;
    if (flag) rows.push({ n: 11 });
    else alias.push({ n: 22 }, { n: 33 });
    Debug.Log(this.First(rows).n);
    Debug.Log(rows[0]?.n ?? 0);
  }
  Early(flag: boolean): void {
    const rows: Row[] = [];
    if (flag) return;
    rows.push({ n: 44 });
    Debug.Log(rows[0]?.n ?? 0);
  }
  Start() {
    let rows: Row[] = [];
    const alias = rows;
    rows.push({ n: 1 });
    alias.push({ n: 2 }, { n: 3 });
    Debug.Log(rows[2]?.n ?? 0);
    Debug.Log(this.First(alias).n);
    rows = [];
    alias.push({ n: 4 });
    rows.push({ n: 9 });
    Debug.Log(rows[0]?.n ?? 0);
    Debug.Log(alias[3]?.n ?? 0);
    Debug.Log(this.First(rows).n);
    const snapshot = [...alias];
    alias.push({ n: 5 });
    Debug.Log(snapshot[3]?.n ?? 0);
    Debug.Log(snapshot.length);
    // Capture receiver before evaluating the rebinding argument.
    let selected: Row[] = [];
    const captured = selected;
    selected.push((selected = [{ n: 6 }])[0] ?? { n: 0 });
    Debug.Log(captured[0]?.n ?? 0);
    Debug.Log(selected[0]?.n ?? 0);
    const numbers: number[] = [];
    const same = numbers;
    numbers.push(10);
    same.push(20);
    Debug.Log((numbers[1] ?? 0) + 1);
    let mutable = [1];
    mutable[0] = 2;
    Debug.Log(mutable[0]++);
    Debug.Log(mutable[0]);
    const sparse = new Array<number>(2);
    const holes = sparse.slice();
    holes.push(3);
    Debug.Log(holes[0] === undefined);
    Debug.Log((holes[0] ?? NaN) + 1);
    this.Branch(true);
    this.Branch(false);
    this.Early(true);
    this.Early(false);
  }
}
