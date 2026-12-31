import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class IntGridGap extends TypeUdonBehaviour {
  private put(rows: number[][], r: number, x: number, v: number): void {
    const row = rows[r];
    if (row === undefined) return;
    row[x] = v;
  }
  Start(): void {
    const rows: number[][] = [];
    for (let r = 0; r < 3; r++) {
      const row: number[] = [];
      for (let c = 0; c < 3; c++) row.push(r * 3 + c);
      rows.push(row);
    }
    this.put(rows, 1, 5, 4);
    this.put(rows, 2, 3, 7);
    this.put(rows, 0, 1, 8);
    for (const row of rows) {
      Debug.Log(row.length);
      Debug.Log(row[5] === undefined ? 1 : 0);
      Debug.Log(row[1] ?? -1);
      Debug.Log(row[3] ?? -1);
    }
  }
}
