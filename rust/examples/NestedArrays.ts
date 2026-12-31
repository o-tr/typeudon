import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
interface Cell { value: number; }
class Piece {
  value: number;
  constructor(value: number) { this.value = value; }
  Read(): number { return this.value; }
}
class Holder { value = [[1]]; constructor() {} }
@UdonBehaviour()
class NestedArrays extends TypeUdonBehaviour {
  private Echo(rows: number[][]): number[][] { return rows; }
  Start(): void {
    const instance = new Holder();
    for (const row of instance.value) {
      for (const value of row) Debug.Log(value ?? -1);
    }
    const rows: number[][] = [[1, 2], [], [3]];
    Debug.Log(this.Echo(rows) === rows);
    Debug.Log(rows[0] !== rows[2]);
    const alias = rows[0] ?? [];
    alias.push(8);
    Debug.Log((rows[0] ?? []).length);
    rows.push(alias);
    Debug.Log(rows.length);
    const copied = [...rows];
    Debug.Log(copied !== rows);
    for (const row of copied) {
      Debug.Log(row === alias);
      for (const value of row) Debug.Log(value ?? -1);
    }
    const deep: number[][][] = [rows];
    for (const plane of deep) {
      for (const row of plane) Debug.Log(row.length);
    }
    const cells: Cell[][] = [[{ value: 11 }], [{ value: 13 }]];
    for (const row of cells) {
      for (const cell of row) { cell.value++; Debug.Log(cell.value); }
    }
    const pieces: Piece[][] = [[new Piece(17)]];
    for (const row of pieces) {
      for (const piece of row) Debug.Log(piece.Read());
    }
    const holder = { rows };
    Debug.Log(holder.rows === rows);
    const sparse = new Array<number | undefined>(3);
    sparse[1] = 19;
    const nested = [sparse];
    for (const row of nested) {
      for (const value of row) Debug.Log(value ?? -1);
    }
  }
}
