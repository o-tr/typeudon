import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
interface View { rows: ReadonlyArray<readonly number[]>; }
class Box {
  constructor(public items: readonly number[]) {}
}
@UdonBehaviour()
class ReadonlyArrays extends TypeUdonBehaviour {
  private Show(values: readonly (number | undefined)[]): void {
    Debug.Log(values.length);
    for (const value of values) Debug.Log(value ?? -1);
    const copied = values.slice(1);
    copied.push(13);
    Debug.Log(copied === values);
    for (const value of copied.concat([17])) Debug.Log(value ?? -1);
  }
  Echo(values: ReadonlyArray<number>): readonly number[] { return values; }
  Start(): void {
    const records: ReadonlyArray<{ name: string }> = [{ name: "first" }, { name: "second" }];
    for (const { name } of records) Debug.Log(name);
    const mutable = [2, 3];
    const view: readonly number[] = mutable;
    Debug.Log(this.Echo(view) === mutable);
    mutable.push(5);
    this.Show(view);
    const box = new Box(view);
    this.Show(box.items);
    const record: View = { rows: [mutable, []] };
    for (const row of record.rows) this.Show(row);
    const sparse: readonly (number | undefined)[] = new Array<number | undefined>(2);
    this.Show(sparse);
    const spread = [...view];
    spread.push(7);
    Debug.Log(view.length);
    Debug.Log(spread.length);
  }
}
