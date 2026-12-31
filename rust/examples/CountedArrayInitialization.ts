import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class CountedArrayInitialization extends TypeUdonBehaviour {
  Fill(): number[] {
    const values: number[] = [];
    for (let index = 0; index < 4; index++) values[index] = index * 3;
    return values;
  }
  Increase(): number[] {
    const values = this.Fill();
    for (let index = 0; index < 4; index++) values[index] = (values[index] ?? 0) + 1;
    return values;
  }
  Read(values: number[]): number { return (values[2] ?? 0) + 10; }
  MissingReads(): void {
    const values: number[] = [];
    for (let i = 0; i < 3; i++) values[i] = (values[i] ?? NaN) + 1;
    Debug.Log(values[2]);
    const sparse = new Array<number>(1);
    Debug.Log((sparse[0] ?? NaN) + 1);
  }
  Start(): void {
    this.MissingReads();
    const strings: string[] = [];
    for (let i = 0; i < 2; i++) strings[i] = "ok";
    Debug.Log((strings[1] ?? "").length);
    const values = this.Increase();
    Debug.Log(this.Read(values));
    Debug.Log(values.length);
    const alias = values;
    alias[2] = 21;
    Debug.Log(this.Read(values));
    Debug.Log(this.Read(this.Increase()));
    const other: number[] = new Array<number>(5);
    const limit = 3;
    for (let i = 0; i < limit; i++) other[i] = 7;
    Debug.Log((other[2] ?? 0) + 1);
    Debug.Log(other[4] ?? -1);
  }
}
