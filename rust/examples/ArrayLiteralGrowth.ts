import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class ArrayLiteralGrowth extends TypeUdonBehaviour {
  Inspect(values: number[]): void {
    Debug.Log(values.length); Debug.Log(values[3]);
  }
  Start() {
    for (let index = 0; index < 6; index++) {
      const values: number[] = [];
      values.push(10, 20);
      const alias = values;
      this.Inspect(values);
      alias[index] = index * 10;
      this.Inspect(values);
      Debug.Log(values[index]); Debug.Log(values[0]); Debug.Log(values[1]);
    }
    const first: number[] = [];
    const second: number[] = [];
    first.push(11); second.push(22);
    for (let i = 0; i < 2; i++) {
      const selected = i === 0 ? first : second;
      selected[i + 2] = i + 30;
    }
    Debug.Log(first.length); Debug.Log(first[0]); Debug.Log(first[1]); Debug.Log(first[2]);
    Debug.Log(second.length); Debug.Log(second[0]); Debug.Log(second[1]); Debug.Log(second[3]);
    let original: number[] = [];
    let alias = original;
    original = alias;
    alias[2] = (alias[2] ?? NaN) + 1;
    Debug.Log(original.length); Debug.Log(original[1]); Debug.Log(original[2]);
    let index = 0;
    alias[index] = (index = 3);
    Debug.Log(original.length); Debug.Log(original[0]); Debug.Log(index);
    const after = first.concat(second);
    for (const value of after) Debug.Log(value);
  }
}
