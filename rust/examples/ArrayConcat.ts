import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
interface Row { value: number; }
class Box {
  constructor(public value: number) {}
}
@UdonBehaviour()
class ArrayConcat extends TypeUdonBehaviour {
  trace = 0;
  Make(value: number): number[] {
    this.trace = this.trace * 10 + value;
    return [value];
  }
  Append(values: number[]): number[] {
    values.push(2);
    return [3];
  }
  Start() {
    const left = [new Box(10), new Box(20)];
    const right = [new Box(30)];
    const joined = left.concat(right, new Box(40), left);
    Debug.Log(joined.length);
    Debug.Log(joined[0] === left[0]);
    Debug.Log(joined[4] === left[0]);
    const head = joined[0];
    if (head === undefined) throw new Error("missing element");
    head.value = 11;
    Debug.Log(left[0]?.value ?? 0); Debug.Log(joined[4]?.value ?? 0);
    joined[1] = new Box(50);
    Debug.Log(left[1]?.value ?? 0); Debug.Log(joined[1].value);
    Debug.Log(joined === left); Debug.Log(left.length); Debug.Log(right.length);
    const copy = left.concat();
    const emptyCopy = left.concat([]);
    Debug.Log(emptyCopy.length); Debug.Log(emptyCopy[0] === left[0]);
    Debug.Log(copy === left); Debug.Log(copy[0] === left[0]);
    const sparse: number[] = new Array(2);
    sparse[1] = 5;
    const scalar = sparse.concat([7], 8, sparse);
    Debug.Log(scalar.length);
    for (let i = 0; i < scalar.length; i++) Debug.Log(scalar[i]);
    scalar[1] = 9;
    Debug.Log(sparse[1]);
    const ordered = this.Make(1).concat(this.Make(2), this.Make(3));
    Debug.Log(this.trace); Debug.Log(ordered.length);
    Debug.Log(ordered[0]); Debug.Log(ordered[1]); Debug.Log(ordered[2]);
    const source = [1];
    const changed = source.concat(this.Append(source));
    Debug.Log(source.length); Debug.Log(changed.length);
    Debug.Log(changed[0]); Debug.Log(changed[1]); Debug.Log(changed[2]);
    const rows: Row[] = [{ value: 1 }];
    const records = rows.concat([{ value: 2 }]);
    Debug.Log(records[0] === rows[0]); Debug.Log(records[1]?.value ?? 0);
    const words = ["ab"].concat("cd", ["ef"]);
    Debug.Log(words.length); Debug.Log(words[0]); Debug.Log(words[1]); Debug.Log(words[2]);
    const exact = [9007199254740993n].concat(-9007199254740995n);
    Debug.Log(`${exact[0]}`); Debug.Log(`${exact[1]}`);
  }
}
