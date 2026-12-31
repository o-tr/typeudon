import { Debug } from "@ootr/typeudon/stubs/UnityTypes";
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";

class Choice {
  readonly values: number[];
  readonly selected: number;
  constructor(values: readonly number[], first: boolean) {
    this.values = first ? [...values] : Choice.copy(values);
    this.selected = first ? Choice.mark(11) : Choice.mark(29);
  }
  static copy(values: readonly number[]): number[] {
    Debug.Log("copy");
    return [...values];
  }
  static mark(value: number): number {
    Debug.Log(value);
    return value;
  }
}
@UdonBehaviour()
export class ConstructorConditionals extends TypeUdonBehaviour {
  Start(): void {
    const left = new Choice([1, 2], true);
    const right = new Choice([3, 4, 5], false);
    Debug.Log(left.values.length);
    Debug.Log(left.selected);
    Debug.Log(right.values.length);
    Debug.Log(right.selected);
  }
}
