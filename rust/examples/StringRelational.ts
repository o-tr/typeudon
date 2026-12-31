import { Debug } from "@ootr/typeudon/stubs/UnityTypes";
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";

function observe(label: string, value: string[]): string[] {
  Debug.Log(label);
  return value;
}
function compare(left: string[], right: string[]): void {
  const a = left[0];
  const b = right[0];
  Debug.Log(a !== undefined && b !== undefined && a < b);
  Debug.Log(a !== undefined && b !== undefined && a <= b);
  Debug.Log(a !== undefined && b !== undefined && a > b);
  Debug.Log(a !== undefined && b !== undefined && a >= b);
}
@UdonBehaviour()
export class StringRelational extends TypeUdonBehaviour {
  Start(): void {
    compare(["a"], ["b"]);
    compare(["a"], ["a"]);
    compare(["ab"], ["a"]);
    compare([""], ["a"]);
    compare(["😀"], ["\uE000"]);
    compare([], ["a"]);
    compare(["a"], []);
    compare([], []);
    const first = observe("left", [])[0];
    const second = observe("right", ["x"])[0];
    Debug.Log(first !== undefined && second !== undefined && first < second);
    const third = observe("left-present", ["z"])[0];
    const fourth = observe("right-absent", [])[0];
    Debug.Log(third !== undefined && fourth !== undefined && third > fourth);
  }
}
