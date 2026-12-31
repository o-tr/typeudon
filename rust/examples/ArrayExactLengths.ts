import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class ArrayExactLengths extends TypeUdonBehaviour {
  Start() {
    const items = [3, 5, 7];
    const shifted: number[] = new Array(items.length + 1);
    shifted[0] = 4;
    for (let index = 0; index < items.length; index++) shifted[index + 1] = items[index] ?? 0;
    for (const value of shifted) Debug.Log(value);
    const counted: number[] = new Array(items.length + 2);
    counted[0] = 8; counted[1] = 9;
    let place = 2;
    for (let cursor = 0; cursor < items.length; cursor++) {
      counted[place] = items[cursor] ?? 0;
      place++;
    }
    Debug.Log(counted.length);
    for (const value of counted) Debug.Log(value);
    const none: number[] = [];
    const lone: number[] = new Array(none.length + 1);
    lone[0] = 6;
    for (let index = 0; index < none.length; index++) lone[index + 1] = none[index] ?? 0;
    Debug.Log(lone.length); Debug.Log(lone[0]);
  }
}
