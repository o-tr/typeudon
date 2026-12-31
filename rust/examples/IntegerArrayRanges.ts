import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class IntegerArrayRanges extends TypeUdonBehaviour {
  Start() {
    const grown: number[] = new Array(2);
    let place = 0;
    for (let cursor = 0; cursor < 3; cursor += 1) {
      grown[place] = cursor;
      place += 1;
    }
    Debug.Log(grown.length);
    Debug.Log(grown[0]); Debug.Log(grown[1]); Debug.Log(grown[2]);
    const alias = grown;
    for (let i = 0; i < 4; i++) {
      alias[i * 2] = i + 10;
    }
    Debug.Log(grown.length); Debug.Log(grown[3]); Debug.Log(grown[6]);
    for (let i = 0; i < 4; i++) {
      const sparse: number[] = new Array(i + 2);
      sparse[i] = i;
      Debug.Log(sparse.length); Debug.Log(sparse[i]); Debug.Log(sparse[i+1]);
    }
    const items = [3, 5, 7];
    const shorter: number[] = new Array(items.length - 1);
    shorter[0] = 20; shorter[1] = 30;
    Debug.Log(shorter.length); Debug.Log(shorter[0]); Debug.Log(shorter[1]);
    const reverse: number[] = new Array(1);
    let target = 5;
    for (let i = 0; i < 3; i++) {
      if (i === 1) continue;
      reverse[target] = i;
      target -= 1;
    }
    Debug.Log(reverse.length); Debug.Log(reverse[4]); Debug.Log(reverse[5]);
    const singleton = [1];
    let knownIndex = 0;
    singleton[knownIndex] = 2;
    Debug.Log(singleton[0]);
    const bounded = [1, 2, 3];
    for (let i = 0; i < 3; i++) bounded[i] = (bounded[i] ?? 0) + 10;
    Debug.Log(bounded[0]); Debug.Log(bounded[2]);
  }
}
