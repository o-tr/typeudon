import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class Loops extends TypeUdonBehaviour {
  Start() {
    let i = 0;
    while (i < 3) {
      Debug.Log(i);
      i = i + 1;
    }
    do {
      Debug.Log("do once");
    } while (false);
    let index = 99;
    for (let index = 0; index < 5; index = index + 1) {
      if (index === 1) continue;
      if (index === 4) break;
      Debug.Log(index);
    }
    Debug.Log(index);
    this.Helper();
    Debug.Log("resumed");
  }

  Helper() {
    let i = 0;
    while (true) {
      i = i + 1;
      if (i < 2) continue;
      Debug.Log("helper return");
      return;
    }
  }
}
