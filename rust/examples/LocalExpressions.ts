import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class LocalExpressions extends TypeUdonBehaviour {
  Start() {
    let flag = true;
    Debug.Log(flag ? this.Mark("selected true", 10) : this.Mark("wrong false", 20));
    flag = false;
    Debug.Log(flag ? this.Mark("wrong true", 10) : this.Mark("selected false", 20));
    let x = 3;
    Debug.Log(x += (x = 2));
    Debug.Log(x);
    x = 3; Debug.Log(x -= (x = 2));
    x = 3; Debug.Log(x *= (x = 2));
    x = 3; Debug.Log(x /= (x = 2));
    x = 3; Debug.Log(x %= (x = 2));
    let text = "old";
    Debug.Log(text += (text = "new"));
    Debug.Log(text);
    x = 3; Debug.Log(this.Pair(x++, x = 7)); Debug.Log(x);
    x = 3; Debug.Log(this.Pair(++x, x = 7)); Debug.Log(x);
    x = 3; Debug.Log(this.Pair(x--, x = 7)); Debug.Log(x);
    x = 3; Debug.Log(this.Pair(--x, x = 7)); Debug.Log(x);
    let y = 0;
    Debug.Log(x = y = 4);
    Debug.Log(x); Debug.Log(y);
    Debug.Log(true ? "yes" : "wrong");
    Debug.Log(false ? true : false);
  }
  Mark(label: string, value: number): number { Debug.Log(label); return value; }
  Pair(left: number, right: number): number { return left * 10 + right; }
}
