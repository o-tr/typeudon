import { Vector3 as Vector } from '@ootr/typeudon/stubs/UnityTypes';
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class VectorConstants extends TypeUdonBehaviour {
  Check(depth: number): void {
    let retained = Vector.up;
    if (depth === 0) retained = Vector.down;
    if (depth > 0) this.Check(depth - 1);
    Debug.Log(retained);
  }
  Start() {
    this.Check(1);
    const zero: Vector = Vector.zero;
    let copy = zero;
    Debug.Log(copy);
    copy = Vector.one;
    Debug.Log(copy); Debug.Log(zero);
    Debug.Log(Vector.up); Debug.Log(Vector.down);
    Debug.Log(Vector.left); Debug.Log(Vector.right);
    Debug.Log(Vector.forward); Debug.Log(Vector.back);
  }
}
