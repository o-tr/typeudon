import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class NestedNullableArrayFields extends TypeUdonBehaviour {
  private g: (number | null)[][] = [[1, null], [null]];
  Start(): void {
    Debug.Log((this.g[0] ?? [])[1] === null);
    Debug.Log((this.g[0] ?? [])[0]);
    Debug.Log(this.g.length);
  }
}
