import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class NestedNullableArrayReads extends TypeUdonBehaviour {
  private g: (number | null)[][] = [[1, 2], [3]];
  private h: (number | null)[][] = [[1, null], [null]];
  Start(): void {
    Debug.Log((this.g[0] ?? [])[1]);
    Debug.Log((this.g[1] ?? [])[0]);
    Debug.Log((this.h[0] ?? [])[1] === null);
    Debug.Log((this.h[1] ?? [])[0] === null);
    const n: (number | null)[][] = [[1, null], [3]];
    Debug.Log((n[0] ?? []).reduce((p, c) => (p === null ? c : p)) === 1);
    Debug.Log((n[1] ?? []).reduce((p, c) => (p === null ? c : p)));
  }
}
