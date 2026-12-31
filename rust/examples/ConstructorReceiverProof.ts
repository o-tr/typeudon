import { Debug } from "@ootr/typeudon/stubs/UnityTypes";
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";

class ValidatedBatch {
  constructor(
    public readonly kind: "pair" | "complete",
    public readonly values: readonly number[],
    public readonly open: boolean = true,
    public readonly mode?: "closed" | "exposed",
  ) { this.validate(); }
  private validate(): void {
    if (this.values.length < 2) throw new Error("short batch");
    if (this.kind === "complete" && this.mode === undefined) throw new Error("missing mode");
    if (this.kind === "complete" && this.mode !== undefined) {
      if (this.mode === "closed" && this.open !== false) throw new Error("closed mismatch");
      if (this.mode === "exposed" && this.open !== true) throw new Error("exposed mismatch");
    }
  }
}
@UdonBehaviour()
export class ConstructorReceiverProof extends TypeUdonBehaviour {
  Start(): void {
    const first = new ValidatedBatch("pair", [1, 2]);
    const second = new ValidatedBatch("complete", [3, 4, 5], false, "closed");
    const third = new ValidatedBatch("complete", [6, 7, 8, 9], true, "exposed");
    Debug.Log(first.kind);
    Debug.Log(first.values.length);
    Debug.Log(second.open);
    Debug.Log(second.mode);
    Debug.Log(third.open);
    Debug.Log(third.values.length);
  }
}
