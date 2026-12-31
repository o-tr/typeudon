import type { Type as RuntimeType } from "@ootr/typeudon/stubs/SystemTypes";
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
interface EmptyContract {}
type Alias = EmptyContract;
@UdonBehaviour()
class EmptyStructuralConst extends TypeUdonBehaviour {
  calls = 0;
  next(): number { this.calls += 1; Debug.Log("effect"); return 42; }
  describe(value: number | null | undefined): void { Debug.Log(typeof value); }
  describeText(value: string | undefined): void { Debug.Log(typeof value); }
  describeFlag(value: boolean | null): void { Debug.Log(typeof value); }
  Start(): void {
    const kind: RuntimeType = typeof this.next();
    const other: Alias = typeof 1;
    Debug.Log(kind === other);
    const text: EmptyContract = "text";
    const count: EmptyContract = 7;
    const flag: Alias = true;
    Debug.Log(text);
    Debug.Log(count);
    Debug.Log(flag);
    Debug.Log(this.calls);
    Debug.Log(typeof null);
    Debug.Log(typeof undefined);
    Debug.Log(typeof false);
    Debug.Log(typeof "hello");
    this.describe(0);
    this.describe(null);
    this.describe(undefined);
    this.describe(3);
    this.describeText(undefined);
    this.describeText("");
    this.describeFlag(null);
    this.describeFlag(false);
    Debug.Log(typeof (this.calls = this.calls + 1));
    Debug.Log(this.calls);
  }
}
