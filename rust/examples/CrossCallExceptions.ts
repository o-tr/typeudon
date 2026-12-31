import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class CrossCallExceptions extends TypeUdonBehaviour {
  Payload(): string { Debug.Log("throw operand"); return "failure"; }
  Fail(fail: boolean): number {
    if (fail) throw new Error(this.Payload());
    return 7;
  }
  Mark(): number { Debug.Log("wrong later operand"); return 9; }
  Pair(first: number, second: number): number { Debug.Log("wrong entered Pair"); return first + second; }
  Middle(): number { return this.Fail(true); }
  Cleanup(): number {
    try { return this.Middle(); }
    finally { Debug.Log("callee cleanup"); }
  }
  Suppress(): number {
    try { return this.Fail(true); }
    finally { return 42; }
  }
  Normal(): number { return 7; }
  Snapshot(): number {
    try { return 17; }
    finally { Debug.Log(this.Normal()); }
  }
  Override(): number {
    try { return 3; }
    finally { throw new Error("replace return"); }
  }
  Start(): void {
    let value = 11;
    try { value = this.Fail(true); }
    catch { Debug.Log(value); }
    try { this.Pair(this.Fail(true), this.Mark()); }
    catch { Debug.Log("later argument skipped"); }
    try { Debug.Log(this.Fail(true) + this.Mark()); }
    catch { Debug.Log("later binary operand skipped"); }
    try { Debug.Log(this.Fail(false)); }
    catch { Debug.Log("wrong normal failure"); }
    try {
      try { Debug.Log(this.Cleanup()); }
      finally { Debug.Log("caller cleanup"); }
    } catch { Debug.Log("cleanup caught"); }
    Debug.Log(this.Suppress());
    try { Debug.Log(this.Suppress()); }
    catch { Debug.Log("wrong suppressed throw"); }
    try { Debug.Log(this.Override()); }
    catch { Debug.Log("return overridden"); }
    try { Debug.Log(this.Fail(false)); }
    catch { Debug.Log("wrong normal failure"); }
    Debug.Log(this.Snapshot());
    Debug.Log("done");
  }
}
