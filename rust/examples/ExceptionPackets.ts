import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Worker {
  Fail(kind: number): number {
    if (kind === 0) throw new Error("error");
    if (kind === 1) throw "text";
    if (kind === 2) throw null;
    if (kind === 3) throw undefined;
    if (kind === 4) throw 42;
    return 7;
  }
  Rethrow(): number {
    try { return this.Fail(0); }
    catch (original) {
      try { this.Fail(1); } catch (other) { Debug.Log(other instanceof Error); }
      throw original;
    }
  }
  Preserve(): number {
    try { return this.Fail(0); }
    finally { try { this.Fail(1); } catch (inner) { Debug.Log(inner instanceof Error); } }
  }
  Override(): number {
    try { return this.Fail(0); } finally { throw "replacement"; }
  }
  Suppress(): number { try { return this.Fail(0); } finally { return 8; } }
  Nullable(value: Error | null | undefined): number { throw value; }
  Mark(value: number): number { Debug.Log(value); return value; }
  Pair(a: number, b: number): number { return a + b; }
}
@UdonBehaviour()
class ExceptionPackets extends TypeUdonBehaviour {
  Start(): void {
    const worker = new Worker();
    for (let kind = 0; kind < 5; kind++) {
      try { worker.Fail(kind); } catch (caught) { Debug.Log(caught instanceof Error); }
    }
    try { worker.Rethrow(); } catch (caught) { Debug.Log(caught instanceof Error); }
    try { worker.Preserve(); } catch (caught) { Debug.Log(caught instanceof Error); }
    try { worker.Override(); } catch (caught) { Debug.Log(caught instanceof Error); }
    Debug.Log(worker.Suppress());
    try { Debug.Log(worker.Fail(5)); } catch (unexpected) { Debug.Log("unexpected normal-call failure"); }
    try { worker.Pair(worker.Fail(0), worker.Mark(99)); }
    catch (caught) { Debug.Log(caught instanceof Error); }
    try { throw worker.Mark(10); } catch (caught) { Debug.Log(caught instanceof Error); }
    let nullable: Error | null | undefined = new Error("first");
    try { worker.Nullable(nullable); } catch (caught) { Debug.Log(caught instanceof Error); }
    nullable = null;
    try { worker.Nullable(nullable); } catch (caught) { Debug.Log(caught instanceof Error); }
    nullable = undefined;
    try { worker.Nullable(nullable); } catch (caught) { Debug.Log(caught instanceof Error); }
    nullable = new Error("last");
    try { worker.Nullable(nullable); } catch (caught) { Debug.Log(caught instanceof Error); }
    try {
      try { worker.Fail(0); }
      catch (same) {
        try { worker.Fail(1); } catch (same) { Debug.Log(same instanceof Error); }
        throw same;
      }
    } catch (same) { Debug.Log(same instanceof Error); }
  }
}
// true,false,false,false,false,false,true,false,true,false,8,7,true,10,false,
// true,false,false,true,false,true
