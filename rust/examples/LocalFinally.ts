import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class LocalFinally extends TypeUdonBehaviour {
  Snapshot(): string {
    let value = "before";
    try { return value; }
    finally { value = "after"; Debug.Log(value); }
  }
  Override(): string {
    try { return "old"; }
    finally { return "replacement"; }
  }
  Cancelled(): string {
    try { return "outer"; }
    finally {
      while (true) {
        try { return "inner"; }
        finally { break; }
      }
    }
    return "fallback";
  }
  CancelledContinue(): string {
    try { return "original"; }
    finally {
      let i = 0;
      while (i < 2) {
        i = i + 1;
        try { return "discard"; }
        finally { continue; }
      }
    }
    return "fallback";
  }
  Start(): void {
    Debug.Log(this.Snapshot());
    Debug.Log(this.Override());
    Debug.Log(this.Cancelled());
    Debug.Log(this.CancelledContinue());
    let i = 0;
    while (i < 3) {
      i = i + 1;
      try {
        if (i === 1) continue;
        break;
      } finally { Debug.Log(i); }
    }
    Debug.Log("after loop");
    let branch = 0;
    while (branch < 2) {
      branch = branch + 1;
      try {
        switch (branch) {
          case 1: break;
          default: Debug.Log("two");
        }
        Debug.Log("after switch");
      } finally { Debug.Log("switch cleanup"); }
    }
    try {
      throw "caught";
    } catch {
      Debug.Log("catch first");
    } finally {
      Debug.Log("finally second");
    }
    try {
      try {
        try { throw "nested"; }
        finally { Debug.Log("inner cleanup"); }
      } finally { Debug.Log("outer cleanup"); }
    } catch { Debug.Log("after cleanups"); }
    try {
      try { return; }
      finally { throw "replace pending return"; }
    } catch { Debug.Log("replacement caught"); }
    Debug.Log("after replacement");
    let state = "before";
    try { state = "changed"; }
    finally { Debug.Log(state); }
  }
}
