import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class LocalExceptions extends TypeUdonBehaviour {
  Payload(): string {
    Debug.Log("payload evaluated");
    return "local";
  }

  Nullable(): string | null {
    return null;
  }

  ReturnEarly(): string {
    try {
      return "returned";
    } catch {
      Debug.Log("wrong return catch");
    }
    return "fallback";
  }

  Guard(value: string | null): void {
    try {
      throw "guard";
    } catch {
      if (value !== null) Debug.Log(value.length);
      else Debug.Log("absent");
    }
  }

  Start(): void {
    let state = "before";
    try {
      state = "changed";
      throw this.Payload();
      Debug.Log("wrong after throw");
    } catch (_ignored) {
      Debug.Log(state);
    }
    Debug.Log("after catch");

    try {
      try {
        throw "inner";
      } catch {
        Debug.Log("inner catch");
        throw "outer";
      }
      Debug.Log("wrong after rethrow");
    } catch {
      Debug.Log("outer catch");
    }

    for (let i = 0; i < 3; i++) {
      try {
        if (i === 0) continue;
        if (i === 1) break;
        Debug.Log("wrong loop continuation");
      } catch {
        Debug.Log("wrong loop catch");
      }
    }
    Debug.Log("after loop");
    Debug.Log(this.ReturnEarly());
    this.Guard("abc");
    this.Guard(null);

    try {
      const value = this.Nullable();
      Debug.Log(value === null ? "null-ok" : value);
    } catch {
      Debug.Log("wrong nullable catch");
    }
    const error = "outer binding";
    try {
      throw 0;
    } catch (error) {
      {
        const error = "inner binding";
        Debug.Log(error);
      }
    }
    Debug.Log(error);

    try {
      Debug.Log("normal completion");
    } catch (_unused) {
      Debug.Log("wrong normal catch");
    }
  }
}
