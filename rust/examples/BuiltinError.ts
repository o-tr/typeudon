import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class BuiltinError extends TypeUdonBehaviour {
  cached: Error | null = null;

  Remember(value: Error | null): void {
    this.cached = value;
  }

  Cached(): string {
    const value = this.cached;
    return value === null ? "empty cache" : value.message;
  }

  Make(message: string | undefined): Error {
    return new Error(message);
  }

  Echo(value: Error): Error {
    return value;
  }

  Maybe(present: boolean): Error | null {
    if (present) return new Error("nullable");
    return null;
  }

  Read(value: Error | null): string {
    return value === null ? "missing" : value.message;
  }

  Message(): string {
    Debug.Log("constructor argument");
    return "thrown";
  }

  Start(): void {
    const first = this.Make("detail");
    const same = this.Echo(first);
    const other = this.Make("detail");
    Debug.Log(this.Cached());
    this.Remember(first);
    Debug.Log(this.Cached());
    this.Remember(null);
    Debug.Log(this.Cached());
    Debug.Log(first.name);
    Debug.Log(first.message);
    Debug.Log(first === same);
    Debug.Log(first === other);
    Debug.Log(first !== other);
    Debug.Log(new Error().message === "");
    Debug.Log(new Error(undefined).message === "");
    Debug.Log(this.Make(undefined).message === "");
    Debug.Log(new Error("direct").message);
    Debug.Log(this.Read(this.Maybe(false)));
    Debug.Log(this.Read(this.Maybe(true)));
    const present = this.Maybe(true);
    if (present !== null) Debug.Log(present.name);
    try {
      const protectedError = new Error("protected");
      Debug.Log(protectedError.message);
      Debug.Log(protectedError.name);
      throw new Error(this.Message());
    } catch {
      Debug.Log("caught Error");
    }
    Debug.Log("after");
  }
}
