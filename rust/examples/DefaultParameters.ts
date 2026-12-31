import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class DefaultParameters extends TypeUdonBehaviour {
  Start() {
    Debug.Log(this.Default(undefined, this.Mark(7)));
    Debug.Log(this.Default(3)); Debug.Log(this.Default(undefined));
    Debug.Log(this.Nullable(null)); Debug.Log(this.Nullable(undefined));
    Debug.Log(this.Optional() ?? 8); Debug.Log(this.Optional(0) ?? 8);
    Debug.Log(this.Bare(true) ?? 9); Debug.Log(this.Bare(false) ?? 9);
    Debug.Log(this.Fall(false) ?? 10); Debug.Log(this.Fall(true) ?? 10);
  }
  Mark(n: number): number { Debug.Log(n); return n; }
  Default(first: number = this.Mark(2), second: number = first + 3): number { return first * 10 + second; }
  Nullable(value: number | null = 4): number { return value === null ? 6 : (value ?? 4); }
  Optional(value?: number): number | undefined { return value; }
  Bare(flag: boolean): number | undefined { if (flag) return; return 3; }
  Fall(flag: boolean): number | undefined { if (flag) return 5; }
}
