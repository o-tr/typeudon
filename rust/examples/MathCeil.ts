import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class MathCeil extends TypeUdonBehaviour {
  Start() {
    let n = 1;
    const skipAnd = 0 && (n = 2); Debug.Log(`${n}`);
    const takeAnd = 1 && (n = 3); Debug.Log(`${n}`);
    const skipOr = 1 || (n = 4); Debug.Log(`${n}`);
    const takeOr = 0 || (n = 5); Debug.Log(`${n}`);
    Debug.Log(this.Logical(true)); Debug.Log(this.Logical(false));
    this.Check(0); this.Check(-0); this.Check(-0.1); this.Check(0.1);
    this.Check(0 / 0); this.Check(1 / 0); this.Check(-1 / 0);
    this.Check(3.2); this.Check(-3.2); this.Check(4503599627370496);
    Debug.Log(this.Format(2.1)); Debug.Log(this.Format(-2.1));
    let value = 2.1; Debug.Log(Math.ceil(value++)); Debug.Log(value);
    Debug.Log(Math.ceil(this.Mark(4.1)));
  }
  Logical(flag: boolean): string {
    let n = 1; const taken = flag && this.Change();
    if (taken) n = 4;
    const skipped = flag || this.Change();
    return `${n}/${Math.ceil(n / 3)}`;
  }
  Change(): boolean { Debug.Log('logical rhs'); return true; }
  Check(value: number) { const result = Math.ceil(value); Debug.Log(result); Debug.Log(result !== result); Debug.Log(1 / result === -1 / 0); }
  Format(value: number): string { return `ceil=${Math.ceil(value)}`; }
  Mark(value: number): number { Debug.Log('argument'); return value; }
}
