import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Rec { n: number; w: number; constructor(n: number, w: number) { this.n = n; this.w = w; } }
class Mgr {
  calc(r: Rec): Rec { return new Rec(r.n + 1, r.w); }
  make(a: number, b: number, c: number): Rec { return new Rec(a + b, c); }
  next(r: Rec, renchan: boolean): Rec {
    let a: number;
    let b: number;
    let c: number;
    if (renchan) {
      a = r.n;
      b = r.w;
      c = 1;
    } else {
      const s = this.calc(r);
      a = s.n;
      b = s.w;
      c = 0;
    }
    return this.make(a, b, c);
  }
}
@UdonBehaviour()
class DefiniteBranchLets extends TypeUdonBehaviour {
  Start() {
    const m = new Mgr();
    Debug.Log(m.next(new Rec(1, 2), false).n);
  }
}
