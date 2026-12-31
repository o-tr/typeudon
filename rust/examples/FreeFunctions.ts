import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class FreeFunctions extends TypeUdonBehaviour {
  Start() {
    let x = 5;
    Debug.Log(combine(x, x = 2)); Debug.Log(x);
    Debug.Log(chain(3)); Debug.Log(chain(8));
    Debug.Log(名前(7));
    Debug.Log(this.same(3)); Debug.Log(same(3));
    Debug.Log(nullable(null) ?? 9); Debug.Log(nullable(0) ?? 9);
    Debug.Log(copied(x)); Debug.Log(x);
  }
  same(n: number): number { return n + 100; }
}
function combine(a: number, b: number): number { return a * 10 + b; }
function chain(n: number): number { return 名前(n) + same(n); }
function 名前(n: number): number { return n * 2; }
function same(n: number): number { return n + 10; }
function nullable(n: number | null): number | null { return n; }
function copied(n: number): number { n += 5; return n; }
