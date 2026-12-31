import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
function mark(value: number): number { Debug.Log(value); return value; }
class Pair { first: number; second: number; constructor(first: number, second: number) { this.first = first; this.second = second; } }
class Inner { value: number; constructor() { this.value = 20; } }
class Factory { value: number; private constructor(value: number) { this.value = value; } static Create(): Factory { return new Factory(15); } }
class Box {
  value: number;
  readonly fixed: number;
  initial = mark(3);
  constructor(value: number = mark(7)) {
    const inner = new Inner(); Debug.Log(inner.value);
    this.value = value; this.fixed = value + 1; this.initial = 9;
  }
  Add(n: number): number { this.value += n; return this.value; }
}
class Branched {
  value: number;
  constructor(flag: boolean) { if (flag) { this.value = 4; return; } this.value = 8; }
}
@UdonBehaviour()
class ExplicitReady extends TypeUdonBehaviour {
  Start() {
    let local = 2; const pair = new Pair(local, local = 9); Debug.Log(pair.first); Debug.Log(pair.second);
    Debug.Log(Factory.Create().value);
    const first = new Box(); Debug.Log(first.value); Debug.Log(first.fixed); Debug.Log(first.initial);
    const alias = this.Identity(first); alias.Add(2); Debug.Log(first.value);
    const second = new Box(mark(11)); Debug.Log(second.value); Debug.Log(first.value);
    Debug.Log(new Branched(true).value); Debug.Log(new Branched(false).value);
  }
  Identity(value: Box): Box { return value; }
}
