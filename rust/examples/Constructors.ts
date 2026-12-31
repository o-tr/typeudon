import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
function mark(value: number): number { Debug.Log(value); return value; }
class Effect {
  constructor(first: number = mark(2), second: number = first + 3) {
    let local = first; local++; Debug.Log(local); Debug.Log(second);
    if (first === 0) return;
    Debug.Log('after');
  }
}
@UdonBehaviour()
class Constructors extends TypeUdonBehaviour {
  Start() {
    new Effect(undefined, mark(7)); new Effect(); new Effect();
    new Effect(0); new Effect(mark(4), mark(8));
  }
}
