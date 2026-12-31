import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
const seed = 4;
function mark(value: number): number { Debug.Log(value); return value; }
class Inner { own = 30; constructor() { Debug.Log(this.own); this.own = 31; } }
class Effect {
  later = 12;
  first = mark(seed);
  second = this.first + 1;
  readonly value: number;
  constructor(seed: number = mark(9)) {
    Debug.Log(this.later);
    Debug.Log(this.first); Debug.Log(this.second); Debug.Log(seed);
    new Inner(); Debug.Log(this.first);
    this.value = seed; Debug.Log(this.value);
    Debug.Log(this.first += (this.first = 2)); Debug.Log(this.first);
  }
}
@UdonBehaviour()
class ConstructorFields extends TypeUdonBehaviour { Start() { new Effect(); new Effect(7); } }
