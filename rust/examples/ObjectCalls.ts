import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Box {
  value = 2;
  Use(other: Box): Box { this.value += other.value; return this; }
}
function alias(value: Box): Box { return value; }
class Factory { static Fresh(): Box { return new Box(); } }
@UdonBehaviour()
class ObjectCalls extends TypeUdonBehaviour {
  Start() {
    const first = Factory.Fresh(); const copy = alias(first); copy.value = 7; Debug.Log(first.value);
    const second = this.Choose(false, first); Debug.Log(second.value); second.value = 4; Debug.Log(first.value);
    let selected = first; Debug.Log(selected.Use(selected = second).value); Debug.Log(first.value); Debug.Log(selected.value);
    Debug.Log(this.Identity(this.Identity(first)).value);
  }
  Choose(flag: boolean, value: Box): Box { if (flag) return value; return new Box(); }
  Identity(value: Box): Box { value.value += 1; return value; }
}
