import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Box {
  value: number;
  constructor(value: number) { Debug.Log(`make=${value}`); this.value = value; }
  Add(value: number): number { this.value += value; return this.value; }
}
class Holder {
  constructor(public readonly box: Box) {}
}
class Plain { value = 3; }
@UdonBehaviour()
class PersistentConstructors extends TypeUdonBehaviour {
  first = new Box(4);
  plain = new Plain();
  second = new Box(7);
  nested = new Holder(new Box(9));
  Start(): void {
    Debug.Log(this.first === this.second);
    Debug.Log(this.first.Add(1));
    Debug.Log(this.second.Add(2));
    Debug.Log(this.nested.box.Add(3));
    Debug.Log(this.plain.value);
    Debug.Log(new Box(11).Add(1));
    Debug.Log(this.first.value);
    Debug.Log(this.second.value);
  }
}
