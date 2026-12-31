import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Child {
  value = 1;
  constructor() { Debug.Log("child initialized"); }
}
class Parent {
  first = new Child();
  second = new Child();
}
@UdonBehaviour()
class NestedReadyConstructors extends TypeUdonBehaviour {
  first = new Parent();
  second = new Parent();
  Start(): void {
    Debug.Log("start");
    this.first.first.value = 7;
    Debug.Log(this.first.first.value);
    Debug.Log(this.first.second.value);
    Debug.Log(this.second.first.value);
    const local = new Parent();
    local.first.value = 9;
    Debug.Log(local.first.value);
    Debug.Log(local.second.value);
    Debug.Log(this.first.first.value);
  }
}
