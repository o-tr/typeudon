import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Child { value = 2; Add(n: number) { this.value += n; } Read(): number { return this.value; } }
class Parent { value = 10; left = new Child(); right = new Child(); Read(): number { return this.left.Read() + this.right.Read(); } }
@UdonBehaviour()
class NestedInstances extends TypeUdonBehaviour {
  first = new Parent(); second = new Parent();
  Start() {
    Debug.Log(this.first.left.value); this.first.left.Add(3);
    Debug.Log(this.first.left.Read()); Debug.Log(this.first.right.Read()); Debug.Log(this.second.left.Read());
    this.first.right.value += 4; Debug.Log(this.first.Read());
    Debug.Log(this.first.value); Debug.Log(this.second.Read());
  }
}
