import { Debug } from "@ootr/typeudon/stubs/UnityTypes";
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";

class Order {
  static mark(label: string, value: number): number {
    Debug.Log(label);
    return value;
  }
}
class Pair {
  initialized: number = Order.mark("field", 7);
  constructor(
    public readonly x: number = Order.mark("default", 3),
    public y: number = x + 1,
  ) {
    Debug.Log(this.x);
    Debug.Log(this.y);
    Debug.Log(this.initialized);
  }
}
class Secret {
  constructor(private readonly text: string) {}
  read(): string { return this.text; }
}
@UdonBehaviour()
export class ParameterProperties extends TypeUdonBehaviour {
  Start(): void {
    const first = new Pair();
    const second = new Pair(Order.mark("argument", 10), 12);
    const alias = first;
    alias.y = 9;
    Debug.Log(first.y);
    Debug.Log(second.x);
    Debug.Log(new Secret("secret").read());
  }
}
