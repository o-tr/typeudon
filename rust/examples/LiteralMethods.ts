import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class LiteralMethods extends TypeUdonBehaviour {
  Start() {
    const first = {
      count: 3,
      add(n: number): number { this.count += n; return this.count; },
      twice(n: number): number { return this.add(n) + this.add(n); },
    };
    const alias = first;
    const second = {
      count: 3,
      add(n: number): number { this.count *= n; return this.count; },
      twice(n: number): number { return this.add(n) - this.add(n); },
    };
    Debug.Log(alias.twice(2));
    Debug.Log(first.count);
    Debug.Log(second.twice(2));
    Debug.Log(second.count);
    Debug.Log(alias === first);
    const plain = { count: 100 };
    Debug.Log(plain.count);
    const renamed = {
      state: 8,
      shift(delta: number = 3): number { this.state -= delta; return this.state; },
    };
    Debug.Log(renamed.shift());
    Debug.Log(renamed.shift(2));
    const empty = { answer(): number { return 42; } };
    Debug.Log(empty.answer());
  }
}
