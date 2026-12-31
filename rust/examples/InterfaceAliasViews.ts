import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
type CounterView = { readonly label: string; count: number; add(amount: number): number };
class Slow implements CounterView {
  readonly label: string = "slow";
  count = 3;
  add(amount: number): number { this.count += amount; return this.count; }
}
class Fast implements CounterView {
  count = 8;
  readonly label: string = "fast";
  add(amount: number): number { this.count += amount * 2; return this.count; }
}
@UdonBehaviour()
class InterfaceAliasViews extends TypeUdonBehaviour {
  Start(): void {
    const slow: CounterView = new Slow();
    const fast: CounterView = new Fast();
    const alias: CounterView = slow;
    Debug.Log(alias === slow);
    Debug.Log(slow.label);
    Debug.Log(fast.label);
    Debug.Log(alias.add(4));
    Debug.Log(slow.count);
    fast.count = 20;
    Debug.Log(fast.add(3));
  }
}
