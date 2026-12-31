import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
interface CounterView {
  value: number;
  add(amount: number): void;
  label(): string;
}
class Small implements CounterView {
  padding = 31;
  value = 1;
  add(amount: number): void { this.value += amount; }
  label(): string { return "small"; }
}
class Large implements CounterView {
  value = 10;
  padding = 42;
  add(amount: number): void { this.value += amount * 2; }
  label(): string { return "large"; }
}
function carry(values: CounterView[]): CounterView[] { return values; }
@UdonBehaviour()
class ViewArrays extends TypeUdonBehaviour {
  values: CounterView[] = [new Small(), new Large()];
  receiver(): CounterView[] { Debug.Log("receiver"); return this.values; }
  argument(): CounterView {
    Debug.Log("argument");
    this.values.push(new Small());
    return new Large();
  }
  Start(): void {
    const first = new Small();
    const local: CounterView[] = [first, new Large()];
    const alias = carry(local);
    for (const item of alias) { Debug.Log(item.label()); item.add(3); }
    Debug.Log(first.value);
    local.push(new Small(), new Large(), new Small(), new Large());
    Debug.Log(alias.length);
    const spread: CounterView[] = [...alias, first];
    const joined = spread.concat(this.values);
    for (const item of joined) item.add(1);
    Debug.Log(first.value);
    Debug.Log(this.receiver().push(this.argument()));
    for (const item of this.values) { Debug.Log(item.label()); Debug.Log(item.value); }
    const live: CounterView[] = [new Small()];
    let count = 0;
    for (const item of live) {
      Debug.Log(item.label());
      count++;
      if (count === 1) live.push(new Large());
    }
    Debug.Log(count);
  }
}
