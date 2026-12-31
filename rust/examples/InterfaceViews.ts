import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
interface View {
  value: number;
  label(): string;
  add(amount: number): number;
}
class First implements View {
  padding = 101;
  value = 1;
  label(): string { return "first"; }
  add(amount: number): number { this.value += amount; return this.value; }
}
class Second {
  value = 10;
  padding = 202;
  label(): string { return "second"; }
  add(amount: number): number { this.value += amount * 2; return this.value; }
}
@UdonBehaviour()
class InterfaceViews extends TypeUdonBehaviour implements View {
  value = 303;
  label(): string { return "entry"; }
  add(amount: number): number { this.value += amount; return this.value; }
  first = new First();
  second = new Second();
  pickFirst = true;
  calls = 0;
  maybe: View | null = new First();
  select(): View {
    this.calls += 1;
    Debug.Log("receiver");
    return this.pickFirst ? this.first : this.second;
  }
  argument(): number {
    Debug.Log("argument");
    this.pickFirst = false;
    return 3;
  }
  rhs(): number {
    Debug.Log("rhs");
    this.pickFirst = true;
    return 27;
  }
  Start(): void {
    Debug.Log(this.label());
    Debug.Log(this.add(1));
    const nullable: View | null = this.maybe;
    if (nullable !== null) { Debug.Log(nullable.value); Debug.Log(nullable.label()); }
    Debug.Log(nullable === null);
    Debug.Log(this.maybe === null);
    this.maybe = null;
    Debug.Log(this.maybe === null);
    Debug.Log(nullable === null);
    const first: View = this.first;
    const second: View = this.second;
    first.value = 5;
    Debug.Log(this.first.value);
    Debug.Log(this.first.padding);
    Debug.Log(this.second.padding);
    Debug.Log(first.label());
    Debug.Log(second.label());
    Debug.Log(this.select().add(this.argument()));
    Debug.Log(this.first.value);
    Debug.Log(this.second.value);
    this.select().value = this.rhs();
    Debug.Log(this.first.value);
    Debug.Log(this.second.value);
    Debug.Log(this.calls);
    Debug.Log(second.add(1));
    Debug.Log(second.add(2));
    const alias = second;
    alias.value = 44;
    Debug.Log(this.second.value);
  }
}
