import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
type Parcel = { value: number; ok: boolean };
interface Chain {
  next(amount: number): Chain;
  read(): number;
  parcel(): Parcel;
  echo(value: Parcel): Parcel;
  maybe(keep: boolean): Chain | null;
}
class Slow implements Chain {
  padding = 81;
  value: number;
  constructor(value: number) { this.value = value; }
  next(amount: number): Chain {
    Debug.Log("slow-next");
    return new Slow(this.value + amount);
  }
  read(): number { return this.value; }
  parcel(): Parcel { return { value: this.value, ok: true }; }
  echo(value: Parcel): Parcel { return value; }
  maybe(keep: boolean): Chain | null { return keep ? this : null; }
}
class Fast implements Chain {
  value: number;
  padding = 92;
  constructor(value: number) { this.value = value; }
  next(amount: number): Chain {
    Debug.Log("fast-next");
    return new Fast(this.value + amount * 2);
  }
  read(): number { return this.value; }
  parcel(): Parcel { return { value: this.value, ok: false }; }
  echo(value: Parcel): Parcel { return value; }
  maybe(keep: boolean): Chain | null { return keep ? this : null; }
}
@UdonBehaviour()
class InterfaceReturns extends TypeUdonBehaviour {
  tick(value: number): number { Debug.Log(value); return value; }
  Start(): void {
    const slow: Chain = new Slow(5);
    const fast: Chain = new Fast(10);
    const first = slow.next(this.tick(1)).next(this.tick(2));
    const second = fast.next(this.tick(3)).next(this.tick(4));
    Debug.Log(first.read());
    Debug.Log(second.read());
    Debug.Log(slow.read());
    Debug.Log(fast.read());
    const parcel = first.parcel();
    const alias = second.echo(parcel);
    alias.value = 77;
    Debug.Log(parcel.value);
    Debug.Log(alias.ok);
    Debug.Log(second.parcel().ok);
    const present = second.maybe(true);
    const absent = first.maybe(false);
    if (present !== null) { Debug.Log(present.next(1).read()); }
    Debug.Log(absent === null);
  }
}
