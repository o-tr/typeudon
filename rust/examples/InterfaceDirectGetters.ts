import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
interface Reading { readonly value: number; }
class First implements Reading {
  reads = 0;
  get value(): number {
    this.reads += 1;
    Debug.Log("first-get");
    return this.reads * 3;
  }
}
class Second implements Reading {
  reads = 10;
  get value(): number {
    this.reads += 2;
    Debug.Log("second-get");
    return this.reads;
  }
}
@UdonBehaviour()
class InterfaceDirectGetters extends TypeUdonBehaviour {
  receiver(value: Reading): Reading { Debug.Log("receiver"); return value; }
  Start(): void {
    const concrete = new First();
    const first: Reading = concrete;
    const alias: Reading = first;
    const second: Reading = new Second();
    Debug.Log(this.receiver(alias).value);
    Debug.Log(this.receiver(second).value);
    Debug.Log(first.value);
    Debug.Log(concrete.reads);
    Debug.Log(alias === first);
  }
}
