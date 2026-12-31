import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class DeadAccessorDelete extends TypeUdonBehaviour {
  Seed(): number { Debug.Log("init"); return 7; }
  Start(): void {
    const box = {
      backing: this.Seed(),
      get value(): number { Debug.Log("getter"); return this.backing; },
      set value(next: number) { Debug.Log("setter"); this.backing = next; },
    };
    delete (box as { value?: number }).value;
    Debug.Log(box.backing);
  }
}
