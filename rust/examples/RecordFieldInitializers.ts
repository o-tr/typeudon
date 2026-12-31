import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
function mark(value: number): number {
  Debug.Log(value);
  return value;
}
class Holder {
  before = mark(10);
  record: { value: number } = { value: mark(20) };
  after = mark(30);
  Replace(): void { this.record = { value: mark(40) }; }
}
@UdonBehaviour()
class RecordFieldInitializers extends TypeUdonBehaviour {
  persistent = new Holder();
  Start(): void {
    const first = new Holder();
    const second = new Holder();
    const saved = first.record;
    saved.value = 71;
    Debug.Log(first.record.value);
    Debug.Log(second.record.value);
    first.Replace();
    Debug.Log(saved.value);
    Debug.Log(first.record.value);
    Debug.Log(saved === first.record);
    Debug.Log(this.persistent.record.value);
  }
}
