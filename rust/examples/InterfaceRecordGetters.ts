import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
type Payload = { count: number };
interface Reader { readonly payload: Payload; }
class Source implements Reader {
  data: Payload = { count: 5 };
  get payload(): Payload { Debug.Log("get"); return this.data; }
}
@UdonBehaviour()
class InterfaceRecordGetters extends TypeUdonBehaviour {
  receiver(value: Reader): Reader { Debug.Log("receiver"); return value; }
  Start(): void {
    const concrete = new Source();
    const view: Reader = concrete;
    const saved = this.receiver(view).payload;
    Debug.Log(saved === concrete.data);
    saved.count = 41;
    Debug.Log(view.payload.count);
    view.payload.count = 63;
    Debug.Log(saved.count);
    Debug.Log(view.payload === saved);
    concrete.data = { count: 101 };
    Debug.Log(view.payload === saved);
    Debug.Log(view.payload.count);
    Debug.Log(saved.count);
  }
}
