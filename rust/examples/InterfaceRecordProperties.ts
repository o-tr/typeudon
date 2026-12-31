import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
type Settings = { count: number; enabled: boolean };
interface Reader { readonly settings: Settings; }
class First implements Reader {
  padding = 19;
  readonly settings: Settings = { count: 4, enabled: true };
}
class Second implements Reader {
  readonly settings: Settings = { count: 11, enabled: false };
  padding = 27;
}
@UdonBehaviour()
class InterfaceRecordProperties extends TypeUdonBehaviour {
  read(value: Reader): Reader { Debug.Log("read"); return value; }
  Start(): void {
    const concrete = new First();
    const first: Reader = concrete;
    const second: Reader = new Second();
    const saved = this.read(first).settings;
    Debug.Log(saved === first.settings);
    saved.count = 31;
    Debug.Log(first.settings.count);
    Debug.Log(concrete.settings.count);
    first.settings.enabled = false;
    Debug.Log(saved.enabled);
    const other = second.settings;
    other.count = 52;
    Debug.Log(second.settings.count);
    Debug.Log(first.settings === second.settings);
    Debug.Log(first.settings.count);
  }
}
