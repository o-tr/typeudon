import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
type Reading = { readonly label: string; readonly payload: { mode: string }; readonly active: boolean };
abstract class Source implements Reading {
  abstract readonly label: string;
  abstract readonly payload: { mode: string };
  get active(): boolean { return this.payload.mode === "ready"; }
}
class Later extends Source {
  readonly payload: { mode: string } = { mode: "waiting" };
  padding = 97;
  readonly label: string = "later";
}
class Earlier extends Source {
  readonly label: string = "earlier";
  padding = 29;
  readonly payload: { mode: string } = { mode: "ready" };
}
@UdonBehaviour()
class InterfaceInheritedGetters extends TypeUdonBehaviour {
  Start(): void {
    const concrete = new Earlier();
    const first: Reading = concrete;
    const second: Reading = new Later();
    Debug.Log(first.label);
    Debug.Log(first.active);
    Debug.Log(second.active);
    const saved = first.payload;
    saved.mode = "waiting";
    Debug.Log(first.active);
    Debug.Log(concrete.active);
    Debug.Log(saved === concrete.payload);
    second.payload.mode = "ready";
    Debug.Log(second.active);
  }
}
