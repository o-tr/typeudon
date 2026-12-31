import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
type Payload = { count: number };
interface Reader { readonly payload: Payload | null; }
interface MissingReader { readonly payload: Payload | undefined; }
class Source implements Reader {
  marker = 0;
  get payload(): Payload | null { Debug.Log("get"); return null; }
}
class MissingSource implements MissingReader {
  marker = 0;
  get payload(): Payload | undefined { Debug.Log("missing-get"); return undefined; }
}
@UdonBehaviour()
class InterfaceOptionalGetters extends TypeUdonBehaviour {
  Read(view: Reader | null): void {
    const payload = view?.payload;
    Debug.Log(payload === undefined);
    Debug.Log(payload === null);
  }
  ReadMissing(view: MissingReader | null): void {
    Debug.Log(view?.payload === undefined);
  }
  Start(): void {
    this.Read(null);
    this.Read(new Source());
    this.ReadMissing(null);
    this.ReadMissing(new MissingSource());
  }
}
