import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Token {
  constructor(public readonly value: number, public readonly label?: string) {
    if (this.value < 0) throw new Error("negative");
    if (this.label === undefined) throw new Error("missing");
  }
  read(): number { return this.value; }
}
@UdonBehaviour()
class DormantThrowingConstructor extends TypeUdonBehaviour {
  inspect(token: Token): number { return token.read(); }
  Start(): void { Debug.Log("no construction"); }
}
