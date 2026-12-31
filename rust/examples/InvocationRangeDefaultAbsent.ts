import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class InvocationRangeDefaultAbsent extends TypeUdonBehaviour { b?: number; Start() { Debug.Log(this.Format(1, this.b)); } Format(a: number = 1, b: number = (a = 2)): string { return `${a}`; } }
