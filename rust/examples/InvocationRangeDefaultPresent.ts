import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class InvocationRangeDefaultPresent extends TypeUdonBehaviour { b: number | undefined = 7; Start() { Debug.Log(this.Format(1, this.b)); } Format(a: number = 1, b: number = (a = 2), c: number = a): string { return `${a}/${c}`; } }
