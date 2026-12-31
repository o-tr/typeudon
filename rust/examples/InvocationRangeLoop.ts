import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class InvocationRangeLoop extends TypeUdonBehaviour { Start() { for (let i=0;i<2;i++) Debug.Log(this.Format(i)); } Format(n: number): string { return `${n}`; } }
