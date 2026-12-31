import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class MathAbs extends TypeUdonBehaviour { Start() { const Math = { abs(n: number) { return n; } }; Math.abs(1); } }