import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class MathFround extends TypeUdonBehaviour { Start() { const Math = { fround(n: number) { return n; } }; Math.fround(1); } }