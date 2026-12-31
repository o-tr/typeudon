import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class MathCeil extends TypeUdonBehaviour { Start() { const Math = { ceil(n: number) { return n; } }; Math.ceil(1); } }