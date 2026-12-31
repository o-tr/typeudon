import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class ShadowedLogMethod extends TypeUdonBehaviour { Start() { const Debug = { Log(x: string) {} }; Debug.Log('x'); } }
