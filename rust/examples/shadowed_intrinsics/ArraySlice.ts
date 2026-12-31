import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class ArraySlice extends TypeUdonBehaviour { Start() { const fake = { slice(n: number) { return [1]; } }; Debug.Log(fake.slice(0).length); } }