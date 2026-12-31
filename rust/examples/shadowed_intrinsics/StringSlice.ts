import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class StringSlice extends TypeUdonBehaviour { Start() { const fake = { slice(n: number) { return 'fake'; } }; Debug.Log(fake.slice(1)); } }