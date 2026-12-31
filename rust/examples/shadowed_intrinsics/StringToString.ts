import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class StringToString extends TypeUdonBehaviour { Start() { const fake = { toString() { return 'fake'; } }; Debug.Log(fake.toString()); } }