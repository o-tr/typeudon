
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
import { Debug } from "@ootr/typeudon/stubs/UnityTypes";

@UdonBehaviour() export class HostLocalDebug extends TypeUdonBehaviour { Start() { const Debug = { Log(message: string) {} }; Debug.Log('local fake'); } }