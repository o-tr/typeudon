import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class Pow extends TypeUdonBehaviour { Start() { const Math = { pow(a:number,b:number){return a+b;} }; Math.pow(2,3); } }