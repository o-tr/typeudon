import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class CountedNumberText extends TypeUdonBehaviour { value = 3; flag = true; Start() { let n = 1; for(let i=0;i<2;i++) n++; Debug.Log(`${n}`); } }
