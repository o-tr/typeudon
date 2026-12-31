import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class FieldArrayCallOrigins extends TypeUdonBehaviour { items:number[]=[]; Store(a:number[]){this.items=a;} Start(){this.Store(new Array<number>(1));this.Store([2]);} }
