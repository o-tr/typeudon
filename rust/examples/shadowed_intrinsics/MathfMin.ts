import {Mathf} from '@ootr/typeudon/stubs/UnityTypes'; @UdonBehaviour() class MathfMin extends TypeUdonBehaviour { Start() { const Mathf = { Min(a:number,b:number){return a+b;} }; Mathf.Min(1,2); } }
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";