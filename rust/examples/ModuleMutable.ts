import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
let trace = 0;
let text = "a";
let flag = false;
const original = trace;
@UdonBehaviour()
class ModuleMutable extends TypeUdonBehaviour {
  bump(): number { trace += 10; return 2; }
  Start(): void {
    trace = 1;
    const captured = trace++;
    Debug.Log(captured);
    Debug.Log(trace);
    trace += this.bump();
    Debug.Log(trace);
    { let trace = 7; trace++; Debug.Log(trace); }
    Debug.Log(trace);
    text += "b";
    flag ||= true;
    Debug.Log(text);
    Debug.Log(flag);
    Debug.Log(original);
    this.bump();
    Debug.Log(trace);
  }
}
