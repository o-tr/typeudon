import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class Methods extends TypeUdonBehaviour {
  Start() {
    Debug.Log("start");
    let enabled = true;
    this.Greet();
    if (enabled) this.Dispatch();
    if (false) this.Skipped();
    this.Greet();
    Debug.Log("done");
  }

  Greet() {
    let enabled = false;
    if (!enabled) Debug.Log("hello from method");
    enabled = true;
    return;
    Debug.Log("after return");
  }

  Dispatch() {
    Debug.Log("dispatch");
    this.Greet();
    Debug.Log("dispatch resumed");
  }

  Skipped() {
    Debug.Log("wrong branch");
  }

  Unused() {
    Debug.Log("unused method");
  }
}
