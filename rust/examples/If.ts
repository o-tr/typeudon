import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class If extends TypeUdonBehaviour {
  Start() {
    let enabled = true;
    if (enabled) {
      Debug.Log("enabled");
    } else {
      Debug.Log("wrong branch");
    }
    enabled = false;
    if (enabled) {
      Debug.Log("wrong branch");
    } else if (!enabled && (false || true)) {
      Debug.Log("disabled");
      if (false) Debug.Log("wrong nested branch");
      else Debug.Log("nested else");
    }
    {
      const enabled = true;
      if (enabled) Debug.Log("inner scope");
    }
    if (enabled) Debug.Log("wrong outer scope");
    Debug.Log("done");
  }
}
