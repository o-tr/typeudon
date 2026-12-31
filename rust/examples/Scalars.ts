import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class Scalars extends TypeUdonBehaviour {
  Start() {
    let a = 10;
    let b = 5;
    Debug.Log(a + b);
    Debug.Log(a - b);
    Debug.Log(a * b);
    Debug.Log(a / b);
    Debug.Log(a % b);
    Debug.Log(+a);
    Debug.Log(-b);
    a = 1;
    Debug.Log(a + (a = 2));
    Debug.Log(a);
    let greeting = "hello";
    greeting = greeting + " scalar";
    Debug.Log(greeting);
    Debug.Log(greeting == "hello scalar");
    Debug.Log(greeting != "other");
    Debug.Log(greeting === greeting);
    Debug.Log(greeting !== "other");
    Debug.Log(a < b);
    Debug.Log(a <= b);
    Debug.Log(b > a);
    Debug.Log(b >= a);
    Debug.Log(a == 2);
    Debug.Log(a != b);
    Debug.Log(a === a);
    Debug.Log(a !== b);
    let enabled = a < b;
    Debug.Log(enabled == enabled);
    Debug.Log(enabled != enabled);
    Debug.Log(enabled === enabled);
    Debug.Log(enabled !== enabled);
    let touched = false;
    Debug.Log(false && (touched = true));
    Debug.Log(touched);
    Debug.Log(true || (touched = true));
    Debug.Log(touched);
    Debug.Log(true && (touched = true));
    Debug.Log(touched);
    Debug.Log(false || (touched = false));
    Debug.Log(touched);
    Debug.Log(0 / 0);
    Debug.Log(1 / 0);
    Debug.Log(-1 / 0);
    Debug.Log(1 / -0);
    Debug.Log(-5 % 2);
    Debug.Log(1 / 3);
    Debug.Log(1e-8);
    Debug.Log(1e20);
    Debug.Log(-0);
  }
}
