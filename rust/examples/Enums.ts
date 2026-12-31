import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
enum Zero { Value = -0 }
enum Mode { First = -2, Second, Third, Last = 9 }
function echo(value: Mode): Mode { return value; }
@UdonBehaviour()
export class Enums extends TypeUdonBehaviour {
  state: Mode = Mode.First;
  Start() {
    Debug.Log(1 / Zero.Value === -1 / 0); Debug.Log(1 / -0 === -1 / 0);
    Debug.Log(Mode.First); Debug.Log(Mode.Second); Debug.Log(Mode.Third); Debug.Log(Mode.Last);
    const selected: number = Mode.Last; Debug.Log(selected === Mode.Last);
    Debug.Log(this.Pick(false));
    this.state = echo(Mode.Last); Debug.Log(this.state);
    let optional: Mode | undefined = this.Maybe(true); Debug.Log(optional ?? -99);
    optional = this.Maybe(false); Debug.Log(optional ?? -99);
  }
  Maybe(flag: boolean): Mode | undefined { return flag ? Mode.Second : undefined; }
  Pick(flag: boolean): Mode { return flag ? Mode.First : Mode.Last; }
}
