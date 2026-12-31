import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class Fields extends TypeUdonBehaviour {
  count: number = 3;
  label: string = "before";
  ready: boolean = false;
  readonly seed: number = 7;
  数: number = 2;
  Start() {
    this.Bump(); this.Bump(); Debug.Log(this.count);
    Debug.Log(this.count + this.Replace(9)); Debug.Log(this.count);
    this.count = 3; Debug.Log(this.count += this.Replace(2)); Debug.Log(this.count);
    this.count = 8; Debug.Log(this.count -= this.Replace(3));
    this.count = 8; Debug.Log(this.count *= this.Replace(3));
    this.count = 8; Debug.Log(this.count /= this.Replace(2));
    this.count = 8; Debug.Log(this.count %= this.Replace(3));
    this.count = 3; Debug.Log(this.Pair(this.count++, this.count = 9));
    this.count = 3; Debug.Log(this.Pair(++this.count, this.count = 9));
    this.count = 3; Debug.Log(this.Pair(this.count--, this.count = 9));
    this.count = 3; Debug.Log(this.Pair(--this.count, this.count = 9));
    Debug.Log(this.label += " after"); this.ready = true; Debug.Log(this.ready);
    let count = 100; Debug.Log(count); Debug.Log(this.count);
    Debug.Log(this.seed); Debug.Log(++this.数);
  }
  Bump() { this.count++; }
  Replace(value: number): number { this.count = value; return value; }
  Pair(left: number, right: number): number { return left * 10 + right; }
}
