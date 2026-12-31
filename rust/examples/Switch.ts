import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class Switch extends TypeUdonBehaviour {
  count = 0;
  Start() {
    switch (2 as number) {
      case 1: Debug.Log('wrong'); break;
      default: Debug.Log('wrong default');
      case 2: Debug.Log('later match');
      case 3: Debug.Log('fallthrough'); break;
    }
    switch (8 as number) {
      case 1: Debug.Log('wrong'); break;
      default: Debug.Log('default');
      case 2: Debug.Log('default fallthrough'); break;
    }
    this.count = 2;
    switch (this.count) {
      case this.Probe(1): Debug.Log('wrong first'); break;
      case this.Probe(2): Debug.Log('snapshot match'); break;
      case this.Probe(3): Debug.Log('wrong later'); break;
    }
    Debug.Log(this.count);
    for (let i = 0; i < 3; i++) {
      switch (i) {
        case 0: continue;
        case 1: this.Inner(); break;
        default: { const label = 'block scope'; Debug.Log(label); }
      }
      Debug.Log(i);
    }
    switch ('日本語' as string) { case 'other': break; case '日本語': Debug.Log('string match'); break; }
    switch (false as boolean) { case true: Debug.Log('wrong'); break; case false: Debug.Log('boolean match'); }
  }
  Probe(value: number): number { Debug.Log(value); this.count += 10; return value; }
  Inner() { switch (1) { case 1: Debug.Log('inner'); break; } Debug.Log('caller resumes'); }
}
