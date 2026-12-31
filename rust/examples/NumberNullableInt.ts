import type { UdonInt as I } from '@ootr/typeudon/stubs/UdonTypes';
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class NumberNullableInt extends TypeUdonBehaviour {
  Start() {
    Debug.Log(Number(null)); const absentLiteral = Number(undefined); Debug.Log(absentLiteral !== absentLiteral);
    this.Absent(null); this.Absent(undefined);
    this.Check(null); this.Check(undefined); this.Check(0n as I);
    this.Check(-2147483648n as I); this.Check(2147483647n as I);
    const values: I[] = [3n as I]; Debug.Log(Number(values[0]));
    const absent = Number(values[9]); Debug.Log(absent !== absent);
    Debug.Log(Number(this.Effect()));
  }
  Absent(value: null | undefined) { const converted = Number(value); Debug.Log(converted); Debug.Log(converted !== converted); }
  Check(value: I | null | undefined) {
    const converted = Number(value); Debug.Log(converted);
    Debug.Log(converted !== converted); Debug.Log(1 / converted === 1 / 0);
  }
  Effect(): I | null { Debug.Log('once'); return 7n as I; }
}
