import type { UdonInt } from "@ootr/typeudon/stubs/UdonTypes";
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Sample {
  constructor(public readonly index: UdonInt) {}
}
@UdonBehaviour()
class IntegerCallSummaries extends TypeUdonBehaviour {
  Rotate(index: UdonInt): UdonInt {
    if (index < (8n as UdonInt)) {
      return (index % (4n as UdonInt) === (3n as UdonInt)
        ? index - (3n as UdonInt) : index + (1n as UdonInt)) as UdonInt;
    }
    return (((index - (8n as UdonInt) + (1n as UdonInt)) % (4n as UdonInt)) + (8n as UdonInt)) as UdonInt;
  }
  Accept(index: UdonInt): number {
    const value = Number(index);
    if (value < 0 || value > 11) throw new Error("range");
    return value;
  }
  Forward(index: UdonInt): number { return this.Accept(this.Rotate(index)); }
  Start(): void {
    const samples: Sample[] = [];
    for (let index = 0; index < 12; index += 1) {
      samples.push(new Sample(BigInt(index) as UdonInt));
    }
    for (const sample of samples) Debug.Log(this.Forward(sample.index));
    Debug.Log(this.Accept(2n as UdonInt));
    Debug.Log(this.Accept(9n as UdonInt));
  }
}
