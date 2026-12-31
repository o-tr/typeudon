import { Debug } from "@ootr/typeudon/stubs/UnityTypes";
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";

@UdonBehaviour()
export class NumericReturnConsumers extends TypeUdonBehaviour {
  Start(): void {
    const value = this.First(1);
    Debug.Log(value);
    if (value > 0) Debug.Log(1);
    else Debug.Log(0);

    const bytes = new Uint8Array(2);
    bytes[0] = 11;
    bytes[1] = 22;
    const index = value > 0 ? 1 : 0;
    Debug.Log(bytes[index]);

    Debug.Log(BigInt(value));
    Debug.Log(this.Consume(value));
  }

  private First(value: number): number {
    return this.Second(value * 2) + this.Second(value * 2 + 1);
  }

  private Second(value: number): number {
    return this.Third(value * 2) + this.Third(value * 2 + 1);
  }

  private Third(value: number): number {
    return this.Fourth(value * 2) + this.Fourth(value * 2 + 1);
  }

  private Fourth(value: number): number {
    return this.Leaf(value * 2) + this.Leaf(value * 2 + 1);
  }

  private Leaf(value: number): number { return value + 1; }
  private Consume(value: number): bigint { return BigInt(value); }
}
