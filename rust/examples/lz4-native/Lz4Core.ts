import { decodeFrameAsync } from './async_decoder';
import { SerializeField, UdonBehaviour } from '@ootr/typeudon/stubs/UdonDecorators';
import { TypeUdonBehaviour } from '@ootr/typeudon/stubs/TypeUdonBehaviour';
import { SystemArray } from '@ootr/typeudon/stubs/SystemTypes';
import { UdonTypeConverters as C } from '@ootr/typeudon/stubs/UdonTypes';
import type { UdonInt } from '@ootr/typeudon/stubs/UdonTypes';
@UdonBehaviour()
export class Lz4Core extends TypeUdonBehaviour {
  @SerializeField input: Uint8Array | null = null;
  @SerializeField capacity: UdonInt = 0n as UdonInt;
  @SerializeField maxOutput: UdonInt = 2147483647n as UdonInt;
  @SerializeField output: Uint8Array | null = null;
  @SerializeField error: UdonInt = 0n as UdonInt;
  Start(): void {
    const input = this.input;
    if (input === null) return;
    // A sliced decode takes only an array nothing else holds.
    const copy = new Uint8Array(input.length);
    const length = C.truncToUdonInt(input.length);
    SystemArray.CopyNative(input, 0n as UdonInt, copy, 0n as UdonInt, length);
    decodeFrameAsync(copy, Number(this.capacity), true, Number(this.maxOutput)).then(result => { this.error = C.toUdonInt(result.error); this.output = result.data; });
  }
}
