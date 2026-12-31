import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
function lane(input: Uint8Array, index: number): number | undefined {
  const first = input[index];
  const last = input[index + 3];
  if (last === undefined || first === undefined) return undefined;
  return (first | (last << 24)) >>> 0;
}
function forwarded(index: number, input: Uint8Array): number | undefined {
  return lane(input, index);
}
class Cursor {
  at: number;
  constructor(index: number) { this.at = index; }
  step(input: Uint8Array): number {
    const value = forwarded(this.at, input);
    if (value === undefined) return -1;
    this.at += 4;
    return value;
  }
  finish(): Uint8Array { return new Uint8Array(this.at); }
}
@UdonBehaviour()
class DefinedInputBounds extends TypeUdonBehaviour {
  Start(): void {
    const bytes = new Uint8Array(8);
    bytes[0] = 1; bytes[3] = 128;
    bytes[4] = 2; bytes[7] = 64;
    const cursor = new Cursor(0);
    Debug.Log(cursor.step(bytes));
    Debug.Log(cursor.step(bytes));
    Debug.Log(cursor.step(bytes));
    Debug.Log(cursor.finish().length);
  }
}
