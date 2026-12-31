import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Cursor {
  position = 0;
  used = 0;
  input: Uint8Array;
  output: Uint8Array;
  constructor() { this.input = new Uint8Array(8); this.output = new Uint8Array(16); }
  read(end: number): number | undefined {
    if (this.position >= end) return undefined;
    const byte = this.input[this.position];
    this.position += 1;
    return byte;
  }
  copy(end: number): void {
    if (end - this.position > this.output.length - this.used) return;
    while (this.position < end) {
      const byte = this.read(end);
      if (byte === undefined) return;
      this.output[this.used] = byte;
      this.used++;
    }
  }
  finish(): Uint8Array { return new Uint8Array(this.used); }
}
@UdonBehaviour()
class ConditionalProgressBudgets extends TypeUdonBehaviour {
  Start(): void {
    const cursor = new Cursor();
    cursor.copy(9);
    Debug.Log(cursor.finish().length);
    Debug.Log(cursor.position);
    cursor.copy(9);
    Debug.Log(cursor.finish().length);
    Debug.Log(cursor.position);
  }
}
