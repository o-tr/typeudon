import { Debug } from "@ootr/typeudon/stubs/UnityTypes";
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";

@UdonBehaviour()
export class Uint8Arrays extends TypeUdonBehaviour {
  private readonly fieldBytes: Uint8Array = new Uint8Array(2);
  private read(bytes: Uint8Array, index: number): number | undefined {
    return bytes[index];
  }
  private passthrough(bytes: Uint8Array): Uint8Array { return bytes; }
  Start(): void {
    const bytes = new Uint8Array(8);
    Debug.Log(bytes.length);
    Debug.Log(bytes[0]);
    const alias = bytes;
    Debug.Log(alias === bytes);
    Debug.Log(new Uint8Array(8) === bytes);

    bytes[0] = 257.9;
    bytes[1] = -1.9;
    bytes[2] = 256;
    bytes[3] = -256;
    bytes[4] = 0 / 0;
    bytes[5] = 1 / 0;
    bytes[6] = -1 / 0;
    bytes[7] = -0;
    for (let i = 0; i < bytes.length; i += 1) Debug.Log(alias[i]);
    Debug.Log(1 / bytes[7]);

    Debug.Log(bytes[0] = 513.75);
    Debug.Log(bytes[0]);
    bytes[0] += 255;
    Debug.Log(bytes[0]);
    bytes[0] = 255;
    Debug.Log(bytes[0]++);
    Debug.Log(bytes[0]);

    bytes[-1] = 71;
    bytes[8] = 72;
    bytes[1.5] = 73;
    bytes[0 / 0] = 74;
    bytes[1 / 0] = 75;
    bytes[-1 / 0] = 76;
    Debug.Log(bytes[-1] === undefined);
    Debug.Log(bytes[8] === undefined);
    Debug.Log(bytes[1.5] === undefined);
    Debug.Log(bytes[0 / 0] === undefined);
    Debug.Log(bytes[1 / 0] === undefined);
    Debug.Log(bytes[-1 / 0] === undefined);
    Debug.Log(bytes.length);
    bytes[-0] = 258;
    Debug.Log(bytes[0]);

    const other = new Uint8Array(8);
    let receiver = bytes;
    let effects = 0;
    receiver[(receiver = other).length + (effects += 1) - 8] = (effects += 10) + 504;
    Debug.Log(effects);
    Debug.Log(bytes[1]);
    Debug.Log(other[1]);
    bytes[8] = (effects += 100) - 69;
    Debug.Log(effects);
    Debug.Log(bytes[8] === undefined);

    const returned = this.passthrough(bytes);
    Debug.Log(returned === bytes);
    returned[2] = 77;
    Debug.Log(bytes[2]);
    Debug.Log(this.read(bytes, 2));
    Debug.Log(this.read(bytes, 99) === undefined);
    Debug.Log(this.read(bytes, 2));
    bytes[2] = bytes[99] ?? 0;
    Debug.Log(bytes[2]);
    bytes[0] = 255;
    Debug.Log(++bytes[0]);
    Debug.Log(bytes[0]);
    const outside = bytes[99] ?? NaN;
    bytes[99] = outside + 1;
    Debug.Log(outside);
    Debug.Log(bytes[99] === undefined);
    this.fieldBytes[0] = 259;
    Debug.Log(this.fieldBytes[0]);
    Debug.Log(this.fieldBytes.length);

    for (let size = 0; size < 3; size += 1) {
      const sized = new Uint8Array(size);
      Debug.Log(sized.length);
      Debug.Log(sized[0] ?? -1);
    }

    const empty = new Uint8Array(0);
    empty[0] = 99;
    Debug.Log(empty.length);
    Debug.Log(empty[0] === undefined);
  }
}
