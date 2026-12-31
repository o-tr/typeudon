import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Cell {
  constructor(public value: number) {}
}
@UdonBehaviour()
class LocalCopyStoragePresence extends TypeUdonBehaviour {
  Choose(values: Cell[], reverse: boolean): Cell {
    let first = values[0];
    let second = values[1];
    if (first === undefined || second === undefined) throw new Error("missing element");
    let saved: Cell;
    if (reverse) {
      saved = first;
      first = second;
      second = saved;
    } else {
      saved = second;
      second = first;
      first = saved;
    }
    second.value += 1;
    return second;
  }
  Start(): void {
    const a = new Cell(13);
    const b = new Cell(29);
    Debug.Log(this.Choose([a, b], true).value);
    Debug.Log(a.value);
    Debug.Log(this.Choose([b, a], false).value);
    Debug.Log(b.value);
  }
}
