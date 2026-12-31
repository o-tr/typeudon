import type { UdonInt as I } from '@ootr/typeudon/stubs/UdonTypes';
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class ArraySpreads extends TypeUdonBehaviour {
  Start() {
    const source = [1, 2]; const copied = [...source];
    Debug.Log(source !== copied); source[0] = 7; Debug.Log(copied[0]);
    const ordered = [...source, source[0] = 9, ...source];
    Debug.Log(ordered[0]); Debug.Log(ordered[2]); Debug.Log(ordered[3]);
    const nested = [...[...copied], ...ordered]; Debug.Log(nested.length);
    const empty: number[] = []; const withEmpty = [...empty, 3]; Debug.Log(withEmpty[0]);
    const words = ['', 'text']; const texts = [...words]; Debug.Log(texts[0]); Debug.Log(texts[1]);
    const flags = [false, true]; const booleans = [...flags]; Debug.Log(booleans[0]);
    const ints: I[] = [1n as I]; const numbers = [...ints]; Debug.Log(numbers[0]);
    let previous = copied;
    for (let i = 0; i < 2; i++) { const fresh = [...source]; Debug.Log(fresh !== previous); previous = fresh; }
    const effects = [this.Mark(1), ...source, this.Mark(2)]; Debug.Log(effects[0]); Debug.Log(effects[3]);
  }
  Mark(value: number): number { Debug.Log('effect'); return value; }
}
