import { Debug } from "@ootr/typeudon/stubs/UnityTypes";
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";

@UdonBehaviour()
export class LoopInitialization extends TypeUdonBehaviour {
  Start(): void {
    for (let base = 1; base < 3; base++) {
      let position: number;
      for (let stride = 2; stride < 4; stride++) {
        position = base;
        while (true) {
          position += stride;
          if (position > 7) break;
          Debug.Log(position);
          if (stride === 3) break;
        }
      }
    }

    let cursor: number;
    for (let round = 0; round < 4; cursor++) {
      cursor = round * 2;
      round++;
      if (round === 2) continue;
      Debug.Log(cursor);
    }

    let threshold: number;
    do {
      threshold = 23;
      ++threshold;
    } while (threshold < 24);
    Debug.Log(threshold);

    let selected: number;
    for (const entry of [7, 11]) {
      selected = entry;
      Debug.Log(selected);
    }
  }
}
