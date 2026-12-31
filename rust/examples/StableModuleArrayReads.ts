import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
const labels: string[] = ["amber", "cyan", "violet", "lime"];
class Entry {
  constructor(public readonly position: number) {}
  Label(): string { return labels[this.position] ?? ""; }
}
@UdonBehaviour()
class StableModuleArrayReads extends TypeUdonBehaviour {
  Start(): void {
    const scratch: number[] = [1];
    scratch[0] = scratch[5] ?? 7;
    Debug.Log(scratch[0] ?? -1);
    for (let position = 0; position < 4; position += 1) {
      const entry = new Entry(position);
      Debug.Log(entry.Label());
    }
    Debug.Log(labels.length);
  }
}
