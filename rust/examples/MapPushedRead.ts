import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class MapPushedRead extends TypeUdonBehaviour {
  Count(n: number): number {
    const buf: number[] = [];
    const log: number[] = [];
    const seen = new Map<number, number>();
    for (let i = 0; i < n; i++) {
      buf.push(i * 3);
      log.push(i);
      seen.set(i, buf[i] ?? 0);
    }
    return log.length + seen.size;
  }
  Waiting(n: number): number {
    const buf: number[] = [];
    const seen = new Map<number, number>();
    let i = 0;
    while (i < n) {
      buf.push(i + 7);
      seen.set(i, buf[i] ?? 0);
      i++;
    }
    return seen.size;
  }
  Start(): void {
    Debug.Log(this.Count(4));
    Debug.Log(this.Waiting(3));
  }
}
