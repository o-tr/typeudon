import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
// `fill` rewrites elements and shortens nothing, so `mark`, which calls it through `fresh`, still keeps
// the length bound of `seen`.
@UdonBehaviour()
class ArrayFillKeepsLength extends TypeUdonBehaviour {
  private items: number[] = [];
  private give(list: number[]): void {
    this.items = list;
  }
  private take(): number {
    const last = this.items.pop();
    return last === undefined ? 0 : last;
  }
  private fresh(): number[] {
    return new Array<number>(34).fill(Math.floor(0));
  }
  private mark(code: number): number {
    const seen: boolean[] = [false, false, false];
    const spare = this.fresh();
    const suit = Math.floor(code / 9);
    if (suit < 0 || suit > 2) throw new Error("suit");
    seen[suit] = true;
    return seen[0] ? spare.length : 0;
  }
  Start() {
    const queue: number[] = [1, 2, 3];
    queue.pop();
    const table = new Map<number, number[]>();
    table.set(1, [7, 8]);
    const entry = table.get(1);
    if (entry !== undefined) entry.pop();
    Debug.Log(queue.length);
    this.give(this.items);
    Debug.Log(this.take());
    const counts = this.fresh();
    Debug.Log(counts.length);
    Debug.Log(this.mark((counts[0] ?? 0) + 10));
  }
}
