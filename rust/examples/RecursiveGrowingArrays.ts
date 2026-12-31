import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
type Group = { kind: string; tiles: number[] };
@UdonBehaviour()
class RecursiveGrowingArrays extends TypeUdonBehaviour {
  private calls: number = 0;
  // Every recursive call sits between stores that may grow an array, and reads locals after it.
  Collect(counts: number[], start: number, needed: number, chosen: Group[], results: Group[][]): void {
    this.calls++;
    if (needed === 0) { results.push([...chosen]); return; }
    let first = -1;
    for (let i = start; i < 12; i += 1) {
      if ((counts[i] ?? 0) > 0) { first = i; break; }
    }
    if (first === -1) return;
    const own = counts[first] ?? 0;
    if (own >= 3) {
      counts[first] = own - 3;
      chosen.push({ kind: "triple", tiles: [first, first, first] });
      this.Collect(counts, first, needed - 1, chosen, results);
      chosen.pop();
      counts[first] = own;
    }
    if (first < 10) {
      const second = counts[first + 1] ?? 0;
      const third = counts[first + 2] ?? 0;
      if (second > 0 && third > 0) {
        counts[first] = own - 1; counts[first + 1] = second - 1; counts[first + 2] = third - 1;
        chosen.push({ kind: "run", tiles: [first, first + 1, first + 2] });
        this.Collect(counts, first, needed - 1, chosen, results);
        chosen.pop();
        counts[first] = own; counts[first + 1] = second; counts[first + 2] = third;
      }
    }
  }
  // The array grows on the way down and on the way back up, around a result that is kept.
  Trail(depth: number, trail: number[]): number {
    trail.push(depth);
    if (depth === 0) return trail.length;
    const before = trail.length;
    const below = this.Trail(depth - 1, trail);
    trail.push(before * 100 + depth);
    return below + before;
  }
  Start(): void {
    const counts: number[] = [];
    for (let i = 0; i < 12; i += 1) counts[i] = 0;
    const initial = [3, 3, 3, 1, 1, 1, 0, 2, 2, 2];
    for (let i = 0; i < 10; i += 1) counts[i] = initial[i] ?? 0;
    const results: Group[][] = [];
    this.Collect(counts, 0, 5, [], results);
    Debug.Log(this.calls);
    Debug.Log(results.length);
    for (const groups of results) {
      let line = "";
      for (const group of groups) line += group.kind + ":" + group.tiles[0] + group.tiles[2] + " ";
      Debug.Log(line);
    }
    Debug.Log(counts.join(","));
    const trail: number[] = [];
    Debug.Log(this.Trail(6, trail));
    Debug.Log(trail.join(","));
  }
}
