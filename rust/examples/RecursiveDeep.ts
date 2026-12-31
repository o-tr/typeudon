import { SerializeField, UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class RecursiveDeep extends TypeUdonBehaviour {
  @SerializeField depth = 300;
  @SerializeField first = 0;
  limit = 0;
  catchAt = 0;
  Mixed(n: number, trail: number[], label: string): string {
    const doubled = n * 2.5;
    const mine = [n, n + 1];
    const text = label + n;
    if (n === 0) return text;
    trail.push(n);
    const inner = this.Mixed(n - 1, trail, label);
    trail.push((mine[1] ?? 0) + doubled);
    return inner.length > 40 ? text + inner.length : text + inner.substring(0, 3);
  }
  Fall(n: number): number {
    const before = n * 3;
    if (n >= this.limit) throw new Error(`bottom ${n}`);
    const below = this.Fall(n + 1);
    return below + before;
  }
  Guarded(n: number): number {
    const keep = [n];
    if (n === this.catchAt) {
      try {
        return this.Fall(n + 1) + (keep[0] ?? 0);
      } catch (e) {
        return -(keep[0] ?? 0);
      }
    }
    const below = this.Guarded(n + 1);
    return below + (keep[0] ?? 0);
  }
  // More live values of one type than a column layout holds, so these frames use blocks.
  Crowded(n: number): string {
    const a = n + 1;
    const b = n + 2;
    const c = n + 3;
    const d = n + 4;
    const e = n + 5;
    const f = "f" + n;
    const g = "g" + n;
    const h = "h" + n;
    if (n === 0) return f + g + h;
    const below = this.Crowded(n - 1);
    return (below + f + g + h + (a + b + c + d + e)).substring(0, 40);
  }
  Start(): void {
    Debug.Log(this.Crowded(this.depth));
    const trail: number[] = [];
    const text = this.Mixed(this.depth, trail, "x");
    Debug.Log(text);
    Debug.Log(trail.length);
    Debug.Log(trail[0]);
    Debug.Log(trail[599]);
    const limits = [260, 90, 200];
    const catches = [100, 100, 3];
    for (let i = 0; i < limits.length; i++) {
      this.limit = limits[i] ?? 0;
      this.catchAt = catches[i] ?? 0;
      Debug.Log(this.Guarded(this.first));
    }
  }
}
