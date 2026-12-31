import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class RecursiveArguments extends TypeUdonBehaviour {
  private log: string = "";
  // `label` and `values` are handed on unchanged; `depth` changes; all are read after the call.
  Same(label: string, values: number[], depth: number): number {
    if (depth === 0) return values.length;
    const below = this.Same(label, values, depth - 1);
    this.log += label + depth;
    return below + (values[depth % values.length] ?? 0);
  }
  // The two arguments trade places at every level.
  Swap(a: string, b: string, depth: number): string {
    if (depth === 0) return a + b;
    const below = this.Swap(b, a, depth - 1);
    return a + below + b;
  }
  // One call hands `values` on, the other hands on a different array.
  Either(values: number[], other: number[], depth: number): number {
    if (depth === 0) return values[0] ?? 0;
    const kept = this.Either(values, other, depth - 1);
    const changed = this.Either(other, values, depth - 1);
    return kept * 10 + changed + (values[1] ?? 0);
  }
  // The parameter is handed on unchanged and reassigned after the call on one path.
  Reassign(text: string, depth: number): string {
    if (depth === 0) return text;
    let below = this.Reassign(text, depth - 1);
    if (depth % 2 === 0) text = text + depth;
    below += this.Reassign(text, depth - 1);
    return below + "|" + text;
  }
  // The value goes round through the other function and comes back in another position.
  Ping(a: number, b: number, depth: number): number {
    if (depth === 0) return a - b;
    const below = this.Pong(depth - 1, a, b);
    return below + a * 2 + b;
  }
  Pong(depth: number, a: number, b: number): number {
    if (depth === 0) return b - a;
    const below = this.Ping(b, a, depth - 1);
    return below + a + b * 3;
  }
  // The result of the first call is kept across the second, whose result is read last.
  Pair(n: number): number {
    if (n < 2) return n;
    const left = this.Pair(n - 1);
    const right = this.Pair(n - 2);
    return left * 2 + right;
  }
  // A throw passes through activations that still read their own arguments.
  Deep(code: number, depth: number): number {
    if (depth === 0) throw new Error("bottom");
    try {
      return this.Deep(code, depth - 1) + code;
    } catch (error) {
      if (depth % 2 === 0) throw error;
      return code * depth;
    }
  }
  Start(): void {
    Debug.Log(this.Same("s", [5, 7, 9], 4));
    Debug.Log(this.Same("t", [1, 2], 3));
    Debug.Log(this.log);
    Debug.Log(this.Swap("x", "y", 3));
    Debug.Log(this.Either([1, 2], [3, 4], 3));
    Debug.Log(this.Reassign("r", 3));
    Debug.Log(this.Ping(7, 2, 4));
    Debug.Log(this.Pong(3, 7, 2));
    Debug.Log(this.Pair(9));
    Debug.Log(this.Deep(11, 3));
    Debug.Log(this.Deep(13, 4));
  }
}
