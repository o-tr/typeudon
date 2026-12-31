import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
type Full = { ready: true; value: number; rows: string[] };
type Empty = { ready: false };
type Choice = Full | Empty;
@UdonBehaviour()
class DiscriminatedRecords extends TypeUdonBehaviour {
  Pick(a: Choice | null, b: Choice | null): Choice {
    if (a?.ready && b !== null && b.ready) return a.value >= b.value ? a : b;
    if (a?.ready) return a;
    if (b?.ready) return b;
    return { ready: false };
  }
  Read(input: Choice | null): void {
    const alias = input;
    if (alias?.ready) {
      Debug.Log(alias.value);
      Debug.Log(alias.rows.length);
    } else Debug.Log("empty");
  }
  Start(): void {
    const first: Full = { ready: true, value: 4, rows: ["a", "b"] };
    const second: Full = { ready: true, value: 7, rows: [] };
    const chosen = this.Pick(first, second);
    this.Read(chosen);
    this.Read(null);
    this.Read(this.Pick({ ready: false }, null));
    const comparison: Choice = second;
    if (chosen.ready) Debug.Log(chosen === comparison);
    this.Read(this.Pick(first, { ready: false }));
  }
}
