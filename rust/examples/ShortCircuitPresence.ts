import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
type Batch = { entries: number[] };
class Store {
  static batch: Batch | null = { entries: [2, 5] };
}
@UdonBehaviour()
class ShortCircuitPresence extends TypeUdonBehaviour {
  hits = 0;
  tick(): number { this.hits += 1; return 9; }
  private count(batch: Batch | null): number {
    if (batch && batch.entries.length > 0) {
      let count = 0;
      for (const entry of batch.entries) count += entry;
      return count;
    }
    return 0;
  }
  private either(batch: Batch | null): number {
    if (!batch || batch.entries.length === 0) return 0;
    return batch.entries.length;
  }
  Start(): void {
    Debug.Log(this.count(Store.batch));
    Debug.Log(this.either(Store.batch));
    Debug.Log(Store.batch && Store.batch.entries.length > 0 ? Store.batch.entries.length : 0);
    const zero: number | null = 0;
    const empty: string | null = "";
    const no: boolean | null = false;
    Debug.Log(zero ?? this.tick());
    Debug.Log(empty ?? "fallback");
    Debug.Log(no ?? true);
    Debug.Log(this.hits);
    const absent: number | null = null;
    Debug.Log(absent ?? this.tick());
    Debug.Log(this.hits);
  }
}
