import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
function make(value: number) { return { child: { score: value } }; }
@UdonBehaviour()
class InferredRecords extends TypeUdonBehaviour {
  Make(value: number) { return { inner: { amount: value }, items: [{ score: value }] }; }
  Start(): void {
    const first = make(11);
    const alias = first.child;
    alias.score = 13;
    Debug.Log(first.child.score);
    const second = { child: { score: 17 } };
    first.child = second.child;
    Debug.Log(first.child === second.child);
    Debug.Log(alias.score);
    second.child.score++;
    Debug.Log(first.child.score);
    const rows = [{ estimate: { maxHan: 7 } }, { estimate: { maxHan: 9 } }];
    Debug.Log(rows[0]?.estimate.maxHan ?? -1);
    const other = rows[1];
    if (other === undefined) throw new Error("missing element");
    const saved = other.estimate;
    saved.maxHan = 21;
    Debug.Log(other.estimate.maxHan);
    const result = this.Make(23);
    Debug.Log(result.inner.amount);
    Debug.Log(result.items[0]?.score ?? 0);
    const head = result.items[0];
    if (head === undefined) throw new Error("missing element");
    head.score = 29;
    Debug.Log(result.items[0]?.score ?? 0);
    const frozen = { node: { text: 'readonly' } } as const;
    Debug.Log(frozen.node.text);
  }
}
