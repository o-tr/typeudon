import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
interface Row { n: number; items: number[]; }
function source(row: Row): Row { Debug.Log("spread"); return row; }
function replace(row: Row): number { Debug.Log("replace"); row.n = 9; return 7; }
function clone(row: Row): Row { return { ...row }; }
function text(): string { Debug.Log("overwritten"); return "old"; }
@UdonBehaviour()
class RecordSpread extends TypeUdonBehaviour {
  Start(): void {
    const original: Row = { n: 1, items: [2, 3] };
    const copy: Row = { ...source(original), n: replace(original) };
    Debug.Log(copy.n === 7);
    Debug.Log(original.n === 9);
    Debug.Log(copy !== original);
    Debug.Log(copy.items === original.items);
    original.items.push(4);
    Debug.Log(copy.items.length === 3);
    original.n = 11;
    const snapshot = { ...original, after: replace(original) };
    original.n = 20;
    Debug.Log(snapshot.n === 11);
    const other: Row = { n: 5, items: [6] };
    const last: Row = { ...copy, ...source(other) };
    Debug.Log(last.n === 5);
    Debug.Log(last.items === other.items);
    const first = clone(original);
    const second = clone(other);
    Debug.Log(first.n === 20);
    Debug.Log(second.n === 5);
    Debug.Log(first !== second);
    const changed = { ...{ n: text() }, n: 4 };
    Debug.Log(changed.n === 4);
    const fixed = { n: 2 } as const;
    const mutable: { n: number } = { ...fixed };
    mutable.n++;
    Debug.Log(mutable.n === 3);
    const empty = {};
    const emptyCopy = { ...empty };
    Debug.Log(emptyCopy !== empty);
    const sparse: number[] = new Array<number>(2);
    const nested = { values: sparse };
    const shared = { ...nested };
    Debug.Log(shared.values === sparse);
    Debug.Log(shared.values[0] === undefined);
  }
}
