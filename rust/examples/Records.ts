import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Piece { value = 6; }
interface Row { count: number; name: string; }
interface Envelope { head: Row; rows: Row[]; values: number[]; piece: Piece; }
function label(value: string): string { Debug.Log(value); return value; }
function count(value: number): number { Debug.Log("count"); return value; }
function make(n: number): Row { return { name: label("row"), count: count(n) }; }
function same(row: Row): Row { return row; }
@UdonBehaviour()
class Records extends TypeUdonBehaviour {
    Start(): void {
        const empty = {};
        const anotherEmpty = {};
        Debug.Log(empty === empty);
        Debug.Log(empty !== anotherEmpty);
        const first = make(2);
        const second = make(3);
        Debug.Log(first.count === 2);
        Debug.Log(second.count === 3);
        Debug.Log(same(first) === first);
        switch (same(first)) {
            case { count: 2, name: "row" }: Debug.Log("wrong structural equality"); break;
            case first: Debug.Log("same reference"); break;
            default: Debug.Log("wrong default");
        }
        const lengthBox = { length: 7 };
        Debug.Log(lengthBox.length === 7);
        const 名前 = { 値: 9 };
        Debug.Log(名前.値 === 9);
        const alias = first;
        alias.count++;
        Debug.Log(first.count === 3);
        const envelope: Envelope = { head: first, rows: [first, second], values: [4, 5], piece: new Piece() };
        for (const row of envelope.rows) row.count += 10;
        Debug.Log(first.count === 13);
        Debug.Log(second.count === 13);
        Debug.Log(envelope.piece.value === 6);
        const old = envelope.head;
        envelope.head = { count: 20, name: "new" };
        Debug.Log(old === first);
        Debug.Log(envelope.head.count === 20);
        let sum = 0;
        for (const n of envelope.values) sum += n;
        Debug.Log(sum === 9);
        const rows: Row[] = [{ count: 1, name: "one" }];
        rows.push({ name: "two", count: 2 });
        for (const row of rows) Debug.Log(row.name);
        const value = 7;
        const shorthand = { value };
        Debug.Log(shorthand.value === 7);
        const nullable: { value: number | null } = { value: null };
        Debug.Log(nullable.value === null);
        nullable.value = 8;
        Debug.Log(nullable.value === 8);
    }
}
