import { Debug } from '@ootr/typeudon/stubs/UnityTypes';
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Entry { constructor(public readonly value:number) {} }
class Copy {
    private values: Entry[];
    constructor(items: readonly Entry[]) { this.values = [...items]; }
    get items(): readonly Entry[] { return this.values; }
}
class Padded {
    readonly items: Entry[];
    constructor(items: readonly Entry[]) {
        this.items = [new Entry(0), ...[...items], new Entry(9)];
    }
}
@UdonBehaviour()
export class ConstructorSpreadBounds extends TypeUdonBehaviour {
    Start() {
        const first = new Copy([new Entry(1), new Entry(2)]);
        const second = new Copy([new Entry(3), new Entry(4), new Entry(5)]);
        Debug.Log(first.items[0]?.value ?? 0);
        Debug.Log(first.items[1]?.value ?? 0);
        Debug.Log(second.items[1]?.value ?? 0);
        Debug.Log(first.items.length);
        Debug.Log(second.items.length);
        Debug.Log(first.items === second.items);
        const padded = new Padded([new Entry(7)]);
        Debug.Log(padded.items[0]?.value ?? 0);
        Debug.Log(padded.items[1]?.value ?? 0);
        Debug.Log(padded.items[2]?.value ?? 0);
    }
}
