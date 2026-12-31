import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Counter {
    count: number = -0;
    readonly output: Uint8Array;
    constructor() { this.output = new Uint8Array(4); }
    push(value: number): number {
        if (this.count >= this.output.length) return -1;
        this.output[this.count] = value;
        return this.count++;
    }
    remove(): void { if (this.count > 0) --this.count; }
    finish(): Uint8Array { return new Uint8Array(this.count); }
    zero(): number { return 1 / this.count; }
}
class SnapshotCounter {
    count = 0;
    constructor() {}
    reset(): number { this.count = 2147483647; return 1; }
    step(): void {
        if (this.count >= 2147483647) return;
        this.count += this.reset();
    }
    finish(): Uint8Array { return new Uint8Array(this.count); }
}
@UdonBehaviour()
class MutableFieldRanges extends TypeUdonBehaviour {
    Start(): void {
        const a = new Counter(); const b = new Counter();
        Debug.Log(a.zero());
        Debug.Log(a.push(7)); Debug.Log(a.push(9)); Debug.Log(a.push(11));
        Debug.Log(a.push(13)); Debug.Log(a.push(15));
        Debug.Log(a.finish().length);
        a.remove(); Debug.Log(a.finish().length);
        Debug.Log(b.finish().length);
        Debug.Log(a.output[0]); Debug.Log(a.output[3]);
        const captured = new SnapshotCounter();
        captured.step(); Debug.Log(captured.finish().length);
        captured.step(); Debug.Log(captured.finish().length);
    }
}
