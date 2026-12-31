import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Counter {
    value: number;
    constructor(value: number) { this.value = value; }
}

@UdonBehaviour()
class CallSummaries extends TypeUdonBehaviour {
    count = 0;
    Touch(a: number[], b: number[], left: Counter, right: Counter): number[] {
        a[0] = (a[0] ?? 0) + 1;
        b[0] = (b[0] ?? 0) + 2;
        left.value += 3;
        right.value += 4;
        this.count += 1;
        return a;
    }
    Fresh(): Counter { return new Counter(10); }
    Text(value: number = 7): string { return `value=${value}`; }
    Start() {
        const a = [10];
        const b = [20];
        const left = new Counter(30);
        const right = new Counter(40);
        this.Touch(a, b, left, right);
        this.Touch(a, b, left, right);
        const alias = this.Touch(a, a, left, left);
        Debug.Log(alias === a);
        Debug.Log(a[0]);
        Debug.Log(b[0]);
        Debug.Log(left.value);
        Debug.Log(right.value);
        Debug.Log(this.count);
        const first = this.Fresh();
        const second = this.Fresh();
        first.value = 99;
        Debug.Log(first === second);
        Debug.Log(second.value);
        Debug.Log(this.Text(1));
        Debug.Log(this.Text(-0));
        Debug.Log(this.Text(1));
        Debug.Log(this.Text());
        Debug.Log(this.Text(undefined));
    }
}
