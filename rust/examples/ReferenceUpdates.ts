import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Counter {
    value = 4;
    reads = 0;
    self(): Counter { this.reads += 1; return this; }
}
function index(values: number[]): 0 {
    values.push(9, 10, 11, 12);
    return 0;
}
@UdonBehaviour()
class ReferenceUpdates extends TypeUdonBehaviour {
    Start(): void {
        const counter = new Counter();
        Debug.Log(counter.self().value++ === 4);
        Debug.Log(counter.reads === 1);
        Debug.Log(++counter.self().value === 6);
        Debug.Log(counter.reads === 2);
        Debug.Log(counter.value-- === 6);
        Debug.Log(--counter.value === 4);
        const values: [number, number, ...number[]] = [2, 3];
        const alias = values;
        Debug.Log(values[index(values)]++ === 2);
        Debug.Log(alias[0] === 3);
        const grown: number = alias.length;
        Debug.Log(grown === 6);
        Debug.Log(++values[1] === 4);
        Debug.Log(values[1]-- === 4);
        Debug.Log(--values[1] === 2);
        const sparse = new Array<number>(2);
        const previous = sparse[1] ?? NaN;
        sparse[1] = previous + 1;
        Debug.Log(previous !== previous);
        Debug.Log(sparse[1] !== sparse[1]);
        const zeros: [number] = [-0];
        Debug.Log(1 / zeros[0]++ === -(1 / 0));
        Debug.Log(zeros[0] === 1);
    }
}
