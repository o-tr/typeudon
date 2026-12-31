import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Counter { value = 1; }

@UdonBehaviour()
class PersistentEntry extends TypeUdonBehaviour {
    values: number[] = [10];
    count = 0;
    counter = new Counter();
    Start() {
        this.values.push(20);
        this.count += 1;
        this.counter.value += 1;
        Debug.Log(this.values.length);
        Debug.Log(this.values[0]);
        Debug.Log(this.values[1]);
        Debug.Log(this.count);
        Debug.Log(this.counter.value);
    }
}
