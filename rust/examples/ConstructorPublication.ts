import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Counter {
  readonly seed: number;
  value = 0;
  constructor(seed: number, publishInBranch: boolean) {
    this.seed = seed;
    if (publishInBranch) this.Add(1);
    this.Set(this.value = seed + 2);
    this.value += 3;
    this.Add(4);
  }
  Add(amount: number): void { this.value += amount; }
  Set(value: number): void { Debug.Log(value); this.value = value; }
}
class Renamed {
  readonly label: string;
  count: number;
  constructor(label: string, count: number) {
    this.label = label;
    this.count = count;
    this.Report();
    this.count = count + 1;
    this.Report();
  }
  Report(): void { Debug.Log(this.label); Debug.Log(this.count); }
}
@UdonBehaviour()
class ConstructorPublication extends TypeUdonBehaviour {
  Start(): void {
    const first = new Counter(2, true);
    const second = new Counter(7, false);
    Debug.Log(first.value);
    Debug.Log(second.value);
    const renamed = new Renamed("ready", 5);
    Debug.Log(renamed.count);
  }
}
// Expected logs: 4, 9, 11, 16, ready, 5, ready, 6, 6.
