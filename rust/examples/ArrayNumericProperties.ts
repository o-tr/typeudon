import { Debug } from "@ootr/typeudon/stubs/UnityTypes";
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class ArrayNumericProperties extends TypeUdonBehaviour {
  read(values: number[], key: number): number { return values[key] ?? -1; }
  Start(): void {
    const values: number[] = [7];
    const alias = values;
    values[5e-1] = 31;
    values[-2] = 19;
    values[4294967295] = 23;
    Debug.Log(this.read(alias, 0.5));
    Debug.Log(this.read(alias, -2));
    Debug.Log(this.read(alias, 4294967295));
    Debug.Log(this.read(alias, 0.25));
    Debug.Log(values.length);
    Debug.Log(values[0]);
    values.push(8);
    Debug.Log(this.read(alias, 0.5));
    const copied = values.concat([9]);
    const spread = [...values];
    Debug.Log(this.read(copied, 0.5));
    Debug.Log(this.read(spread, 0.5));
    values.pop();
    values.pop();
    Debug.Log(this.read(alias, 0.5));
    Debug.Log(values.length);
    const empty: number[] = [];
    empty[0.5] = 42;
    Debug.Log(empty[0] ?? -1);
    Debug.Log(empty.length);
    const signed = new Array<number | undefined>(1);
    signed[-0] = 6;
    Debug.Log(signed[0]);
    Debug.Log(signed.length);
    signed[0.5] = 17;
    signed[0.5] = undefined;
    Debug.Log(signed[0.5] ?? 99);
    // An append may fill an element a test found absent.
    const late: (number | string)[] = [];
    if (typeof late[0] !== "number") {
      late.push(1);
      Debug.Log((late[0] ?? "d") + 1);
    }
    const strings: string[] = ["index"];
    strings[-0.25] = "property";
    Debug.Log(strings[-0.25] ?? "missing");
    const flags: boolean[] = [false];
    flags[-1] = true;
    Debug.Log(flags[-1] ?? false);
    const updates: number[] = [3];
    const before = updates[0.5] ?? NaN;
      updates[0.5] = before + 1;
    Debug.Log(before !== before);
    const stored = updates[0.5];
    Debug.Log(stored !== stored);
    updates[0.5] = 12;
    Debug.Log(updates[0.5]++);
    Debug.Log(++updates[0.5]);
    Debug.Log(updates[0.5]);
    Debug.Log(updates[0]);
    Debug.Log(updates.length);
  }
}
