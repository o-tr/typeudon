import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class MapFirstKey extends TypeUdonBehaviour {
  First(collection: Map<string, number>): string | undefined {
    return collection.keys().next().value;
  }
  Once(collection: Map<string, number>): Map<string, number> {
    Debug.Log("receiver");
    collection.set("added", 9);
    return collection;
  }
  Start(): void {
    const renamed = new Map<string, number>();
    Debug.Log(this.First(renamed) === undefined);
    renamed.set("second", 2).set("first", 1);
    Debug.Log(this.First(renamed) ?? "empty");
    renamed.set("second", 20);
    Debug.Log(this.First(renamed) ?? "empty");
    renamed.delete("second");
    renamed.set("second", 3);
    Debug.Log(this.First(renamed) ?? "empty");
    renamed.delete("first");
    Debug.Log(this.First(renamed) ?? "empty");
    renamed.clear();
    Debug.Log(this.First(renamed) === undefined);
    Debug.Log(this.Once(renamed).keys().next().value ?? "empty");
    renamed.clear();
    Debug.Log(this.First(renamed) === undefined);
    const numeric = new Map<number, string>();
    Debug.Log(numeric.keys().next().value === undefined);
    numeric.set(-0, "zero");
    Debug.Log(1 / (numeric.keys().next().value ?? 1));
    numeric.delete(0);
    numeric.set(7, "seven");
    Debug.Log(numeric.keys().next().value ?? -1);
    const flags = new Map<boolean, number>();
    flags.set(false, 1).set(true, 2);
    Debug.Log(flags.keys().next().value === false);
    flags.delete(false);
    Debug.Log(flags.keys().next().value === true);
    flags.clear();
    Debug.Log(flags.keys().next().value === undefined);
  }
}
