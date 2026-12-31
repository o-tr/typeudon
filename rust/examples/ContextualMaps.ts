import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
interface Labelled { readonly label: string; }
class Item implements Labelled { readonly label: string = "item"; }
@UdonBehaviour()
class ContextualMaps extends TypeUdonBehaviour {
  Start(): void {
    const numbers: Map<string, number> = new Map();
    numbers.set("count", 7);
    Debug.Log(numbers.get("count") ?? 0);
    const objects: Map<string, Labelled> = new Map();
    objects.set("first", new Item());
    const value = objects.get("first");
    Debug.Log(value !== undefined ? value.label : "missing");
    Debug.Log(objects.get("absent") === undefined);
  }
}
