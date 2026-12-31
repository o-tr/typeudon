import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
interface Row { value: number; label: string; }
interface Parent { child: Row; children: Row[]; }
interface Frozen { readonly label: string; }
@UdonBehaviour()
class RecordClasses extends TypeUdonBehaviour {
  Keep(row: Row): Row { return row; }
  Read(parent: Parent): number { return parent.child.value; }
  Start(): void {
    const first: Row = { label: "first", value: 7 };
    const alias = this.Keep(first);
    alias.value = 9;
    const copy: Row = { ...first, value: 12 };
    Debug.Log(first.value);
    Debug.Log(copy.value);
    Debug.Log(copy.label);
    Debug.Log(first === alias);
    Debug.Log(first === copy);
    const parent: Parent = { child: first, children: [copy] };
    Debug.Log(this.Read(parent));
    for (const row of parent.children) Debug.Log(row.label);
    const frozen: Frozen = { label: "readonly" };
    Debug.Log(frozen.label);
  }
}
