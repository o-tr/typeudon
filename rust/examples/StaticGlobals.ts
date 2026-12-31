import { Debug } from '@ootr/typeudon/stubs/UnityTypes';
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
let original = 1;
let copied = original;
class Shared {
    static value = 2;
    static ordered = Shared.value + copied + 2;
    static optional: number | null | undefined = null;
    static items: number[] | null = [4, 5];
    static Bump(): number { Shared.value += 1; return Shared.value; }
}
class Other { static value = 20; static previous = Shared.ordered; }
class Box { static current: Box | null = null; static value = 30; value = 7; Read(): number { return this.value; } }
@UdonBehaviour()
export class StaticGlobals extends TypeUdonBehaviour {
    Start() {
        original += 1;
        Debug.Log(original);
        Debug.Log(copied);
        Debug.Log(Shared.Bump());
        Debug.Log(Shared.value);
        Debug.Log(Other.value);
        Debug.Log(Shared.ordered);
        Debug.Log(Other.previous);
        Shared.optional = undefined;
        Debug.Log(Shared.optional ?? 9);
        Shared.optional = 0;
        Debug.Log(Shared.optional ?? 9);
        const first = Shared.items ?? [0];
        const again = Shared.items ?? [0];
        Debug.Log(first === again);
        Shared.items = new Array<number>(3);
        const sparse = Shared.items ?? [0];
        Debug.Log(sparse[0] === undefined);
        Debug.Log(first[0] ?? -1);
        Shared.items = null;
        Debug.Log((Shared.items ?? [0]).length);
        const box = new Box();
        Box.current = box;
        Debug.Log((Box.current ?? box) === box);
        Box.current = null;
        Debug.Log(Box.current === null);
        Box.value += 1;
        Debug.Log(box.Read());
        Debug.Log(Box.value);
    }
}
