import type { UdonInt as I } from '@ootr/typeudon/stubs/UdonTypes';
import { Debug } from '@ootr/typeudon/stubs/UnityTypes';
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Item { constructor(public readonly value: number) {} }
class Cache {
    static values: Item[] | null = null;
    static Get(): Item[] {
        if (Cache.values !== null) return Cache.values;
        const result: Item[] = [];
        const count = 4;
        for (let i = 0; i < count; i += 1) result.push(new Item(i + 10));
        Cache.values = result;
        return result;
    }
    static Read(index: number): number { return Cache.Get()[index]?.value ?? 0; }
    static ReadInt(index: I): number { return Cache.Get()[Number(index)]?.value ?? 0; }
    static Reset(): void { Cache.values = null; }
}
class Other {
    static values: Item[] | null = null;
    static Get(): Item[] {
        if (Other.values !== null) return Other.values;
        const result: Item[] = [];
        for (let i = 0; i < 2; i++) result.push(new Item(i + 20));
        Other.values = result;
        return result;
    }
}
let visits = 0;
@UdonBehaviour()
export class GlobalCacheProofs extends TypeUdonBehaviour {
    Start() {
        visits += 1;
        Debug.Log(visits);
        const first = Cache.Get();
        const again = Cache.Get();
        Debug.Log(first === again);
        Debug.Log(Cache.Read(0));
        Debug.Log(Cache.Read(3));
        Debug.Log(Cache.ReadInt(1n as I));
        Debug.Log(Cache.ReadInt(3n as I));
        Debug.Log(Other.Get()[1]?.value ?? 0);
        Cache.Reset();
        const fresh = Cache.Get();
        Debug.Log(first === fresh);
        Debug.Log(first[3]?.value ?? 0);
        Debug.Log(fresh[3]?.value ?? 0);
        Debug.Log(Cache.Get() === fresh);
    }
}
