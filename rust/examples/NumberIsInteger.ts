import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Item { value = 3; }
@UdonBehaviour()
class NumberIsInteger extends TypeUdonBehaviour {
    nullable(value: number | null): void { Debug.Log(Number.isInteger(value)); }
    optional(value: number | undefined): void { Debug.Log(Number.isInteger(value)); }
    effect(value: number): number { Debug.Log(value); return value; }
    Start(): void {
        Debug.Log(Number.isInteger(0));
        Debug.Log(Number.isInteger(-0));
        Debug.Log(Number.isInteger(-13));
        Debug.Log(Number.isInteger(0.5));
        Debug.Log(Number.isInteger(0 / 0));
        Debug.Log(Number.isInteger(1 / 0));
        Debug.Log(Number.isInteger(-1 / 0));
        Debug.Log(Number.isInteger(9007199254740992));
        Debug.Log(Number.isInteger(1e100));
        Debug.Log(Number.isInteger("13"));
        Debug.Log(Number.isInteger(true));
        Debug.Log(Number.isInteger(null));
        Debug.Log(Number.isInteger(undefined));
        const values: number[] = [13];
        Debug.Log(Number.isInteger(values));
        Debug.Log(Number.isInteger(new Item()));
        this.nullable(null); this.nullable(13); this.nullable(0.5);
        this.optional(undefined); this.optional(-0); this.optional(0.5);
        Debug.Log(Number.isInteger(this.effect(17)));
        this.shadowed();
    }
    shadowed(): void {
        const Number = new Predicate();
        Debug.Log(Number.isInteger(1));
    }
}
class Predicate { isInteger(value: number): boolean { return value === 0.5; } }
