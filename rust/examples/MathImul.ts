import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class MathImul extends TypeUdonBehaviour {
    next(value: number): number { Debug.Log(value); return value; }
    Start(): void {
        Debug.Log(Math.imul(0xffffffff, 5));
        Debug.Log(Math.imul(0xffffffff, 0xffffffff));
        Debug.Log(Math.imul(0x7fffffff, 2));
        Debug.Log(Math.imul(-2147483648, -1));
        Debug.Log(Math.imul(-3, 7));
        Debug.Log(Math.imul(-3.9, 7.9));
        Debug.Log(Math.imul((0 / 0), 7));
        Debug.Log(Math.imul((1 / 0), 7));
        Debug.Log(Math.imul((-1 / 0), 7));
        Debug.Log(Math.imul(-0, -7));
        Debug.Log(1 / Math.imul(-0, -7));
        Debug.Log(Math.imul(0, 7));
        Debug.Log(Math.imul(4294967297, 4294967298));
        Debug.Log(Math.imul(9007199254740991, 3));
        Debug.Log(Math.imul(1e100, 3));
        let value = 3;
        Debug.Log(Math.imul(value++, value++));
        Debug.Log(value);
        Debug.Log(Math.imul(this.next(13), this.next(17)));
        this.shadowed();
    }
    shadowed(): void {
        const Math = new Product();
        Debug.Log(Math.imul(23, 29));
    }
}
class Product {
    imul(left: number, right: number): number { return left + right; }
}
