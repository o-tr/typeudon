import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Item {
    score: number;
    constructor(score: number) { this.score = score; }
    bump(): number { return this.score + 1; }
}
class Box {
    items: Item[] = [];
    drop(): void { this.items.pop(); }
}
function mark(): number { Debug.Log("rhs"); return 7; }
function letLocal(box: Box): number {
    let total = 0;
    for (let i = 0; i < box.items.length; i += 1) {
        box.drop();
        let item = box.items[i];
        if (item === undefined) throw new TypeError("missing element");
        total += item.score;
    }
    return total;
}
function method(box: Box): number {
    let total = 0;
    for (let i = 0; i < box.items.length; i += 1) {
        box.drop();
        const item = box.items[i];
        if (item === undefined) throw new TypeError("missing element");
        total += item.bump();
    }
    return total;
}
function writePure(box: Box): void {
    for (let i = 0; i < box.items.length; i += 1) {
        box.drop();
        const item = box.items[i];
        if (item === undefined) throw new TypeError("missing element");
        item.score = 5;
    }
}
function writeCompound(box: Box): void {
    for (let i = 0; i < box.items.length; i += 1) {
        box.drop();
        const item = box.items[i];
        if (item === undefined) throw new TypeError("missing element");
        item.score += mark();
    }
}
function fresh(): Box {
    const box = new Box();
    box.items.push(new Item(1));
    return box;
}
@UdonBehaviour()
class ElementDereferenceForms extends TypeUdonBehaviour {
    Start() {
        try { Debug.Log(letLocal(fresh())); } catch (error) { Debug.Log("let " + (error instanceof TypeError)); }
        try { Debug.Log(method(fresh())); } catch (error) { Debug.Log("method " + (error instanceof TypeError)); }
        try { writePure(fresh()); } catch (error) { Debug.Log("writePure " + (error instanceof TypeError)); }
        try { writeCompound(fresh()); } catch (error) { Debug.Log("writeCompound " + (error instanceof TypeError)); }
    }
}
