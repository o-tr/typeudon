import { Debug } from '@ootr/typeudon/stubs/UnityTypes';
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Item { constructor(public readonly value:number) {} }
class Holder { constructor(public readonly items:Item[]) {} }
class Outer { constructor(public readonly holder:Holder) {} }
class Other { constructor(public readonly items:Item[]) {} }
@UdonBehaviour()
export class ReadonlyFieldLoops extends TypeUdonBehaviour {
    Sum(holder:Holder):number {
        let sum=0;
        for(let i=0;i<holder.items.length;i++) sum+=(holder.items[i]?.value ?? 0);
        return sum;
    }
    Nested(outer:Outer):number {
        let sum=0;
        for(let i=0;i<outer.holder.items.length;i++) sum+=(outer.holder.items[i]?.value ?? 0);
        return sum;
    }
    Start() {
        const first=new Holder([new Item(1),new Item(2)]);
        const second=new Holder([new Item(7)]);
        Debug.Log(this.Sum(first));
        Debug.Log(this.Sum(second));
        Debug.Log(this.Sum(new Holder([])));
        Debug.Log(this.Nested(new Outer(first)));
        const other=new Other([new Item(9),new Item(10),new Item(11)]);
        for(let i=0;i<other.items.length;i++) Debug.Log(other.items[i]?.value ?? 0);
        for(let i=0;i<second.items.length;i++) {
            if(i===0)second.items.push(new Item(8));
            Debug.Log(second.items[i]?.value ?? 0);
        }
    }
}
