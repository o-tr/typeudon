import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
interface Item { value: number; }
@UdonBehaviour()
class ArraySplice extends TypeUdonBehaviour {
  insert(array:number[]):number { array.push(8); return 7; }
  Start():void {
    const items:number[]=[1,2,3,4];
    const alias=items;
    items[-1]=42;
    const deleted=items.splice(1,2,9,10,11);
    Debug.Log(deleted.length);
    for(let i=0;i<deleted.length;i++) Debug.Log(deleted[i]);
    for(let i=0;i<alias.length;i++) Debug.Log(alias[i]);
    Debug.Log(items === alias);
    Debug.Log(alias[-1]);
    Debug.Log(items.splice(-2,(1/0)).length);
    Debug.Log(items.splice(-(1/0),-5,6).length);
    Debug.Log(items.splice((0/0),0,5).length);
    Debug.Log(items.splice(1.9,0.9).length);
    for(let i=0;i<items.length;i++) Debug.Log(items[i]);
    Debug.Log(items.splice(1,undefined).length);
    const tail=items.splice(2);
    for(let i=0;i<tail.length;i++) Debug.Log(tail[i]);
    Debug.Log(items.length);
    const sparse=new Array<number>(4);
    sparse[1]=3;
    const removed=sparse.splice(0,3,4);
    Debug.Log(removed.length);
    for(let i=0;i<removed.length;i++) Debug.Log(removed[i]);
    for(let i=0;i<sparse.length;i++) Debug.Log(sparse[i]);
    const order=[1,2];
    order.splice(0,0,this.insert(order));
    for(let i=0;i<order.length;i++) Debug.Log(order[i]);
    const references:Item[]=[{value:1},{value:2}];
    const first:Item={value:3};
    const old=references.splice(1,1,first);
    for(let i=0;i<old.length;i++) Debug.Log(old[i]?.value);
    for(let i=0;i<references.length;i++) Debug.Log(references[i] === first);
  }
}
