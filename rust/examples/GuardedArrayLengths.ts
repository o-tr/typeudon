import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
interface Row { value:number; }
class Storage {
  rows:Row[];
  constructor(rows:Row[]) { this.rows=[...rows]; }
  reserve():number {
    if(this.rows.length===0) return -1;
    const output=new Array<number>(this.rows.length-1);
    return output.length;
  }
  trim():void { this.rows.splice(0,1); }
}
@UdonBehaviour()
class GuardedArrayLengths extends TypeUdonBehaviour {
  local(rows:number[]):number {
    if(0>=rows.length) return -1;
    const output=new Array<number>(rows.length-1);
    return output.length;
  }
  Start():void {
    const store=new Storage([{value:1},{value:2},{value:3}]);
    Debug.Log(store.reserve());
    store.trim();
    Debug.Log(store.reserve());
    store.trim();
    Debug.Log(store.reserve());
    store.trim();
    Debug.Log(store.reserve());
    Debug.Log(this.local([]));
    Debug.Log(this.local([4]));
    Debug.Log(this.local([4,5,6,7]));
  }
}
