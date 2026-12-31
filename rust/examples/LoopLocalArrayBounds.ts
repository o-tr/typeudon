import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
interface Item { value:number; }
class Bucket {
  rows:Item[];
  constructor(rows:Item[]) { this.rows=[...rows]; }
  before(left:Item,right:Item):boolean { return left.value<=right.value; }
  insert(item:Item):void {
    let begin=0;
    let end=this.rows.length;
    while(begin<end) {
      const center=(end+begin)>>>1;
      if(this.before(this.rows[center] ?? item,item)) begin=center+1;
      else end=center;
    }
    this.rows.splice(begin,0,item);
  }
  dumpAndRemove():void {
    for(let cursor=0;cursor<this.rows.length;cursor+=1) {
      Debug.Log(this.rows[cursor]?.value);
    }
    this.rows.splice(0,1);
  }
}
@UdonBehaviour()
export class LoopLocalArrayBounds extends TypeUdonBehaviour {
  Start():void {
    const bucket=new Bucket([{value:2},{value:6},{value:8}]);
    bucket.insert({value:0});
    bucket.insert({value:5});
    bucket.insert({value:10});
    bucket.dumpAndRemove();
    bucket.dumpAndRemove();
    const empty=new Bucket([]);
    empty.insert({value:4});
    empty.dumpAndRemove();
  }
}
