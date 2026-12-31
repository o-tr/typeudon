import {Debug} from '@ootr/typeudon/stubs/UnityTypes';
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Card {
    total=0;
    constructor(public readonly kind:number){}
    get grade():string|null{return this.kind<27?String((this.kind%9)+1):null;}
    get raw():string{return String(this.kind);}
    Set(value:number):void{this.total=value;}
}
class Other {constructor(public readonly kind:number){}get raw():string{return String(this.kind+1);}}
@UdonBehaviour()
export class ReadonlyNumericDomains extends TypeUdonBehaviour {
    Start(){
        const first=new Card(4);
        const second=new Card(8);
        const third=new Card(30);
        Debug.Log(first.grade);
        Debug.Log(second.grade);
        Debug.Log(third.grade);
        const alias=first;
        alias.Set(99);
        Debug.Log(alias===first);
        Debug.Log(first.grade);
        Debug.Log(first.total);
        Debug.Log(new Other(100).raw);
        Debug.Log(new Card(-0).raw);
        Debug.Log(new Card(0/0).raw);
        Debug.Log(new Card(1/0).raw);
        Debug.Log(new Card(-1/0).raw);
    }
}
