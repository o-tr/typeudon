import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class ImmutableUnknown extends TypeUdonBehaviour {
    Maybe(flag:boolean):number|null|undefined { if(flag)return 3;return undefined; }
    Mark():number {Debug.Log('once');return 8;}
    Start() {
        const effect:unknown=this.Mark();
        Debug.Log(effect);
        const absent:unknown=null;
        Debug.Log(absent);
        Debug.Log(absent===null);
        const number:unknown=4;
        const text:unknown='hello';
        const flag:unknown=false;
        Debug.Log(number);
        Debug.Log(text);
        Debug.Log(flag);
        if(flag===false)Debug.Log('false');
        const maybe:unknown=this.Maybe(false);
        Debug.Log(maybe);
        Debug.Log(maybe===undefined);
        const present:unknown=this.Maybe(true);
        Debug.Log(present);
        const values:number[]=[];
        values.push(10,20);
        values[4]=40;
        const hole:unknown=values[3];
        const item:unknown=values[4];
        Debug.Log(hole);
        Debug.Log(hole===undefined);
        Debug.Log(item);
    }
}
