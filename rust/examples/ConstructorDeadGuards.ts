import { Debug } from '@ootr/typeudon/stubs/UnityTypes';
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Guarded {
    readonly capacity:number;
    value:number;
    constructor(capacity:number, public readonly label:string='default') {
        if(capacity<=0)throw new Error('capacity');
        this.capacity=capacity;
        this.value=0;
        const marker=4;
        this.value=marker;
        Debug.Log(`${marker}`);
    }
}
@UdonBehaviour()
export class ConstructorDeadGuards extends TypeUdonBehaviour {
    Mark(value:number):number { Debug.Log(value);return value; }
    Receiver(value:Guarded):Guarded { Debug.Log('receiver');return value; }
    Start() {
        const first=new Guarded(2);
        const second=new Guarded(5,'explicit');
        Debug.Log(first.capacity);
        Debug.Log(first.label);
        Debug.Log(second.capacity);
        Debug.Log(second.label);
        let local=1;
        first.value=(local=3);
        Debug.Log(`${local}`);
        let selected=first;
        selected.value=(selected=second).capacity;
        Debug.Log(first.value);
        Debug.Log(second.value);
        first.value=this.Mark(6);
        Debug.Log(first.value);
        this.Receiver(first).value=this.Mark(8);
        Debug.Log(first.value);
    }
}
