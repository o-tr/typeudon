import { Debug } from '@ootr/typeudon/stubs/UnityTypes';
import { UdonTypeConverters as C } from '@ootr/typeudon/stubs/UdonTypes';
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
export class ProtectedTotalOperations extends TypeUdonBehaviour {
    Read(index:number):void {
        try {
            const numbers=[10,20];
            const flags=[false,true];
            const strings=['','x'];
            Debug.Log(numbers[index]);
            Debug.Log(flags[index]);
            Debug.Log(strings[index]);
            Debug.Log((index|0));
        } catch { Debug.Log('unexpected'); }
    }
    Pick(value:number):number {
        const integer=Number(C.toUdonInt(value));
        if(integer<0)throw new Error('negative');
        const flags=[false,true];
        return flags[integer]?1:0;
    }
    Start() {
        this.Read(0);this.Read(1);this.Read(-1);this.Read(0.5);
        this.Read(0/0);this.Read(1/0);this.Read(-1/0);this.Read(4294967296);
        const sparse=new Array<number>(2);
        try { Debug.Log(sparse[0]);Debug.Log(sparse[5]); } catch {Debug.Log('unexpected sparse');}
        try { Debug.Log(Number(C.toUdonInt(1.9)));Debug.Log(Number(C.toUdonInt(0/0)));Debug.Log(Number(C.toUdonInt(1/0))); } catch { Debug.Log('unexpected conversion'); }
        try { Debug.Log((4294967295|0));Debug.Log((-1>>>0));Debug.Log((1<<33));Debug.Log(~(0/0)); } catch { Debug.Log('unexpected bitwise'); }
        try { Debug.Log(this.Pick(-1)); } catch { Debug.Log('caught negative'); }
        try { Debug.Log(this.Pick(1)); } catch { Debug.Log('unexpected status'); }
    }
}
