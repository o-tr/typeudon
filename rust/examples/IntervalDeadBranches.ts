import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class IntervalDeadBranches extends TypeUdonBehaviour {
    Check():number {
        const items=[1,2,3,4];
        if(items.length===0)throw 'empty';
        if(items.length<2)throw 'short';
        if(items.length>8)throw 'long';
        if(items.length!==4)throw 'wrong';
        return items.length;
    }
    Start(){
        Debug.Log(this.Check());
        const small=[1];
        if(small.length<=0)throw 'small';
        Debug.Log(small.length);
        const larger=[1,2,3,4,5,6];
        if(larger.length>=7)throw 'larger';
        Debug.Log(larger.length);
        let value=0;
        if((value=2)<0)throw 'negative';
        Debug.Log(value);
        let marker=0;
        if((marker=3)===3)Debug.Log('marked');
        Debug.Log(marker);
        let index=0;
        if(index++ >= (index=3))throw 'wrong ordering';
        Debug.Log(index);
    }
}
