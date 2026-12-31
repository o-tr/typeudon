import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
type Payload={first:number;second:number};
type Win={tag:true;box:Payload};
type Lose={tag:false;text:string};
type Outcome=Win|Lose;
@UdonBehaviour()
class RecordUnionReturns extends TypeUdonBehaviour{
    Make(flag:boolean):Outcome{
        if(flag)return {tag:true,box:{first:2,second:3}};
        const other:Win={tag:true,box:{first:7,second:8}};
        return other;
    }
    Forward(flag:boolean):Outcome{const value=this.Make(flag);return value;}
    Echo(value:Win):Outcome{return value;}
    Start(){
        const first=this.Forward(true);
        const second:Outcome=this.Forward(false);
        if(first.tag)Debug.Log(first.box.first+first.box.second);
        if(second.tag)Debug.Log(second.box.first+second.box.second);
        if(first.tag){
            const alias=this.Echo(first);
            if(alias.tag){
                Debug.Log(alias===first);
                alias.box.first=9;
                Debug.Log(first.box.first);
                alias.box={first:11,second:12};
                Debug.Log(first.box.second);
            }
        }
    }
}
