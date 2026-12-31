import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
type Payload={left:number;right:number};
type Present={ready:true;payload:Payload};
type Missing={ready:false;message:string};
type Result=Present|Missing;
@UdonBehaviour()
class ImmutableUnionCarriers extends TypeUdonBehaviour {
    Read(value:Present):number{return value.payload.left*10+value.payload.right;}
    Change(value:Present):void{value.payload.left=7;}
    Start(){
        const selected:Result={ready:true,payload:{left:3,right:5}};
        if(selected.ready)Debug.Log(this.Read(selected));else Debug.Log(0);
        const alias=selected;
        this.Change(alias);
        Debug.Log(this.Read(selected));
        alias.payload={left:8,right:9};
        Debug.Log(this.Read(selected));
        const missing:Result={ready:false,message:'missing'};
        if(!missing.ready)Debug.Log(missing.message);
        const numeric:number|string=4;
        const textual:number|string='text';
        Debug.Log(numeric);
        Debug.Log(textual);
    }
}
