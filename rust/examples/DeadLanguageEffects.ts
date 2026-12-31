import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class DeadLanguageEffects extends TypeUdonBehaviour {
    Safe(flag:boolean):number { if(flag)throw 'unreachable';return 7; }
    Tail():number { return 9;throw 'tail'; }
    Choose():number { const yes=1===1;switch(yes?'safe':'bad'){case 'bad':throw 'bad';default:return 11;} }
    Mark(value:number):number { Debug.Log(value);return value; }
    DefaultFirst():number { switch('match'){default:throw 'bad';case 'match':return 13;} }
    BreakFirst():number { switch('match'){case 'match':break;default:throw 'bad';}return 15; }
    Start() {
        Debug.Log(this.Safe(false));
        Debug.Log(this.Safe(false));
        Debug.Log(this.Tail());
        Debug.Log(this.Choose());
        Debug.Log(this.DefaultFirst());
        Debug.Log(this.BreakFirst());
        let counter=0;
        while(counter<2){counter++;switch('next'){case 'next':continue;default:Debug.Log('unexpected');}Debug.Log('unreachable loop tail');}
        Debug.Log(counter);
        if(false)throw this.Mark(99);
        Debug.Log(this.Mark(1)+this.Safe(false)+this.Mark(2));
        try { if(false)throw 'dead';Debug.Log('body'); }
        catch { Debug.Log('unexpected catch'); }
        finally { Debug.Log('cleanup'); }
        try { throw 'live'; }
        catch { Debug.Log('caught'); }
        finally { Debug.Log('last'); }
    }
}
