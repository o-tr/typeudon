import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class ArrayCallObligations extends TypeUdonBehaviour {
  private First(values:number[]):number { return values[0] ?? 0; }
  private Head(values:number[]):number { return this.First(values); }
  private Maybe(values:number[]):number|undefined { return values[0]; }
  private Log(values:number[]):void { Debug.Log(values[0]); }
  private Unused(values:number[]):number|undefined { return values[0]; }
  private UnusedLog(values:number[]):void { Debug.Log(values[0]); }
  private Word(values:string[]):string { return values[0] ?? ""; }
  private Flag(values:boolean[]):boolean { return values[0] ?? false; }
  private Big(values:bigint[]):bigint { return values[0] ?? 0n; }
  Start() {
    Debug.Log(this.Head([10]));
    Debug.Log(this.Head([20,30]));
    const fresh:number[]=[];
    fresh.push(40);
    Debug.Log(this.Head(fresh));
    Debug.Log(this.Maybe([50]));
    Debug.Log(this.Maybe([]) === undefined);
    Debug.Log(this.Maybe(new Array<number>(1)) === undefined);
    this.Log([60]);
    this.Log([]);
    Debug.Log(this.Word(["first"]));
    Debug.Log(this.Word(["second", "third"]));
    Debug.Log(this.Flag([false]));
    Debug.Log(this.Flag([true]));
    Debug.Log(this.Big([9007199254740993n]));
  }
}
