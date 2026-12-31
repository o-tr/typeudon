import type {UdonInt} from '@ootr/typeudon/stubs/UdonTypes';
import {UdonTypeConverters} from '@ootr/typeudon/stubs/UdonTypes';
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Cell {
  readonly value:UdonInt;
  constructor(value:UdonInt) { this.value=value; }
  static increment(value:UdonInt):UdonInt {
    return UdonTypeConverters.toUdonInt(Number(value)+1);
  }
  static checked(value:UdonInt):number {
    const n=Number(value);
    if(n<1 || n>8) throw new Error('outside range');
    return n;
  }
}
@UdonBehaviour()
class DormantNumericCalls extends TypeUdonBehaviour {
  dormant(cell:Cell):boolean { return Cell.increment(cell.value)>0n; }
  Start():void {
    for(let i=0;i<8;i+=1) {
      const cell=new Cell(UdonTypeConverters.toUdonInt(i));
      Debug.Log(Cell.checked(Cell.increment(cell.value)));
    }
  }
}
