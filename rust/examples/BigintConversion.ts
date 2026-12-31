import type { UdonInt, UdonLong } from "@ootr/typeudon/stubs/UdonTypes";
import { DataList, DataToken, TokenType } from "@ootr/typeudon/stubs/DataContainerTypes";
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
function numberOf(token: DataToken): number { return token.TokenType === TokenType.Double ? token.Double : -1; }
@UdonBehaviour()
class BigintConversion extends TypeUdonBehaviour {
  private ToBig(value: number): bigint { return BigInt(value); }
  private ToInt(value: number): UdonInt { return BigInt(value) as UdonInt; }
  Start() {
    Debug.Log(this.ToBig(9007199254740991));
    Debug.Log(this.ToBig(-9007199254740991));
    Debug.Log(this.ToBig(-0) === 0n);
    Debug.Log(this.ToInt(-2147483648)); Debug.Log(this.ToInt(2147483647));
    Debug.Log(BigInt(true) === 1n); Debug.Log(BigInt(false) === 0n);
    const nativeBool = BigInt(true) as UdonInt;
    Debug.Log(nativeBool);
    Debug.Log(BigInt(18446744073709551617n) === 18446744073709551617n);
    const long = 9223372036854775807n as UdonLong;
    Debug.Log(BigInt(long) === 9223372036854775807n);
    const small = BigInt(2) as UdonInt;
    Debug.Log(1.5 < small); Debug.Log(small < 2.5); Debug.Log(small < 2);
    Debug.Log(2 <= small); Debug.Log((0/0) < small); Debug.Log(small < (1/0));
    const list = new DataList();
    list.Add(new DataToken(10)); list.Add(new DataToken(20)); list.Add(new DataToken(30));
    let i = 0;
    while (i < list.Count) {
      Debug.Log(numberOf(list.get_Item(BigInt(i) as UdonInt)));
      i = i + 1;
    }
    Debug.Log(BigInt(list.Count)); Debug.Log(BigInt(Number(list.Count)));
    const values = [1, 2, 3, 4, 5];
    let sum = 0n as UdonInt;
    for (const value of values) {
      if (value === 2) continue;
      if (value === 5) break;
      sum = (sum + (BigInt(value) as UdonInt)) as UdonInt;
    }
    Debug.Log(sum);
    for (let n=0;n<3;n=n+1) Debug.Log(BigInt(n));
    const grown: number[]=[];
    let cursor=0;
    while(cursor<3){grown[cursor]=cursor+1;cursor++;}
    Debug.Log(grown.length); Debug.Log(grown[2]);
  }
}
