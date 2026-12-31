import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class IntegerText extends TypeUdonBehaviour {
  flag = 0;
  Branches(): void {
    let n = 1;
    const selected = this.flag && (n = 2);
    Debug.Log(`and=${n}`);
    let m = 1;
    const other = this.flag || (m = 2);
    Debug.Log(`or=${m}`);
    let k = 1;
    if (this.flag) k = 2;
    Debug.Log(`if=${k}`);
    Debug.Log(`conditional=${this.flag ? 1 : 2}`);
  }
  Show(values: number[]): void {
    const count = values.length;
    Debug.Log(`count=${count}`);
    Debug.Log('negative=' + (0 - count));
    Debug.Log(`scaled=${count * 4194304}`);
    for (let i = 0; i < values.length; i++) Debug.Log(`index=${i}`);
  }
  Start(): void {
    this.Branches();
    this.flag = 1;
    this.Branches();
    const values = [3, 5, 7];
    this.Show(values);
    values.push(11);
    this.Show(values);
    this.Show([]);
  }
}
