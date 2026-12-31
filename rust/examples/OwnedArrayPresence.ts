import { Debug } from "@ootr/typeudon/stubs/UnityTypes";
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Row {
  readonly parts: string[];
  constructor(parts: string[]) { this.parts = [...parts]; }
}
class Labels {
  readonly rows: Row[];
  constructor(rows: Row[]) { this.rows = [...rows]; }
  text(): string {
    let result = "empty";
    if (this.rows.length > 0) {
      const labels: string[] = [];
      for (let m = 0; m < this.rows.length; m += 1) {
        const row = this.rows[m];
        if (row === undefined) continue;
        let text = "value:";
        for (let t = 0; t < row.parts.length; t += 1) {
          if (t > 0) text = `${text},`;
          text = `${text}${row.parts[t]}`;
        }
        labels[m] = text;
      }
      for (let i = 1; i < labels.length; i += 1) {
        const current = labels[i];
        if (current === undefined) continue;
        let j = i - 1;
        while (j >= 0 && (labels[j] ?? current) > current) {
          labels[j + 1] = labels[j] ?? current;
          j -= 1;
        }
        labels[j + 1] = current;
      }
      result = labels[0] ?? "empty";
      for (let i = 1; i < labels.length; i += 1) result = `${result}|${labels[i]}`;
    }
    return result;
  }
}
@UdonBehaviour()
export class OwnedArrayPresence extends TypeUdonBehaviour {
  Start(): void {
    Debug.Log(new Labels([]).text());
    Debug.Log(new Labels([new Row(["c", "a"]), new Row(["a"]), new Row([])]).text());
    Debug.Log(new Labels([new Row(["g"])]).text());
  }
}
