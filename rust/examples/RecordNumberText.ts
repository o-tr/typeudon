import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
interface Reading { value: number; }
interface Other { value: number; tag: string; }
@UdonBehaviour()
class RecordNumberText extends TypeUdonBehaviour {
  Report(row: Reading): void {
    Debug.Log(`value=${row.value}`);
    Debug.Log("concat=" + row.value);
  }
  Replace(row: Reading): void { row.value = 1e23; }
  Unknown(): number { return 5; }
  Start(): void {
    const rows: Reading[] = [
      { value: 0 }, { value: -0 }, { value: 1e-7 }, { value: 1e-6 },
      { value: 1e21 }, { value: 1e23 }, { value: 1.2345678901234567 },
      { value: 1.0000000000000002 }, { value: 5e-324 },
      { value: 0.1 + 0.2 }, { value: 0 / 0 }, { value: 1 / 0 },
      { value: -1 / 0 }, { value: 2 ** -1074 },
    ];
    for (const row of rows) this.Report(row);
    const row: Reading = { value: 1 };
    const alias = row;
    this.Report(row);
    this.Replace(alias);
    this.Report(row);
    row.value = -1e-7;
    this.Report(alias);
    const map = new Map<string, Reading>();
    map.set("saved", row);
    for (const saved of Array.from(map.values())) this.Report(saved);
    for (const row of rows.slice(2, 4)) this.Report(row);
    const other: Other = { value: this.Unknown(), tag: "different layout" };
    Debug.Log(other.value);
    this.Report(row);
  }
}
