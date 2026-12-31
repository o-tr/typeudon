import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class StringConversion extends TypeUdonBehaviour {
  count = 0;
  Next(): number { this.count++; return 1.25; }
  Show(value: string | null | undefined): void {
    Debug.Log(String(value));
    Debug.Log(`value=${value}`);
  }
  ShowFlag(value: boolean | undefined): void { Debug.Log(String(value)); }
  ShowBig(value: bigint | null): void { Debug.Log(`${value}`); }
  Start(): void {
    Debug.Log(String());
    Debug.Log(String("text"));
    Debug.Log(String(true));
    Debug.Log(String(false));
    Debug.Log(String(123456789012345678901234567890n));
    Debug.Log(String(-0));
    Debug.Log(String(1 / 0));
    Debug.Log(String(-1 / 0));
    Debug.Log(String(0 / 0));
    Debug.Log(String(1e21));
    Debug.Log(String(1e-7));
    Debug.Log(String(this.Next()));
    Debug.Log(String(this.Next()).toUpperCase());
    Debug.Log(String("ab").toUpperCase());
    Debug.Log(String("xyz").slice(1));
    Debug.Log(this.count);
    this.Show("present");
    this.Show(null);
    this.Show(undefined);
    this.ShowFlag(true);
    this.ShowFlag(false);
    this.ShowFlag(undefined);
    this.ShowBig(42n);
    this.ShowBig(null);
    const missing: null | undefined = this.count === 2 ? null : undefined;
    Debug.Log(String(missing));
    Debug.Log(`${missing}`);
    Debug.Log(String(undefined));
    Debug.Log(String(null));
    const values = [2, 3];
    Debug.Log(String(values.length));
  }
}
