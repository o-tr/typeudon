import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class Nullable extends TypeUdonBehaviour {
  Start() {
    let value: number | null | undefined = null;
    Debug.Log(value ?? 11);
    value = 7; const copy: number | null | undefined = value;
    value = undefined; Debug.Log(copy ?? 12); Debug.Log(value ?? 13);
    value = null; Debug.Log(this.Pair(value, value = 8)); Debug.Log(value ?? 14);
    value = 3; Debug.Log(this.Pair(value, value = undefined));
    Debug.Log(this.Number(0) ?? this.Fallback());
    Debug.Log(this.Boolean(false) ?? true);
    Debug.Log(this.Text('') ?? 'wrong');
    Debug.Log(this.Number(null) ?? this.Fallback());
    Debug.Log(this.Number(undefined) ?? this.Fallback());
    this.Compare(null, undefined); this.Compare(null, null); this.Compare(0, 0);
    let cycle: number | null | undefined = null;
    for (let i = 0; i < 3; i++) {
      Debug.Log(cycle ?? 90);
      cycle = i; Debug.Log(cycle ?? 91);
      cycle = undefined; Debug.Log(cycle ?? 92);
      cycle = null;
    }
    { let undefined = 3; Debug.Log(undefined ?? 1); }
    Debug.Log(this.Shadow(0));
    this.Truth(null); this.Truth(undefined); this.Truth(0); this.Truth(4);
  }
  Shadow(undefined: number): number { return undefined ?? 9; }
  Pair(first: number | null | undefined, second: number | null | undefined): number {
    return (first ?? 5) * 10 + (second ?? 6);
  }
  Number(value: number | null | undefined): number | null | undefined { return value; }
  Boolean(value: boolean | null): boolean | null { return value; }
  Text(value: string | undefined): string | undefined { return value; }
  Fallback(): number { Debug.Log('fallback evaluated'); return 9; }
  Compare(left: number | null | undefined, right: number | null | undefined) {
    Debug.Log(left === right); Debug.Log(left !== right);
  }
  Truth(value: number | null | undefined) { if (value) Debug.Log('truthy'); else Debug.Log('falsy'); }
}
