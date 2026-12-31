import { Debug } from "@ootr/typeudon/stubs/UnityTypes";
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Box {
  constructor(public value: number) {}
}
@UdonBehaviour()
export class UninitializedLet extends TypeUdonBehaviour {
  Choose(flag: boolean): number {
    let chosen: Box | undefined;
    if (flag) chosen = new Box(4);
    else chosen = new Box(9);
    let copy: Box | undefined;
    copy = chosen;
    return copy.value;
  }
  Restore(flag: boolean): void {
    let value: Box | undefined;
    Debug.Log(value === undefined);
    if (flag) value = new Box(6);
    Debug.Log(value?.value ?? -1);
  }
  Skip(skip: boolean, take: boolean, established: boolean | undefined): void {
    let skipped: Box | undefined;
    skip ||= (skipped = new Box(22)) !== undefined;
    Debug.Log(skipped?.value ?? -4);
    let unused: Box | undefined;
    take &&= (unused = new Box(23)) !== undefined;
    Debug.Log(unused?.value ?? -5);
    let absent: Box | undefined;
    established ??= (absent = new Box(24)) !== undefined;
    Debug.Log(absent?.value ?? -6);
  }
  Default(value: number | undefined, fallback: number = (value = 7)): void {
    Debug.Log(value ?? -7);
    Debug.Log(fallback);
  }
  Fallthrough(which: number): void {
    let value: Box | undefined;
    switch (which) {
      case 0:
      case (value = new Box(1)).value:
        Debug.Log(value?.value ?? -8);
        break;
    }
  }
  Start(): void {
    Debug.Log(this.Choose(true));
    Debug.Log(this.Choose(false));
    this.Restore(true);
    this.Restore(false);
    this.Skip(true, false, true);
    this.Default(undefined, 8);
    this.Default(undefined);
    this.Fallthrough(0);
    this.Fallthrough(1);
    {
      let undefined = 31;
      for (let i = 0; i < 2; i++) {
        let fresh: number | undefined;
        Debug.Log(fresh ?? -2);
        fresh = i;
        Debug.Log(fresh);
      }
      Debug.Log(undefined);
    }
  }
}
// 4, 9, True, 6, True, -1, -4, -5, -6, -7, 8, 7, 7, -8, 1, -2, 0, -2, 1, 31
