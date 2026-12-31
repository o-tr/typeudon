import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
interface Row { value: number; }
class Box { value = 7; }
function choose(row: Row, present: boolean): Row | null { return present ? row : null; }
function pass(row: Row | null | undefined): Row | null | undefined { return row; }
function box(present: boolean): Box | null { return present ? new Box() : null; }
function array(present: boolean): number[] | null { return present ? [1, 2] : null; }
function fallback(): Row { Debug.Log("fallback"); return { value: 9 }; }
@UdonBehaviour()
class NullableReferences extends TypeUdonBehaviour {
  Start(): void {
    const row: Row = { value: 3 };
    const yes = choose(row, true);
    const no = choose(row, false);
    Debug.Log(yes === row);
    Debug.Log(no === null);
    Debug.Log(yes !== no);
    Debug.Log(pass(yes) === yes);
    Debug.Log(pass(no) === no);
    Debug.Log(pass(undefined) === undefined);
    Debug.Log(pass(undefined) !== no);
    Debug.Log((yes ?? fallback()).value === 3);
    Debug.Log((no ?? fallback()).value === 9);
    if (yes) Debug.Log("present");
    if (!no) Debug.Log("absent");
    let saved: Row | null = yes;
    saved = no;
    Debug.Log(saved === null);
    saved = row;
    Debug.Log(saved === row);
    Debug.Log((box(true) ?? new Box()).value === 7);
    Debug.Log(box(false) === null);
    const values = array(true);
    Debug.Log(values === values);
    Debug.Log(array(false) === null);
    const empty: number[] = [];
    Debug.Log((values ?? empty).length === 2);
  }
}
