import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class Arrays extends TypeUdonBehaviour {
  Start() {
    const values = [3, 7]; const alias = values; const other = [3, 7];
    Debug.Log(values === alias); Debug.Log(values !== other);
    const empty: number[] = []; const another: number[] = [];
    Debug.Log(empty.length); Debug.Log(empty !== another); if (empty) Debug.Log('truthy empty');
    Debug.Log(values[0] ?? 90); Debug.Log(values[1] ?? 90);
    Debug.Log(values[-0] ?? 90); Debug.Log(values[2] ?? 90); Debug.Log(values[-1] ?? 90);
    Debug.Log(values[0.5] ?? 90); Debug.Log(values[0 / 0] ?? 90);
    Debug.Log(values[1 / 0] ?? 90); Debug.Log(values[-1 / 0] ?? 90); Debug.Log(values[1e20] ?? 90);
    const words = ['', '日本語']; const flags = [false, true];
    Debug.Log(words[0] ?? 'wrong'); Debug.Log(words[1] ?? 'wrong');
    Debug.Log(flags[0] ?? true); Debug.Log(flags[1] ?? false);
    const built = [this.Mark(1), this.Mark(2)]; let index = 0;
    Debug.Log(built[index++] ?? 90); Debug.Log(index);
    const replacement = [11, 13];
    let selected = values; Debug.Log(selected[(selected = replacement).length - 2] ?? 90);
    Debug.Log(selected === replacement);
    const chosen = true ? values : other; Debug.Log(chosen === values);
    let previous: number[] = [];
    for (let i = 0; i < 2; i++) { const fresh: number[] = []; Debug.Log(previous !== fresh); previous = fresh; }
  }
  Mark(value: number): number { Debug.Log(value); return value; }
}
