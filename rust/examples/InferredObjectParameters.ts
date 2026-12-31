import { Debug } from "@ootr/typeudon/stubs/UnityTypes";
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";

let defaultsUsed: number = 0;
const outerFlag: boolean = true;

function absentDefault(): boolean | undefined { Debug.Log(100); return undefined; }
function absentArgument(): boolean | undefined { Debug.Log(200); return undefined; }

function defaultRetain(): boolean {
  defaultsUsed++;
  Debug.Log(defaultsUsed);
  return false;
}

function before(): number { Debug.Log(300); return 17; }
function after(): boolean { Debug.Log(400); return true; }
function append({ items = [1] } = {}): number {
  items.push(7);
  return items.length;
}
function mark(label: string): number { Debug.Log(label); return 7; }
function absentCtor(): number | undefined { Debug.Log("whole"); return undefined; }

class Constructed {
  field: number = mark("field");
  constructor({ value = mark("default") } = { value: absentCtor() }) {
    Debug.Log(value);
  }
}

@UdonBehaviour()
export class InferredObjectParameters extends TypeUdonBehaviour {
  private reset({ retain = false } = {}): void { Debug.Log(retain); }
  private renamed({ persist: selected = false } = {}): void { Debug.Log(selected); }
  private effects({ retain = defaultRetain() } = { retain: absentDefault() }): void {
    Debug.Log(retain);
  }
  private ordered(prefix: number = before(), { retain = after() } = {}): void {
    Debug.Log(prefix); Debug.Log(retain);
  }
  private outer({ keep: selected = outerFlag } = {}): void {
    const different = false;
    Debug.Log(selected); Debug.Log(different);
  }

  Start(): void {
    this.reset();
    this.reset(undefined);
    this.reset({});
    this.reset({ retain: false });
    this.reset({ retain: true });
    this.reset({ retain: undefined });

    this.renamed({});
    this.renamed({ persist: true });
    this.renamed({ persist: undefined });

    this.effects();
    this.effects(undefined);
    this.effects({});
    this.effects({ retain: true });
    this.effects({ retain: undefined });
    this.effects({ retain: absentArgument() });
    Debug.Log(defaultsUsed);
    this.ordered();
    this.outer();

    const values = [3];
    Debug.Log(append({ items: values }));
    Debug.Log(values.length); Debug.Log(values[1] ?? -1);
    new Constructed();
  }
}
