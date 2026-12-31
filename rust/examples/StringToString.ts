import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class StringToString extends TypeUdonBehaviour {
  value?: string;
  Start() {
    Debug.Log('日本語😀'.toString()); Debug.Log(''.toString());
    Debug.Log(this.Word('')?.toString() ?? 'wrong');
    Debug.Log(this.Word('text')?.toString() ?? this.Fallback());
    Debug.Log(this.Word(null)?.toString() ?? this.Fallback());
    Debug.Log(this.Word(undefined)?.toString() ?? this.Fallback());
    Debug.Log(this.value?.toString() ?? 'field absent');
    this.value = 'field'; Debug.Log(this.value?.toString() ?? 'wrong');
  }
  Word(value: string | null | undefined): string | null | undefined { Debug.Log('receiver'); return value; }
  Fallback(): string { Debug.Log('fallback'); return 'absent'; }
}
