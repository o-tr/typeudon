import { SerializeField, UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import type { UdonInt, UdonLong, UdonFloat } from "@ootr/typeudon/stubs/UdonTypes";
import { Debug } from "@ootr/typeudon/stubs/UnityTypes";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class SerializedFields extends TypeUdonBehaviour {
  @SerializeField score: number = 2;
  @SerializeField gain: UdonFloat = 0 as UdonFloat;
  @SerializeField enabled: boolean = true;
  @SerializeField count: UdonInt = 7n as UdonInt;
  @SerializeField large: UdonLong = 9n as UdonLong;
  @SerializeField caption: string | null = null;
  @SerializeField title: string | null = "default";
  @SerializeField index: number = 0;
  private localOnly: number = 11;
  Start(): void {
    Debug.Log(this.score);
    Debug.Log(this.gain === 1.100000023841858);
    Debug.Log(this.enabled);
    Debug.Log(this.count);
    Debug.Log(this.large);
    Debug.Log(this.title ?? "title-null");
    const snapshot = this.caption;
    this.caption = "inside";
    Debug.Log(snapshot ?? "caption-null");
    Debug.Log(this.caption);
    this.caption = null;
    this.caption ??= "fallback";
    Debug.Log(this.caption);
    const items = ["A"];
    const offset = this.index;
    if (offset === 0) Debug.Log(items[offset] ?? "missing");
    else Debug.Log("outside");
    Debug.Log(this.localOnly);
  }
}
