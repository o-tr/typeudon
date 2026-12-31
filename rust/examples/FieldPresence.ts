import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
type Payload = { values: number[] };
type Envelope = { payload: Payload | null };
type Container = { inner: Envelope | null };
@UdonBehaviour()
class FieldPresence extends TypeUdonBehaviour {
  private read(envelope: Envelope): number {
    if (!!envelope.payload && envelope.payload.values.length > 0) {
      let total = 0;
      for (const value of envelope.payload.values) total += value;
      return total;
    }
    return 0;
  }
  private nested(container: Container): number {
    return container.inner && container.inner.payload
      ? container.inner.payload.values.length : 0;
  }
  private absent(envelope: Envelope): boolean {
    return envelope.payload === null || envelope.payload.values.length === 0;
  }
  Start(): void {
    const envelope: Envelope = { payload: { values: [3, 8] } };
    Debug.Log(this.read(envelope));
    Debug.Log(this.nested({ inner: envelope }));
    Debug.Log(this.absent(envelope));
    envelope.payload = null;
    Debug.Log(this.read(envelope));
    Debug.Log(this.absent(envelope));
  }
}
