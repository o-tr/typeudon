import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
interface Leaf { value: number; }
interface Row { leaf: Leaf; values: number[]; }
interface Bucket { items: number[] | undefined; }
class Item {
  value = 9;
  get grade(): number { Debug.Log('getter'); return this.value; }
}
@UdonBehaviour()
class OptionalMembers extends TypeUdonBehaviour {
  reads = 0;
  Read(present: boolean): Row | null {
    this.reads++;
    Debug.Log('receiver');
    return present ? { leaf: { value: 7 }, values: [3, 5] } : null;
  }
  Index(): number { Debug.Log('index'); return 1; }
  Text(present: boolean): string | undefined { return present ? '' : undefined; }
  Item(present: boolean): Item | null { return present ? new Item() : null; }
  Pair(first: number, second: number): number { return first + second; }
  Before(): number { Debug.Log('before'); return 10; }
  Bucket(present: boolean): Bucket { return { items: present ? [11, 13] : undefined }; }
  LogLength(value: string | null): void { Debug.Log(value?.length); }
  Start(): void {
    this.LogLength(null);
    this.LogLength('');
    this.LogLength('changed');
    Debug.Log(this.Read(false)?.leaf.value ?? -1);
    Debug.Log(this.Read(true)?.leaf.value ?? -1);
    Debug.Log(this.Read(false)?.values?.[this.Index()] ?? -1);
    Debug.Log(this.Read(true)?.values?.[this.Index()] ?? -1);
    Debug.Log(this.Text(true)?.length ?? -1);
    Debug.Log(this.Text(false)?.length ?? -1);
    Debug.Log(this.Item(false)?.grade ?? -1);
    Debug.Log(this.Item(true)?.grade ?? -1);
    Debug.Log(this.Pair(this.Before(), this.Read(true)?.leaf.value ?? -1));
    Debug.Log(false ? this.Read(true)?.leaf.value ?? -1 : 0);
    let i = 0;
    while (this.Read(i++ < 2)?.values.length) { Debug.Log(i); }
    Debug.Log(this.reads);
    const _optional = 99;
    Debug.Log(_optional);
    const missing = this.Bucket(false);
    Debug.Log(missing.items?.[this.Index()] ?? -1);
    const bucket = this.Bucket(true);
    const alias = bucket;
    Debug.Log(alias.items?.[this.Index()] ?? -1);
    bucket.items = undefined;
    Debug.Log(alias.items?.length ?? -1);
    let text: string | undefined = undefined;
    if ((text = this.Text(true)) != null) { Debug.Log(text.length); }
    if (null != (text = this.Text(false))) { Debug.Log(text.length); }
  }
}
