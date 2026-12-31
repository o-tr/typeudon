import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class StringTransform extends TypeUdonBehaviour {
  private Case(value: string, other: string): void {
    Debug.Log(value.toLowerCase());
    Debug.Log(value.toUpperCase());
    Debug.Log(value ? "present" : "empty");
    Debug.Log(value === other);
    Debug.Log((value + "!").toUpperCase());
    Debug.Log(value.slice(1).toLowerCase());
  }
  private Trim(value: string): void {
    Debug.Log("[" + value.trim() + "]");
    Debug.Log("[" + value.trimStart() + "]");
    Debug.Log("[" + value.trimEnd() + "]");
  }
  Start() {
    this.Case("HeLLo World", "HeLLo World");
    this.Case("GoodBYE", "other");
    this.Case("", "not empty");
    this.Trim(" \thi\r\n ");
    this.Trim("\uFEFFhello\uFEFF");
    this.Trim("\u0085 hi \u0085");
    this.Trim("\u180E hi \u180E");
    this.Trim("\u200B hi \u200B");
    this.Trim(" \t😀\n ");
    const half = " " + "😀".slice(0, 1) + " ";
    Debug.Log(half.trim().length);
    Debug.Log(half.trim().charCodeAt(0));
    Debug.Log(half.trimStart().length);
    Debug.Log(half.trimEnd().length);
    this.Case("\u0000\u0001\u0002\u0003\u0004\u0005\u0006\u0007\b\t\n\u000b\f\r\u000e\u000f\u0010\u0011\u0012\u0013\u0014\u0015\u0016\u0017\u0018\u0019\u001a\u001b\u001c\u001d\u001e\u001f !\"#$%&'()*+,-./0123456789:;<=>?@ABCDEFGHIJKLMNOPQRSTUVWXYZ[\\]^_`abcdefghijklmnopqrstuvwxyz{|}~\u007f", "different");
    this.Trim("\t\n\u000b\f\r \u00a0\u1680\u2000\u2001\u2002\u2003\u2004\u2005\u2006\u2007\u2008\u2009\u200a\u2028\u2029\u202f\u205f\u3000\ufeffX\t\n\u000b\f\r \u00a0\u1680\u2000\u2001\u2002\u2003\u2004\u2005\u2006\u2007\u2008\u2009\u200a\u2028\u2029\u202f\u205f\u3000\ufeff");
    this.Trim(" 𐀠 ");
    this.Trim("");
    this.Trim("  ");
    Debug.Log(" \uFEFFhello\uFEFF ".trim().toUpperCase());
  }
}
