import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
function KeepDescriptor(_target: object, _key: string, descriptor: PropertyDescriptor): PropertyDescriptor { return descriptor; }
class Counter {
  constructor(public value: number) {}
  Alternate(other: Counter, n: number): number {
    const own = this.value;
    if (n === 0) return own;
    const child = other.Alternate(this, n - 1);
    return child + this.value * 10 + own;
  }
  Branch(n: number): number {
    const own = this.value;
    if (n <= 1) return own;
    const left = this.Branch(n - 1);
    return left + this.Branch(n - 2) + (this.value - own);
  }
}
@UdonBehaviour()
class RecursiveFrames extends TypeUdonBehaviour {
  @KeepDescriptor
  Sum(n: number): number { if (n <= 0) return 0; const tail = this.Sum(n - 1); return n + tail; }
  Fib(n: number): number { if (n <= 1) return 1; return this.Fib(n - 1) + this.Fib(n - 2); }
  Even(n: number): boolean { if (n === 0) return true; return this.Odd(n - 1); }
  Odd(n: number): boolean { if (n === 0) return false; return this.Even(n - 1); }
  Maybe(n: number): number | undefined { if (n === 0) return; const saved = this.Maybe(n - 1); return (saved ?? 0) + n; }
  Append(n: number, values: number[]): void { values.push(n); if (n > 0) this.Append(n - 1, values); values.push(n + 10); }
  KeepNumber(value: number, n: number): number { if (n > 0) this.KeepNumber(n, n - 1); return value; }
  Defaults(n: number, value: number = n + 1): number { if (n === 0) return value; return this.Defaults(n - 1) + value; }
  Text(n: number): string { if (n === 0) return ""; return `${n}` + this.Text(n - 1); }
  Echo(value: bigint, n: number): bigint { const saved = value; if (n > 0) this.Echo(1n, n - 1); return saved; }
  Start(): void {
    Debug.Log(1 / this.KeepNumber(-0, 3));
    Debug.Log(this.KeepNumber(0 / 0, 3));
    Debug.Log(this.KeepNumber(1 / 0, 3));
    Debug.Log(this.Defaults(4));
    Debug.Log(this.Text(3));
    Debug.Log(`${this.Echo(9007199254740993n, 3)}`);
    Debug.Log(this.Sum(10));
    Debug.Log(this.Fib(5));
    Debug.Log(this.Fib(6));
    Debug.Log(this.Even(8));
    Debug.Log(this.Odd(8));
    Debug.Log(this.Maybe(4));
    Debug.Log(this.Maybe(0));
    const a = new Counter(2);
    const b = new Counter(3);
    Debug.Log(a.Alternate(b, 4));
    Debug.Log(b.Alternate(a, 3));
    Debug.Log(new Counter(2).Branch(5));
    Debug.Log(new Counter(3).Branch(4));
    const values: number[] = [];
    this.Append(3, values);
    for (const value of values) Debug.Log(value);
  }
}
