import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Holder {
    value: bigint = -18446744073709551616n;
    replace(value: bigint): bigint { const old = this.value; this.value = value; return old; }
}
@UdonBehaviour()
class BigintStorage extends TypeUdonBehaviour {
    echo(value: bigint): bigint { return value; }
    Start(): void {
        let value: bigint = 18446744073709551616n;
        const saved = value;
        value = 18446744073709551617n;
        Debug.Log(saved !== value);
        Debug.Log(saved === 0x10000000000000000n);
        Debug.Log(0b1000n === 0o10n);
        Debug.Log(1_000_000n === 1000000n);
        Debug.Log(-0n === 0n);
        const zero = 0n;
        const one = 1n;
        Debug.Log(!zero);
        Debug.Log(!one);
        Debug.Log(this.echo(saved));
        Debug.Log(this.echo(value));
        Debug.Log(this.echo(-18446744073709551617n));
        const holder = new Holder();
        Debug.Log(holder.replace(value));
        Debug.Log(holder.value === value);
        const values: bigint[] = [saved, value];
        values.push(-1n);
        for (const item of values) Debug.Log(`big=${item}`);
        Debug.Log(values.pop() === -1n);
        Debug.Log(values.length);
        let maybe: bigint | undefined = undefined;
        maybe = saved;
        Debug.Log(maybe === saved);
        const empty = new Array<bigint>(1);
        Debug.Log(empty[0] === undefined);
        empty[0] = saved;
        Debug.Log(empty[0] === saved);
    }
}
