import { SystemArray } from "@ootr/typeudon/stubs/SystemTypes";
import type { UdonInt } from "@ootr/typeudon/stubs/UdonTypes";
import { Debug } from "@ootr/typeudon/stubs/UnityTypes";
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";

@UdonBehaviour()
export class SystemArrayExample extends TypeUdonBehaviour {
  private trace = 0;
  private sourceIndex(): UdonInt { this.trace = this.trace * 10 + 1; return 0n as UdonInt; }
  private destinationIndex(): UdonInt { this.trace = this.trace * 10 + 2; return 1n as UdonInt; }
  private count(): UdonInt { this.trace = this.trace * 10 + 3; return 2n as UdonInt; }
  private log(bytes: Uint8Array): void {
    for (let i = 0; i < bytes.length; i += 1) Debug.Log(bytes[i]);
  }
  Start(): void {
    const source = new Uint8Array(6);
    for (let i = 0; i < source.length; i += 1) source[i] = i + 1;
    const destination = new Uint8Array(6);
    SystemArray.Copy(source, destination, 6n as UdonInt);
    this.log(destination);
    const alias = destination;
    SystemArray.Copy(destination, 0n as UdonInt, alias, 1n as UdonInt, 5n as UdonInt);
    this.log(destination);
    SystemArray.Copy(alias, 1n as UdonInt, destination, 0n as UdonInt, 5n as UdonInt);
    this.log(alias);

    SystemArray.ConstrainedCopy(source, 2n as UdonInt, destination, 1n as UdonInt, 3n as UdonInt);
    this.log(destination);
    SystemArray.Clear(alias, 2n as UdonInt, 2n as UdonInt);
    this.log(destination);
    SystemArray.Reverse(alias, 1n as UdonInt, 4n as UdonInt);
    this.log(destination);
    SystemArray.Reverse(destination);
    this.log(alias);

    SystemArray.Copy(source, 6n as UdonInt, destination, 6n as UdonInt, 0n as UdonInt);
    SystemArray.ConstrainedCopy(source, 6n as UdonInt, destination, 6n as UdonInt, 0n as UdonInt);
    SystemArray.Clear(destination, 6n as UdonInt, 0n as UdonInt);
    SystemArray.Reverse(destination, 6n as UdonInt, 0n as UdonInt);
    this.log(destination);

    SystemArray.Copy(source, this.sourceIndex(), destination, this.destinationIndex(), this.count());
    Debug.Log(this.trace);
    this.log(destination);
    Debug.Log(alias === destination);
    Debug.Log(source.length);
    Debug.Log(destination.length);
    const empty = new Uint8Array(0);
    SystemArray.Copy(empty, empty, 0n as UdonInt);
    SystemArray.Clear(empty, 0n as UdonInt, 0n as UdonInt);
    SystemArray.Reverse(empty);
    Debug.Log(empty.length);
  }
}
