import { SystemArray } from "@ootr/typeudon/stubs/SystemTypes";
import type { UdonInt } from "@ootr/typeudon/stubs/UdonTypes";
import { Debug } from "@ootr/typeudon/stubs/UnityTypes";
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";

@UdonBehaviour()
export class JsArrayCopy extends TypeUdonBehaviour {
  make(): number[] { return [1, 2]; }

  Start(): void {
    const holes = new Array<number | undefined>(4);
    const destination: (number | undefined)[] = [10, 20, 30, 40];
    const alias = destination;
    Debug.Log(alias[0] ?? -1);
    Debug.Log(alias[3] ?? -1);
    SystemArray.Copy(holes, destination, 4n as UdonInt);
    Debug.Log(alias[0] ?? -1);
    Debug.Log(alias[3] ?? -1);
    Debug.Log(destination.length);
    Debug.Log(alias === destination);

    const source: (number | undefined)[] = [5, undefined, 7, undefined];
    SystemArray.Copy(source, 0n as UdonInt, destination, 0n as UdonInt, 4n as UdonInt);
    Debug.Log(alias[0] ?? -1);
    Debug.Log(alias[1] ?? -1);
    Debug.Log(alias[2] ?? -1);
    Debug.Log(alias[3] ?? -1);

    SystemArray.Copy(destination, 0n as UdonInt, alias, 1n as UdonInt, 3n as UdonInt);
    Debug.Log(destination[0] ?? -1);
    Debug.Log(destination[1] ?? -1);
    Debug.Log(destination[2] ?? -1);
    Debug.Log(destination[3] ?? -1);
    SystemArray.Copy(alias, 1n as UdonInt, destination, 0n as UdonInt, 3n as UdonInt);
    Debug.Log(alias[0] ?? -1);
    Debug.Log(alias[1] ?? -1);
    Debug.Log(alias[2] ?? -1);
    Debug.Log(alias[3] ?? -1);

    SystemArray.Copy(holes, 1n as UdonInt, alias, 1n as UdonInt, 2n as UdonInt);
    Debug.Log(destination[0] ?? -1);
    Debug.Log(destination[1] ?? -1);
    Debug.Log(destination[2] ?? -1);
    Debug.Log(destination[3] ?? -1);
    SystemArray.Copy(source, 4n as UdonInt, destination, 4n as UdonInt, 0n as UdonInt);
    Debug.Log(source.length);
    Debug.Log(destination.length);
    Debug.Log(alias[3] ?? -1);

    const factoryDestination = this.make();
    const factoryAlias = factoryDestination;
    SystemArray.Copy([3, 4], factoryDestination, 2n as UdonInt);
    Debug.Log(factoryAlias[0] ?? -1);
    Debug.Log(factoryAlias[1] ?? -1);
    Debug.Log(factoryAlias === factoryDestination);
  }
}
