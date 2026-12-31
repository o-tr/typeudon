import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
interface RemovedContract { read(): number }
class RemovedHelper implements RemovedContract {
  read(): number { return 1; }
}
function removedConstruction(): void { new RemovedHelper(); }
function removedOptionalDelete(target: { value?: number }): void {
  delete target.value;
}
async function removedAsyncTask(): Promise<void> {}
function removedRestInput(...values: number[]): void {}
function selectedOrder(first: number, second: number): number {
  Debug.Log("live");
  return first * 10 + second;
}
function nextArgument(value: number): number {
  Debug.Log(value);
  return value;
}
@UdonBehaviour()
class DeadFunctions extends TypeUdonBehaviour {
  Start(): void {
    Debug.Log(selectedOrder(nextArgument(1), nextArgument(2)));
    Debug.Log(selectedOrder(nextArgument(3), nextArgument(4)));
  }
}
