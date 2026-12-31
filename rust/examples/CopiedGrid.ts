import { Debug } from "@ootr/typeudon/stubs/UnityTypes";
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";

@UdonBehaviour()
export class CopiedGrid extends TypeUdonBehaviour {
  Start(): void {
    let grid: number[][] = [[1, 2], [3, 4]];
    for (let i = 0; i < 3; i++) grid = grid.slice();
    Debug.Log((grid[0] ?? [])[1]);
  }
}
