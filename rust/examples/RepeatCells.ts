import { UdonBehaviour } from '@ootr/typeudon/stubs/UdonDecorators';
import { TypeUdonBehaviour } from '@ootr/typeudon/stubs/TypeUdonBehaviour';
import { Debug } from '@ootr/typeudon/stubs/UnityTypes';
@UdonBehaviour()
export class RepeatCells extends TypeUdonBehaviour {
  private cells: number[] | null = null;
  Start(): void {
    let cells = this.cells;
    if (cells === null) {
      cells = [3, 4];
      this.cells = cells;
    }
    cells[1] = (cells[1] ?? 0) + 10;
    Debug.Log(cells[0]);
    Debug.Log(cells[1]);
  }
}
