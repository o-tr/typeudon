import { Debug } from "@ootr/typeudon/stubs/UnityTypes";
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";

@UdonBehaviour()
export class VaryingCallFanout extends TypeUdonBehaviour {
  Start(): void { this.BranchA(3); }
  private BranchA(value: number): void { this.BranchB(value * 2); this.BranchB(value * 2 + 1); }
  private BranchB(value: number): void { this.BranchC(value * 2); this.BranchC(value * 2 + 1); }
  private BranchC(value: number): void { this.BranchD(value * 2); this.BranchD(value * 2 + 1); }
  private BranchD(value: number): void { this.BranchE(value * 2); this.BranchE(value * 2 + 1); }
  private BranchE(value: number): void { this.BranchF(value * 2); this.BranchF(value * 2 + 1); }
  private BranchF(value: number): void { this.BranchG(value * 2); this.BranchG(value * 2 + 1); }
  private BranchG(value: number): void { this.Observe(value * 2); this.Observe(value * 2 + 1); }
  private Observe(value: number): void { Debug.Log(value); }
}
