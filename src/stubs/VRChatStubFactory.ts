import type { UdonInt } from "./UdonTypes.js";
import type { VRCPlayerApi } from "./VRChatTypes.js";

export type MockVRCStation = {
  isOccupied: boolean;

  occupant: VRCPlayerApi;

  useStation(player: VRCPlayerApi): void;

  exitStation(player: VRCPlayerApi): void;
};

export declare class VRChatStubFactory {
  static createMockVRCPlayerApi(
    playerId: UdonInt,
    displayName: string,
    isMaster?: boolean,
    isLocal?: boolean,
  ): VRCPlayerApi;
  static createMockVRCStation(): MockVRCStation;
}
