import { UdonTypeConverters } from "./UdonTypes.js";
import { VRCPlayerApi } from "./VRChatTypes.js";

class MockVRCStation {
  constructor() {
    this.emptyPlayer = new VRCPlayerApi(
      UdonTypeConverters.toUdonInt(BigInt("-1")),
      "",
      false,
      false,
      false,
    );
    this._occupant = this.emptyPlayer;
  }

  get isOccupied() {
    return this._occupant.isValid;
  }

  get occupant() {
    return this._occupant;
  }

  useStation(player) {
    if (this._occupant.isValid) {
      throw new Error("Cannot use station: station is already occupied");
    }
    this._occupant = player;
  }

  exitStation(player) {
    if (!this._occupant.isValid) {
      throw new Error("Cannot exit station: station is not occupied");
    }
    if (this._occupant.playerId !== player.playerId) {
      throw new Error(
        "Cannot exit station: player is not the current occupant",
      );
    }
    this._occupant = this.emptyPlayer;
  }
}

export class VRChatStubFactory {
  static createMockVRCPlayerApi(
    playerId,
    displayName,
    isMaster = false,
    isLocal = false,
  ) {
    return new VRCPlayerApi(playerId, displayName, isMaster, isLocal, true);
  }

  static createMockVRCStation() {
    return new MockVRCStation();
  }
}
