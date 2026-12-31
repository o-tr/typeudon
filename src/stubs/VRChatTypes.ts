import {
  createNullableReferenceSlots,
  getReferenceSlot,
  referenceSlotsLength,
  setReferenceSlot,
} from "./NativeReferenceArray.js";
import { UdonExtern, UdonStub } from "./UdonDecorators.js";
import type { UdonDouble, UdonFloat, UdonInt } from "./UdonTypes.js";
import type { GameObject, Transform } from "./UnityTypes.js";
import {
  activeAndEnabled,
  Component,
  type ForceMode,
  type Quaternion,
  refuseProperties,
  undocumentedMember,
  type Vector3,
} from "./UnityTypes.js";
import { UnmeasuredBehaviorError } from "./VrcJsonParser.js";

export { VRChatStubFactory } from "./VRChatStubFactory.js";

@UdonStub("UnityEngine.HumanBodyBones")
export class HumanBodyBones {}

@UdonStub("VRC.SDKBase.VRCPlayerApi+TrackingDataType")
export class TrackingDataType {}

@UdonStub("VRC.SDKBase.VRCPlayerApi+TrackingData")
export class TrackingData {
  @UdonExtern("position")
  declare position: Vector3;
  @UdonExtern("rotation")
  declare rotation: Quaternion;
}

// Fields: https://creators.vrchat.com/worlds/udon/networking/network-details/ (`OnPostSerialization`).
@UdonStub("VRC.Udon.Common.SerializationResult")
export class SerializationResult {
  @UdonExtern("success")
  declare readonly success: boolean;
  @UdonExtern("byteCount")
  declare readonly byteCount: UdonInt;
}

// A JavaScript array is not this array: `VRCPlayerApi[]` in C# has a fixed length, starts with every
// slot null and faults on an index outside it, so it is a class of its own, as `TransformArray` is.
@UdonStub("VRC.SDKBase.VRCPlayerApi[]")
export class VRCPlayerApiArray {
  readonly #slots: (VRCPlayerApi | null)[];

  constructor(length: UdonInt) {
    this.#slots = createNullableReferenceSlots<VRCPlayerApi>(length);
  }

  get Length(): UdonInt {
    return referenceSlotsLength(this.#slots);
  }

  Get(index: UdonInt): VRCPlayerApi | null {
    return getReferenceSlot(this.#slots, index);
  }

  Set(index: UdonInt, value: VRCPlayerApi | null): void {
    setReferenceSlot(this.#slots, index, value);
  }
}

/**
 * VRChat-host-only persistence. Calling these methods in the Node stub does
 * not simulate a store. Use the host only after OnPlayerRestored.
 * Members: https://creators.vrchat.com/worlds/udon/persistence/player-data/
 */
@UdonStub("VRC.SDK3.Persistence.PlayerData")
export class PlayerData {
  static HasKey(_player: VRCPlayerApi, _key: string): boolean {
    throw new UnmeasuredBehaviorError("PlayerData.HasKey outside VRChat");
  }

  static SetInt(_key: string, _value: UdonInt): void {
    throw new UnmeasuredBehaviorError("PlayerData.SetInt outside VRChat");
  }

  // Undefined represents the SDK's false result, not the value written to its out argument.
  static TryGetInt(_player: VRCPlayerApi, _key: string): UdonInt | undefined {
    throw new UnmeasuredBehaviorError("PlayerData.TryGetInt outside VRChat");
  }
}

@UdonStub("VRC.SDKBase.VRCPlayerApi")
export class VRCPlayerApi {
  private static players: VRCPlayerApi[] = [];

  static GetPlayerCount(): UdonInt {
    return BigInt(VRCPlayerApi.players.length) as UdonInt;
  }

  // The host fills the caller's array with the players it lists and returns that same array; slots past the
  // player count are not written. The documentation states neither an order nor what happens to an array
  // shorter than the player count, so the stub lists players in the order the host registered them and refuses
  // a short array.
  static GetPlayers(players: VRCPlayerApiArray): VRCPlayerApiArray {
    const count = VRCPlayerApi.players.length;
    if (Number(players.Length) < count) {
      throw new UnmeasuredBehaviorError(
        "GetPlayers into an array shorter than the player count",
      );
    }
    for (let i = 0; i < count; i += 1) {
      const player = VRCPlayerApi.players[i];
      if (player !== undefined) players.Set(BigInt(i) as UdonInt, player);
    }
    return players;
  }

  static GetPlayerById(playerId: UdonInt): VRCPlayerApi | null {
    for (const player of VRCPlayerApi.players) {
      if (player.playerId === playerId) {
        return player;
      }
    }
    return null;
  }

  readonly playerId: UdonInt;

  readonly displayName: string | null;

  readonly isMaster: boolean;

  readonly isLocal: boolean;

  isValid: boolean;

  GetPosition(): Vector3 {
    throw new Error("VRChat runtime required for VRCPlayerApi.GetPosition");
  }

  TeleportTo(_position: Vector3, _rotation: Quaternion): void {}

  GetRotation(): Quaternion {
    throw new Error("VRChat runtime required for VRCPlayerApi.GetRotation");
  }

  GetVelocity(): Vector3 {
    throw new Error("VRChat runtime required for VRCPlayerApi.GetVelocity");
  }

  IsOwner(_gameObject: GameObject): boolean {
    throw undocumentedMember("VRCPlayerApi.IsOwner");
  }

  Immobilize(_immobilize: boolean): void {}

  UseLegacyLocomotion(): void {}

  GetWalkSpeed(): UdonFloat {
    throw undocumentedMember("VRCPlayerApi.GetWalkSpeed");
  }

  GetRunSpeed(): UdonFloat {
    throw undocumentedMember("VRCPlayerApi.GetRunSpeed");
  }

  GetStrafeSpeed(): UdonFloat {
    throw undocumentedMember("VRCPlayerApi.GetStrafeSpeed");
  }

  GetJumpImpulse(): UdonFloat {
    throw undocumentedMember("VRCPlayerApi.GetJumpImpulse");
  }

  GetGravityStrength(): UdonFloat {
    throw undocumentedMember("VRCPlayerApi.GetGravityStrength");
  }

  SetWalkSpeed(_speed: UdonFloat): void {}

  SetRunSpeed(_speed: UdonFloat): void {}

  SetStrafeSpeed(_speed: UdonFloat): void {}

  SetJumpImpulse(_impulse: UdonFloat): void {}

  SetGravityStrength(_strength: UdonFloat): void {}

  EnablePickups(_enable: boolean): void {}

  SetVelocity(_velocity: Vector3): void {}

  GetBonePosition(_bone: HumanBodyBones): Vector3 {
    throw new Error("VRChat runtime required for VRCPlayerApi.GetBonePosition");
  }

  GetBoneRotation(_bone: HumanBodyBones): Quaternion {
    throw new Error("VRChat runtime required for VRCPlayerApi.GetBoneRotation");
  }

  GetTrackingData(_type: TrackingDataType): TrackingData {
    throw undocumentedMember("VRCPlayerApi.GetTrackingData");
  }

  IsUserInVR(): boolean {
    throw undocumentedMember("VRCPlayerApi.IsUserInVR");
  }

  constructor(
    playerId: UdonInt,
    displayName: string,
    isMaster: boolean = false,
    isLocal: boolean = false,
    isValid: boolean = true,
  ) {
    this.playerId = playerId;
    this.displayName = displayName;
    this.isMaster = isMaster;
    this.isLocal = isLocal;
    this.isValid = isValid;
  }
}

export enum VRCPickupAutoHoldMode {
  AutoDetect = 0,
  Sometimes = 1,
  No = 2,
  Yes = 3,
}

export enum VRCPickupOrientation {
  Any = 0,
  Grip = 1,
  Gun = 2,
}

@UdonStub("VRC.SDK3.Components.VRCPickup")
export class VRCPickup extends Component {
  enabled: boolean = true;
  get isActiveAndEnabled(): boolean {
    return activeAndEnabled(this);
  }
  declare pickupable: boolean;
  declare DisallowTheft: boolean;
  declare allowManipulationWhenEquipped: boolean;
  declare proximity: UdonFloat;
  // The VRCPickup page (https://creators.vrchat.com/worlds/components/vrc_pickup/) lists `Proximity` (read-only) beside the writable `proximity`.
  declare readonly Proximity: UdonFloat;
  declare ThrowVelocityBoostMinSpeed: UdonFloat;
  declare ThrowVelocityBoostScale: UdonFloat;
  declare AutoHold: VRCPickupAutoHoldMode;
  declare orientation: VRCPickupOrientation;
  declare MomentumTransferMethod: ForceMode;
  declare readonly IsHeld: boolean;
  declare InteractionText: string | null;
  declare UseText: string | null;
  ExactGrip: Transform | null = null;
  ExactGun: Transform | null = null;
}

refuseProperties(VRCPickup, [
  "pickupable",
  "DisallowTheft",
  "allowManipulationWhenEquipped",
  "proximity",
  "Proximity",
  "ThrowVelocityBoostMinSpeed",
  "ThrowVelocityBoostScale",
  "AutoHold",
  "orientation",
  "MomentumTransferMethod",
  "IsHeld",
  "InteractionText",
  "UseText",
]);

@UdonStub("VRC.SDK3.Components.VRCStation")
export class VRCStation extends Component {
  enabled: boolean = true;
  get isActiveAndEnabled(): boolean {
    return activeAndEnabled(this);
  }
  declare canUseStationFromStation: boolean;
  declare disableStationExit: boolean;
  declare readonly seated: boolean;
  stationEnterPlayerLocation: Transform | null = null;
  stationExitPlayerLocation: Transform | null = null;
}

// The UdonSharp VRChat API page states a default of true for `canUseStationFromStation` and `seated`, and none for `disableStationExit`; all three refuse because the stub does not model station state.
refuseProperties(VRCStation, [
  "canUseStationFromStation",
  "disableStationExit",
  "seated",
]);

@UdonStub("VRC.SDK3.Components.VRCObjectSync")
export class VRCObjectSync extends Component {
  enabled: boolean = true;
  get isActiveAndEnabled(): boolean {
    return activeAndEnabled(this);
  }
}

@UdonStub("VRC.SDK3.Components.VRCPortalMarker")
export class VRCPortalMarker extends Component {
  enabled: boolean = true;
  get isActiveAndEnabled(): boolean {
    return activeAndEnabled(this);
  }
  roomId: string | null = null;
}

@UdonStub("VRC.SDK3.Components.VRCAvatarPedestal")
export class VRCAvatarPedestal extends Component {
  enabled: boolean = true;
  get isActiveAndEnabled(): boolean {
    return activeAndEnabled(this);
  }
  declare ChangeAvatarsOnUse: boolean;
  declare scale: UdonFloat;
  declare blueprintId: string | null;
  Placement: Transform | null = null;
}

// No public page states these initial values, so they refuse.
refuseProperties(VRCAvatarPedestal, [
  "ChangeAvatarsOnUse",
  "scale",
  "blueprintId",
]);

export type VRChatNetworking = {
  localPlayer: VRCPlayerApi;
  getOwner(gameObject: GameObject): VRCPlayerApi;
  setOwner(player: VRCPlayerApi, gameObject: GameObject): void;
  isOwner(gameObject: GameObject): boolean;
};

// Members: https://creators.vrchat.com/worlds/udon/networking/network-components/ (`Master`, `IsInstanceOwner`, `IsMaster`, `IsOwner`,
// `IsNetworkSettled`, `GetServerTimeInSeconds`, `CalculateServerDeltaTime`).
@UdonStub("VRC.SDKBase.Networking")
export class Networking {
  static LocalPlayer: VRCPlayerApi | null = null;
  static IsMaster: boolean = false;
  static readonly IsInstanceOwner: boolean = false;
  static readonly IsClogged: boolean = false;
  static readonly IsNetworkSettled: boolean = false;
  static readonly Master: VRCPlayerApi | null = null;

  static GetOwner(_gameObject: GameObject): VRCPlayerApi | null {
    return null;
  }

  static SetOwner(_player: VRCPlayerApi, _gameObject: GameObject): void {}

  static IsOwner(_gameObject: GameObject): boolean;
  static IsOwner(_player: VRCPlayerApi, _gameObject: GameObject): boolean;
  static IsOwner(
    _playerOrObject: VRCPlayerApi | GameObject,
    _gameObject?: GameObject,
  ): boolean {
    return false;
  }

  static GetServerTimeInMilliseconds(): UdonInt {
    return BigInt.asIntN(32, BigInt(Date.now())) as UdonInt;
  }

  // The Node stub has neither VRChat's shared clock nor its wrap behavior.
  static GetServerTimeInSeconds(): UdonDouble {
    throw new UnmeasuredBehaviorError(
      "Networking.GetServerTimeInSeconds outside VRChat",
    );
  }

  static CalculateServerDeltaTime(
    _timeInSeconds: UdonDouble,
    _previousTimeInSeconds: UdonDouble,
  ): UdonDouble {
    throw new UnmeasuredBehaviorError(
      "Networking.CalculateServerDeltaTime outside VRChat",
    );
  }
}

// https://creators.vrchat.com/worlds/udon/networking/events/#accessing-the-sender-of-an-event
@UdonStub("VRC.SDK3.UdonNetworkCalling.NetworkCalling")
export class NetworkCalling {
  // The Node stub never runs inside a VRChat network call.
  static get CallingPlayer(): VRCPlayerApi | null {
    return null;
  }

  static get InNetworkCall(): boolean {
    return false;
  }
}

@UdonStub("VRC.SDKBase.Utilities")
export class Utilities {
  static IsValid(obj: unknown): obj is {} {
    if (obj === null || obj === undefined) {
      return false;
    }
    return !(obj instanceof VRCPlayerApi) || obj.isValid;
  }
}

@UdonStub("VRC.SDK3.Dynamics.Constraint.Components.VRCAimConstraint")
export class VRCAimConstraint extends Component {
  enabled: boolean = true;
  declare FreezeToWorld: boolean;
  declare GlobalWeight: UdonFloat;
  declare IsActive: boolean;
  declare Locked: boolean;
  declare RebakeOffsetsWhenUnfrozen: boolean;
  SmoothingFactor: UdonFloat = 0 as UdonFloat;
  SolveInLocalSpace: boolean = false;
  declare AimAxis: Vector3;
  declare RotationAtRest: Vector3;
  declare RotationOffset: Vector3;
  declare UpAxis: Vector3;
  WorldUpTransform: Transform | null = null;
  declare WorldUpVector: Vector3;
  readonly TargetTransform: Transform | null = null;
}

// RotationAtRest/RotationOffset on VRCAimConstraint and VRCLookAtConstraint, and PositionAtRest/RotationAtRest on VRCParentConstraint, are an inference
// like ScaleAtRest below: the Constraints API page names the at-rest and offset values only as examples for position and rotation constraints
// (and per-source ParentPositionOffset/ParentRotationOffset for parent constraints) and says the properties are "appropriately named"; the other classes
// follow that rule and were not measured.
refuseProperties(VRCAimConstraint, [
  "FreezeToWorld",
  "GlobalWeight",
  "IsActive",
  "Locked",
  "RebakeOffsetsWhenUnfrozen",
  "AimAxis",
  "RotationAtRest",
  "RotationOffset",
  "UpAxis",
  "WorldUpVector",
]);

@UdonStub("VRC.SDK3.Dynamics.Constraint.Components.VRCLookAtConstraint")
export class VRCLookAtConstraint extends Component {
  enabled: boolean = true;
  declare FreezeToWorld: boolean;
  declare GlobalWeight: UdonFloat;
  declare IsActive: boolean;
  declare Locked: boolean;
  declare RebakeOffsetsWhenUnfrozen: boolean;
  SmoothingFactor: UdonFloat = 0 as UdonFloat;
  SolveInLocalSpace: boolean = false;
  declare Roll: UdonFloat;
  declare RotationAtRest: Vector3;
  declare RotationOffset: Vector3;
  declare UseUpTransform: boolean;
  WorldUpTransform: Transform | null = null;
  readonly TargetTransform: Transform | null = null;
}

refuseProperties(VRCLookAtConstraint, [
  "FreezeToWorld",
  "GlobalWeight",
  "IsActive",
  "Locked",
  "RebakeOffsetsWhenUnfrozen",
  "Roll",
  "UseUpTransform",
  "RotationAtRest",
  "RotationOffset",
]);

@UdonStub("VRC.SDK3.Dynamics.Constraint.Components.VRCParentConstraint")
export class VRCParentConstraint extends Component {
  enabled: boolean = true;
  declare FreezeToWorld: boolean;
  declare GlobalWeight: UdonFloat;
  declare IsActive: boolean;
  declare Locked: boolean;
  declare RebakeOffsetsWhenUnfrozen: boolean;
  SmoothingFactor: UdonFloat = 0 as UdonFloat;
  SolveInLocalSpace: boolean = false;
  declare PositionAtRest: Vector3;
  declare RotationAtRest: Vector3;
  readonly TargetTransform: Transform | null = null;
}

refuseProperties(VRCParentConstraint, [
  "FreezeToWorld",
  "GlobalWeight",
  "IsActive",
  "Locked",
  "RebakeOffsetsWhenUnfrozen",
  "PositionAtRest",
  "RotationAtRest",
]);

@UdonStub("VRC.SDK3.Dynamics.Constraint.Components.VRCPositionConstraint")
export class VRCPositionConstraint extends Component {
  enabled: boolean = true;
  declare FreezeToWorld: boolean;
  declare GlobalWeight: UdonFloat;
  declare IsActive: boolean;
  declare Locked: boolean;
  declare RebakeOffsetsWhenUnfrozen: boolean;
  SmoothingFactor: UdonFloat = 0 as UdonFloat;
  SolveInLocalSpace: boolean = false;
  declare PositionAtRest: Vector3;
  declare PositionOffset: Vector3;
  readonly TargetTransform: Transform | null = null;
}

refuseProperties(VRCPositionConstraint, [
  "FreezeToWorld",
  "GlobalWeight",
  "IsActive",
  "Locked",
  "RebakeOffsetsWhenUnfrozen",
  "PositionAtRest",
  "PositionOffset",
]);

@UdonStub("VRC.SDK3.Dynamics.Constraint.Components.VRCRotationConstraint")
export class VRCRotationConstraint extends Component {
  enabled: boolean = true;
  declare FreezeToWorld: boolean;
  declare GlobalWeight: UdonFloat;
  declare IsActive: boolean;
  declare Locked: boolean;
  declare RebakeOffsetsWhenUnfrozen: boolean;
  SmoothingFactor: UdonFloat = 0 as UdonFloat;
  SolveInLocalSpace: boolean = false;
  declare RotationAtRest: Vector3;
  declare RotationOffset: Vector3;
  readonly TargetTransform: Transform | null = null;
}

refuseProperties(VRCRotationConstraint, [
  "FreezeToWorld",
  "GlobalWeight",
  "IsActive",
  "Locked",
  "RebakeOffsetsWhenUnfrozen",
  "RotationAtRest",
  "RotationOffset",
]);

// Every constraint class refuses all its properties except `enabled` (true, with no page behind it), SmoothingFactor (0) and SolveInLocalSpace (false), which
// https://creators.vrchat.com/common-components/constraints/ states ("By default, the smoothing factor is set to zero"; "Normally, a constraint is solved in world space") and the null reference fields.
// ScaleAtRest and ScaleOffset: the VRChat Constraints API page (https://creators.vrchat.com/common-components/constraints/constraints-api/,
// "At-Rest and Offset Values") says each constraint type has its own at-rest and offset values under the "appropriately named"
// properties and names the position and rotation ones; the scale names follow that rule. The Scale Constraint page
// (https://creators.vrchat.com/common-components/constraints/vrc-scale-constraint/) documents "Scale At Rest" and "Scale Offset".
@UdonStub("VRC.SDK3.Dynamics.Constraint.Components.VRCScaleConstraint")
export class VRCScaleConstraint extends Component {
  enabled: boolean = true;
  declare FreezeToWorld: boolean;
  declare GlobalWeight: UdonFloat;
  declare IsActive: boolean;
  declare Locked: boolean;
  declare RebakeOffsetsWhenUnfrozen: boolean;
  SmoothingFactor: UdonFloat = 0 as UdonFloat;
  SolveInLocalSpace: boolean = false;
  // Inferred names, not measured; see the comment above this class.
  declare ScaleAtRest: Vector3;
  declare ScaleOffset: Vector3;
  readonly TargetTransform: Transform | null = null;
}

refuseProperties(VRCScaleConstraint, [
  "FreezeToWorld",
  "GlobalWeight",
  "IsActive",
  "Locked",
  "RebakeOffsetsWhenUnfrozen",
  "ScaleAtRest",
  "ScaleOffset",
]);

// `VRCInstantiate(GameObject original)` is listed on https://udonsharp.docs.vrchat.com/vrchat-api/, which gives no namespace for it. The
// extern `VRCInstantiate.__Instantiate__UnityEngineGameObject__UnityEngineGameObject` is written verbatim in MIT UdonSharp
// `aecbdbb7` (`BoundInvocationExpression.cs`); no public source writes the qualifier `VRC.SDKBase.VRCInstantiate`.
@UdonStub("VRC.SDKBase.VRCInstantiate")
export class VRCInstantiate {
  static Instantiate(_obj: GameObject): GameObject {
    throw new Error("VRChat runtime required for VRCInstantiate.Instantiate");
  }
}
