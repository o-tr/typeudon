// Signature strings: see the naming-rule note at the top of UdonBehaviour.ts.
import { UdonExtern, UdonStub } from "./UdonDecorators.js";
import type {
  NetworkEventTarget,
  UdonFloat,
  UdonInt,
  UdonLong,
} from "./UdonTypes.js";
import { EventTiming } from "./UdonTypes.js";
import {
  type Collider,
  GameObject,
  refuseProperties,
  type Transform,
  undocumentedMember,
} from "./UnityTypes.js";
import type { SerializationResult, VRCPlayerApi } from "./VRChatTypes.js";

type UdonInputEventArgs = unknown;
type VRCVideoError = unknown;
type VRCImageDownloadResult = unknown;
type VRCStringDownloadResult = unknown;
type VRCControllerColliderHit = unknown;
type VRCDeserializationResult = unknown;

@UdonStub("UdonSharp.UdonSharpBehaviour")
export class TypeUdonBehaviour {
  // The GameObject a behaviour sits on, made on first use as a fresh, active one.
  #gameObject: GameObject | undefined;

  get gameObject(): GameObject {
    this.#gameObject ??= new GameObject();
    return this.#gameObject;
  }

  get transform(): Transform {
    return this.gameObject.transform;
  }

  GetProgramVariable(_name: string): unknown {
    return null;
  }

  SetProgramVariable(_name: string, _value: unknown): void {}

  SendCustomEvent(_eventName: string): void {}

  SendCustomNetworkEvent(
    _target: NetworkEventTarget,
    _eventName: string,
  ): void {}

  @UdonExtern({
    signature:
      "VRCUdonCommonInterfacesIUdonEventReceiver.__SendCustomEventDelayedSeconds__SystemString_SystemSingle_VRCUdonCommonEnumsEventTiming__SystemVoid",
  })
  SendCustomEventDelayedSeconds(
    _eventName: string,
    _delaySeconds: UdonFloat,
    _eventTiming: EventTiming = EventTiming.Update,
  ): void {}

  @UdonExtern({
    signature:
      "VRCUdonCommonInterfacesIUdonEventReceiver.__SendCustomEventDelayedFrames__SystemString_SystemInt32_VRCUdonCommonEnumsEventTiming__SystemVoid",
  })
  SendCustomEventDelayedFrames(
    _eventName: string,
    _delayFrames: UdonInt,
    _eventTiming: EventTiming = EventTiming.Update,
  ): void {}

  DisableInteractive: boolean = false;

  declare InteractionText: string | null;

  protected static VRCInstantiate<T>(_original: T): T {
    return _original;
  }

  RequestSerialization(): void {}

  GetUdonTypeID(): UdonLong {
    throw undocumentedMember("TypeUdonBehaviour.GetUdonTypeID");
  }

  static GetUdonTypeID<_T extends TypeUdonBehaviour>(): UdonLong {
    throw undocumentedMember("TypeUdonBehaviour.GetUdonTypeID");
  }

  GetUdonTypeName(): string {
    throw undocumentedMember("TypeUdonBehaviour.GetUdonTypeName");
  }

  static GetUdonTypeName<_T extends TypeUdonBehaviour>(): string {
    throw undocumentedMember("TypeUdonBehaviour.GetUdonTypeName");
  }

  Start(): void {}
  Awake(): void {}
  Update(): void {}
  LateUpdate(): void {}
  FixedUpdate(): void {}
  Reset(): void {}
  PostLateUpdate(): void {}
  Interact(): void {}

  OnAudioFilterRead(_data: UdonFloat[], _channels: UdonInt): void {}
  OnDrawGizmos(): void {}
  OnDrawGizmosSelected(): void {}
  OnValidate(): void {}

  OnAvatarChanged(_player: VRCPlayerApi): void {}
  OnAvatarEyeHeightChanged(
    _player: VRCPlayerApi,
    _prevEyeHeightAsMeters: number,
  ): void {}
  OnDrop(): void {}

  OnOwnershipTransferred(_player: VRCPlayerApi): void {}

  OnPickup(): void {}
  OnPickupUseDown(): void {}
  OnPickupUseUp(): void {}
  OnPersistenceUsageUpdated(): void {}

  OnPlayerJoined(_player: VRCPlayerApi): void {}
  OnPlayerLeft(_player: VRCPlayerApi): void {}
  // Event: https://creators.vrchat.com/worlds/udon/persistence/player-data/
  OnPlayerRestored(_player: VRCPlayerApi): void {}
  OnSpawn(): void {}
  OnStationEntered(_player: VRCPlayerApi): void {}
  OnStationExited(_player: VRCPlayerApi): void {}

  OnVideoEnd(): void {}
  OnVideoError(_videoError: VRCVideoError): void {}
  OnVideoLoop(): void {}
  OnVideoPause(): void {}
  OnVideoPlay(): void {}
  OnVideoReady(): void {}
  OnVideoStart(): void {}

  OnPreSerialization(): void {}
  OnDeserialization(_result: VRCDeserializationResult): void {}

  OnPlayerTriggerEnter(_player: VRCPlayerApi): void {}
  OnPlayerTriggerExit(_player: VRCPlayerApi): void {}
  OnPlayerTriggerStay(_player: VRCPlayerApi): void {}

  OnPlayerCollisionEnter(_player: VRCPlayerApi): void {}
  OnPlayerCollisionExit(_player: VRCPlayerApi): void {}
  OnPlayerCollisionStay(_player: VRCPlayerApi): void {}

  OnPlayerParticleCollision(_player: VRCPlayerApi): void {}
  OnControllerColliderHitPlayer(_hit: VRCControllerColliderHit): void {}
  OnPlayerRespawn(_player: VRCPlayerApi): void {}

  OnImageLoadSuccess(_result: VRCImageDownloadResult): void {}
  OnImageLoadError(_result: VRCImageDownloadResult): void {}
  OnStringLoadSuccess(_result: VRCStringDownloadResult): void {}
  OnStringLoadError(_result: VRCStringDownloadResult): void {}

  OnPostSerialization(_result: SerializationResult): void {}

  OnOwnershipRequest(
    _requester: VRCPlayerApi,
    _newOwner: VRCPlayerApi,
  ): boolean {
    return true;
  }

  OnAnimatorIK(_layerIndex: UdonInt): void {}
  OnAnimatorMove(): void {}
  OnBecameInvisible(): void {}
  OnBecameVisible(): void {}
  OnCollisionEnter(_other: unknown): void {}
  OnCollisionEnter2D(_other: unknown): void {}
  OnCollisionExit(_other: unknown): void {}
  OnCollisionExit2D(_other: unknown): void {}
  OnCollisionStay(_other: unknown): void {}
  OnCollisionStay2D(_other: unknown): void {}
  OnControllerColliderHit(_hit: unknown): void {}
  OnDestroy(): void {}
  OnDisable(): void {}
  OnEnable(): void {}
  OnInputMethodChanged(_inputMethod: unknown): void {}
  OnJointBreak(_breakForce: number): void {}
  OnJointBreak2D(_brokenJoint: unknown): void {}
  OnLanguageChanged(_language: string): void {}
  OnMasterTransferred(_newMaster: VRCPlayerApi): void {}
  OnMouseDown(): void {}
  OnMouseDrag(): void {}
  OnMouseEnter(): void {}
  OnMouseExit(): void {}
  OnMouseOver(): void {}
  OnMouseUp(): void {}
  OnMouseUpAsButton(): void {}
  OnParticleCollision(_other: GameObject): void {}
  OnParticleTrigger(): void {}
  OnPlayerDataStorageExceeded(_player: VRCPlayerApi): void {}
  OnPlayerDataStorageWarning(_player: VRCPlayerApi): void {}
  OnPlayerObjectStorageExceeded(_player: VRCPlayerApi): void {}
  OnPlayerObjectStorageWarning(_player: VRCPlayerApi): void {}
  OnPlayerSuspendChanged(_player: VRCPlayerApi): void {}
  OnPostRender(): void {}
  OnPreCull(): void {}
  OnPreRender(): void {}
  OnRenderImage(_src: unknown, _dest: unknown): void {}
  OnRenderObject(): void {}
  OnScreenUpdate(_data: unknown): void {}
  OnTransformChildrenChanged(): void {}
  OnTransformParentChanged(): void {}
  OnTriggerEnter(_other: Collider): void {}
  OnTriggerEnter2D(_other: unknown): void {}
  OnTriggerExit(_other: Collider): void {}
  OnTriggerExit2D(_other: unknown): void {}
  OnTriggerStay(_other: Collider): void {}
  OnTriggerStay2D(_other: unknown): void {}
  OnVRCCameraSettingsChanged(_camera: unknown): void {}
  OnVRCPlusMassGift(_gifter: VRCPlayerApi, _numGifts: UdonInt): void {}
  OnVRCQualitySettingsChanged(): void {}
  OnWillRenderObject(): void {}

  MidiNoteOn(_channel: UdonInt, _number: UdonInt, _velocity: UdonInt): void {}
  MidiNoteOff(_channel: UdonInt, _number: UdonInt, _velocity: UdonInt): void {}
  MidiControlChange(
    _channel: UdonInt,
    _number: UdonInt,
    _value: UdonInt,
  ): void {}

  InputJump(_value: boolean, _args: UdonInputEventArgs): void {}
  InputUse(_value: boolean, _args: UdonInputEventArgs): void {}
  InputGrab(_value: boolean, _args: UdonInputEventArgs): void {}
  InputDrop(_value: boolean, _args: UdonInputEventArgs): void {}
  InputMoveHorizontal(_value: number, _args: UdonInputEventArgs): void {}
  InputMoveVertical(_value: number, _args: UdonInputEventArgs): void {}
  InputLookHorizontal(_value: number, _args: UdonInputEventArgs): void {}
  InputLookVertical(_value: number, _args: UdonInputEventArgs): void {}
}

refuseProperties(TypeUdonBehaviour, ["InteractionText"]);
