// Extern signature strings below follow the public Udon naming rule: the .NET type name without separators, then
// `.__<member>__<parameter types>__<return type>`, each type spelled without separators (the rule UdonSharp's public
// source applies, https://github.com/vrchat-community/UdonSharp at aecbdbb7fc52c6f53fec2f4d314f0c11ffddb40c, MIT, credited
// in NOTICE), with `_` between parameter types, and with the IUdonEventReceiver interface type named in place of the
// UdonBehaviour class where the rule's receiver is the interface. Each string is the name that rule gives, not a name
// copied from an SDK binary.

import { UdonExtern, UdonStub } from "./UdonDecorators.js";
import type { NetworkEventTarget, UdonFloat, UdonInt } from "./UdonTypes.js";
import { EventTiming } from "./UdonTypes.js";

@UdonStub("VRC.Udon.UdonBehaviour")
export class UdonBehaviour {
  @UdonExtern({
    signature:
      "VRCUdonCommonInterfacesIUdonEventReceiver.__GetProgramVariable__SystemString__SystemObject",
  })
  GetProgramVariable(_name: string): unknown {
    return null;
  }

  @UdonExtern({
    signature:
      "VRCUdonCommonInterfacesIUdonEventReceiver.__SetProgramVariable__SystemString_SystemObject__SystemVoid",
  })
  SetProgramVariable(_name: string, _value: object): void {}

  @UdonExtern({
    signature:
      "VRCUdonCommonInterfacesIUdonEventReceiver.__SendCustomEvent__SystemString__SystemVoid",
  })
  SendCustomEvent(_eventName: string): void {}

  @UdonExtern({
    signature:
      "VRCUdonCommonInterfacesIUdonEventReceiver.__SendCustomNetworkEvent__VRCUdonCommonInterfacesNetworkEventTarget_SystemString__SystemVoid",
  })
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

  @UdonExtern({
    signature:
      "VRCUdonCommonInterfacesIUdonEventReceiver.__RequestSerialization__SystemVoid",
  })
  RequestSerialization(): void {}
}
