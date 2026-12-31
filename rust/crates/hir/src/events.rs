//! The Udon events a behaviour can answer. Names and arguments come from the public VRChat documentation (the
//! Udon event-nodes, UdonSharp events, avatar-events and network-components pages) and, for the callbacks Unity sends, the public Unity
//! scripting reference (the 2022.3 pages for `other`, `breakForce` and `brokenJoint`); an event those pages do not list is
//! refused. The argument names of the `Input*` events, `OnAvatarChanged`, `OnAvatarEyeHeightChanged`, `OnDeserialization` and
//! the image and string load events are not given on those pages as handler parameters. The first four event groups'
//! ABI names were checked through public APIs. The load events' argument is named as the node definition names its output
//! (`IVRCImageDownload`, `IVRCStringDownload`; the compiled UdonSharp program names the heap symbol the same way), and no handler parameter
//! type for it is known, so only a handler without parameters is admitted. The
//! `OnRenderImage` names `src` and `dest` are those of the example code on the Unity 2022.3 page, not measured (its
//! parameter table says source and destination).
//! For the Unity callbacks and the other events whose arguments those checks do not cover (`other`, `hit`,
//! `layerIndex`, `data`/`channels`, `breakForce`, `brokenJoint`, `OnOwnershipTransferred`, `OnPostSerialization`,
//! `OnControllerColliderHitPlayer`), the argument name is the C# handler parameter name from those pages, assumed to equal
//! the Udon event-node output name. The C# name does not always decide the symbol, so this is an
//! unconfirmed inference.
//! The label and heap-symbol rule below follows the MIT-licensed
//! UdonSharp compiler (https://github.com/vrchat-community/UdonSharp at aecbdbb7fc52c6f53fec2f4d314f0c11ffddb40c, credited in `NOTICE`),
//! because no public page states it. The list holds no event bodies, constants or evaluation order. Entries that are
//! declared by `TypeUdonBehaviour` or inherited from Unity's `MonoBehaviour` but have no event node
//! are included so a batch cannot silently compile them as ordinary methods. An event's
//! label is `_` plus its name with a lowercase first letter, and each argument arrives in the heap
//! symbol named by the label without `_` plus the argument name with an uppercase first letter.
//! `OnVariableChange` is left out because its label carries the variable name, and
//! `Custom` and `Custom_<n>_Parameters` because their labels are chosen by the caller. The
//! `OnOwnershipRequest` UdonSharp callback returns a value, which the entry leaves in the heap
//! symbol `__returnValue` for the host (see `Event::returns_value`). Unity callbacks without a recorded Udon event are
//! recognized too, so selecting one fails instead of producing a program whose handler nothing is known to call.

pub(crate) struct EventSpec {
    pub(crate) method: &'static str,
    pub(crate) label: &'static str,
    /// Argument name and .NET type, in delivery order.
    pub(crate) arguments: &'static [(&'static str, &'static str)],
}

pub(crate) static EVENTS: &[EventSpec] = &[
    EventSpec {
        method: "Start",
        label: "_start",
        arguments: &[],
    },
    EventSpec {
        method: "Awake",
        label: "_awake",
        arguments: &[],
    },
    EventSpec {
        method: "FixedUpdate",
        label: "_fixedUpdate",
        arguments: &[],
    },
    EventSpec {
        method: "InputDrop",
        label: "_inputDrop",
        arguments: &[
            ("boolValue", "System.Boolean"),
            ("args", "VRC.Udon.Common.UdonInputEventArgs"),
        ],
    },
    EventSpec {
        method: "InputGrab",
        label: "_inputGrab",
        arguments: &[
            ("boolValue", "System.Boolean"),
            ("args", "VRC.Udon.Common.UdonInputEventArgs"),
        ],
    },
    EventSpec {
        method: "InputJump",
        label: "_inputJump",
        arguments: &[
            ("boolValue", "System.Boolean"),
            ("args", "VRC.Udon.Common.UdonInputEventArgs"),
        ],
    },
    EventSpec {
        method: "InputLookHorizontal",
        label: "_inputLookHorizontal",
        arguments: &[
            ("floatValue", "System.Single"),
            ("args", "VRC.Udon.Common.UdonInputEventArgs"),
        ],
    },
    EventSpec {
        method: "InputLookVertical",
        label: "_inputLookVertical",
        arguments: &[
            ("floatValue", "System.Single"),
            ("args", "VRC.Udon.Common.UdonInputEventArgs"),
        ],
    },
    EventSpec {
        method: "InputMoveHorizontal",
        label: "_inputMoveHorizontal",
        arguments: &[
            ("floatValue", "System.Single"),
            ("args", "VRC.Udon.Common.UdonInputEventArgs"),
        ],
    },
    EventSpec {
        method: "InputMoveVertical",
        label: "_inputMoveVertical",
        arguments: &[
            ("floatValue", "System.Single"),
            ("args", "VRC.Udon.Common.UdonInputEventArgs"),
        ],
    },
    EventSpec {
        method: "InputUse",
        label: "_inputUse",
        arguments: &[
            ("boolValue", "System.Boolean"),
            ("args", "VRC.Udon.Common.UdonInputEventArgs"),
        ],
    },
    EventSpec {
        method: "Interact",
        label: "_interact",
        arguments: &[],
    },
    EventSpec {
        method: "LateUpdate",
        label: "_lateUpdate",
        arguments: &[],
    },
    EventSpec {
        method: "MidiControlChange",
        label: "_midiControlChange",
        arguments: &[
            ("channel", "System.Int32"),
            ("number", "System.Int32"),
            ("value", "System.Int32"),
        ],
    },
    EventSpec {
        method: "MidiNoteOff",
        label: "_midiNoteOff",
        arguments: &[
            ("channel", "System.Int32"),
            ("number", "System.Int32"),
            ("velocity", "System.Int32"),
        ],
    },
    EventSpec {
        method: "MidiNoteOn",
        label: "_midiNoteOn",
        arguments: &[
            ("channel", "System.Int32"),
            ("number", "System.Int32"),
            ("velocity", "System.Int32"),
        ],
    },
    EventSpec {
        method: "OnAnimatorIK",
        label: "_onAnimatorIK",
        arguments: &[("layerIndex", "System.Int32")],
    },
    EventSpec {
        method: "OnAnimatorMove",
        label: "_onAnimatorMove",
        arguments: &[],
    },
    EventSpec {
        method: "OnAudioFilterRead",
        label: "_onAudioFilterRead",
        arguments: &[("data", "System.Single[]"), ("channels", "System.Int32")],
    },
    EventSpec {
        method: "OnAvatarChanged",
        label: "_onAvatarChanged",
        arguments: &[("player", "VRC.SDKBase.VRCPlayerApi")],
    },
    EventSpec {
        method: "OnAvatarEyeHeightChanged",
        label: "_onAvatarEyeHeightChanged",
        arguments: &[
            ("player", "VRC.SDKBase.VRCPlayerApi"),
            ("prevEyeHeightAsMeters", "System.Single"),
        ],
    },
    EventSpec {
        method: "OnBecameInvisible",
        label: "_onBecameInvisible",
        arguments: &[],
    },
    EventSpec {
        method: "OnBecameVisible",
        label: "_onBecameVisible",
        arguments: &[],
    },
    EventSpec {
        method: "OnCollisionEnter",
        label: "_onCollisionEnter",
        arguments: &[("other", "UnityEngine.Collision")],
    },
    EventSpec {
        method: "OnCollisionEnter2D",
        label: "_onCollisionEnter2D",
        arguments: &[("other", "UnityEngine.Collision2D")],
    },
    EventSpec {
        method: "OnCollisionExit",
        label: "_onCollisionExit",
        arguments: &[("other", "UnityEngine.Collision")],
    },
    EventSpec {
        method: "OnCollisionExit2D",
        label: "_onCollisionExit2D",
        arguments: &[("other", "UnityEngine.Collision2D")],
    },
    EventSpec {
        method: "OnCollisionStay",
        label: "_onCollisionStay",
        arguments: &[("other", "UnityEngine.Collision")],
    },
    EventSpec {
        method: "OnCollisionStay2D",
        label: "_onCollisionStay2D",
        arguments: &[("other", "UnityEngine.Collision2D")],
    },
    EventSpec {
        method: "OnControllerColliderHit",
        label: "_onControllerColliderHit",
        arguments: &[("hit", "UnityEngine.ControllerColliderHit")],
    },
    EventSpec {
        method: "OnControllerColliderHitPlayer",
        label: "_onControllerColliderHitPlayer",
        arguments: &[("hit", "VRC.SDK3.ControllerColliderPlayerHit")],
    },
    EventSpec {
        method: "OnDeserialization",
        label: "_onDeserialization",
        arguments: &[("result", "VRC.Udon.Common.DeserializationResult")],
    },
    EventSpec {
        method: "OnDrawGizmos",
        label: "_onDrawGizmos",
        arguments: &[],
    },
    EventSpec {
        method: "OnDrawGizmosSelected",
        label: "_onDrawGizmosSelected",
        arguments: &[],
    },
    EventSpec {
        method: "OnDestroy",
        label: "_onDestroy",
        arguments: &[],
    },
    EventSpec {
        method: "OnDisable",
        label: "_onDisable",
        arguments: &[],
    },
    EventSpec {
        method: "OnDrop",
        label: "_onDrop",
        arguments: &[],
    },
    EventSpec {
        method: "OnEnable",
        label: "_onEnable",
        arguments: &[],
    },
    EventSpec {
        method: "OnImageLoadError",
        label: "_onImageLoadError",
        arguments: &[("IVRCImageDownload", "VRC.SDK3.Image.IVRCImageDownload")],
    },
    EventSpec {
        method: "OnImageLoadSuccess",
        label: "_onImageLoadSuccess",
        arguments: &[("IVRCImageDownload", "VRC.SDK3.Image.IVRCImageDownload")],
    },
    EventSpec {
        method: "OnInputMethodChanged",
        label: "_onInputMethodChanged",
        arguments: &[("inputMethod", "VRC.SDKBase.VRCInputMethod")],
    },
    EventSpec {
        method: "OnJointBreak",
        label: "_onJointBreak",
        arguments: &[("breakForce", "System.Single")],
    },
    EventSpec {
        method: "OnJointBreak2D",
        label: "_onJointBreak2D",
        arguments: &[("brokenJoint", "UnityEngine.Joint2D")],
    },
    EventSpec {
        method: "OnLanguageChanged",
        label: "_onLanguageChanged",
        arguments: &[("language", "System.String")],
    },
    EventSpec {
        method: "OnMasterTransferred",
        label: "_onMasterTransferred",
        arguments: &[("newMaster", "VRC.SDKBase.VRCPlayerApi")],
    },
    EventSpec {
        method: "OnMouseDown",
        label: "_onMouseDown",
        arguments: &[],
    },
    EventSpec {
        method: "OnMouseDrag",
        label: "_onMouseDrag",
        arguments: &[],
    },
    EventSpec {
        method: "OnMouseEnter",
        label: "_onMouseEnter",
        arguments: &[],
    },
    EventSpec {
        method: "OnMouseExit",
        label: "_onMouseExit",
        arguments: &[],
    },
    EventSpec {
        method: "OnMouseOver",
        label: "_onMouseOver",
        arguments: &[],
    },
    EventSpec {
        method: "OnMouseUp",
        label: "_onMouseUp",
        arguments: &[],
    },
    EventSpec {
        method: "OnMouseUpAsButton",
        label: "_onMouseUpAsButton",
        arguments: &[],
    },
    EventSpec {
        method: "OnOwnershipRequest",
        label: "_onOwnershipRequest",
        arguments: &[
            ("requester", "VRC.SDKBase.VRCPlayerApi"),
            ("newOwner", "VRC.SDKBase.VRCPlayerApi"),
        ],
    },
    EventSpec {
        method: "OnOwnershipTransferred",
        label: "_onOwnershipTransferred",
        arguments: &[("player", "VRC.SDKBase.VRCPlayerApi")],
    },
    EventSpec {
        method: "OnParticleCollision",
        label: "_onParticleCollision",
        arguments: &[("other", "UnityEngine.GameObject")],
    },
    EventSpec {
        method: "OnParticleTrigger",
        label: "_onParticleTrigger",
        arguments: &[],
    },
    EventSpec {
        method: "OnPersistenceUsageUpdated",
        // The public Event Nodes page lists a `player` output, but this compiler supports no
        // argument for this event.
        label: "_onPersistenceUsageUpdated",
        arguments: &[],
    },
    EventSpec {
        method: "OnPickup",
        label: "_onPickup",
        arguments: &[],
    },
    EventSpec {
        method: "OnPickupUseDown",
        label: "_onPickupUseDown",
        arguments: &[],
    },
    EventSpec {
        method: "OnPickupUseUp",
        label: "_onPickupUseUp",
        arguments: &[],
    },
    EventSpec {
        method: "OnPlayerCollisionEnter",
        label: "_onPlayerCollisionEnter",
        arguments: &[("player", "VRC.SDKBase.VRCPlayerApi")],
    },
    EventSpec {
        method: "OnPlayerCollisionExit",
        label: "_onPlayerCollisionExit",
        arguments: &[("player", "VRC.SDKBase.VRCPlayerApi")],
    },
    EventSpec {
        method: "OnPlayerCollisionStay",
        label: "_onPlayerCollisionStay",
        arguments: &[("player", "VRC.SDKBase.VRCPlayerApi")],
    },
    EventSpec {
        method: "OnPlayerDataStorageExceeded",
        label: "_onPlayerDataStorageExceeded",
        arguments: &[("player", "VRC.SDKBase.VRCPlayerApi")],
    },
    EventSpec {
        method: "OnPlayerDataStorageWarning",
        label: "_onPlayerDataStorageWarning",
        arguments: &[("player", "VRC.SDKBase.VRCPlayerApi")],
    },
    EventSpec {
        method: "OnPlayerJoined",
        label: "_onPlayerJoined",
        arguments: &[("player", "VRC.SDKBase.VRCPlayerApi")],
    },
    EventSpec {
        method: "OnPlayerLeft",
        label: "_onPlayerLeft",
        arguments: &[("player", "VRC.SDKBase.VRCPlayerApi")],
    },
    EventSpec {
        method: "OnPlayerObjectStorageExceeded",
        label: "_onPlayerObjectStorageExceeded",
        arguments: &[("player", "VRC.SDKBase.VRCPlayerApi")],
    },
    EventSpec {
        method: "OnPlayerObjectStorageWarning",
        label: "_onPlayerObjectStorageWarning",
        arguments: &[("player", "VRC.SDKBase.VRCPlayerApi")],
    },
    EventSpec {
        method: "OnPlayerParticleCollision",
        label: "_onPlayerParticleCollision",
        arguments: &[("player", "VRC.SDKBase.VRCPlayerApi")],
    },
    EventSpec {
        method: "OnPlayerRespawn",
        label: "_onPlayerRespawn",
        arguments: &[("player", "VRC.SDKBase.VRCPlayerApi")],
    },
    EventSpec {
        method: "OnPlayerRestored",
        label: "_onPlayerRestored",
        arguments: &[("player", "VRC.SDKBase.VRCPlayerApi")],
    },
    EventSpec {
        method: "OnPlayerSuspendChanged",
        label: "_onPlayerSuspendChanged",
        arguments: &[("player", "VRC.SDKBase.VRCPlayerApi")],
    },
    EventSpec {
        method: "OnPlayerTriggerEnter",
        label: "_onPlayerTriggerEnter",
        arguments: &[("player", "VRC.SDKBase.VRCPlayerApi")],
    },
    EventSpec {
        method: "OnPlayerTriggerExit",
        label: "_onPlayerTriggerExit",
        arguments: &[("player", "VRC.SDKBase.VRCPlayerApi")],
    },
    EventSpec {
        method: "OnPlayerTriggerStay",
        label: "_onPlayerTriggerStay",
        arguments: &[("player", "VRC.SDKBase.VRCPlayerApi")],
    },
    EventSpec {
        method: "OnPostRender",
        label: "_onPostRender",
        arguments: &[],
    },
    EventSpec {
        method: "OnPostSerialization",
        label: "_onPostSerialization",
        arguments: &[("result", "VRC.Udon.Common.SerializationResult")],
    },
    EventSpec {
        method: "OnPreCull",
        label: "_onPreCull",
        arguments: &[],
    },
    EventSpec {
        method: "OnPreRender",
        label: "_onPreRender",
        arguments: &[],
    },
    EventSpec {
        method: "OnPreSerialization",
        label: "_onPreSerialization",
        arguments: &[],
    },
    EventSpec {
        method: "OnRenderImage",
        label: "_onRenderImage",
        arguments: &[
            ("src", "UnityEngine.RenderTexture"),
            ("dest", "UnityEngine.RenderTexture"),
        ],
    },
    EventSpec {
        method: "OnRenderObject",
        label: "_onRenderObject",
        arguments: &[],
    },
    EventSpec {
        method: "OnScreenUpdate",
        label: "_onScreenUpdate",
        arguments: &[("data", "VRC.SDK3.Platform.ScreenUpdateData")],
    },
    EventSpec {
        method: "OnSpawn",
        label: "_onSpawn",
        arguments: &[],
    },
    EventSpec {
        method: "OnStationEntered",
        label: "_onStationEntered",
        arguments: &[("player", "VRC.SDKBase.VRCPlayerApi")],
    },
    EventSpec {
        method: "OnStationExited",
        label: "_onStationExited",
        arguments: &[("player", "VRC.SDKBase.VRCPlayerApi")],
    },
    EventSpec {
        method: "OnStringLoadError",
        label: "_onStringLoadError",
        arguments: &[(
            "IVRCStringDownload",
            "VRC.SDK3.StringLoading.IVRCStringDownload",
        )],
    },
    EventSpec {
        method: "OnStringLoadSuccess",
        label: "_onStringLoadSuccess",
        arguments: &[(
            "IVRCStringDownload",
            "VRC.SDK3.StringLoading.IVRCStringDownload",
        )],
    },
    EventSpec {
        method: "OnTransformChildrenChanged",
        label: "_onTransformChildrenChanged",
        arguments: &[],
    },
    EventSpec {
        method: "OnTransformParentChanged",
        label: "_onTransformParentChanged",
        arguments: &[],
    },
    EventSpec {
        method: "OnTriggerEnter",
        label: "_onTriggerEnter",
        arguments: &[("other", "UnityEngine.Collider")],
    },
    EventSpec {
        method: "OnTriggerEnter2D",
        label: "_onTriggerEnter2D",
        arguments: &[("other", "UnityEngine.Collider2D")],
    },
    EventSpec {
        method: "OnTriggerExit",
        label: "_onTriggerExit",
        arguments: &[("other", "UnityEngine.Collider")],
    },
    EventSpec {
        method: "OnTriggerExit2D",
        label: "_onTriggerExit2D",
        arguments: &[("other", "UnityEngine.Collider2D")],
    },
    EventSpec {
        method: "OnTriggerStay",
        label: "_onTriggerStay",
        arguments: &[("other", "UnityEngine.Collider")],
    },
    EventSpec {
        method: "OnTriggerStay2D",
        label: "_onTriggerStay2D",
        arguments: &[("other", "UnityEngine.Collider2D")],
    },
    EventSpec {
        method: "OnVRCCameraSettingsChanged",
        label: "_onVRCCameraSettingsChanged",
        arguments: &[("camera", "VRC.SDK3.Rendering.VRCCameraSettings")],
    },
    EventSpec {
        method: "OnVRCPlusMassGift",
        label: "_onVRCPlusMassGift",
        arguments: &[
            ("gifter", "VRC.SDKBase.VRCPlayerApi"),
            ("numGifts", "System.Int32"),
        ],
    },
    EventSpec {
        method: "OnVRCQualitySettingsChanged",
        label: "_onVRCQualitySettingsChanged",
        arguments: &[],
    },
    EventSpec {
        method: "OnVideoEnd",
        label: "_onVideoEnd",
        arguments: &[],
    },
    EventSpec {
        method: "OnVideoError",
        label: "_onVideoError",
        arguments: &[("videoError", "VRC.SDK3.Components.Video.VideoError")],
    },
    EventSpec {
        method: "OnVideoLoop",
        label: "_onVideoLoop",
        arguments: &[],
    },
    EventSpec {
        method: "OnVideoPause",
        label: "_onVideoPause",
        arguments: &[],
    },
    EventSpec {
        method: "OnVideoPlay",
        label: "_onVideoPlay",
        arguments: &[],
    },
    EventSpec {
        method: "OnVideoReady",
        label: "_onVideoReady",
        arguments: &[],
    },
    EventSpec {
        method: "OnVideoStart",
        label: "_onVideoStart",
        arguments: &[],
    },
    EventSpec {
        method: "OnValidate",
        label: "_onValidate",
        arguments: &[],
    },
    EventSpec {
        method: "OnWillRenderObject",
        label: "_onWillRenderObject",
        arguments: &[],
    },
    EventSpec {
        method: "PostLateUpdate",
        label: "_postLateUpdate",
        arguments: &[],
    },
    EventSpec {
        method: "Reset",
        label: "_reset",
        arguments: &[],
    },
    EventSpec {
        method: "Update",
        label: "_update",
        arguments: &[],
    },
];
