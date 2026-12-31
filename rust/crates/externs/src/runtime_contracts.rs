//! Effect contracts of target operations that have no compile-time evaluator.
//! Only operations with a known read-only contract are declared. Calls that may mutate state,
//! allocate managed objects, or invoke project code remain conservative.
//!
//! Each contract follows from the member's public description: the getters and queries of the
//! VRChat data containers (https://creators.vrchat.com/worlds/udon/data-containers/) and of the
//! player API (https://creators.vrchat.com/worlds/udon/players/) only return values;
//! `DateTime.Ticks`, `Guid.GetHashCode`, `Object.ReferenceEquals`
//! (https://learn.microsoft.com/dotnet/api/system.datetime.ticks,
//! https://learn.microsoft.com/dotnet/api/system.guid.gethashcode,
//! https://learn.microsoft.com/dotnet/api/system.object.referenceequals) and
//! `Animator.StringToHash`
//! (https://docs.unity.com/en-us/engine/current/script-reference/unityengine/animator.stringtohash)
//! are described as pure value computations. `GameObject.activeSelf` and `activeInHierarchy`
//! (https://docs.unity.com/en-us/engine/current/script-reference/unityengine/gameobject/activeSelf,
//! https://docs.unity.com/en-us/engine/current/script-reference/unityengine/gameobject/activeInHierarchy),
//! `Networking.LocalPlayer`, `Networking.IsOwner` and the player's `isLocal` and `isMaster`
//! (https://creators.vrchat.com/worlds/udon/players/getting-players/) only report state.

typeudon_fold_vm::declare_runtime!(
    Pure,
    [
        "SystemDateTime.__get_Ticks__SystemInt64",
        "SystemGuid.__GetHashCode__SystemInt32",
        "SystemObject.__ReferenceEquals__SystemObject_SystemObject__SystemBoolean",
        "UnityEngineAnimator.__StringToHash__SystemString__SystemInt32",
    ]
);

typeudon_fold_vm::declare_runtime!(
    Reads,
    [
        "UnityEngineGameObject.__get_activeInHierarchy__SystemBoolean",
        "UnityEngineGameObject.__get_activeSelf__SystemBoolean",
        "VRCSDK3DataDataDictionary.__ContainsKey__VRCSDK3DataDataToken__SystemBoolean",
        "VRCSDK3DataDataDictionary.__get_Count__SystemInt32",
        "VRCSDK3DataDataDictionary.__get_Item__VRCSDK3DataDataToken__VRCSDK3DataDataToken",
        "VRCSDK3DataDataList.__IndexOf__VRCSDK3DataDataToken__SystemInt32",
        "VRCSDK3DataDataList.__get_Count__SystemInt32",
        "VRCSDK3DataDataList.__get_Item__SystemInt32__VRCSDK3DataDataToken",
        "VRCSDK3DataDataToken.__get_Boolean__SystemBoolean",
        "VRCSDK3DataDataToken.__get_Byte__SystemByte",
        "VRCSDK3DataDataToken.__get_DataDictionary__VRCSDK3DataDataDictionary",
        "VRCSDK3DataDataToken.__get_DataList__VRCSDK3DataDataList",
        "VRCSDK3DataDataToken.__get_Double__SystemDouble",
        "VRCSDK3DataDataToken.__get_Error__VRCSDK3DataDataError",
        "VRCSDK3DataDataToken.__get_Float__SystemSingle",
        "VRCSDK3DataDataToken.__get_Int__SystemInt32",
        "VRCSDK3DataDataToken.__get_IsNull__SystemBoolean",
        "VRCSDK3DataDataToken.__get_IsNumber__SystemBoolean",
        "VRCSDK3DataDataToken.__get_Long__SystemInt64",
        "VRCSDK3DataDataToken.__get_Number__SystemDouble",
        "VRCSDK3DataDataToken.__get_Reference__SystemObject",
        "VRCSDK3DataDataToken.__get_SByte__SystemSByte",
        "VRCSDK3DataDataToken.__get_Short__SystemInt16",
        "VRCSDK3DataDataToken.__get_TokenType__VRCSDK3DataTokenType",
        "VRCSDK3DataDataToken.__get_UInt__SystemUInt32",
        "VRCSDK3DataDataToken.__get_ULong__SystemUInt64",
        "VRCSDK3DataDataToken.__get_UShort__SystemUInt16",
        "VRCSDKBaseNetworking.__IsOwner__VRCSDKBaseVRCPlayerApi_UnityEngineGameObject__SystemBoolean",
        "VRCSDKBaseNetworking.__get_LocalPlayer__VRCSDKBaseVRCPlayerApi",
        "VRCSDKBaseVRCPlayerApi.__GetPlayerCount__SystemInt32",
        "VRCSDKBaseVRCPlayerApi.__get_isLocal__SystemBoolean",
        "VRCSDKBaseVRCPlayerApi.__get_isMaster__SystemBoolean",
        "VRCSDKBaseVRCPlayerApi.__get_playerId__SystemInt32",
        "VRCSDKBaseVRCPlayerApiArray.__Get__SystemInt32__VRCSDKBaseVRCPlayerApi",
    ]
);
