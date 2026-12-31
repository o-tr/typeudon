use crate::{ExternalAccess, NativeKind, NativeMember, ScalarKind, ValueType};
use anyhow::Result;

/// The extern signature of a native member, its argument types and its result.
type NativeSignature = (&'static str, &'static [ValueType], Option<ValueType>);

pub struct NativeCallContract {
    pub signature: &'static str,
    pub receiver: NativeKind,
    pub arguments: &'static [ValueType],
    pub result: Option<ValueType>,
}

/// The source arguments and exact Udon ABI of a selected native method, including the
/// compiler-owned operands not present in the source argument list.
pub struct NativeCallAbi {
    pub signature: &'static str,
    pub arguments: &'static [ValueType],
    pub has_receiver: bool,
    pub type_argument: Option<usize>,
    pub ref_result: bool,
}

impl NativeCallContract {
    fn vector3_signature(member: NativeMember) -> Option<NativeSignature> {
        const VECTOR: ValueType = ValueType::native(NativeKind::Vector3);
        const SINGLE: ValueType = ValueType::plain(ScalarKind::Single);
        match member {
            NativeMember::Vector3Add => Some((
                "UnityEngineVector3.__op_Addition__UnityEngineVector3_UnityEngineVector3__UnityEngineVector3",
                &[VECTOR],
                Some(VECTOR),
            )),
            NativeMember::Vector3Subtract => Some((
                "UnityEngineVector3.__op_Subtraction__UnityEngineVector3_UnityEngineVector3__UnityEngineVector3",
                &[VECTOR],
                Some(VECTOR),
            )),
            NativeMember::Vector3Multiply => Some((
                "UnityEngineVector3.__op_Multiply__UnityEngineVector3_SystemSingle__UnityEngineVector3",
                &[SINGLE],
                Some(VECTOR),
            )),
            NativeMember::Vector3Divide => Some((
                "UnityEngineVector3.__op_Division__UnityEngineVector3_SystemSingle__UnityEngineVector3",
                &[SINGLE],
                Some(VECTOR),
            )),
            NativeMember::Vector3Scale => Some((
                "UnityEngineVector3.__Scale__UnityEngineVector3_UnityEngineVector3__UnityEngineVector3",
                &[VECTOR],
                Some(VECTOR),
            )),
            NativeMember::Vector3Lerp => Some((
                "UnityEngineVector3.__Lerp__UnityEngineVector3_UnityEngineVector3_SystemSingle__UnityEngineVector3",
                &[VECTOR, SINGLE],
                Some(VECTOR),
            )),
            NativeMember::Vector3Dot => Some((
                "UnityEngineVector3.__Dot__UnityEngineVector3_UnityEngineVector3__SystemSingle",
                &[VECTOR],
                Some(SINGLE),
            )),
            NativeMember::Vector3Distance => Some((
                "UnityEngineVector3.__Distance__UnityEngineVector3_UnityEngineVector3__SystemSingle",
                &[VECTOR],
                Some(SINGLE),
            )),
            NativeMember::Vector3Angle => Some((
                "UnityEngineVector3.__Angle__UnityEngineVector3_UnityEngineVector3__SystemSingle",
                &[VECTOR],
                Some(SINGLE),
            )),
            NativeMember::Vector3ClampMagnitude => Some((
                "UnityEngineVector3.__ClampMagnitude__UnityEngineVector3_SystemSingle__UnityEngineVector3",
                &[SINGLE],
                Some(VECTOR),
            )),
            NativeMember::Vector3LerpUnclamped => Some((
                "UnityEngineVector3.__LerpUnclamped__UnityEngineVector3_UnityEngineVector3_SystemSingle__UnityEngineVector3",
                &[VECTOR, SINGLE],
                Some(VECTOR),
            )),
            NativeMember::Vector3Max => Some((
                "UnityEngineVector3.__Max__UnityEngineVector3_UnityEngineVector3__UnityEngineVector3",
                &[VECTOR],
                Some(VECTOR),
            )),
            NativeMember::Vector3Min => Some((
                "UnityEngineVector3.__Min__UnityEngineVector3_UnityEngineVector3__UnityEngineVector3",
                &[VECTOR],
                Some(VECTOR),
            )),
            NativeMember::Vector3MoveTowards => Some((
                "UnityEngineVector3.__MoveTowards__UnityEngineVector3_UnityEngineVector3_SystemSingle__UnityEngineVector3",
                &[VECTOR, SINGLE],
                Some(VECTOR),
            )),
            NativeMember::Vector3Project => Some((
                "UnityEngineVector3.__Project__UnityEngineVector3_UnityEngineVector3__UnityEngineVector3",
                &[VECTOR],
                Some(VECTOR),
            )),
            NativeMember::Vector3ProjectOnPlane => Some((
                "UnityEngineVector3.__ProjectOnPlane__UnityEngineVector3_UnityEngineVector3__UnityEngineVector3",
                &[VECTOR],
                Some(VECTOR),
            )),
            NativeMember::Vector3Reflect => Some((
                "UnityEngineVector3.__Reflect__UnityEngineVector3_UnityEngineVector3__UnityEngineVector3",
                &[VECTOR],
                Some(VECTOR),
            )),
            NativeMember::Vector3SignedAngle => Some((
                "UnityEngineVector3.__SignedAngle__UnityEngineVector3_UnityEngineVector3_UnityEngineVector3__SystemSingle",
                &[VECTOR, VECTOR],
                Some(SINGLE),
            )),
            NativeMember::Vector3Cross => Some((
                "UnityEngineVector3.__Cross__UnityEngineVector3_UnityEngineVector3__UnityEngineVector3",
                &[VECTOR],
                Some(VECTOR),
            )),
            _ => None,
        }
    }

    fn vector2_signature(member: NativeMember) -> Option<NativeSignature> {
        const VECTOR2: ValueType = ValueType::native(NativeKind::Vector2);
        const SINGLE: ValueType = ValueType::plain(ScalarKind::Single);
        match member {
            NativeMember::Vector2Add => Some((
                "UnityEngineVector2.__op_Addition__UnityEngineVector2_UnityEngineVector2__UnityEngineVector2",
                &[VECTOR2],
                Some(VECTOR2),
            )),
            NativeMember::Vector2Subtract => Some((
                "UnityEngineVector2.__op_Subtraction__UnityEngineVector2_UnityEngineVector2__UnityEngineVector2",
                &[VECTOR2],
                Some(VECTOR2),
            )),
            NativeMember::Vector2Multiply => Some((
                "UnityEngineVector2.__op_Multiply__UnityEngineVector2_SystemSingle__UnityEngineVector2",
                &[SINGLE],
                Some(VECTOR2),
            )),
            NativeMember::Vector2Dot => Some((
                "UnityEngineVector2.__Dot__UnityEngineVector2_UnityEngineVector2__SystemSingle",
                &[VECTOR2],
                Some(SINGLE),
            )),
            NativeMember::Vector2Distance => Some((
                "UnityEngineVector2.__Distance__UnityEngineVector2_UnityEngineVector2__SystemSingle",
                &[VECTOR2],
                Some(SINGLE),
            )),
            NativeMember::Vector2Scale => Some((
                "UnityEngineVector2.__Scale__UnityEngineVector2_UnityEngineVector2__UnityEngineVector2",
                &[VECTOR2],
                Some(VECTOR2),
            )),
            NativeMember::Vector2Lerp => Some((
                "UnityEngineVector2.__Lerp__UnityEngineVector2_UnityEngineVector2_SystemSingle__UnityEngineVector2",
                &[VECTOR2, SINGLE],
                Some(VECTOR2),
            )),
            NativeMember::Vector2Angle => Some((
                "UnityEngineVector2.__Angle__UnityEngineVector2_UnityEngineVector2__SystemSingle",
                &[VECTOR2],
                Some(SINGLE),
            )),
            NativeMember::Vector2ClampMagnitude => Some((
                "UnityEngineVector2.__ClampMagnitude__UnityEngineVector2_SystemSingle__UnityEngineVector2",
                &[SINGLE],
                Some(VECTOR2),
            )),
            NativeMember::Vector2LerpUnclamped => Some((
                "UnityEngineVector2.__LerpUnclamped__UnityEngineVector2_UnityEngineVector2_SystemSingle__UnityEngineVector2",
                &[VECTOR2, SINGLE],
                Some(VECTOR2),
            )),
            NativeMember::Vector2Max => Some((
                "UnityEngineVector2.__Max__UnityEngineVector2_UnityEngineVector2__UnityEngineVector2",
                &[VECTOR2],
                Some(VECTOR2),
            )),
            NativeMember::Vector2Min => Some((
                "UnityEngineVector2.__Min__UnityEngineVector2_UnityEngineVector2__UnityEngineVector2",
                &[VECTOR2],
                Some(VECTOR2),
            )),
            NativeMember::Vector2MoveTowards => Some((
                "UnityEngineVector2.__MoveTowards__UnityEngineVector2_UnityEngineVector2_SystemSingle__UnityEngineVector2",
                &[VECTOR2, SINGLE],
                Some(VECTOR2),
            )),
            NativeMember::Vector2Perpendicular => Some((
                "UnityEngineVector2.__Perpendicular__UnityEngineVector2__UnityEngineVector2",
                &[],
                Some(VECTOR2),
            )),
            NativeMember::Vector2Reflect => Some((
                "UnityEngineVector2.__Reflect__UnityEngineVector2_UnityEngineVector2__UnityEngineVector2",
                &[VECTOR2],
                Some(VECTOR2),
            )),
            NativeMember::Vector2SignedAngle => Some((
                "UnityEngineVector2.__SignedAngle__UnityEngineVector2_UnityEngineVector2__SystemSingle",
                &[VECTOR2],
                Some(SINGLE),
            )),
            _ => None,
        }
    }

    fn list_signature(member: NativeMember) -> Option<NativeSignature> {
        const INDEX: ValueType = ValueType::plain(ScalarKind::UdonInt);
        const TOKEN: ValueType = ValueType::native(NativeKind::Token);
        match member {
            NativeMember::ListAdd => Some((
                "VRCSDK3DataDataList.__Add__VRCSDK3DataDataToken__SystemVoid",
                &[TOKEN],
                None,
            )),
            NativeMember::ListGetItem => Some((
                "VRCSDK3DataDataList.__get_Item__SystemInt32__VRCSDK3DataDataToken",
                &[INDEX],
                Some(TOKEN),
            )),
            NativeMember::ListSetItem => Some((
                "VRCSDK3DataDataList.__set_Item__SystemInt32_VRCSDK3DataDataToken__SystemVoid",
                &[INDEX, TOKEN],
                None,
            )),
            NativeMember::ListRemove => Some((
                "VRCSDK3DataDataList.__Remove__VRCSDK3DataDataToken__SystemBoolean",
                &[TOKEN],
                Some(ValueType::plain(ScalarKind::Boolean)),
            )),
            NativeMember::ListInsert => Some((
                "VRCSDK3DataDataList.__Insert__SystemInt32_VRCSDK3DataDataToken__SystemVoid",
                &[INDEX, TOKEN],
                None,
            )),
            NativeMember::ListRemoveAt => Some((
                "VRCSDK3DataDataList.__RemoveAt__SystemInt32__SystemVoid",
                &[INDEX],
                None,
            )),
            NativeMember::ListClear => Some(("VRCSDK3DataDataList.__Clear__SystemVoid", &[], None)),
            NativeMember::ListSort => Some(("VRCSDK3DataDataList.__Sort__SystemVoid", &[], None)),
            NativeMember::ListIndexOf => Some((
                "VRCSDK3DataDataList.__IndexOf__VRCSDK3DataDataToken__SystemInt32",
                &[TOKEN],
                Some(INDEX),
            )),
            NativeMember::ListGetRange => Some((
                "VRCSDK3DataDataList.__GetRange__SystemInt32_SystemInt32__VRCSDK3DataDataList",
                &[INDEX, INDEX],
                Some(ValueType::native(NativeKind::List)),
            )),
            _ => None,
        }
    }

    fn dictionary_signature(member: NativeMember) -> Option<NativeSignature> {
        const TOKEN: ValueType = ValueType::native(NativeKind::Token);
        match member {
            NativeMember::DictionarySetValue => Some((
                "VRCSDK3DataDataDictionary.__SetValue__VRCSDK3DataDataToken_VRCSDK3DataDataToken__SystemVoid",
                &[TOKEN, TOKEN],
                None,
            )),
            NativeMember::DictionaryGetItem => Some((
                "VRCSDK3DataDataDictionary.__get_Item__VRCSDK3DataDataToken__VRCSDK3DataDataToken",
                &[TOKEN],
                Some(TOKEN),
            )),
            NativeMember::DictionaryContainsKey => Some((
                "VRCSDK3DataDataDictionary.__ContainsKey__VRCSDK3DataDataToken__SystemBoolean",
                &[TOKEN],
                Some(ValueType::plain(ScalarKind::Boolean)),
            )),
            NativeMember::DictionaryRemove => Some((
                "VRCSDK3DataDataDictionary.__Remove__VRCSDK3DataDataToken__SystemBoolean",
                &[TOKEN],
                Some(ValueType::plain(ScalarKind::Boolean)),
            )),
            NativeMember::DictionaryGetKeys => Some((
                "VRCSDK3DataDataDictionary.__GetKeys__VRCSDK3DataDataList",
                &[],
                Some(ValueType::native(NativeKind::List)),
            )),
            NativeMember::DictionaryGetValues => Some((
                "VRCSDK3DataDataDictionary.__GetValues__VRCSDK3DataDataList",
                &[],
                Some(ValueType::native(NativeKind::List)),
            )),
            NativeMember::DictionaryShallowClone => Some((
                "VRCSDK3DataDataDictionary.__ShallowClone__VRCSDK3DataDataDictionary",
                &[],
                Some(ValueType::native(NativeKind::Dictionary)),
            )),
            NativeMember::DictionaryClear => {
                Some(("VRCSDK3DataDataDictionary.__Clear__SystemVoid", &[], None))
            }
            _ => None,
        }
    }
    /// The fixed callable declarations whose names are the ABI member names.
    pub fn declared_methods() -> &'static [NativeMember] {
        ABI_NAMED_METHODS
    }

    pub fn for_member(member: NativeMember) -> Result<Self> {
        let (receiver, (signature, arguments, result)) = Self::vector3_signature(member)
            .map(|contract| (NativeKind::Vector3, contract))
            .or_else(|| {
                Self::vector2_signature(member).map(|contract| (NativeKind::Vector2, contract))
            })
            .or_else(|| Self::list_signature(member).map(|contract| (NativeKind::List, contract)))
            .or_else(|| {
                Self::dictionary_signature(member)
                    .map(|contract| (NativeKind::Dictionary, contract))
            })
            .ok_or_else(|| anyhow::anyhow!("native member is not a callable"))?;
        Ok(Self {
            receiver,
            signature,
            arguments,
            result,
        })
    }
}

/// The declared property name a canonical ABI getter member (`get_Name`) reads, if it names one.
pub fn abi_getter_property(member: &str) -> Option<&str> {
    let name = member.strip_prefix("get_")?;
    (!name.is_empty()).then_some(name)
}

/// How a declaration of a native class names its member: a method or a property.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum NativeMemberShape {
    Method,
    Property,
}

/// Callable declarations whose written method name is the actual ABI member name.
/// The receiver, name, arguments and result are all taken from that same call
/// contract; this inventory does not repeat either the name or the receiver.
const ABI_NAMED_METHODS: &[NativeMember] = &[
    NativeMember::Vector3Dot,
    NativeMember::Vector3Distance,
    NativeMember::Vector3Angle,
    NativeMember::Vector3ClampMagnitude,
    NativeMember::Vector3LerpUnclamped,
    NativeMember::Vector3Max,
    NativeMember::Vector3Min,
    NativeMember::Vector3MoveTowards,
    NativeMember::Vector3Project,
    NativeMember::Vector3ProjectOnPlane,
    NativeMember::Vector3Reflect,
    NativeMember::Vector3SignedAngle,
    NativeMember::Vector3Cross,
    NativeMember::Vector3Scale,
    NativeMember::Vector3Lerp,
    NativeMember::Vector2Dot,
    NativeMember::Vector2Distance,
    NativeMember::Vector2Scale,
    NativeMember::Vector2Lerp,
    NativeMember::Vector2Angle,
    NativeMember::Vector2ClampMagnitude,
    NativeMember::Vector2LerpUnclamped,
    NativeMember::Vector2Max,
    NativeMember::Vector2Min,
    NativeMember::Vector2MoveTowards,
    NativeMember::Vector2Perpendicular,
    NativeMember::Vector2Reflect,
    NativeMember::Vector2SignedAngle,
    NativeMember::ListAdd,
    NativeMember::ListGetItem,
    NativeMember::ListSetItem,
    NativeMember::ListRemove,
    NativeMember::ListInsert,
    NativeMember::ListRemoveAt,
    NativeMember::ListClear,
    NativeMember::ListSort,
    NativeMember::ListIndexOf,
    NativeMember::ListGetRange,
    NativeMember::DictionarySetValue,
    NativeMember::DictionaryGetItem,
    NativeMember::DictionaryContainsKey,
    NativeMember::DictionaryRemove,
    NativeMember::DictionaryGetKeys,
    NativeMember::DictionaryGetValues,
    NativeMember::DictionaryShallowClone,
    NativeMember::DictionaryClear,
];

/// The existing declaration aliases whose written names differ from their ABI
/// method names, and the two nullable token properties with no call contract.
const NAMED_MEMBERS: &[(NativeKind, NativeMemberShape, &str, NativeMember)] = &[
    (
        NativeKind::Vector3,
        NativeMemberShape::Method,
        "Add",
        NativeMember::Vector3Add,
    ),
    (
        NativeKind::Vector3,
        NativeMemberShape::Method,
        "Subtract",
        NativeMember::Vector3Subtract,
    ),
    (
        NativeKind::Vector3,
        NativeMemberShape::Method,
        "Multiply",
        NativeMember::Vector3Multiply,
    ),
    (
        NativeKind::Vector3,
        NativeMemberShape::Method,
        "Divide",
        NativeMember::Vector3Divide,
    ),
    (
        NativeKind::Vector2,
        NativeMemberShape::Method,
        "Add",
        NativeMember::Vector2Add,
    ),
    (
        NativeKind::Vector2,
        NativeMemberShape::Method,
        "Subtract",
        NativeMember::Vector2Subtract,
    ),
    (
        NativeKind::Vector2,
        NativeMemberShape::Method,
        "Multiply",
        NativeMember::Vector2Multiply,
    ),
    (
        NativeKind::Token,
        NativeMemberShape::Property,
        "DataDictionary",
        NativeMember::TokenDictionary,
    ),
    (
        NativeKind::Token,
        NativeMemberShape::Property,
        "DataList",
        NativeMember::TokenList,
    ),
];

impl NativeMember {
    /// The existing non-ABI declaration aliases and nullable token properties.
    /// Ordinary callable names are selected through their checked ABI contract
    /// by the extern catalog.
    pub fn declared_alias(kind: NativeKind, is_method: bool, name: &str) -> Option<Self> {
        NAMED_MEMBERS
            .iter()
            .find(|(row_kind, shape, row_name, _)| {
                *row_kind == kind
                    && (*shape == NativeMemberShape::Method) == is_method
                    && *row_name == name
            })
            .map(|row| row.3)
    }

    /// The ABI of the selected method; a property or other non-callable member has none.
    pub fn call_abi(self) -> Option<NativeCallAbi> {
        match self {
            Self::External(member) => match &member.access {
                crate::ExternalAccess::Method {
                    signature,
                    arguments,
                    type_argument,
                    result_by_reference,
                    ..
                } => Some(NativeCallAbi {
                    signature,
                    arguments,
                    has_receiver: !member.is_static,
                    type_argument: type_argument.map(|(ordinal, ..)| ordinal),
                    ref_result: result_by_reference.is_some(),
                }),
                crate::ExternalAccess::Owner
                | crate::ExternalAccess::Property { .. }
                | crate::ExternalAccess::Constructor { .. } => None,
            },
            _ => NativeCallContract::for_member(self)
                .ok()
                .map(|contract| NativeCallAbi {
                    signature: contract.signature,
                    arguments: contract.arguments,
                    has_receiver: true,
                    type_argument: None,
                    ref_result: false,
                }),
        }
    }

    /// The arity is the length of the same registered argument list.
    pub fn arity(self) -> Option<usize> {
        self.call_abi().map(|abi| abi.arguments.len())
    }

    /// The type a read of this property answers, or `None` for a member that is not a property.
    pub fn read_type(self) -> Option<ValueType> {
        let plain = ValueType::plain;
        let native = ValueType::native;
        let nullable = |ty: ValueType| ValueType { null: true, ..ty };
        Some(match self {
            Self::BehaviourOwner(owner) => native(NativeKind::External(owner)),
            Self::External(member) => match &member.access {
                ExternalAccess::Owner => native(NativeKind::External(member.receiver)),
                ExternalAccess::Property { value, .. } => *value,
                ExternalAccess::Method { .. } | ExternalAccess::Constructor { .. } => return None,
            },
            Self::VectorConstant(kind, _) => native(kind),
            Self::Vector3Normalized => native(NativeKind::Vector3),
            Self::Vector2Normalized => native(NativeKind::Vector2),
            Self::TokenDictionary => nullable(native(NativeKind::Dictionary)),
            Self::TokenList => nullable(native(NativeKind::List)),
            Self::TokenString => nullable(plain(ScalarKind::String)),
            Self::MathfConstant(_)
            | Self::Vector3Magnitude
            | Self::Vector3SqrMagnitude
            | Self::Vector3X
            | Self::Vector3Y
            | Self::Vector3Z
            | Self::Vector2Magnitude
            | Self::Vector2SqrMagnitude
            | Self::Vector2X
            | Self::Vector2Y
            | Self::TokenFloat => plain(ScalarKind::Single),
            Self::ListCount | Self::DictionaryCount | Self::TokenInt => plain(ScalarKind::UdonInt),
            Self::TokenType | Self::TokenError | Self::TokenDouble => plain(ScalarKind::Number),
            Self::TokenBoolean | Self::TokenIsNull | Self::TokenIsNumber => {
                plain(ScalarKind::Boolean)
            }
            Self::TokenLong => plain(ScalarKind::UdonLong),
            Self::Vector3Add
            | Self::Vector3Subtract
            | Self::Vector3Multiply
            | Self::Vector3Dot
            | Self::Vector3Distance
            | Self::Vector3Angle
            | Self::Vector3ClampMagnitude
            | Self::Vector3LerpUnclamped
            | Self::Vector3Max
            | Self::Vector3Min
            | Self::Vector3MoveTowards
            | Self::Vector3Project
            | Self::Vector3ProjectOnPlane
            | Self::Vector3Reflect
            | Self::Vector3SignedAngle
            | Self::Vector3Cross
            | Self::Vector3Scale
            | Self::Vector3Lerp
            | Self::Vector3Divide
            | Self::Vector2Add
            | Self::Vector2Subtract
            | Self::Vector2Multiply
            | Self::Vector2Dot
            | Self::Vector2Distance
            | Self::Vector2Scale
            | Self::Vector2Lerp
            | Self::Vector2Angle
            | Self::Vector2ClampMagnitude
            | Self::Vector2LerpUnclamped
            | Self::Vector2Max
            | Self::Vector2Min
            | Self::Vector2MoveTowards
            | Self::Vector2Perpendicular
            | Self::Vector2Reflect
            | Self::Vector2SignedAngle
            | Self::ListAdd
            | Self::ListGetItem
            | Self::ListSetItem
            | Self::ListRemove
            | Self::ListInsert
            | Self::ListRemoveAt
            | Self::ListClear
            | Self::ListSort
            | Self::ListIndexOf
            | Self::ListGetRange
            | Self::DictionarySetValue
            | Self::DictionaryGetItem
            | Self::DictionaryContainsKey
            | Self::DictionaryRemove
            | Self::DictionaryGetKeys
            | Self::DictionaryGetValues
            | Self::DictionaryShallowClone
            | Self::DictionaryClear => return None,
        })
    }

    /// Both the host component read and a checked nominal owner read are
    /// bound by the VM; neither runs an external getter.
    pub fn is_behaviour_owner(self) -> bool {
        matches!(self, Self::BehaviourOwner(_))
            || matches!(self, Self::External(member) if member.access == ExternalAccess::Owner)
    }

    /// Whether reading this getter on a non-null receiver cannot fault. IsNull, IsNumber and
    /// TokenType and Error answer for every token type; the typed getters fault on a token of another type.
    pub fn is_fault_free_getter(self) -> bool {
        matches!(
            self,
            Self::TokenIsNull | Self::TokenIsNumber | Self::TokenType | Self::TokenError
        )
    }
}
