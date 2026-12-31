//! Typed extern identities. The ABI signature string (`Class.__member__Parameter_Parameter__Result`)
//! is generated from these values at one place, `ExternId::signature`, so a code generator names
//! an extern by its parts and never concatenates the grammar itself. Why closed enums for the
//! types: a spelling that is not one of the types the compiler emits fails to construct rather
//! than producing a signature that no row describes.
use typeudon_fold_vm::abi::{Direction, ExternAbi};

/// The value types of `System` that Udon holds unboxed.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Scalar {
    Boolean,
    Byte,
    SByte,
    Int16,
    UInt16,
    Char,
    Int32,
    UInt32,
    Int64,
    UInt64,
    Single,
    Double,
}

impl Scalar {
    pub const ALL: [Scalar; 12] = [
        Scalar::Boolean,
        Scalar::Byte,
        Scalar::SByte,
        Scalar::Int16,
        Scalar::UInt16,
        Scalar::Char,
        Scalar::Int32,
        Scalar::UInt32,
        Scalar::Int64,
        Scalar::UInt64,
        Scalar::Single,
        Scalar::Double,
    ];

    /// The scalar a `System` member name spells: `Int32` for `SystemInt32`.
    pub fn from_name(name: &str) -> Option<Scalar> {
        Self::ALL.into_iter().find(|scalar| scalar.name() == name)
    }

    /// The `System` member name: `Int32` for `SystemInt32`.
    pub fn name(self) -> &'static str {
        match self {
            Self::Boolean => "Boolean",
            Self::Byte => "Byte",
            Self::SByte => "SByte",
            Self::Int16 => "Int16",
            Self::UInt16 => "UInt16",
            Self::Char => "Char",
            Self::Int32 => "Int32",
            Self::UInt32 => "UInt32",
            Self::Int64 => "Int64",
            Self::UInt64 => "UInt64",
            Self::Single => "Single",
            Self::Double => "Double",
        }
    }
}

/// The element types of the `System` arrays the compiler emits.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Element {
    Scalar(Scalar),
    String,
    Object,
}

/// Additional platform types named by registered declarations. Unlike a string prefix, a
/// spelling not present in this closed set is not a catalog identity.
macro_rules! named_types {
    ($($name:ident),+ $(,)? ; arrays: $($array:ident),+ $(,)?) => {
        // Variant spellings are the exact ABI type names, including TMP_Dropdown.
        #[allow(non_camel_case_types)]
        #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
        pub enum NamedType { $($name,)+ $($array),+ }
        impl NamedType {
            pub(crate) const ARRAY_TYPES: &[Self] = &[$(Self::$array),+];
            fn from_abi_name(name: &str) -> Option<Self> {
                match name { $(stringify!($name) => Some(Self::$name),)+ $(stringify!($array) => Some(Self::$array),)+ _ => None }
            }
            /// The canonical ABI type name, also usable in static host declaration tables.
            pub const fn name(self) -> &'static str {
                match self { $(Self::$name => stringify!($name),)+ $(Self::$array => stringify!($array),)+ }
            }
        }
    };
}

named_types!(
    SystemBitConverter,
    SystemDateTime,
    SystemGlobalizationCultureInfo,
    SystemGuid,
    SystemIFormatProvider,
    SystemStringComparison,
    SystemType,
    UnityEngineAnimator,
    UnityEngineBounds,
    UnityEngineColor,
    UnityEngineComponent,
    UnityEngineDebug,
    UnityEngineMathf,
    UnityEngineObject,
    UnityEngineQuaternion,
    UnityEngineRandom,
    UnityEngineTime,
    UnityEngineVector2,
    UnityEngineVector3,
    UnityEngineVector4,
    VRCSDK3DataDataDictionary,
    VRCSDK3DataDataError,
    VRCSDK3DataDataList,
    VRCSDK3DataDataToken,
    VRCSDK3DataTokenType,
    VRCSDK3DataVRCJson,
    VRCSDKBaseNetworking,
    VRCSDKBaseUtilities,
    VRCSDKBaseVRCPlayerApi,
    VRCUdonCommonEnumsEventTiming,
    VRCUdonCommonInterfacesIUdonEventReceiver,
    SystemArray,
    TMProTMP_Dropdown,
    TMProTMP_InputField,
    TMProTextMeshPro,
    TMProTextMeshProUGUI,
    UnityEngineAudioClip,
    UnityEngineAudioSource,
    UnityEngineBoxCollider,
    UnityEngineCamera,
    UnityEngineCanvas,
    UnityEngineCanvasGroup,
    UnityEngineCollider,
    UnityEngineColor32,
    UnityEngineGameObject,
    UnityEngineLight,
    UnityEngineMaterial,
    UnityEngineMeshFilter,
    UnityEngineMeshRenderer,
    UnityEngineParticleSystem,
    UnityEngineRectTransform,
    UnityEngineRenderer,
    UnityEngineRigidbody,
    UnityEngineTransform,
    UnityEngineUIButton,
    UnityEngineUIDropdown,
    UnityEngineUIImage,
    UnityEngineUIInputField,
    UnityEngineUIRawImage,
    UnityEngineUIScrollRect,
    UnityEngineUIScrollbar,
    UnityEngineUISlider,
    UnityEngineUIText,
    UnityEngineUIToggle,
    UnityEngineUIToggleGroup,
    VRCSDK3ComponentsVRCAvatarPedestal,
    VRCSDK3ComponentsVRCObjectSync,
    VRCSDK3ComponentsVRCPickup,
    VRCSDK3ComponentsVRCPortalMarker,
    VRCSDK3ComponentsVRCStation,
    VRCSDK3DynamicsConstraintComponentsVRCAimConstraint,
    VRCSDK3DynamicsConstraintComponentsVRCLookAtConstraint,
    VRCSDK3DynamicsConstraintComponentsVRCParentConstraint,
    VRCSDK3DynamicsConstraintComponentsVRCPositionConstraint,
    VRCSDK3DynamicsConstraintComponentsVRCRotationConstraint,
    VRCSDK3DynamicsConstraintComponentsVRCScaleConstraint,
    VRCUdonUdonBehaviour,

    ; arrays:
    TMProTMP_DropdownArray,
    TMProTMP_InputFieldArray,
    TMProTextMeshProArray,
    TMProTextMeshProUGUIArray,
    UnityEngineAnimatorArray,
    UnityEngineAudioClipArray,
    UnityEngineAudioSourceArray,
    UnityEngineBoundsArray,
    UnityEngineBoxColliderArray,
    UnityEngineCameraArray,
    UnityEngineCanvasArray,
    UnityEngineCanvasGroupArray,
    UnityEngineColliderArray,
    UnityEngineColor32Array,
    UnityEngineColorArray,
    UnityEngineComponentArray,
    UnityEngineGameObjectArray,
    UnityEngineLightArray,
    UnityEngineMaterialArray,
    UnityEngineMeshFilterArray,
    UnityEngineMeshRendererArray,
    UnityEngineObjectArray,
    UnityEngineParticleSystemArray,
    UnityEngineQuaternionArray,
    UnityEngineRectTransformArray,
    UnityEngineRendererArray,
    UnityEngineRigidbodyArray,
    UnityEngineTransformArray,
    UnityEngineUIButtonArray,
    UnityEngineUIDropdownArray,
    UnityEngineUIImageArray,
    UnityEngineUIInputFieldArray,
    UnityEngineUIRawImageArray,
    UnityEngineUIScrollRectArray,
    UnityEngineUIScrollbarArray,
    UnityEngineUISliderArray,
    UnityEngineUITextArray,
    UnityEngineUIToggleArray,
    UnityEngineUIToggleGroupArray,
    UnityEngineVector2Array,
    UnityEngineVector3Array,
    UnityEngineVector4Array,
    VRCSDK3ComponentsVRCAvatarPedestalArray,
    VRCSDK3ComponentsVRCObjectSyncArray,
    VRCSDK3ComponentsVRCPickupArray,
    VRCSDK3ComponentsVRCPortalMarkerArray,
    VRCSDK3ComponentsVRCStationArray,
    VRCSDK3DynamicsConstraintComponentsVRCAimConstraintArray,
    VRCSDK3DynamicsConstraintComponentsVRCLookAtConstraintArray,
    VRCSDK3DynamicsConstraintComponentsVRCParentConstraintArray,
    VRCSDK3DynamicsConstraintComponentsVRCPositionConstraintArray,
    VRCSDK3DynamicsConstraintComponentsVRCRotationConstraintArray,
    VRCSDK3DynamicsConstraintComponentsVRCScaleConstraintArray,
    VRCSDKBaseVRCPlayerApiArray,
    VRCUdonCommonInterfacesIUdonEventReceiverArray,
    VRCUdonUdonBehaviourArray,
);

/// A parameter or result type of an extern.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Ty {
    Void,
    Scalar(Scalar),
    String,
    Object,
    Array(Element),
    Named(NamedType),
}

impl Ty {
    pub const INT32: Ty = Ty::Scalar(Scalar::Int32);
    pub const DOUBLE: Ty = Ty::Scalar(Scalar::Double);

    /// The name a heap cell of this type carries in the emitted program.
    pub fn heap_name(self) -> String {
        let mut out = String::new();
        self.write(&mut out);
        out
    }

    /// The type a heap cell of that type name holds, for the names the compiler emits as unboxed
    /// `System` types. The one place a spelling becomes a type: a heap cell's declared type is
    /// text at the boundary with the emitted program.
    pub fn from_heap_name(name: &str) -> Option<Ty> {
        Self::from_system_name(name.strip_prefix("System")?)
    }

    /// The type a `System` member name spells, without the namespace: `Int32`, `StringArray`.
    pub fn from_system_name(name: &str) -> Option<Ty> {
        if let Some(element) = name.strip_suffix("Array") {
            return Element::from_name(element).map(Ty::Array);
        }
        match name {
            "String" => Some(Ty::String),
            "Object" => Some(Ty::Object),
            _ => Scalar::from_name(name).map(Ty::Scalar),
        }
    }

    fn from_abi_name(name: &str) -> Option<Ty> {
        if name == "SystemVoid" {
            return Some(Ty::Void);
        }
        Self::from_heap_name(name).or_else(|| NamedType::from_abi_name(name).map(Ty::Named))
    }

    fn write(self, out: &mut String) {
        if let Self::Named(ty) = self {
            out.push_str(ty.name());
            return;
        }
        out.push_str("System");
        match self {
            Self::Void => out.push_str("Void"),
            Self::Scalar(scalar) => out.push_str(scalar.name()),
            Self::String => out.push_str("String"),
            Self::Object => out.push_str("Object"),
            Self::Array(element) => {
                out.push_str(element.name());
                out.push_str("Array");
            }
            Self::Named(_) => unreachable!(),
        }
    }
}

impl Element {
    pub fn from_name(name: &str) -> Option<Element> {
        match name {
            "String" => Some(Element::String),
            "Object" => Some(Element::Object),
            _ => Scalar::from_name(name).map(Element::Scalar),
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::Scalar(scalar) => scalar.name(),
            Self::String => "String",
            Self::Object => "Object",
        }
    }
}

/// The class a member belongs to.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Class {
    /// A member of a scalar type: its operators.
    Scalar(Scalar),
    Convert,
    Math,
    String,
    Array(Element),
    Named(NamedType),
    Object,
}

impl Class {
    fn from_abi_name(name: &str) -> Option<Self> {
        match name {
            "SystemConvert" => Some(Self::Convert),
            "SystemMath" => Some(Self::Math),
            _ => match Ty::from_abi_name(name)? {
                Ty::Scalar(scalar) => Some(Self::Scalar(scalar)),
                Ty::String => Some(Self::String),
                Ty::Object => Some(Self::Object),
                Ty::Array(element) => Some(Self::Array(element)),
                Ty::Named(ty) => Some(Self::Named(ty)),
                Ty::Void => None,
            },
        }
    }
}

/// Comparison operations on two values of the same scalar type.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Comparison {
    LessThan,
    LessThanOrEqual,
    GreaterThan,
    GreaterThanOrEqual,
    Equality,
    Inequality,
}

impl Comparison {
    pub fn operator(self) -> &'static str {
        match self {
            Self::LessThan => "LessThan",
            Self::LessThanOrEqual => "LessThanOrEqual",
            Self::GreaterThan => "GreaterThan",
            Self::GreaterThanOrEqual => "GreaterThanOrEqual",
            Self::Equality => "Equality",
            Self::Inequality => "Inequality",
        }
    }
}

/// The direction is separate from the type: a by-reference Int32 is not a different scalar.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Parameter {
    pub ty: Ty,
    pub direction: Direction,
}

impl Parameter {
    fn input(ty: Ty) -> Self {
        Self {
            ty,
            direction: Direction::In,
        }
    }
    fn write(self, out: &mut String) {
        self.ty.write(out);
        if self.direction == Direction::ByReference {
            out.push_str("Ref");
        }
    }
}

/// An extern named by its parts.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ExternId {
    class: Class,
    member: String,
    parameters: Vec<Parameter>,
    result: Parameter,
}

impl ExternId {
    pub fn new(class: Class, member: impl Into<String>, parameters: &[Ty], result: Ty) -> Self {
        Self {
            class,
            member: member.into(),
            parameters: parameters.iter().copied().map(Parameter::input).collect(),
            result: Parameter::input(result),
        }
    }

    /// Evaluator declarations registered as signature strings enter the catalog at this ABI boundary. Re-encoding
    /// must be lossless: no malformed or unrecognized type can acquire a contract.
    pub(crate) fn from_registered(signature: &str) -> Option<Self> {
        let abi = ExternAbi::parse(signature)?;
        let (result, direction) = match abi.result.strip_suffix("Ref") {
            Some(ty) => (ty, Direction::ByReference),
            None => (abi.result, Direction::In),
        };
        let id = Self {
            class: Class::from_abi_name(abi.class)?,
            member: abi.member.to_owned(),
            parameters: abi
                .parameters()
                .map(|p| {
                    Some(Parameter {
                        ty: Ty::from_abi_name(p.ty)?,
                        direction: p.direction,
                    })
                })
                .collect::<Option<Vec<_>>>()?,
            result: Parameter {
                ty: Ty::from_abi_name(result)?,
                direction,
            },
        };
        (id.signature() == signature).then_some(id)
    }

    /// An extern named by the ABI spellings of its parts, for the passes that choose the types of
    /// an array, scalar or token at run time. None when a part is outside the catalog's closed set
    /// of types, so a signature cannot be assembled from a spelling the catalog does not know.
    pub fn from_abi_parts(
        class: &str,
        member: &str,
        parameters: &[&str],
        result: &str,
    ) -> Option<Self> {
        let parameters = parameters
            .iter()
            .map(|ty| Ty::from_abi_name(ty))
            .collect::<Option<Vec<_>>>()?;
        Some(Self::new(
            Class::from_abi_name(class)?,
            member,
            &parameters,
            Ty::from_abi_name(result)?,
        ))
    }

    pub fn class(&self) -> Class {
        self.class
    }
    pub fn member(&self) -> &str {
        &self.member
    }

    /// The declared property name a parameterless value getter (`get_Name`) reads. A non-getter,
    /// a parameterized indexer and a void or by-reference member name no property.
    pub fn property_name(&self) -> Option<&str> {
        let name = typeudon_hir::abi_getter_property(&self.member)?;
        (self.parameters.is_empty()
            && self.result.direction == Direction::In
            && self.result.ty != Ty::Void)
            .then_some(name)
    }

    pub fn parameters(&self) -> &[Parameter] {
        &self.parameters
    }
    pub fn result(&self) -> Parameter {
        self.result
    }

    /// The type of the final result operand, when the ABI returns a value rather
    /// than a reference or void. This does not describe writes to Ref parameters.
    pub fn value_result(&self) -> Option<Ty> {
        (self.result.direction == Direction::In && self.result.ty != Ty::Void)
            .then_some(self.result.ty)
    }

    /// The declaring type, both by-value operands and Boolean result must agree.
    /// Use this with identities from registered catalog rows.
    pub fn scalar_comparison(&self) -> Option<(Scalar, Comparison)> {
        let Class::Scalar(scalar) = self.class else {
            return None;
        };
        if self.parameters != [Parameter::input(Ty::Scalar(scalar)); 2]
            || self.result != Parameter::input(Ty::Scalar(Scalar::Boolean))
        {
            return None;
        }
        let comparison = match self.member.as_str() {
            "op_LessThan" => Comparison::LessThan,
            "op_LessThanOrEqual" => Comparison::LessThanOrEqual,
            "op_GreaterThan" => Comparison::GreaterThan,
            "op_GreaterThanOrEqual" => Comparison::GreaterThanOrEqual,
            "op_Equality" => Comparison::Equality,
            "op_Inequality" => Comparison::Inequality,
            _ => return None,
        };
        Some((scalar, comparison))
    }

    /// A by-value conversion with exactly the given source and result types.
    pub fn is_conversion(&self, source: Ty, target: Ty) -> bool {
        self == &Self::convert(target, source)
    }

    /// The event-receiver operation that returns a boxed program variable.
    /// Called on identities obtained from the registered catalog.
    pub fn is_program_variable_read(&self) -> bool {
        self.class == Class::Named(NamedType::VRCUdonCommonInterfacesIUdonEventReceiver)
            && self.member == "GetProgramVariable"
            && self.parameters == [Parameter::input(Ty::String)]
            && self.result == Parameter::input(Ty::Object)
    }

    /// The event-receiver operation that writes a named program variable.
    pub fn is_program_variable_write(&self) -> bool {
        self.class == Class::Named(NamedType::VRCUdonCommonInterfacesIUdonEventReceiver)
            && self.member == "SetProgramVariable"
            && self.parameters == [Parameter::input(Ty::String), Parameter::input(Ty::Object)]
            && self.result == Parameter::input(Ty::Void)
    }

    /// A one-dimensional array allocation with one by-value length operand and
    /// a result of the same array type. The host array types are distinct from
    /// System.Array itself, which has no such constructor.
    pub fn is_array_constructor(&self) -> bool {
        if self.member != "ctor" || self.parameters != [Parameter::input(Ty::INT32)] {
            return false;
        }
        let array = match self.class {
            Class::Array(element) => Ty::Array(element),
            Class::Named(ty) if NamedType::ARRAY_TYPES.contains(&ty) => Ty::Named(ty),
            _ => return false,
        };
        self.result == Parameter::input(array)
    }

    /// `System{Element}Array.__Get__SystemInt32__System{Element}`.
    pub fn array_get(element: Element) -> Self {
        Self::new(
            Class::Array(element),
            "Get",
            &[Ty::INT32],
            element_ty(element),
        )
    }

    /// `System{Element}Array.__Set__SystemInt32_System{Element}__SystemVoid`.
    pub fn array_set(element: Element) -> Self {
        Self::new(
            Class::Array(element),
            "Set",
            &[Ty::INT32, element_ty(element)],
            Ty::Void,
        )
    }

    /// `System{Element}Array.__ctor__SystemInt32__System{Element}Array`.
    pub fn array_new(element: Element) -> Self {
        Self::new(
            Class::Array(element),
            "ctor",
            &[Ty::INT32],
            Ty::Array(element),
        )
    }

    /// `SystemConvert.__To{Target}__{Source}__System{Target}`.
    pub fn convert(target: Ty, source: Ty) -> Self {
        let mut name = String::new();
        target.write(&mut name);
        let member = format!("To{}", name.strip_prefix("System").unwrap_or(&name));
        Self::new(Class::Convert, member, &[source], target)
    }

    /// `System{Left}.__op_{operator}__System{Left}_{Right}__{Result}`.
    pub fn operator(operator: &str, left: Scalar, right: Scalar, result: Scalar) -> Self {
        Self::new(
            Class::Scalar(left),
            format!("op_{operator}"),
            &[Ty::Scalar(left), Ty::Scalar(right)],
            Ty::Scalar(result),
        )
    }

    /// `SystemMath.__{name}__SystemDouble__SystemDouble`.
    pub fn math_unary(name: &str) -> Self {
        Self::new(Class::Math, name, &[Ty::DOUBLE], Ty::DOUBLE)
    }

    /// `SystemString.__{name}__{parameters}__{result}`.
    pub fn string_member(name: &str, parameters: &[Ty], result: Ty) -> Self {
        Self::new(Class::String, name, parameters, result)
    }

    /// The ABI signature string.
    pub fn signature(&self) -> String {
        let mut out = String::new();
        match self.class {
            Class::Convert => out.push_str("SystemConvert"),
            Class::Math => out.push_str("SystemMath"),
            Class::String => Ty::String.write(&mut out),
            Class::Object => Ty::Object.write(&mut out),
            Class::Named(ty) => out.push_str(ty.name()),
            Class::Scalar(scalar) => Ty::Scalar(scalar).write(&mut out),
            Class::Array(element) => Ty::Array(element).write(&mut out),
        }
        out.push_str(".__");
        out.push_str(&self.member);
        // Udon omits the parameter section of a member with no parameters, except for a constructor.
        if !self.parameters.is_empty() || self.member == "ctor" {
            out.push_str("__");
        }
        for (position, parameter) in self.parameters.iter().enumerate() {
            if position > 0 {
                out.push('_');
            }
            parameter.write(&mut out);
        }
        out.push_str("__");
        self.result.write(&mut out);
        out
    }
}

fn element_ty(element: Element) -> Ty {
    match element {
        Element::Scalar(scalar) => Ty::Scalar(scalar),
        Element::String => Ty::String,
        Element::Object => Ty::Object,
    }
}
