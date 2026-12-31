//! One descriptor for the selected native getters whose property names and ABI are registered
//! `KnownExtern` getters. The checked declaration authentication and backend emission both read
//! this table, so a getter's declared name comes from its canonical ABI signature and its
//! operation-to-extern choice is authored once here.
use crate::{KnownExtern, NamedType};
use std::sync::OnceLock;
use typeudon_fold_vm::abi::ExternAbi;
use typeudon_hir::{NativeCallContract, NativeKind, NativeMember};

/// The native member selected by the actual trusted class declaration.
/// Registered getter descriptors, existing declaration aliases and ordinary
/// methods all use their canonical owners. Ordinary method spellings come
/// from the fixed ABI contracts, including historical contracts that do not
/// have a separate KnownExtern effect row.
pub fn declared_native_member(
    kind: NativeKind,
    is_method: bool,
    is_static: bool,
    name: &str,
) -> Option<NativeMember> {
    if let Some(getter) = KnownNativeGetter::declared(kind, is_method, is_static, name) {
        return Some(getter.operation());
    }
    let alias = NativeMember::declared_alias(kind, is_method, name);
    if alias.is_some() || !is_method {
        return alias;
    }
    static METHODS: OnceLock<Vec<(NativeKind, &'static str, NativeMember)>> = OnceLock::new();
    METHODS
        .get_or_init(|| {
            NativeCallContract::declared_methods()
                .iter()
                .filter_map(|&member| {
                    let contract = NativeCallContract::for_member(member).ok()?;
                    let abi = ExternAbi::parse(contract.signature)?;
                    Some((contract.receiver, abi.member, member))
                })
                .collect()
        })
        .iter()
        .find(|(receiver, member_name, _)| *receiver == kind && *member_name == name)
        .map(|row| row.2)
}

/// The measured enum constructor accepts every signed Int32 code. A numeric
/// representation alone says nothing about a different enum's accepted domain.
pub fn signed_enum_domain(udon: &str) -> bool {
    udon == NamedType::VRCSDK3DataDataError.name()
}

/// The declaration shape a selected known getter authenticates in the trusted host declarations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NativeGetterShape {
    /// A property declaration, whether or not it is `static`.
    Property,
    /// A property declaration that is not `static`.
    InstanceProperty,
}

impl NativeGetterShape {
    fn accepts(self, is_static: bool) -> bool {
        match self {
            Self::Property => true,
            Self::InstanceProperty => !is_static,
        }
    }
}

/// A semantic native getter operation paired with its canonical `KnownExtern` ABI descriptor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KnownNativeGetter {
    operation: NativeMember,
    receiver: NativeKind,
    shape: NativeGetterShape,
    known: KnownExtern,
}

impl KnownNativeGetter {
    /// Every selected registered known getter, in deterministic order.
    pub const ALL: &'static [Self] = &[
        Self {
            operation: NativeMember::Vector3SqrMagnitude,
            receiver: NativeKind::Vector3,
            shape: NativeGetterShape::InstanceProperty,
            known: KnownExtern::Vector3GetSqrMagnitude,
        },
        Self {
            operation: NativeMember::Vector3Normalized,
            receiver: NativeKind::Vector3,
            shape: NativeGetterShape::InstanceProperty,
            known: KnownExtern::Vector3GetNormalized,
        },
        Self {
            operation: NativeMember::Vector3Magnitude,
            receiver: NativeKind::Vector3,
            shape: NativeGetterShape::InstanceProperty,
            known: KnownExtern::Vector3GetMagnitude,
        },
        Self {
            operation: NativeMember::Vector3X,
            receiver: NativeKind::Vector3,
            shape: NativeGetterShape::InstanceProperty,
            known: KnownExtern::Vector3GetX,
        },
        Self {
            operation: NativeMember::Vector3Y,
            receiver: NativeKind::Vector3,
            shape: NativeGetterShape::InstanceProperty,
            known: KnownExtern::Vector3GetY,
        },
        Self {
            operation: NativeMember::Vector3Z,
            receiver: NativeKind::Vector3,
            shape: NativeGetterShape::InstanceProperty,
            known: KnownExtern::Vector3GetZ,
        },
        Self {
            operation: NativeMember::Vector2Normalized,
            receiver: NativeKind::Vector2,
            shape: NativeGetterShape::InstanceProperty,
            known: KnownExtern::Vector2GetNormalized,
        },
        Self {
            operation: NativeMember::Vector2Magnitude,
            receiver: NativeKind::Vector2,
            shape: NativeGetterShape::InstanceProperty,
            known: KnownExtern::Vector2GetMagnitude,
        },
        Self {
            operation: NativeMember::Vector2X,
            receiver: NativeKind::Vector2,
            shape: NativeGetterShape::InstanceProperty,
            known: KnownExtern::Vector2GetX,
        },
        Self {
            operation: NativeMember::Vector2Y,
            receiver: NativeKind::Vector2,
            shape: NativeGetterShape::InstanceProperty,
            known: KnownExtern::Vector2GetY,
        },
        Self {
            operation: NativeMember::Vector2SqrMagnitude,
            receiver: NativeKind::Vector2,
            shape: NativeGetterShape::InstanceProperty,
            known: KnownExtern::Vector2GetSqrMagnitude,
        },
        Self {
            operation: NativeMember::ListCount,
            receiver: NativeKind::List,
            shape: NativeGetterShape::Property,
            known: KnownExtern::DataListGetCount,
        },
        Self {
            operation: NativeMember::DictionaryCount,
            receiver: NativeKind::Dictionary,
            shape: NativeGetterShape::Property,
            known: KnownExtern::DataDictionaryGetCount,
        },
        Self {
            operation: NativeMember::TokenDouble,
            receiver: NativeKind::Token,
            shape: NativeGetterShape::Property,
            known: KnownExtern::DataTokenGetDouble,
        },
        Self {
            operation: NativeMember::TokenString,
            receiver: NativeKind::Token,
            shape: NativeGetterShape::Property,
            known: KnownExtern::DataTokenGetString,
        },
        Self {
            operation: NativeMember::TokenBoolean,
            receiver: NativeKind::Token,
            shape: NativeGetterShape::Property,
            known: KnownExtern::DataTokenGetBoolean,
        },
        Self {
            operation: NativeMember::TokenInt,
            receiver: NativeKind::Token,
            shape: NativeGetterShape::Property,
            known: KnownExtern::DataTokenGetInt,
        },
        Self {
            operation: NativeMember::TokenLong,
            receiver: NativeKind::Token,
            shape: NativeGetterShape::Property,
            known: KnownExtern::DataTokenGetLong,
        },
        Self {
            operation: NativeMember::TokenFloat,
            receiver: NativeKind::Token,
            shape: NativeGetterShape::Property,
            known: KnownExtern::DataTokenGetFloat,
        },
        Self {
            operation: NativeMember::TokenIsNull,
            receiver: NativeKind::Token,
            shape: NativeGetterShape::Property,
            known: KnownExtern::DataTokenGetIsNull,
        },
        Self {
            operation: NativeMember::TokenIsNumber,
            receiver: NativeKind::Token,
            shape: NativeGetterShape::Property,
            known: KnownExtern::DataTokenGetIsNumber,
        },
        Self {
            operation: NativeMember::TokenType,
            receiver: NativeKind::Token,
            shape: NativeGetterShape::Property,
            known: KnownExtern::DataTokenGetTokenType,
        },
        Self {
            operation: NativeMember::TokenError,
            receiver: NativeKind::Token,
            shape: NativeGetterShape::Property,
            known: KnownExtern::DataTokenGetError,
        },
    ];

    /// The descriptor of a selected native getter operation.
    pub fn of(operation: NativeMember) -> Option<Self> {
        Self::ALL
            .iter()
            .copied()
            .find(|getter| getter.operation == operation)
    }

    /// The semantic operation this descriptor authenticates and emits.
    pub fn operation(self) -> NativeMember {
        self.operation
    }

    /// The native kind of the receiver this getter reads.
    pub fn receiver(self) -> NativeKind {
        self.receiver
    }

    /// The declaration shape authenticated for this getter.
    pub fn shape(self) -> NativeGetterShape {
        self.shape
    }

    /// The canonical extern this getter emits.
    pub fn known(self) -> KnownExtern {
        self.known
    }

    /// The declared property name, projected from the canonical parsed ABI member.
    pub fn property_name(self) -> &'static str {
        self.known
            .definition()
            .property_name()
            .expect("a selected known native getter names a property getter")
    }

    /// The selected getter that a trusted declaration of `kind`, `is_method`, `is_static` and
    /// `name` selects, if any.
    pub fn declared(
        kind: NativeKind,
        is_method: bool,
        is_static: bool,
        name: &str,
    ) -> Option<Self> {
        if is_method {
            return None;
        }
        Self::ALL.iter().copied().find(|getter| {
            getter.receiver == kind
                && getter.shape.accepts(is_static)
                && getter.property_name() == name
        })
    }
}
