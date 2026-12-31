//! How a method named like a Unity event relates to the event, shared by the type check and the
//! catalog.
use super::{MethodSignature, ReturnKind};
use crate::hir as h;

/// How a method named like an event relates to it. UdonSharp treats a method as the event when it
/// has no parameters or exactly the event's argument types, and as an ordinary method otherwise, so
/// a method is only called ordinary once its signature is shown to differ. Whatever cannot be shown
/// either way is `Unproven` and fails the build: guessing "ordinary" would silently drop an event
/// the host raises, and guessing "event" would deliver values of the wrong type.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Resolution {
    Ordinary,
    Event,
    Unproven,
}

pub fn resolve(event: h::Event, plain: bool, signature: &MethodSignature) -> Resolution {
    let returns_expected_type = if event.returns_value() {
        matches!(
            signature.return_kind,
            ReturnKind::Value(h::ValueType {
                payload: Some(h::PayloadKind::Scalar(h::ScalarKind::Boolean)),
                null: false,
                undefined: false,
            })
        )
    } else {
        // Why a Promise too: TypeScript lets `async` override a `void` method, and the host
        // starts the handler without waiting for it, as a caller of a `void` method does.
        matches!(
            signature.return_kind,
            ReturnKind::Void | ReturnKind::Async(None)
        )
    };
    if !plain || !returns_expected_type {
        return Resolution::Ordinary;
    }
    if signature.parameters.is_empty() {
        return Resolution::Event;
    }
    // A handler may leave out trailing arguments, as TypeScript lets an override.
    if signature.parameters.len() > event.arguments().count() {
        return Resolution::Ordinary;
    }
    let mut proven = true;
    for (parameter, (_, argument)) in signature.parameters.iter().zip(event.arguments()) {
        match argument_match(parameter.ty, argument) {
            Resolution::Ordinary => return Resolution::Ordinary,
            Resolution::Unproven => proven = false,
            Resolution::Event => {}
        }
    }
    if proven {
        Resolution::Event
    } else {
        Resolution::Unproven
    }
}

/// The scalar kinds a parameter may have to receive an event argument of a primitive .NET type.
/// The published stubs declare float arguments as plain `number`, so a Single arrives in either.
fn primitive_kinds(argument: &str) -> Option<&'static [h::ScalarKind]> {
    match argument {
        "System.Boolean" => Some(&[h::ScalarKind::Boolean]),
        "System.Int32" => Some(&[h::ScalarKind::UdonInt]),
        "System.Single" => Some(&[h::ScalarKind::Single, h::ScalarKind::Number]),
        _ => None,
    }
}

fn array_element_kind(argument: &str) -> Option<h::ScalarKind> {
    match argument.strip_suffix("[]")? {
        "System.Boolean" => Some(h::ScalarKind::Boolean),
        "System.Byte" => Some(h::ScalarKind::UdonByte),
        "System.Int32" => Some(h::ScalarKind::UdonInt),
        "System.Int64" => Some(h::ScalarKind::UdonLong),
        "System.Single" => Some(h::ScalarKind::Single),
        "System.String" => Some(h::ScalarKind::String),
        _ => None,
    }
}

fn argument_match(parameter: h::ValueType, argument: &str) -> Resolution {
    let primitive = primitive_kinds(argument);
    match (parameter.payload, primitive) {
        (Some(h::PayloadKind::Scalar(kind)), Some(kinds))
            if !parameter.null && !parameter.undefined =>
        {
            if kinds.contains(&kind) {
                Resolution::Event
            } else {
                Resolution::Ordinary
            }
        }
        // A host object is the argument only when it is exactly that class: UdonSharp compares the
        // types, and a base class or another host type would receive a value it cannot hold.
        (Some(h::PayloadKind::Native(h::NativeKind::External(class))), None)
            if !parameter.null && !parameter.undefined =>
        {
            if class.0.clr == argument {
                Resolution::Event
            } else {
                Resolution::Ordinary
            }
        }
        // A `System.String` argument is written by the host into the string variable the
        // handler's parameter is exported as, so only a string parameter receives it.
        (Some(h::PayloadKind::Scalar(h::ScalarKind::String)), None)
            if argument == "System.String" && !parameter.null && !parameter.undefined =>
        {
            Resolution::Event
        }
        // A scalar is never a host object, and an array or object is never a primitive.
        (Some(h::PayloadKind::Scalar(_)), None) if !parameter.null && !parameter.undefined => {
            Resolution::Ordinary
        }
        (Some(h::PayloadKind::Array(h::ArrayElementKind::Scalar(kind))), None)
            if !parameter.null && !parameter.undefined =>
        {
            if array_element_kind(argument) == Some(kind) {
                Resolution::Event
            } else if argument.ends_with("[]") {
                Resolution::Ordinary
            } else {
                Resolution::Unproven
            }
        }
        (Some(h::PayloadKind::NativeArray(kind)), None)
            if !parameter.null && !parameter.undefined =>
        {
            if array_element_kind(argument) == Some(kind.element()) {
                Resolution::Event
            } else if argument.ends_with("[]") {
                Resolution::Ordinary
            } else {
                Resolution::Unproven
            }
        }
        (
            Some(
                h::PayloadKind::Unknown
                | h::PayloadKind::OpaqueNonThenable
                | h::PayloadKind::Scalar(_)
                | h::PayloadKind::Mixed(_),
            )
            | None,
            _,
        ) => Resolution::Unproven,
        (Some(_), Some(_)) => Resolution::Ordinary,
        // Maps and the project's own objects are never what the SDK passes to an event. Arrays
        // with a scalar ABI element type are compared above; other arrays stay unproven because
        // their CLR element identity is not modeled here.
        (
            Some(
                h::PayloadKind::View(_)
                | h::PayloadKind::Builtin(_)
                | h::PayloadKind::Map(_)
                | h::PayloadKind::List(_)
                | h::PayloadKind::Object(_),
            ),
            None,
        ) => Resolution::Ordinary,
        (
            Some(
                h::PayloadKind::Array(_)
                | h::PayloadKind::TypedArray(_)
                | h::PayloadKind::NativeArray(_)
                | h::PayloadKind::ExternalArray(..)
                | h::PayloadKind::Native(_),
            ),
            None,
        ) => Resolution::Unproven,
    }
}
