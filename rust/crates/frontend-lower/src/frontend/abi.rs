//! How a method of one behaviour is reached from another.
//!
//! Both the provider's retention check and the caller's handover proof
//! apply to precisely the positions whose checked layout copies identity.
use super::*;
use record_arguments::{Layout, ResultLayout, StorageEffect};

/// A copied record or array differs from the callee's own where something else still holds it, so
/// such an export is lowered provisionally, and the returned tree must then pass the shared
/// whole-program ownership check (`handover::refused_returns`). This is the reason for one that
/// does not.
pub(super) fn returned_tree_refusal(result: &ResultLayout) -> Option<&'static str> {
    match &result.form {
        Layout::Array(catalog::CarriedArray::Jagged(_)) => {
            Some("it returns an array of arrays whose inner arrays are not proven exclusive")
        }
        Layout::Array(_) => Some("it returns an array that is not proven freshly allocated"),
        Layout::Record { .. } if result.flat_leaves().is_none() => {
            Some("it returns a record whose nested objects and arrays are not proven exclusive")
        }
        Layout::Record { .. } => Some(
            "it returns a record that is not proven freshly built, so a copy could differ from an object the class keeps",
        ),
        Layout::Rows(_) => Some("it returns an array of records that are not proven exclusive"),
        Layout::Value(_)
        | Layout::Optional(_)
        | Layout::Reference(_)
        | Layout::OwnerReference { .. } => None,
    }
}

/// Parameter indices are zero-based here. A synthetic caller function also
/// takes the receiver, while the provider has only the declared parameters.
pub(super) fn parameter_storage(
    layout: impl Fn(h::ValueType) -> Option<Layout>,
    parameters: impl IntoIterator<Item = h::ValueType>,
    effect: StorageEffect,
) -> impl Iterator<Item = (usize, Layout)> {
    parameters
        .into_iter()
        .enumerate()
        .filter_map(move |(position, ty)| {
            let form = layout(ty)?;
            (form.storage_effect() == effect).then_some((position, form))
        })
}

pub(super) fn foreign_element_writes(
    facts: &check::ObjectFacts,
    parameters: impl IntoIterator<Item = h::ValueType>,
) -> Vec<usize> {
    parameter_storage(
        |ty| record_arguments::layout(facts, ty),
        parameters,
        StorageEffect::ForeignElementWrites,
    )
    .map(|(position, _)| position)
    .collect()
}

/// One method's entry in the type id: `;label(name:kind,...)->name:kind;`. Why one spelling for
/// the exporting and the calling side: a caller finds its own fragment in the callee's type id as
/// text, so the two must be written by the same function.
pub(super) fn fragment<'a>(
    label: &str,
    parameters: impl IntoIterator<Item = (&'a str, (String, bool))>,
    result: Option<(&str, String)>,
) -> String {
    // Older callers advertised the hole-free form without inspecting
    // scalar leaves. A version on the checked fragment rejects stale
    // artifacts in either direction without changing any physical slot.
    let mut version = "";
    let parameters: Vec<_> = parameters
        .into_iter()
        .map(|(name, (kind, leaves))| {
            if leaves {
                version = "~p1";
            }
            format!("{name}:{kind}")
        })
        .collect();
    let result = result.map_or_else(String::new, |(name, kind)| format!("{name}:{kind}"));
    format!(";{label}({}){version}->{result};", parameters.join(","))
}

/// The typed call's private entry; its version also participates in the checked ABI fragment.
pub(super) fn typed_label(label: &str) -> String {
    format!("__typeudon_call_v2_{label}")
}
