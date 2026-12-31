//! Export slots follow the original receiver chain, even when a linked
//! declaration has no body or its visible signature lives on another type.
use super::*;
use crate::behaviour_names::{ExportLayout, ExportNames, authenticated_class};
use crate::hir::BehaviourCallBinding;
use crate::shared::BehaviourSelection;

pub struct ClassLayout {
    pub names: ExportNames,
    pub nominal: Option<BehaviourCallBinding>,
    pub contract: InvocationContract,
    pub owner: String,
    pub retained: bool,
}

pub(in crate::check) fn layout_of(
    checked: &CheckedSource,
    held: &str,
    selection: &BehaviourSelection,
) -> Option<ClassLayout> {
    let (last, _, origin) = selection.lineage.last()?;
    if last != held || selection.overloaded {
        return None;
    }
    let mut chain = Vec::new();
    let mut owner = None;
    for (name, site, expected) in &selection.lineage {
        let written = checked.generated.behaviour_classes.get(name)?;
        if &written.site != site || &written.origin != expected {
            return None;
        }
        let mut retained = false;
        if let Some(origin) = expected {
            let mut matches = checked
                .nominal_behaviours
                .declarations
                .iter()
                .filter(|class| class.linked_name == *name);
            let actual = matches.next()?;
            if matches.next().is_some() || authenticated_class(written, actual)? != origin {
                return None;
            }
            retained = !actual.projected;
        }
        if name == &selection.owner {
            let mut methods = written
                .methods
                .iter()
                .filter(|method| method.key_start == selection.key_start);
            let method = methods.next()?;
            if methods.next().is_some()
                || owner.is_some()
                || method.is_static
                || method.name != selection.name
            {
                return None;
            }
            owner = Some((name, retained, method));
        }
        chain.push(written);
    }
    let (owner, retained, method) = owner?;
    let layout = ExportLayout::of_classes(&chain, true)?;
    let names = layout.get(false, &method.name)?.clone();
    let nominal = if let Some(held) = origin {
        let path = names.nominal_path.as_ref()?;
        let selected = method.origin.as_ref()?;
        if selected.key_start != selection.key_start || path.last() != Some(selected) {
            return None;
        }
        Some(BehaviourCallBinding {
            held: held.clone(),
            path: path.clone(),
        })
    } else {
        None
    };
    Some(ClassLayout {
        names,
        nominal,
        contract: method.invocation.clone()?,
        owner: owner.clone(),
        retained,
    })
}
