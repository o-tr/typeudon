//! A capture type is a projection of the same authenticated closed source
//! component and actual created class identities as authored storage.
use super::*;
use crate::check::ClosureCapture;
use crate::hir::{ValueType, ViewId};

pub(super) struct PreparedCapture {
    declaration: SourceSpan,
    reads: std::vec::Vec<SourceSpan>,
    origins: std::vec::Vec<SourceSpan>,
}

pub(super) fn prepare(component: &ClosureStorageComponent) -> std::vec::Vec<PreparedCapture> {
    component
        .bindings
        .iter()
        .filter(|binding| !binding.capture_reads.is_empty())
        .map(|binding| PreparedCapture {
            declaration: binding.declaration,
            reads: binding.capture_reads.clone(),
            // The source component proves one immutable origin for all aliases.
            origins: component.origins.clone(),
        })
        .collect()
}

struct Projection {
    reads: HashSet<SourceSpan>,
    classes: std::vec::Vec<String>,
    view: ViewId,
}

#[derive(Default)]
pub(in crate::tsnormalize) struct GeneratedCaptures {
    bindings: HashMap<u32, Option<Projection>>,
    pub(super) projected_origins: HashSet<SourceSpan>,
}

impl GeneratedCaptures {
    pub(super) fn add(
        &mut self,
        component: &Prepared,
        checked: &CheckedSource,
        copy_origins: Option<&CopyOrigins>,
        classes: &HashMap<SourceSpan, Option<(usize, &str)>>,
    ) {
        let Some(group) = checked.function_tags.closures.get(component.signature) else {
            return;
        };
        for capture in &component.captures {
            let Some(classes) = actual_classes(
                copy_origins,
                classes,
                &checked.function_tags,
                component.signature,
                &capture.origins,
            ) else {
                continue;
            };
            let projection = Projection {
                reads: capture.reads.iter().copied().collect(),
                classes,
                view: group.view,
            };
            self.bindings
                .entry(capture.declaration.start)
                .and_modify(|entry| *entry = None)
                .or_insert(Some(projection));
        }
    }

    fn projection(&self, capture: &ClosureCapture) -> Option<&Projection> {
        let view = capture.generated_callable_capture()?;
        let projection = self.bindings.get(&capture.declaration.offset)?.as_ref()?;
        if view != projection.view {
            return None;
        }
        capture
            .reads
            .iter()
            .all(|read| {
                read.start.instance == 0
                    && projection.reads.contains(&SourceSpan {
                        start: read.start.offset,
                        end: read.end,
                    })
            })
            .then_some(projection)
    }

    pub(in crate::tsnormalize) fn projected(&self, origin: SourceSpan) -> bool {
        self.projected_origins.contains(&origin)
    }

    pub(in crate::tsnormalize) fn has(&self, capture: &ClosureCapture) -> bool {
        self.projection(capture).is_some()
    }

    pub(in crate::tsnormalize) fn annotation<'a>(
        &self,
        capture: &ClosureCapture,
        carrier: ValueType,
        builder: &oxc_ast::builder::AstBuilder<'a>,
    ) -> Option<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>> {
        if carrier != capture.ty {
            return None;
        }
        let proof = self.projection(capture)?;
        Some(TSTypeAnnotation::boxed(
            SPAN,
            class_type(&proof.classes, false, false, builder),
            builder,
        ))
    }
}
