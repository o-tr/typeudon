//! The text form of a class that is projected to an interface: the edits of its own text that
//! leave the interface `erased_classes::project` builds, so that the file joins the program as
//! written.

use super::text_form::TextForm;
use oxc_ast::ast::*;
use oxc_span::{GetSpan, Span};

fn public(accessibility: Option<TSAccessibility>) -> bool {
    matches!(accessibility, None | Some(TSAccessibility::Public))
}

/// Only non-behaviour data classes without instance methods reach this form.
pub(super) fn interface_form(class: &Class<'_>, id: &BindingIdentifier<'_>, form: &mut TextForm) {
    for decorator in &class.decorators {
        if decorator.span.start < class.span.start {
            form.replace(decorator.span, "");
        }
    }
    form.replace(Span::new(class.span.start, id.span.start), "interface ");
    let body = class.body.span.start;
    let header_end = class
        .type_parameters
        .as_ref()
        .map_or(id.span.end, |parameters| parameters.span.end);
    match &class.heritage {
        Some(heritage) => {
            let base = heritage.expression.span();
            form.replace(Span::new(header_end, base.start), " extends ");
            form.replace(Span::new(base.end, body), " ");
        }
        None => {
            if !class.implements.is_empty() {
                form.replace(Span::new(header_end, body), " ");
            }
        }
    }
    // A `;` between members belongs to none of them, and an interface takes no stray one.
    let mut end = body + 1;
    for member in &class.body.body {
        form.replace(Span::new(end, member.span().start), "");
        end = member.span().end;
        match member {
            // `project_property` says what a property becomes.
            ClassElement::PropertyDefinition(_) | ClassElement::TSIndexSignature(_) => {}
            ClassElement::MethodDefinition(method)
                if method.kind == MethodDefinitionKind::Constructor =>
            {
                parameter_property_forms(method.span, &method.value.params, form)
            }
            _ => form.replace(member.span(), ""),
        }
    }
    form.replace(Span::new(end, class.body.span.end - 1), "");
}

/// The constructor becomes a property signature for each of its leading public parameter
/// properties.
fn parameter_property_forms(method: Span, params: &FormalParameters<'_>, form: &mut TextForm) {
    let properties = params
        .items
        .iter()
        .take_while(|parameter| parameter.has_modifier() && public(parameter.accessibility));
    // The end of what is written of the property before.
    let mut end = None;
    for parameter in properties {
        // `project_method` refuses one with no written type or no plain name.
        let Some(annotation) = &parameter.type_annotation else {
            break;
        };
        let readonly = if parameter.readonly { "readonly " } else { "" };
        let name = parameter.pattern.span().start;
        match end {
            None => form.replace(Span::new(method.start, name), readonly),
            Some(end) => form.replace(Span::new(end, name), format!("; {readonly}")),
        }
        end = Some(annotation.span.end);
    }
    match end {
        None => form.replace(method, ""),
        Some(end) => form.replace(Span::new(end, method.end), ";"),
    }
}
