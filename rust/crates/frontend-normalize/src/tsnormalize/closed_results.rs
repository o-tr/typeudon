//! Actual authored ordinary method/result annotation at its retained class home.
use super::retained_source::{authored_declaration, source_span};
use super::*;
use crate::check::{SourceSpan, type_projection::ClosedMethodResult};
use oxc_span::GetSpan;
use typeudon_frontend_support::generics::CopyOrigins;

pub(super) struct Source<'a> {
    pub allocator: &'a Allocator,
    pub text: &'a str,
    pub copies: Option<&'a CopyOrigins>,
}
pub(super) struct Site<'a> {
    pub class: Option<SourceSpan>,
    pub declaration: SourceSpan,
    pub home: Option<SourceSpan>,
    pub annotation: Option<SourceSpan>,
    pub proof: &'a ClosedMethodResult,
}

pub(super) fn matches<'a>(
    source: Source<'a>,
    method: &MethodDefinition<'a>,
    site: Site<'_>,
) -> bool {
    let Site {
        class,
        declaration,
        home,
        annotation,
        proof,
    } = site;
    let Source {
        allocator,
        text: source,
        copies: copy_origins,
    } = source;
    let PropertyKey::StaticIdentifier(key) = &method.key else {
        return false;
    };
    class == Some(proof.class)
        && method.kind == MethodDefinitionKind::Method
        && method.r#static == proof.static_method
        && authored_declaration(copy_origins, source_span(key.span)) == declaration
        && Some(authored_declaration(copy_origins, source_span(method.span))) == home
        && annotation_matches(allocator, source, copy_origins, annotation, &method.value)
}

pub(super) fn annotation_matches<'a>(
    allocator: &'a Allocator,
    source: &'a str,
    copy_origins: Option<&CopyOrigins>,
    annotation: Option<SourceSpan>,
    function: &Function<'a>,
) -> bool {
    match (annotation, function.return_type.as_ref()) {
        (None, None) => true,
        (Some(expected), Some(written)) => {
            let site = source_span(written.type_annotation.span());
            authored_declaration(copy_origins, site) == expected
                && super::retained_source::annotation_matches(
                    allocator,
                    source,
                    site,
                    &written.type_annotation,
                )
        }
        _ => false,
    }
}

/// The actual retained call, not the written method name or declared type,
/// identifies the same checked ordinary result producer.
pub(super) fn matches_call_target(
    checked: &CheckedSource,
    call: &CallExpression<'_>,
    target: u32,
    static_method: bool,
) -> bool {
    checked.project_calls.ordinary_method_target(
        typeudon_frontend_registration::site::Site::of_oxc_call(call),
        static_method,
    ) == Some(crate::hir::FunctionId(target))
}

/// Bodyless signatures have no runtime entry. The implementation's return
/// annotation is projected later by the retained closure storage proof.
pub(super) fn erase_signatures(
    program: &mut Program<'_>,
    checked: &CheckedSource,
    scoping: Scoping,
) -> Scoping {
    let erased = &checked.function_tags.result_overloads;
    if erased.is_empty() {
        return scoping;
    }
    let signature = |span: Span| erased.contains_key(&crate::check::SourceOffset(span.start));
    program.body.retain_mut(|statement| {
        match statement {
            Statement::FunctionDeclaration(function) if function.body.is_none() => {
                return !function.id.as_ref().is_some_and(|id| signature(id.span));
            }
            Statement::ClassDeclaration(class) => {
                class.body.body.retain(|member| {
                    !matches!(member, ClassElement::MethodDefinition(method)
                        if method.value.body.is_none() && signature(method.key.span()))
                });
            }
            _ => {}
        }
        true
    });
    rebuilt(program)
}
