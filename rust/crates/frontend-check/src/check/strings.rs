use super::*;
use crate::hir::{RefusedStringMethod, StringSearch, StringTransform};

// Only called on authenticated default-library files. Member/signature identity
// is checked again at each call; spelling alone never grants an intrinsic.
pub(super) fn collect(node: P<Node>, declarations: &mut Vec<(P<Node>, StringMember)>) {
    node.for_each_child(&mut |node| {
        if node.kind() == Kind::InterfaceDeclaration
            && node.name().is_some_and(|name| name.text() == "String")
        {
            for member in node.as_interface_declaration().members().nodes() {
                let Some(name) = member.name().filter(|name| name.kind() == Kind::Identifier)
                else {
                    continue;
                };
                let capability = match (member.kind(), name.text()) {
                    (Kind::PropertySignature, "length") => StringMember::Length,
                    (Kind::MethodSignature, "slice") => StringMember::Slice,
                    (Kind::MethodSignature, "split") => StringMember::Split,
                    (Kind::MethodSignature, "replace") => StringMember::Replace,
                    (Kind::MethodSignature, "toString") => StringMember::ToString,
                    (Kind::MethodSignature, "indexOf") => {
                        StringMember::Search(StringSearch::IndexOf)
                    }
                    (Kind::MethodSignature, "includes") => {
                        StringMember::Search(StringSearch::Includes)
                    }
                    (Kind::MethodSignature, "startsWith") => {
                        StringMember::Search(StringSearch::StartsWith)
                    }
                    (Kind::MethodSignature, "endsWith") => {
                        StringMember::Search(StringSearch::EndsWith)
                    }
                    (Kind::MethodSignature, "charCodeAt") => {
                        StringMember::Search(StringSearch::CharCodeAt)
                    }
                    (Kind::MethodSignature, "charAt") => StringMember::Search(StringSearch::CharAt),
                    (Kind::MethodSignature, "codePointAt") => {
                        StringMember::Search(StringSearch::CodePointAt)
                    }
                    (Kind::MethodSignature, "repeat") => StringMember::Search(StringSearch::Repeat),
                    (Kind::MethodSignature, "substring") => {
                        StringMember::Search(StringSearch::Substring)
                    }
                    (Kind::MethodSignature, "substr") => StringMember::Search(StringSearch::Substr),
                    (Kind::MethodSignature, "concat") => StringMember::Search(StringSearch::Concat),
                    (Kind::MethodSignature, "lastIndexOf") => {
                        StringMember::Search(StringSearch::LastIndexOf)
                    }
                    (Kind::MethodSignature, "trim") => {
                        StringMember::Transform(StringTransform::Trim)
                    }
                    (Kind::MethodSignature, "trimStart") => {
                        StringMember::Transform(StringTransform::TrimStart)
                    }
                    (Kind::MethodSignature, "trimEnd") => {
                        StringMember::Transform(StringTransform::TrimEnd)
                    }
                    (Kind::MethodSignature, "replaceAll") => StringMember::ReplaceAll,
                    (Kind::MethodSignature, "localeCompare") => {
                        StringMember::Refused(RefusedStringMethod::LocaleCompare)
                    }
                    (Kind::MethodSignature, "normalize") => StringMember::Normalize,
                    (Kind::MethodSignature, "padStart") => StringMember::Pad(true),
                    (Kind::MethodSignature, "padEnd") => StringMember::Pad(false),
                    (Kind::MethodSignature, "toLowerCase") => {
                        StringMember::Transform(StringTransform::Lowercase)
                    }
                    (Kind::MethodSignature, "toUpperCase") => {
                        StringMember::Transform(StringTransform::Uppercase)
                    }
                    _ => continue,
                };
                declarations.push((*member, capability));
            }
        }
        false
    });
}
