//! The text of a property key that is written out in the parsed source.
use oxc_ast::ast::PropertyKey;
use std::borrow::Cow;
use typeudon_hir::constant::number_text;

/// The name of the property `key` selects, computed or not. `None` for a key that is not written
/// out, a private name, and a text that is not well formed UTF-16.
/// Why not Oxc's `PropertyKey::static_name`: it formats a number as Rust does, not as ECMAScript.
pub fn property_name<'k>(key: &'k PropertyKey<'_>) -> Option<Cow<'k, str>> {
    Some(match key {
        PropertyKey::StaticIdentifier(name) => name.name.as_str().into(),
        PropertyKey::StringLiteral(text) => text.value.as_str()?.into(),
        PropertyKey::NumericLiteral(number) => number_text(number.value).into(),
        PropertyKey::BigIntLiteral(number) => number.value.as_str().into(),
        PropertyKey::NullLiteral(_) => "null".into(),
        PropertyKey::TemplateLiteral(text) if text.expressions.is_empty() => {
            let [part] = text.quasis.as_slice() else {
                return None;
            };
            part.value.cooked.as_ref()?.as_str()?.into()
        }
        _ => return None,
    })
}
