//! The checked RegExp value helper class, its wrapper helpers, and the diagnostics that name it.

/// The checked helper source carrying the RegExp value class and its string-method wrappers.
pub const VALUE_SOURCE: &str = include_str!("regexp_value.ts");
/// The helpers of a replacement function with a value as the pattern.
pub const FUNCTION_HELPERS: &str = include_str!("regexp_value_fn.ts");

/// The note a type error that names the class gets, with the class named `RegExp`, since the
/// author wrote a regular expression and not the class.
pub fn explain(message: &str, prefix: &str) -> Option<String> {
    let class = format!("{prefix}_RegExp");
    message.contains(&class).then(|| {
        format!(
            "{}\n    note: a regular expression is lowered to a value that has only `test`, \
             `exec` (the match and the groups, without `index`, `input` or `groups`), \
             `lastIndex`, `source`, `flags` and the flag accessors; the string methods \
             (`replace`, `split`, `match`, `search`) take a regular expression where the literal \
             or a constant that holds it is written at the call, or an expression the type check \
             types as `RegExp` (a variable, parameter, field, element or call result) with a text \
             replacement or a function of the match alone, and a \
             literal written as an argument of any method call stays a literal",
            message.replace(&class, "RegExp")
        )
    })
}

/// Adds the value-helper note to a diagnostic that names the library `RegExp` type directly.
pub fn explain_regexp_name(message: &str) -> Option<String> {
    if !message.contains("'RegExp'") || message.contains("note: a regular expression") {
        return None;
    }
    Some(format!(
        "{message}\n    note: a regular expression is lowered to a value that has only `test`, \
         `exec` (the match and the groups, without `index`, `input` or `groups`), \
         `lastIndex`, `source`, `flags` and the flag accessors; the string methods \
         (`replace`, `split`, `match`, `search`) take a regular expression where the literal \
         or a constant that holds it is written at the call, or an expression the type check \
         types as `RegExp` (a variable, parameter, field, element or call result) with a text \
         replacement or a function of the match alone, and a \
         literal written as an argument of any method call stays a literal"
    ))
}

/// Names the capture-array representation when a member is missing on a library match array.
pub fn explain_match_array_members(message: &str) -> Option<String> {
    let mut updated = message.to_owned();
    for name in ["RegExpExecArray", "RegExpMatchArray"] {
        for (arguments, elements) in [
            ("", "(string | undefined)[]"),
            ("<string | undefined>", "(string | undefined)[]"),
            ("<string>", "string[]"),
        ] {
            updated = updated.replace(
                &format!("does not exist on type '{name}{arguments}'"),
                &format!("does not exist on type '{elements}'"),
            );
        }
    }
    (updated != message).then_some(updated)
}
