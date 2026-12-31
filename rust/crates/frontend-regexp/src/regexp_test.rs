//! The regular-expression matcher's runtime source and the programs its typed lowering compiles.
/// The prefix of the names of the matcher's functions for `source`: one no spelled name or string
/// of the source starts with, so that no declaration the author wrote carries it. Why by cooked spelling: the generated class and functions are identified
/// after reprinting, which decodes escaped identifiers, and a member the author wrote under
/// the prefix is not a binding the symbol table names.
pub fn matcher_prefix(source: &str) -> String {
    let mut prefix = String::from("__typeudon_regex");
    // Without an escape, a name or string starting with the prefix occurs verbatim in the
    // text, so only a source that holds one (or an escape that could spell one) is parsed.
    if !source.contains(prefix.as_str()) && !source.contains("\\u") {
        return prefix;
    }
    let spelled = crate::shared_parse::with_recovered(source, |syntax| {
        typeudon_frontend_check::spelled_names::SpelledNames::of(&syntax.program)
    });
    while spelled.any_with_prefix(&prefix) {
        prefix.push('_');
    }
    prefix
}

/// The function that runs a program.
pub const AUTOMATON: &str = include_str!("regexp_test.ts");

/// The program of the regular expression `raw` and the flags it has, if it is in the subset the
/// matcher runs. Why a function of its own: the rewrite of a held `g` or `y` expression decides
/// before the calls are lowered whether they can be, and must reach the same answer.
pub fn compile_raw(
    raw: &str,
    global_ok: bool,
    ordered: bool,
    sticky_ok: bool,
) -> Option<(crate::regexp_program::Compiled, String)> {
    let close = raw.rfind('/')?;
    compile_parts(
        raw.get(1..close)?,
        &raw[close + 1..],
        global_ok,
        ordered,
        sticky_ok,
    )
}

/// Compile the actual body and flags, without inventing a literal delimiter
/// around a cooked constructor string.
pub(crate) fn compile_parts(
    pattern: &str,
    written_flags: &str,
    global_ok: bool,
    ordered: bool,
    sticky_ok: bool,
) -> Option<(crate::regexp_program::Compiled, String)> {
    let mut flags = crate::regexp_program::Flags::default();
    let mut seen = String::new();
    let mut global = false;
    let mut sticky = false;
    for flag in written_flags.chars() {
        if seen.contains(flag) {
            return None;
        }
        seen.push(flag);
        match flag {
            'm' => flags.multiline = true,
            's' => flags.dot_all = true,
            'i' => flags.ignore_case = true,
            // `v` reads the pattern as `u` does, with classes that are set expressions; the two
            // together are a syntax error.
            'u' if !written_flags.contains('v') => flags.unicode = true,
            'v' if !written_flags.contains('u') => {
                flags.unicode = true;
                flags.unicode_sets = true;
            }
            // `d` adds `indices` to the array a match gives and makes `hasIndices` true, which the
            // library the type check reads declares neither of, so a program cannot read them;
            // the match itself is the same.
            'd' => {}
            'g' if global_ok && !(sticky_ok && written_flags.contains('y')) => {
                global = true;
            }
            'y' if sticky_ok && !written_flags.contains('g') => {
                sticky = true;
            }
            _ => return None,
        }
    }
    let mut compiled = crate::regexp_program::compile(pattern, flags)?;
    compiled.global = global;
    compiled.sticky = sticky;
    // A repetition that can match nothing is left to the backtracking matcher where the match
    // found first matters. Why not the automaton: it visits a state once, so it cannot drop an
    // iteration that consumed nothing as ECMAScript does, which the other checks by itself.
    compiled.backtracks |= ordered && compiled.empty_loop;
    Some((compiled, seen))
}

/// The flags of a copied matcher whose sticky cursor is not observed.
pub(crate) fn flags_without_sticky(flags: &str) -> String {
    flags.chars().filter(|&c| c != 'y').collect()
}

/// The literal without its `y` flag.
pub(crate) fn without_sticky(raw: &str) -> String {
    match raw.rfind('/') {
        Some(close) => {
            let flags = flags_without_sticky(&raw[close + 1..]);
            format!("{}{flags}", &raw[..=close])
        }
        None => raw.to_owned(),
    }
}

/// `replacement` with each `$<name>` of a pattern that has named groups written as the `$nn` of
/// its group, or removed when no group has the name, and a `$<` that is not closed left as it is,
/// as `GetSubstitution` reads them. `None` for a group above 99, which `$nn` cannot name.
pub fn named_replacement(replacement: &str, names: &[(String, usize)]) -> Option<String> {
    let mut out = String::new();
    let mut rest = replacement;
    while let Some(at) = rest.find('$') {
        out.push_str(&rest[..at]);
        let after = &rest[at + 1..];
        if let Some(inner) = after.strip_prefix('<')
            && let Some(close) = inner.find('>')
        {
            // Groups of one name are in different alternatives: the one that took part has
            // text and the others are empty, so their `$nn` in a row read the text of the one.
            for (_, index) in names.iter().filter(|(name, _)| name == &inner[..close]) {
                if *index > 99 {
                    return None;
                }
                out.push_str(&format!("${index:02}"));
            }
            rest = &inner[close + 1..];
        } else if let Some(after_dollar) = after.strip_prefix('$') {
            out.push_str("$$");
            rest = after_dollar;
        } else {
            out.push('$');
            rest = after;
        }
    }
    out.push_str(rest);
    Some(out)
}
