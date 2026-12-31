//! Which literal a RegExp operand always holds, and whether a call may act as that literal: the
//! one answer every consumer of a pattern asks, function tags included.
use super::host_registry::LibraryDeclarations;
use super::initialized::initialized_before;
use super::value_flow::{Sink, constant_reads, sink, unwrapped};
use super::*;
use crate::files::GlobalPosition as _;

/// The checked pattern `node` always holds: a literal or constant library
/// constructor, directly or through stable constants and fields whose shared
/// declaration, write, initialization and exposure proof holds.
pub fn constant_regexp(
    checker: &mut Checker,
    source: &str,
    node: P<Node>,
) -> Option<crate::check::ConstantPattern> {
    let origin = pattern_origin(checker, node, false)?;
    let terminal = origin.terminal;
    let (body, constructed, flags) = checker.constructed_from(terminal);
    let source = if constructed
        && matches!(terminal.arguments().len(), 1 | 2)
        && (terminal.arguments().len() == 1 || flags.is_some())
    {
        CheckedPatternSource::Constructed {
            body: body.text().to_string(),
            flags: flags.map_or_else(String::new, |flags| flags.text().to_string()),
        }
    } else if terminal.kind() == Kind::RegularExpressionLiteral {
        CheckedPatternSource::Literal(source_of(source, terminal)?)
    } else {
        return None;
    };
    Some(ConstantPattern {
        source,
        initialized: origin.initialized,
        held: origin.held,
        acts_as_literal: !origin.held,
    })
}

struct PatternOrigin {
    terminal: P<Node>,
    initialized: bool,
    held: bool,
}

/// The actual stable declaration chain, shared by checked typing and lowering.
/// The checker retains its inferred-const contract, and admits no new foreign
/// or annotated alias entrance. Lowering keeps its established source policy.
fn pattern_origin(
    checker: &mut Checker,
    node: P<Node>,
    inferred_local: bool,
) -> Option<PatternOrigin> {
    let inferred_source = if inferred_local {
        Some(tsrs_ast::get_source_file_of_node(node)?)
    } else {
        None
    };
    let mut current = tsrs_ast::skip_parentheses(node);
    let mut initialized = None;
    let mut seen = HashSet::default();
    loop {
        let name = match current.kind() {
            Kind::Identifier => current,
            Kind::PropertyAccessExpression
                if current.as_property_access_expression().expression().kind()
                    == Kind::ThisKeyword =>
            {
                current.as_property_access_expression().name()
            }
            Kind::PropertyAccessExpression => return None,
            _ => {
                return Some(PatternOrigin {
                    terminal: current,
                    initialized: initialized.unwrap_or(true),
                    held: initialized.is_some(),
                });
            }
        };
        let declarations = if current.kind() == Kind::PropertyAccessExpression {
            super::called_body::local_value_symbol(checker, current)?
        } else {
            checker.get_symbol_at_location_exported(name)?
        }
        .declarations();
        if inferred_local && declarations.len() != 1 {
            return None;
        }
        let mut next = None;
        for &declaration in declarations.iter() {
            let constant = match declaration.kind() {
                Kind::VariableDeclaration => {
                    tsrs_ast::is_var_const(declaration)
                        && (!inferred_local
                            || declaration.type_node().is_none()
                                && initialized_before(declaration, current))
                }
                Kind::PropertyDeclaration => {
                    super::field_stability::stable_field_for_pattern(checker, declaration)
                }
                _ => false,
            };
            if !constant
                || inferred_source.is_some_and(|source| {
                    tsrs_ast::get_source_file_of_node(declaration) != Some(source)
                })
                || !seen.insert(declaration)
            {
                continue;
            }
            // Only the operand's own read can fail: each further constant was read to
            // initialize the one before. A stable field's shared proof establishes its
            // initialization against every use in its class.
            initialized.get_or_insert_with(|| match declaration.kind() {
                Kind::VariableDeclaration => initialized_before(declaration, node),
                _ => true,
            });
            let Some(initializer) = declaration.initializer() else {
                continue;
            };
            next = Some(tsrs_ast::skip_outer_expressions(
                initializer,
                tsrs_ast::OuterExpressionKinds::Parentheses,
            ));
            break;
        }
        current = next?;
    }
}

/// Checker callback for a copied pattern. Authenticate the exact same origin
/// and initialization as lowering, before exposing its checked literal/body
/// and constant flags to the existing result and replacement-signature logic.
pub(crate) fn written_pattern_alias_origin(
    checker: &mut Checker,
    node: P<Node>,
) -> Option<P<Node>> {
    let origin = pattern_origin(checker, node, true)?;
    if !origin.held || !origin.initialized {
        return None;
    }
    let terminal = origin.terminal;
    let (_, constructed, flags) = checker.constructed_from(terminal);
    (terminal.kind() == Kind::RegularExpressionLiteral
        || constructed
            && matches!(terminal.arguments().len(), 1 | 2)
            && (terminal.arguments().len() == 1 || flags.is_some()))
    .then_some(terminal)
}

pub struct LastIndexFlags {
    pub global: bool,
    pub sticky: bool,
}

impl ConstantPattern {
    pub fn last_index_flags(&self) -> Option<LastIndexFlags> {
        let flags = match &self.source {
            CheckedPatternSource::Literal(raw) => &raw[raw.rfind('/')? + 1..],
            CheckedPatternSource::Constructed { flags, .. } => flags,
        };
        Some(LastIndexFlags {
            global: flags.contains('g'),
            sticky: flags.contains('y'),
        })
    }
}

/// [`constant_regexp`] of the pattern `operand` of the library call `call`, with whether that
/// call may act as the literal. Without `g` or `y` no operation reads what another wrote to the
/// object, and a `g` object that only string methods take is left as it was made, its
/// `lastIndex` 0.
pub fn pattern_of_call(
    checker: &mut Checker,
    source: &str,
    library: &LibraryDeclarations,
    program: &[P<Node>],
    call: P<Node>,
    operand: P<Node>,
) -> Option<crate::check::ConstantPattern> {
    let mut constant = constant_regexp(checker, source, operand)?;
    if constant.held {
        let flags = constant.last_index_flags()?;
        // A held constructor's actual state remains observable. The
        // constructive origin authenticates its pattern, not substitution.
        constant.acts_as_literal = if constant.source.literal_text().is_none() || flags.sticky {
            false
        } else if flags.global {
            only_string_methods_take(checker, library, program, operand)
        } else {
            // `replaceAll` throws for a pattern without `g`, which the value does.
            checker
                .get_resolved_signature_exported(call)
                .declaration()
                .is_none_or(|declaration| {
                    !library.regexp_string_replace_alls.contains(&declaration)
                })
        };
    }
    Some(constant)
}

/// Whether every use of the constant `operand` names is as the pattern of a string method. False
/// where [`constant_reads`] does not know every read, and for a constant initialized by another.
fn only_string_methods_take(
    checker: &mut Checker,
    library: &LibraryDeclarations,
    program: &[P<Node>],
    operand: P<Node>,
) -> bool {
    let operand = tsrs_ast::skip_parentheses(operand);
    let symbol = if operand.kind() == Kind::PropertyAccessExpression {
        super::called_body::local_value_symbol(checker, operand)
    } else {
        checker.get_symbol_at_location_exported(operand)
    };
    let Some(symbol) = symbol else {
        return false;
    };
    let [declaration] = symbol.declarations()[..] else {
        return false;
    };
    let literal = declaration.initializer().is_some_and(|initializer| {
        tsrs_ast::skip_parentheses(initializer).kind() == Kind::RegularExpressionLiteral
    });
    literal
        && constant_reads(checker, program, declaration).is_some_and(|reads| {
            reads
                .into_iter()
                .all(|read| taken_as_pattern(checker, library, unwrapped(read)))
        })
}

/// Whether what `value` goes to only reads the pattern.
fn taken_as_pattern(checker: &mut Checker, library: &LibraryDeclarations, value: P<Node>) -> bool {
    match sink(value) {
        Sink::Unused | Sink::Thrown | Sink::Compared => true,
        Sink::Argument(call) => {
            call.kind() == Kind::CallExpression
                && call.arguments().first() == Some(&value)
                && checker
                    .get_resolved_signature_exported(call)
                    .declaration()
                    .is_some_and(|declaration| {
                        [
                            &library.regexp_string_searches,
                            &library.regexp_string_replaces,
                            &library.regexp_string_replace_alls,
                            &library.regexp_string_splits,
                            &library.regexp_string_matches,
                            &library.regexp_string_match_alls,
                        ]
                        .iter()
                        .any(|methods| methods.contains(&declaration))
                    })
        }
        Sink::Through(_)
        | Sink::Assigned { .. }
        | Sink::Initializes(_)
        | Sink::Member(_)
        | Sink::Element(_)
        | Sink::Callee(_)
        | Sink::Tag(_)
        | Sink::Returned(_)
        | Sink::ArrayElement(_)
        | Sink::Property { .. }
        | Sink::Spread(_)
        | Sink::ObjectSpread(_)
        | Sink::Iterated(_)
        | Sink::Awaited(_)
        | Sink::Yielded { .. }
        | Sink::Declares(_)
        | Sink::Default(_)
        | Sink::Unknown(_) => false,
    }
}

/// The source text of `node`, without the trivia before it.
fn source_of(source: &str, node: P<Node>) -> Option<String> {
    let start = tsrs_scanner::skip_trivia(source, node.global_pos()?);
    Some(source[start as usize..node.global_end()? as usize].to_owned())
}
