//! Ordinary mutable lexical storage placement shared by closure and class
//! evaluation captures. Each consumer still owns lifetime and use census.
use super::*;
use crate::files::GlobalPosition as _;

#[derive(Clone)]
pub enum Placement {
    Parameter,
    ParameterEntry { owner: P<Node>, reads: Vec<P<Node>> },
    InitializedLocal { statement: P<Node> },
    IterationPattern,
}

/// The common storage placement discriminator. A client may further
/// constrain whether an initialized header is an ordinary location or an
/// iteration copy, but cannot invent a different parameter/let readiness.
pub fn placement(
    checker: &mut Checker,
    declaration: P<Node>,
    holder: P<Node>,
    at: u32,
) -> Option<Placement> {
    if declaration.name()?.kind() != Kind::Identifier {
        return None;
    }
    if holder.kind() == Kind::Parameter {
        return parameter_placement(checker, declaration, holder, at);
    }
    if holder.kind() != Kind::VariableDeclaration
        || !tsrs_ast::is_var_let(holder)
        || holder.global_end()? > at
    {
        return None;
    }
    let statement = holder.parent()?.parent()?;
    if holder.initializer().is_none() {
        // A pattern of a for-of head binds anew in each iteration.
        let body = (holder != declaration && statement.kind() == Kind::ForOfStatement)
            .then(|| statement.as_for_in_or_of_statement().statement())?;
        return (body.global_pos()? <= at).then_some(Placement::IterationPattern);
    }
    Some(Placement::InitializedLocal { statement })
}

impl Placement {
    pub fn ordinary(&self) -> bool {
        match self {
            Self::Parameter => true,
            Self::InitializedLocal { statement } => statement.kind() == Kind::VariableStatement,
            _ => false,
        }
    }
}

/// Ordinary parameter cells are created in the body. A use before then
/// needs a distinct proof that the owner initializes its bindings in order
/// as locals. No pattern or retained activation can assume this placement.
fn parameter_placement(
    checker: &mut Checker,
    declaration: P<Node>,
    holder: P<Node>,
    at: u32,
) -> Option<Placement> {
    let function = super::value_flow::enclosing_function(holder)?;
    let start = function.body()?.global_pos()?;
    if at < start {
        return None;
    }
    let parameters = function.parameters();
    let position = parameters
        .iter()
        .position(|&parameter| parameter == holder)?;
    let mut reads = Vec::new();
    for (index, parameter) in parameters.iter().enumerate() {
        let evaluated = [
            parameter.initializer(),
            parameter
                .name()
                .filter(|name| name.kind() != Kind::Identifier),
        ];
        for expression in evaluated.into_iter().flatten() {
            let mut nodes = Vec::new();
            super::collect_nodes(expression, &mut nodes);
            for node in nodes.into_iter().filter(|&node| {
                node.kind() == Kind::Identifier
                    && declaration.name() != Some(node)
                    && !tsrs_ast::is_right_side_of_property_access(node)
                    && super::registration::use_symbol(checker, node)
                        .and_then(|symbol| symbol.value_declaration())
                        == Some(declaration)
            }) {
                if holder != declaration
                    || index <= position
                    || super::is_written(node)
                    || !super::held_generators::is_generator(function)
                {
                    return None;
                }
                reads.push(node);
            }
        }
    }
    if reads.is_empty() {
        Some(Placement::Parameter)
    } else {
        Some(Placement::ParameterEntry {
            owner: function,
            reads,
        })
    }
}

/// Whether `declaration` is the `let` of a `for` header that only the header's update writes:
/// each iteration holds its own copy, and a function made in it reads the copy it was made
/// with, as the object that holds the value does.
pub fn written_by_header_only(
    checker: &mut Checker,
    source: &str,
    declaration: P<Node>,
    holder: P<Node>,
) -> bool {
    use super::registration::SymbolAt;
    let Some(statement) = holder
        .parent()
        .and_then(|list| list.parent())
        .filter(|statement| statement.kind() == Kind::ForStatement)
    else {
        return false;
    };
    if tsrs_ast::is_var_const(declaration) {
        return false;
    }
    let Some(update) = statement.as_for_statement().incrementor() else {
        return false;
    };
    let (Some(from), Some(to)) = (update.global_pos(), update.global_end()) else {
        return false;
    };

    let from = tsrs_scanner::skip_trivia(source, from);
    // Why the statement only: the binding is not visible outside it.
    let mut within = Vec::new();
    crate::check::collect_nodes(statement, &mut within);
    for node in within {
        if node.kind() != Kind::Identifier || !crate::check::is_written(node) {
            continue;
        }
        let Some(symbol) = checker.symbol_at(node) else {
            continue;
        };
        if symbol.value_declaration() != Some(declaration) {
            continue;
        }
        let (Some(start), Some(end)) = (node.global_pos(), node.global_end()) else {
            return false;
        };
        if tsrs_scanner::skip_trivia(source, start) < from || end > to {
            return false;
        }
    }
    true
}
