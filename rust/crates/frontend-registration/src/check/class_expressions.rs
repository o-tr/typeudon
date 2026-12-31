//! The two bindings of a named class expression evaluated once by a module.
//! Keep the lexical class name (also its observable function name). Only the
//! outside receivers move, so class evaluation and static dispatch see an
//! ordinary declaration at the original evaluation point.

use super::*;
use crate::files::GlobalPosition as _;
use crate::syntax_edits::Edits;
use registration::{MemberAccess, SymbolAt};
use value_flow::{Sink, sink};

pub fn normalize(source: &str) -> Option<String> {
    let program = input_program(source);
    let file = program.get_source_file(&crate::check::input_path())?;
    let mut checker = program.get_type_checker_for_file(&program.context, file);
    let mut nodes = Vec::new();
    collect_nodes(file.as_node(), &mut nodes);
    let mut classes = Vec::new();
    let references = source::reference_inventory(&mut checker, &nodes, |node| {
        if node.kind() == Kind::ClassExpression {
            classes.push(node);
        }
    });
    let mut edits = Edits::default();
    for class in classes {
        let Some((statement, binding)) = written_binding(&mut checker, class) else {
            continue;
        };
        let Some(uses) = references.get(&binding) else {
            continue;
        };
        if let Some(changes) = declaration(&mut checker, &nodes, class, statement, uses, source) {
            for (range, text) in changes {
                edits.rewrite(range, text);
            }
        }
    }
    edits.apply(source)
}

fn written_binding(
    checker: &mut Checker,
    class: P<Node>,
) -> Option<(P<Node>, P<tsrs_ast::Symbol>)> {
    let Sink::Initializes(declaration) = sink(class) else {
        return None;
    };
    if declaration.kind() != Kind::VariableDeclaration
        || !tsrs_ast::is_var_const(declaration)
        || !module_evaluation::module_owned_declaration(declaration)
        || declaration.type_node().is_some()
    {
        return None;
    }
    let list = declaration.parent()?;
    let statement = list.parent()?;
    let name = declaration.name()?;
    if name.kind() != Kind::Identifier
        || list.as_variable_declaration_list().declarations().nodes() != [declaration]
        || statement
            .modifier_flags()
            .contains(tsrs_ast::ModifierFlags::Export)
    {
        return None;
    }
    let binding = checker.symbol_at(name)?;
    (binding.declarations() == [declaration]).then_some((statement, binding))
}

type Change = (std::ops::Range<usize>, String);

fn declaration(
    checker: &mut Checker,
    nodes: &[P<Node>],
    class: P<Node>,
    statement: P<Node>,
    uses: &[P<Node>],
    source: &str,
) -> Option<Vec<Change>> {
    if tsrs_ast::has_decorators(class) {
        return None;
    }
    let inner = class.name()?;
    let lexical = checker.symbol_at(inner)?;
    // Lifting the name must neither capture another use nor move a receiver
    // under a shadow. Compare cooked identifiers only for name hygiene.
    if lexical.declarations() != [class]
        || nodes.iter().any(|&node| {
            node.kind() == Kind::Identifier
                && node.text() == inner.text()
                && registration::use_symbol(checker, node) != Some(lexical)
        })
    {
        return None;
    }
    let start =
        |node: P<Node>| Some(tsrs_scanner::skip_trivia(source, node.global_pos()?) as usize);
    let mut changes = vec![(start(statement)?..start(class)?, String::new())];
    let declaration = class.parent()?;
    for &receiver in uses {
        if Some(receiver) == declaration.name() {
            continue;
        }
        // During initialization the inner name exists before the outside
        // constant does. Never turn a read of the latter into an inner read.
        if receiver.pos() >= class.pos() && receiver.end() <= class.end() {
            return None;
        }
        let (Sink::Member(access) | Sink::Element(access)) = sink(receiver) else {
            return None;
        };
        let member = MemberAccess::checked(access, checker)?.single_declaration(checker)?;
        let owner = inheritance::member_declaring_owner(member)?;
        if !tsrs_ast::has_static_modifier(member)
            || !inheritance::is_or_extends(checker, class, owner)
            || !initialized::initialized_before(declaration, receiver)
        {
            return None;
        }
        changes.push((
            start(receiver)?..receiver.global_end()? as usize,
            inner.text().to_owned(),
        ));
    }
    (changes.len() > 1).then_some(changes)
}
