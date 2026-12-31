//! Which top-level functions and classes the program reaches. This is the one owner of that
//! answer: an unreached declaration is left out of the registration and of the lowered program,
//! so nothing after this asks whether it is used.
use super::*;

/// The candidates that nothing the program runs mentions, by the site of their names.
///
/// Every statement that is not a candidate runs or may run, and everything a reached
/// declaration mentions is reached, in a type position too. Why not only what may be called or
/// constructed: a mention is all a later stage needs to name the declaration.
pub(super) fn unreached(
    checker: &mut Checker,
    nodes: &[P<Node>],
    file: P<Node>,
    source: &str,
    retained: &HashSet<String>,
    storage: &host_registry::StorageTypes,
    entry: Option<(&str, &host_registry::HostDeclarations)>,
) -> HashMap<P<Node>, crate::site::Site<crate::site::Ident>> {
    // Without an authenticated root there is no other program. In particular a
    // missing entry must still diagnose the declared behaviours in the file.
    let entry = entry.filter(|(name, host)| {
        file.statements().iter().copied().any(|class| {
            tsrs_ast::is_class_declaration(class)
                && class.name().is_some_and(|id| id.text() == *name)
                && {
                    let written = host.written_behaviour(checker, class);
                    written.based && written.decorated
                }
        })
    });
    let mut candidates: HashMap<P<Node>, (P<Node>, _)> = HashMap::default();
    let mut declarations = HashMap::default();
    // In source order, so that a base class is judged before the classes that extend it.
    for node in nodes.iter().copied() {
        if node.parent() != Some(file)
            || node
                .modifier_flags()
                .intersects(ModifierFlags::Default | ModifierFlags::Ambient)
        {
            continue;
        }
        let Some(name) = node.name().filter(|name| name.kind() == Kind::Identifier) else {
            continue;
        };
        // A sibling program is a root only in its own compilation. Keep it in the
        // same graph as the helpers it constructs, so any mention in reached code
        // (including a type annotation) retains both and the usual owner checks.
        let sibling = entry.is_some_and(|(requested, host)| {
            name.text() != requested
                && tsrs_ast::is_class_declaration(node)
                && inert_behaviour(checker, node, host)
        });
        if !sibling && node.modifier_flags().contains(ModifierFlags::Export) {
            continue;
        }
        let droppable = match node.kind() {
            Kind::FunctionDeclaration => node.body().is_some(),
            Kind::ClassDeclaration => declaring_runs_nothing(checker, node, &declarations, sibling),
            _ => false,
        };
        if !droppable || retained.contains(name.text()) {
            continue;
        }
        let Some(symbol) = checker.get_symbol_at_location_exported(name) else {
            continue;
        };
        // Overloads and merged declarations are kept whole.
        if symbol.declarations() != [node] {
            continue;
        }
        let Some(site) = crate::site::Site::of_tsrs_node(source, name) else {
            continue;
        };
        declarations.insert(symbol, node);
        candidates.insert(node, (name, site));
    }
    // The candidate each node is written in, if any. A parent precedes its children.
    let mut within: HashMap<P<Node>, P<Node>> = HashMap::default();
    let mut mentions: HashMap<P<Node>, Vec<P<Node>>> = HashMap::default();
    let mut pending = Vec::new();
    // A reached base takes its subclasses with it. Why: class tests and dispatch are answered
    // from every class that extends it, whether or not the program names the subclass.
    for &class in candidates.keys() {
        if class.kind() == Kind::ClassDeclaration
            && let Some(base) = super::inheritance::base_class(checker, class)
        {
            mentions.entry(base).or_default().push(class);
        }
    }
    for node in nodes.iter().copied() {
        let owner = if candidates.contains_key(&node) {
            Some(node)
        } else {
            node.parent()
                .and_then(|parent| within.get(&parent).copied())
        };
        if let Some(owner) = owner {
            within.insert(node, owner);
        }
        if owner.is_some_and(|owner| candidates[&owner].0 == node) {
            continue;
        }
        let mut mention = |symbol| {
            if let Some(&target) = declarations.get(&symbol) {
                match owner {
                    Some(owner) => mentions.entry(owner).or_default().push(target),
                    None => pending.push(target),
                }
            }
        };
        if let Some(symbol) = mentioned(checker, node) {
            mention(symbol);
        }
        storage.mentions(checker, node, mention);
    }
    let mut reached = HashSet::default();
    while let Some(declaration) = pending.pop() {
        if reached.insert(declaration) {
            pending.extend(mentions.get(&declaration).into_iter().flatten().copied());
        }
    }
    candidates
        .into_iter()
        .filter(|(node, _)| !reached.contains(node))
        .map(|(node, (_, site))| (node, site))
        .collect()
}

fn mentioned(checker: &mut Checker, node: P<Node>) -> Option<P<Symbol>> {
    if node.kind() == Kind::ExportSpecifier {
        return checker.get_export_specifier_local_target_symbol(node);
    }
    if node.kind() != Kind::Identifier {
        return None;
    }
    super::registration::use_symbol(checker, node)
}

/// Only the host marker itself runs at declaration time. An argument, extra
/// decorator or evaluated receiver could run arbitrary code before Start.
fn inert_behaviour(
    checker: &mut Checker,
    class: P<Node>,
    host: &host_registry::HostDeclarations,
) -> bool {
    let written = host.written_behaviour(checker, class);
    written.based
        && written.decorated
        && super::inheritance::extends_expression(class).is_some_and(tsrs_ast::is_identifier)
        && class.decorators().len() == 1
        && class.decorators()[0].expression().is_some_and(|call| {
            call.arguments().is_empty() && call.expression().is_some_and(tsrs_ast::is_identifier)
        })
}

/// Whether evaluating the class declaration runs no code and hands the class to nothing: no
/// decorator, static block, static initializer or computed member name, and
/// no base other than a class of which the same holds. An authenticated sibling
/// can also have the host base and marker. Its members obey the same rules.
fn declaring_runs_nothing(
    checker: &mut Checker,
    class: P<Node>,
    droppable: &HashMap<P<Symbol>, P<Node>>,
    sibling: bool,
) -> bool {
    let based = super::inheritance::extends_clause(class).is_some();
    let droppable_base = !based
        || super::inheritance::base_class(checker, class).is_some_and(|base| {
            base.name()
                .and_then(|name| checker.get_symbol_at_location_exported(name))
                .is_some_and(|symbol| droppable.get(&symbol) == Some(&base))
        });
    let inert = |member: P<Node>| {
        let flags = member.modifier_flags();
        !flags.contains(ModifierFlags::Decorator)
            && member.kind() != Kind::ClassStaticBlockDeclaration
            && member
                .name()
                .is_none_or(|name| name.kind() != Kind::ComputedPropertyName)
            && (member.kind() != Kind::PropertyDeclaration
                || !flags.contains(ModifierFlags::Static)
                || member.initializer().is_none())
    };
    (sibling || (!class.modifier_flags().contains(ModifierFlags::Decorator) && droppable_base))
        // A parameter decorator runs even when the constructor or method never does.
        && !tsrs_ast::child_is_decorated(true, class, None)
        && class.members().iter().copied().all(inert)
}
