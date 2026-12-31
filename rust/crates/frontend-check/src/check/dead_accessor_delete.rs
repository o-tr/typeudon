use super::*;
use crate::files::GlobalPosition as _;

struct Witness {
    statements: Vec<P<Node>>,
    exemptions: HashSet<P<Node>>,
}

pub(super) fn collect(
    checker: &mut Checker,
    nodes: &[P<Node>],
    source: &str,
    checked: &mut CheckedSource,
) -> HashSet<P<Node>> {
    let (statements, exempt) = witnesses(checker, nodes);
    for statement in statements {
        if let Some(site) = crate::site::Site::of_tsrs_node(source, statement) {
            checked.accessors.dead_accessor_deletes.insert(site);
        }
    }
    exempt
}

/// The statements that delete an accessor nothing observes afterwards, and the nodes of those
/// that the accessor checks leave out.
pub(super) fn witnesses(
    checker: &mut Checker,
    nodes: &[P<Node>],
) -> (HashSet<P<Node>>, HashSet<P<Node>>) {
    let mut statements = HashSet::default();
    let mut exempt = HashSet::default();
    // Why built on the first candidate: most programs have none, and the map asks the checker
    // for the symbol of every identifier.
    let mut references = None;
    for &declaration in nodes {
        if declaration.kind() != Kind::VariableDeclaration {
            continue;
        }
        if let Some(witness) = prove(checker, nodes, &mut references, declaration) {
            statements.extend(witness.statements);
            exempt.extend(witness.exemptions);
        }
    }
    (statements, exempt)
}

type References = HashMap<P<Node>, Vec<P<Node>>>;

/// The identifiers that name each value declaration. Symbols are keyed by their value
/// declaration so one pass over the identifiers serves every candidate declaration.
fn references_by_declaration(checker: &mut Checker, nodes: &[P<Node>]) -> References {
    let mut references = References::default();
    for &reference in nodes {
        if reference.kind() != Kind::Identifier {
            continue;
        }
        let symbol = super::registration::use_symbol(checker, reference);
        if let Some(declaration) = symbol.and_then(|symbol| symbol.value_declaration()) {
            references.entry(declaration).or_default().push(reference);
        }
    }
    references
}

fn prove(
    checker: &mut Checker,
    nodes: &[P<Node>],
    references: &mut Option<References>,
    declaration: P<Node>,
) -> Option<Witness> {
    let name = declaration.name()?;
    if name.kind() != Kind::Identifier {
        return None;
    }
    let list = declaration.parent()?;
    if list.kind() != Kind::VariableDeclarationList
        || !list.flags().contains(tsrs_ast::NodeFlags::Const)
        || list
            .as_variable_declaration_list()
            .declarations()
            .nodes()
            .len()
            != 1
    {
        return None;
    }
    let declaration_statement = list.parent()?;
    let block = declaration_statement.parent()?;
    if declaration_statement.kind() != Kind::VariableStatement || block.kind() != Kind::Block {
        return None;
    }
    let literal = declaration.initializer()?;
    if literal.kind() != Kind::ObjectLiteralExpression {
        return None;
    }
    let mut data = HashSet::default();
    let mut getters = HashSet::default();
    let mut setters = HashSet::default();
    for &property in literal.properties() {
        let key = property.name()?;
        if key.kind() != Kind::Identifier || key.text() == "__proto__" {
            return None;
        }
        let keys = match property.kind() {
            Kind::PropertyAssignment => &mut data,
            Kind::GetAccessor => &mut getters,
            Kind::SetAccessor => &mut setters,
            _ => return None,
        };
        if !keys.insert(key.text().to_owned()) {
            return None;
        }
    }
    if getters.is_empty() || getters != setters || !data.is_disjoint(&getters) {
        return None;
    }
    let owner = checker.get_symbol_at_location_exported(name)?;
    let mut statements = Vec::new();
    let mut exemptions = HashSet::default();
    let references = references.get_or_insert_with(|| references_by_declaration(checker, nodes));
    for &reference in owner
        .value_declaration()
        .and_then(|declaration| references.get(&declaration))
        .map_or(&[][..], Vec::as_slice)
    {
        if reference == name {
            continue;
        }
        // Direct sibling statements establish dominance without treating source
        // order inside a closure or nested control-flow region as execution order.
        let statement = direct_statement(reference, block)?;
        if statement.global_pos()? < declaration_statement.global_end()? {
            return None;
        }
        let mut receiver = reference;
        let mut wrappers = Vec::new();
        while let Some(parent) = receiver.parent()
            && matches!(
                parent.kind(),
                Kind::ParenthesizedExpression | Kind::AsExpression | Kind::TypeAssertionExpression
            )
            && parent.expression() == Some(receiver)
        {
            wrappers.push(parent);
            receiver = parent;
        }
        let member = receiver.parent()?;
        let key = if member.kind() == Kind::PropertyAccessExpression
            && member.as_property_access_expression().expression() == receiver
        {
            member
                .as_property_access_expression()
                .name()
                .text()
                .to_owned()
        } else if member.kind() == Kind::ElementAccessExpression
            && member.as_element_access_expression().expression() == receiver
        {
            let key = member.as_element_access_expression().argument_expression;
            super::literal_keys::constant_member_name(checker, key)?
        } else {
            return None;
        };
        let parent = member.parent()?;
        if parent.kind() == Kind::DeleteExpression {
            if !getters.contains(&key)
                || statement.kind() != Kind::ExpressionStatement
                || parent.parent() != Some(statement)
                || statement.expression() != Some(parent)
            {
                return None;
            }
            statements.push(statement);
            exemptions.insert(reference);
            exemptions.insert(member);
            exemptions.extend(wrappers);
        } else {
            if !data.contains(&key) || !wrappers.is_empty() || crate::check::is_written(member) {
                return None;
            }
            let flags = crate::check::element_types::type_at(checker, member).flags();
            if !flags
                .intersects(TypeFlags::NumberLike | TypeFlags::StringLike | TypeFlags::BooleanLike)
            {
                return None;
            }
            // A member call would pass the owner as `this`, escaping the object.
            if parent.kind() == Kind::CallExpression && parent.expression() == Some(member) {
                return None;
            }
        }
    }
    (!statements.is_empty()).then_some(Witness {
        statements,
        exemptions,
    })
}

fn direct_statement(mut node: P<Node>, block: P<Node>) -> Option<P<Node>> {
    loop {
        let parent = node.parent()?;
        if parent == block {
            return Some(node);
        }
        if parent.kind() == Kind::Block || tsrs_ast::is_function_like_declaration(parent) {
            return None;
        }
        node = parent;
    }
}
