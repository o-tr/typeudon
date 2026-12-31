//! The assignment view for a constant with a written union of function
//! types. Only a single stable initializer can tell us which signature the
//! value actually implements. The ordinary checker verdict remains intact.
use super::*;

pub fn proved_uses(
    program: &InputProgram,
    source: &str,
    verdict: &Verdict,
) -> Option<HashSet<P<Node>>> {
    if verdict.codes.is_empty() || !verdict.codes.iter().all(|code| matches!(code, 2322 | 2353)) {
        return None;
    }
    let file = program.get_source_file(&crate::check::input_path())?;
    let mut arguments = HashSet::default();
    let mut nodes = Vec::new();
    collect_nodes(file.as_node(), &mut nodes);
    let mut checker = program.get_type_checker_for_file(&program.context, file);
    let mut proved = HashSet::default();
    for node in nodes {
        match node.kind() {
            Kind::VariableDeclaration if tsrs_ast::is_var_const(node) => {
                if let Some(name) = node.name().filter(|name| name.kind() == Kind::Identifier)
                    && let Some(pos) = offset_of(name, source)
                    && verdict.offsets.contains(&pos)
                    && member_copy(&mut checker, node).is_some()
                {
                    proved.insert((2322, pos));
                }
            }
            Kind::ObjectLiteralExpression => {
                if let Some((key, call)) = argument(&mut checker, node) {
                    for member in node.as_object_literal_expression().properties().nodes() {
                        if let Some(name) = member.name()
                            && name.kind() == Kind::Identifier
                            && let Some(pos) = offset_of(name, source)
                            && verdict.offsets.contains(&pos)
                            && accepts_record(&mut checker, node, call, key, name)
                        {
                            proved.insert((2353, pos));
                            arguments.insert(node);
                        }
                    }
                }
            }
            _ => {}
        }
    }
    verdict
        .codes
        .iter()
        .zip(&verdict.offsets)
        .all(|(&code, &pos)| proved.contains(&(code, pos)))
        .then_some(arguments)
}

fn binding(checker: &mut Checker, id: P<Node>) -> Option<(P<Node>, P<Type>)> {
    let id = tsrs_ast::skip_parentheses(id);
    if id.kind() != Kind::Identifier {
        return None;
    }
    let symbol = checker.symbol_at(id)?;
    let decl = symbol.value_declaration()?;
    if decl.kind() != Kind::VariableDeclaration
        || !tsrs_ast::is_var_const(decl)
        || symbol.declarations() != [decl]
    {
        return None;
    }
    let union = crate::check::element_types::type_at(checker, decl.type_node()?);
    if union.flags() != TypeFlags::Union
        || !union
            .types()
            .iter()
            .all(|member| is_function_value_type(checker, *member))
    {
        return None;
    }
    Some((tsrs_ast::skip_parentheses(decl.initializer()?), union))
}

/// A zero-argument function is assignable to a signature taking more arguments.
/// The union alone is too wide to copy to the zero-argument signature. Require
/// the initializer to implement exactly the member that the copy requests.
fn member_copy(checker: &mut Checker, decl: P<Node>) -> Option<()> {
    let target = crate::check::element_types::type_at(checker, decl.type_node()?);
    let (initial, union) = binding(checker, decl.initializer()?)?;
    if !matches!(
        initial.kind(),
        Kind::ArrowFunction | Kind::FunctionExpression
    ) {
        return None;
    }
    let own = crate::check::element_types::type_at(checker, initial);
    let signatures = union
        .types()
        .iter()
        .copied()
        .enumerate()
        .map(|(i, ty)| (ty, i))
        .collect();
    let chosen = super::union_member(checker, own, initial.parameters().len(), union, &signatures)?;
    let member = union.types()[chosen];
    (member == target && checker.is_type_assignable_to_exported(member, own)).then_some(())
}

fn argument(checker: &mut Checker, literal: P<Node>) -> Option<(usize, P<Type>)> {
    let call = literal
        .parent()
        .filter(|parent| parent.kind() == Kind::CallExpression)?;
    let position = call.arguments().iter().position(|node| *node == literal)?;
    let callee = call.as_call_expression().expression();
    let (_, union) = binding(checker, callee)?;
    let narrowed = crate::check::element_types::type_at(checker, callee);
    union
        .types()
        .contains(&narrowed)
        .then_some((position, union))
}

/// A literal passed to one narrowed member can also supply the fields
/// of the other members. A structural argument must satisfy *all* of them.
/// Extra keys unknown to every parameter and missing fields stay errors.
fn accepts_record(
    checker: &mut Checker,
    literal: P<Node>,
    union: P<Type>,
    position: usize,
    name: P<Node>,
) -> bool {
    let object = crate::check::element_types::type_at(checker, literal);
    let wide = checker.get_widened_type_exported(object);
    let mut parameters = Vec::new();
    let mut other = false;
    for &ty in union.types() {
        let [signature] = checker.get_signatures_of_type_exported(ty, SignatureKind::Call) else {
            return false;
        };
        if signature.parameters().len() <= position {
            return false;
        }
        let parameter = checker.get_type_at_position_exported(*signature, position);
        if !parameter.flags().intersects(TypeFlags::Object)
            || !checker.is_type_assignable_to_exported(wide, parameter)
        {
            return false;
        }
        if checker
            .get_property_of_type_exported(parameter, name.text())
            .is_none()
        {
            other = true;
        }
        parameters.push(parameter);
    }
    // The checker reports only the first excess property. One valid key cannot
    // justify discarding another key (including one evaluated for its effects).
    other
        && literal
            .as_object_literal_expression()
            .properties()
            .nodes()
            .iter()
            .all(|member| {
                matches!(
                    member.kind(),
                    Kind::PropertyAssignment | Kind::ShorthandPropertyAssignment
                ) && member.name().is_some_and(|key| {
                    key.kind() == Kind::Identifier
                        && parameters.iter().any(|&parameter| {
                            checker
                                .get_property_of_type_exported(parameter, key.text())
                                .is_some()
                        })
                })
            })
}
