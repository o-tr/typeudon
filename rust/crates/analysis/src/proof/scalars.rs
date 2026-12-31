use super::*;

pub(super) fn module_literals(program: &Program) -> HashMap<BindingId, Fact> {
    fn inert(expression: &Expr) -> bool {
        match &expression.kind {
            ExprKind::Literal(_) => true,
            ExprKind::Array { items, .. } => items
                .iter()
                .all(|item| matches!(item, ArrayItem::Element(value) if inert(value))),
            ExprKind::Record { fields, .. } => fields
                .iter()
                .all(|field| matches!(field, RecordItem::Field(_, value) if inert(value))),
            _ => false,
        }
    }
    let mut result = HashMap::default();
    for declaration in &program.modules {
        if !inert(&declaration.initializer) {
            break;
        }
        if declaration.binding.mutable {
            continue;
        }
        let value = match &declaration.initializer.kind {
            ExprKind::Literal(Literal::Number(value)) => Fact::number(*value),
            ExprKind::Literal(Literal::String(value)) => Fact::String(value.clone()),
            ExprKind::Literal(Literal::Boolean(value)) => Fact::Boolean(*value),
            ExprKind::Literal(Literal::Int32(value)) => Fact::Int32(*value),
            ExprKind::Literal(Literal::Null) => Fact::Null,
            ExprKind::Literal(Literal::Undefined) => Fact::Undefined,
            _ => continue,
        };
        result.insert(declaration.binding.id, value);
    }
    result
}
