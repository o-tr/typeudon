//! A behaviour constructor that only stores constants into its own fields.
//!
//! Such a constructor is the same as giving each field the literal as its starting value, which
//! costs nothing at run time, so the stores are read here and the constructor is dropped.
use oxc_ast::ast::*;
use oxc_ast_visit::Visit;
use oxc_syntax::operator::AssignmentOperator;

use crate::syntax_effects::is_constant;

/// Whether a statement is the `super();` that opens a constructor.
pub fn calls_super(statement: &Statement<'_>) -> bool {
    matches!(statement, Statement::ExpressionStatement(statement)
        if matches!(&statement.expression, Expression::CallExpression(call)
            if matches!(call.callee, Expression::Super(_)) && call.arguments.is_empty() && !call.optional))
}

/// The field a `this.f = <literal>;` statement stores to, and the value.
pub fn stored<'b, 'a>(statement: &'b Statement<'a>) -> Option<(&'b str, &'b Expression<'a>)> {
    let Statement::ExpressionStatement(statement) = statement else {
        return None;
    };
    let Expression::AssignmentExpression(assignment) = &statement.expression else {
        return None;
    };
    if assignment.operator != AssignmentOperator::Assign || !is_constant(&assignment.right) {
        return None;
    }
    let AssignmentTarget::StaticMemberExpression(member) = &assignment.left else {
        return None;
    };
    (matches!(member.object, Expression::ThisExpression(_)) && !member.optional)
        .then_some((member.property.name.as_str(), &assignment.right))
}

/// Whether an expression mentions `this` or `super`: the initializer would then read a field that the
/// constructor changes only after every initializer has run.
struct ReadsThis(bool);
impl<'a> Visit<'a> for ReadsThis {
    fn visit_this_expression(&mut self, _: &ThisExpression) {
        self.0 = true;
    }
    // `super.m()` runs the inherited body on the same instance, as a call on `this` does.
    fn visit_super(&mut self, _: &Super) {
        self.0 = true;
    }
}

/// The constructor of `class` and the literal each of its stores gives a field, when the
/// constructor only stores literals into fields of the class whose own starting values run
/// nothing; `None` otherwise. A constructor with no store at all is the constructor a derived
/// class has without writing one.
pub struct LiteralConstructor<'b, 'a> {
    /// Where the constructor is among the members of the class.
    pub position: usize,
    pub stores: Vec<(&'b str, &'b Expression<'a>)>,
}

pub fn literal_constructor<'b, 'a>(class: &'b Class<'a>) -> Option<LiteralConstructor<'b, 'a>> {
    let position = class.body.body.iter().position(|element| {
        matches!(element, ClassElement::MethodDefinition(method)
            if method.kind == MethodDefinitionKind::Constructor)
    })?;
    let ClassElement::MethodDefinition(constructor) = &class.body.body[position] else {
        return None;
    };
    let function = &constructor.value;
    let body = function.body.as_ref()?;
    if constructor.decorators.len() + function.params.items.len() != 0
        || function.params.rest.is_some()
        || function.r#async
        || function.generator
        || !matches!(body.statements.first(), Some(first) if calls_super(first))
    {
        return None;
    }
    let mut stores = Vec::new();
    for statement in body.statements.iter().skip(1) {
        stores.push(stored(statement)?);
    }
    if stores.is_empty() {
        return Some(LiteralConstructor { position, stores });
    }
    // A starting value that reads `this` sees the field before the constructor stores to it, so
    // moving the store into the initializer would change what that value reads.
    let mut reads = ReadsThis(false);
    for element in &class.body.body {
        if let ClassElement::PropertyDefinition(field) = element
            && !field.r#static
            && let Some(value) = &field.value
        {
            reads.visit_expression(value);
        }
    }
    if reads.0 {
        return None;
    }
    // Every target must be a field of this class whose own starting value has no effect.
    for (name, _) in &stores {
        let field = class.body.body.iter().find_map(|element| match element {
            ClassElement::PropertyDefinition(field)
                if matches!(&field.key, PropertyKey::StaticIdentifier(key) if key.name == *name)
                    && !field.computed =>
            {
                Some(field)
            }
            _ => None,
        })?;
        if field.r#static
            || field.declare
            || !field.decorators.is_empty()
            || !field.value.as_ref().is_none_or(is_constant)
        {
            return None;
        }
    }
    Some(LiteralConstructor { position, stores })
}
