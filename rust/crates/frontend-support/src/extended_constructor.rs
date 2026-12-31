//! What the constructor of a class that others extend may touch.
//!
//! Node runs the constructor of a base before the field initializers of the classes below it,
//! and lowering runs every constructor of a chain at the first event, after all of them. The
//! body of a base is the same in both only where it reaches nothing a class below it declares:
//! so it may store to and read the fields of `this`, but not name `this` as a value, read `super`,
//! or read a field that the class declares without an initializer for a class below to give. A
//! call of a method on `this` (an override of a class below would run) is judged on the typed
//! program, where accessors are calls too.
use oxc_ast::ast::*;
use oxc_ast_visit::Visit;

struct Reach<'n> {
    /// Fields the class only declares: a class below initializes them after this body ran.
    abstract_fields: &'n [String],
    reason: Option<&'static str>,
}

impl<'a> Visit<'a> for Reach<'_> {
    fn visit_this_expression(&mut self, _: &ThisExpression) {
        self.reason
            .get_or_insert("uses `this` as a value, which a class below may not have initialized");
    }
    fn visit_super(&mut self, _: &Super) {
        self.reason.get_or_insert("reads `super`");
    }
    fn visit_static_member_expression(&mut self, member: &StaticMemberExpression<'a>) {
        if matches!(member.object, Expression::ThisExpression(_)) {
            if self
                .abstract_fields
                .iter()
                .any(|name| name == member.property.name.as_str())
            {
                self.reason.get_or_insert(
                    "names a field that only this class declares, which a class below initializes later",
                );
            }
            return;
        }
        oxc_ast_visit::walk::walk_static_member_expression(self, member);
    }
    fn visit_assignment_target(&mut self, target: &AssignmentTarget<'a>) {
        if let AssignmentTarget::StaticMemberExpression(member) = target
            && matches!(member.object, Expression::ThisExpression(_))
        {
            return;
        }
        oxc_ast_visit::walk::walk_assignment_target(self, target);
    }
}

/// Why the constructor of `class`, which a class below extends, may not run after the initializers
/// of those classes, if it may not.
pub fn refusal(class: &Class<'_>) -> Option<&'static str> {
    let constructor = class.body.body.iter().find_map(|element| match element {
        ClassElement::MethodDefinition(method)
            if method.kind == MethodDefinitionKind::Constructor =>
        {
            Some(method)
        }
        _ => None,
    })?;
    let abstract_fields: Vec<String> = class
        .body
        .body
        .iter()
        .filter_map(|element| match element {
            ClassElement::PropertyDefinition(field)
                if field.r#type == PropertyDefinitionType::TSAbstractPropertyDefinition =>
            {
                match &field.key {
                    PropertyKey::StaticIdentifier(key) => Some(key.name.to_string()),
                    _ => None,
                }
            }
            _ => None,
        })
        .collect();
    let mut reach = Reach {
        abstract_fields: &abstract_fields,
        reason: None,
    };
    // The leading `super();` is the call of the base's own constructor.
    for statement in constructor.value.body.as_ref()?.statements.iter().skip(1) {
        reach.visit_statement(statement);
    }
    reach.reason
}
