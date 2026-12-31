//! `ref.field` where `ref` has a behaviour class's type: the variable the field is exported as.
use super::*;
use crate::check::BehaviourField;
use crate::check::types::{Position, stored_type};

impl Registration<'_> {
    /// A field a class declares on the behaviour a reference holds. UdonSharp exports a public
    /// field as the variable of its own name, so the fact carries that name and the field's type;
    /// the lowering decides whether the class is one whose program can be reached that way.
    pub(super) fn register_behaviour_field(&mut self, node: P<Node>) {
        if !matches!(
            node.kind(),
            Kind::PropertyAccessExpression | Kind::ElementAccessExpression
        ) || node.question_dot_token().is_some()
        {
            return;
        }
        let Some(member) = self.member(node) else {
            return;
        };
        let checker = &mut *self.checker;
        let receiver = checker.type_at(member.expression());
        let Some(handle) = self.host.native.behaviour_handles.get(&receiver) else {
            return;
        };
        let class = handle.class;
        let Some(symbol) = member.symbol(checker) else {
            return;
        };
        let [declaration] = symbol.declarations() else {
            return;
        };
        let declaration = *declaration;
        if !(tsrs_ast::is_property_signature_declaration(declaration)
            || tsrs_ast::is_property_declaration(declaration)
            || tsrs_ast::is_parameter_declaration(declaration))
            || declaration.modifier_flags().intersects(
                ModifierFlags::Private | ModifierFlags::Protected | ModifierFlags::Static,
            )
            || declaration.question_token().is_some()
            || declaration
                .name()
                .is_none_or(|name| name.kind() != Kind::Identifier)
            || !crate::check::inheritance::member_declaring_owner(declaration)
                .is_some_and(|owner| self.host.native.is_behaviour_handle(owner))
        {
            return;
        }
        let Some(site) = crate::site::Site::of_tsrs(self.input.text, member.name()) else {
            return;
        };
        let raw = crate::check::element_types::symbol_type(checker, symbol);
        // A field that holds a function has no type a variable of the other program holds.
        let holds_functions = super::calls::holds_function(
            checker,
            &self.host.native,
            false,
            raw,
            &mut HashSet::default(),
        );
        let ty = stored_type(
            checker,
            raw,
            Position::Signature,
            self.host.core.udon_int,
            self.host.core.array_targets,
            &self.project.source_shapes,
            &self.project.records,
        )
        .ok()
        .filter(|_| !holds_functions);
        let name = declaration.name().map(|name| name.text().to_owned());
        let Some(name) = name else {
            return;
        };
        self.checked
            .project_calls
            .behaviour_fields
            .insert(site, BehaviourField { class, name, ty });
    }
}
