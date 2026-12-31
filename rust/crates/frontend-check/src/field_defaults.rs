//! Decide when an ordinary field default needs the instance under construction.
//! Both the behaviour and an implicit helper constructor must run the original
//! expression once. The lowered construction checks decide which fields are ready.
use crate::check::{self, CheckedSource, SourceOffset};
use crate::hir as h;
use crate::hir::{ScalarKind, ValueType};
use crate::site::Site;
use crate::source_action::{SourceAction, action};
use oxc_ast::ast::{CallExpression, Expression};
use oxc_ast_visit::{Visit, walk};

pub enum FieldDefault {
    Literal(ScalarKind, String),
    Runtime,
}

type LiftedTarget<'a> = dyn Fn(&CallExpression<'_>) -> Option<h::FunctionId> + 'a;

impl CheckedSource {
    fn ordinary_initializer_call(
        &self,
        call: &CallExpression<'_>,
        lifted: &LiftedTarget<'_>,
    ) -> Option<h::FunctionId> {
        let calls = &self.project_calls;
        let site = Site::of_oxc_call(call);
        // A direct lift replaces the callee after checking. Its actual call
        // can justify evaluating the initializer in place, never preloading it.
        match calls
            .function_calls
            .get(&site)
            .or_else(|| calls.static_calls.get(&site))
        {
            Some(selected) => selected.ordinary(),
            None => lifted(call),
        }
    }

    pub fn ordinary_field_default(
        &self,
        expression: &Expression<'_>,
        ty: ValueType,
        lifted: &LiftedTarget<'_>,
    ) -> Option<FieldDefault> {
        if [ScalarKind::Boolean, ScalarKind::Number, ScalarKind::String]
            .into_iter()
            .any(|kind| ty == ValueType::plain(kind))
        {
            if let Some((kind, text)) = closed_scalar_field_literal(expression, self, ty) {
                return Some(FieldDefault::Literal(kind, text));
            }
        } else {
            // A callable view describes storage, not a value to preload. Keep
            // the call at its declaration so every construction runs the factory.
            let h::PayloadKind::View(view) = ty.payload? else {
                return None;
            };
            let SourceAction::Call(call) = action(expression.without_parentheses()) else {
                return None;
            };
            let target = self.ordinary_initializer_call(call, lifted)?;
            let offset = SourceOffset(target.0);
            let calls = &self.project_calls;
            let signature = calls
                .function_signatures
                .get(&offset)
                .or_else(|| calls.method_signatures.get(&offset))?;
            if !self.view_facts.function_members.contains_key(&view)
                || signature.return_kind != check::ReturnKind::Value(ty)
            {
                return None;
            }
        }
        let mut proof = Operands {
            checked: self,
            lifted,
            runtime: false,
            valid: true,
        };
        proof.visit_expression(expression);
        (proof.runtime && proof.valid).then_some(FieldDefault::Runtime)
    }
}

struct Operands<'s> {
    checked: &'s CheckedSource,
    lifted: &'s LiftedTarget<'s>,
    runtime: bool,
    valid: bool,
}

impl<'a> Visit<'a> for Operands<'_> {
    fn visit_expression(&mut self, node: &Expression<'a>) {
        if !self.valid || !self.checked.ordinary_source_constant_operand(node) {
            self.valid = false;
            return;
        }
        match action(node) {
            SourceAction::Call(call) if !call.optional => {
                if self
                    .checked
                    .ordinary_initializer_call(call, self.lifted)
                    .is_none()
                {
                    self.valid = false;
                    return;
                }
                self.runtime = true;
                for arg in &call.arguments {
                    let Some(value) = arg.as_expression() else {
                        self.valid = false;
                        return;
                    };
                    self.visit_expression(value);
                }
            }
            SourceAction::Read(member)
                if !member.optional
                    && matches!(member.object, Expression::ThisExpression(_))
                    && (self
                        .checked
                        .references
                        .field_references
                        .contains_key(&Site::of_oxc_expr(node))
                        || self
                            .checked
                            .object_facts
                            .object_field_references
                            .contains_key(&crate::site::InstancePosition::from_oxc(
                                member.property.span.start,
                            ))) =>
            {
                self.runtime = true;
            }
            SourceAction::Select | SourceAction::Convert(_) => walk::walk_expression(self, node),
            SourceAction::Nothing => match node {
                Expression::Identifier(read) => {
                    self.valid = self
                        .checked
                        .literals
                        .ordinary_field_constants
                        .contains_key(&Site::of_oxc_ident(read))
                }
                Expression::NumericLiteral(_)
                | Expression::BooleanLiteral(_)
                | Expression::StringLiteral(_) => {}
                Expression::ParenthesizedExpression(inner) => {
                    self.visit_expression(&inner.expression)
                }
                _ => self.valid = false,
            },
            _ => self.valid = false,
        }
    }
}

/// A closed ordinary JS scalar can be installed exactly like its literal, without
/// moving any evaluation to construction or startup. Do not reinterpret native
/// arithmetic as Number arithmetic, or take a value from a type or unresolved read.
fn closed_scalar_field_literal(
    expression: &Expression<'_>,
    checked: &check::CheckedSource,
    ty: h::ValueType,
) -> Option<(h::ScalarKind, String)> {
    use h::ScalarKind;
    use typeudon_semantics::constant::{Constant, evaluate_ordinary_source};

    let value = evaluate_ordinary_source(
        expression,
        &mut |node| checked.ordinary_source_constant_operand(node),
        &mut |node| {
            let Expression::Identifier(read) = node else {
                return None;
            };
            checked
                .literals
                .ordinary_field_constants
                .get(&Site::of_oxc_ident(read))
                .cloned()
        },
    )?;
    let (kind, text) = match value {
        Constant::Number(value) => (ScalarKind::Number, format!("{:016x}", value.to_bits())),
        Constant::Boolean(value) => (ScalarKind::Boolean, value.to_string()),
        Constant::String(units) => (ScalarKind::String, String::from_utf16(&units).ok()?),
        _ => return None,
    };
    // The existing catalog admission and serializer still decide the carrier.
    (ty == h::ValueType::plain(kind)).then_some((kind, text))
}
