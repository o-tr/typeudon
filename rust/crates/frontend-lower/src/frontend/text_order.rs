//! `a + b` evaluates both operands before it converts either (ECMAScript
//! `ApplyStringOrNumericBinaryOperator`). A conversion of an object operand is lowered at the
//! operand, so a left one would run its `selected conversion method` before the right operand is evaluated.

use super::*;
use typeudon_frontend_registration::site::InstanceSpan;
use typeudon_frontend_registration::source_action::runs_primitive_conversion;

impl Builder<'_> {
    /// `left + right` as a call of a function that takes the object behind `left` and the value of
    /// `right`, so that both are evaluated as arguments and `selected conversion method` runs inside. `None` when
    /// the order cannot be observed: `left` runs no project code, or `right` is a literal.
    pub(super) fn ordered_text_addition(
        &mut self,
        source: &Expression<'_>,
        left: &h::Expr,
        right: &h::Expr,
        span: oxc_span::Span,
    ) -> Result<Option<h::ExprKind>> {
        if matches!(right.kind, h::ExprKind::Literal(_))
            || !runs_primitive_conversion(self.checked, source)
        {
            return Ok(None);
        }
        let mut converted = left.clone();
        let call = match &mut converted.kind {
            h::ExprKind::NumberText {
                value,
                usage: h::NumberTextUsage::AdditionOperand,
                ..
            } => &mut value.kind,
            kind @ (h::ExprKind::Await(_)
            | h::ExprKind::PromiseThen { .. }
            | h::ExprKind::Local(_)
            | h::ExprKind::CaughtIsError(_)
            | h::ExprKind::SetCaughtScalar { .. }
            | h::ExprKind::ViewUpcast { .. }
            | h::ExprKind::ViewDowncast { .. }
            | h::ExprKind::ViewIs { .. }
            | h::ExprKind::MixedNarrow { .. }
            | h::ExprKind::NumberText { .. }
            | h::ExprKind::Literal(_)
            | h::ExprKind::Module(_)
            | h::ExprKind::This
            | h::ExprKind::Unary { .. }
            | h::ExprKind::Binary { .. }
            | h::ExprKind::Logical { .. }
            | h::ExprKind::Conditional { .. }
            | h::ExprKind::Assign { .. }
            | h::ExprKind::Update { .. }
            | h::ExprKind::Call { .. }
            | h::ExprKind::New { .. }
            | h::ExprKind::Get { .. }
            | h::ExprKind::Index(_)
            | h::ExprKind::Record { .. }
            | h::ExprKind::Array { .. }
            | h::ExprKind::Template { .. }
            | h::ExprKind::Caught(_)) => kind,
        };
        let (held, held_type) = match call {
            h::ExprKind::Call {
                target:
                    h::CallTarget::Project {
                        kind: h::CallableKind::ObjectMethod,
                        shape: Some(shape),
                        ..
                    },
                receiver: Some(receiver),
                ..
            } => {
                let present = h::ValueType::object(*shape);
                (&mut **receiver, present)
            }
            h::ExprKind::Call {
                target:
                    h::CallTarget::Project {
                        function,
                        kind: h::CallableKind::FreeFunction,
                        ..
                    },
                receiver: None,
                arguments,
            } if arguments.len() == 1 && self.element_texts.contains_key(function) => {
                let ty = self.element_texts[function];
                (&mut arguments[0], ty)
            }
            h::ExprKind::Call {
                target:
                    h::CallTarget::Project {
                        kind: h::CallableKind::FreeFunction,
                        ..
                    },
                receiver: None,
                arguments,
            } if arguments.len() == 1 => {
                let Some(&(view, _)) = InstanceSpan::from_oxc(source.span())
                    .and_then(|site| self.checked.view_facts.text_view_calls.get(&site))
                else {
                    typeudon_hir::bail_unsupported!(
                        "text addition cannot run this conversion after its right operand"
                    );
                };
                let ty = h::ValueType {
                    payload: Some(h::PayloadKind::View(view)),
                    ..h::ValueType::plain(h::ScalarKind::String)
                };
                (&mut arguments[0], ty)
            }
            _ => typeudon_hir::bail_unsupported!(
                "text addition cannot run this conversion after its right operand"
            ),
        };
        let object = self.binding("object", held_type, false);
        let text = self.binding("text", h::ValueType::plain(h::ScalarKind::String), false);
        let parameter_read = self.read(&object, span);
        let argument = std::mem::replace(held, parameter_read);
        let text_read = self.read(&text, span);
        let sum = self.synthetic(
            h::ExprKind::Binary {
                operator: h::BinaryOperator::Addition,
                left: Box::new(converted),
                right: Box::new(text_read),
            },
            span,
        );
        let answer = self.synthetic_statement(h::StmtKind::Return(Some(sum)), span);
        let id = self.reserve_deferred_callable()?;
        let parameter = |binding: &h::Binding| h::Parameter {
            binding: binding.id,
            name: binding.name.clone(),
            ty: binding.declared,
            initialization: h::ParameterInit::Required,
            stable_reference: false,
        };
        let function = h::Function {
            id,
            is_async: false,
            kind: h::CallableKind::FreeFunction,
            parameters: vec![parameter(&object), parameter(&text)],
            return_kind: h::ReturnKind::Value(h::ValueType::plain(h::ScalarKind::String)),
            body: h::Block {
                bindings: Vec::new(),
                statements: vec![answer],
            },
            object_shape: None,
            object_fields: None,
            default_locals: Vec::new(),
            never: false,
        };
        self.behaviour_calls.insert(
            ("<text addition>".to_owned(), id.0.to_string()),
            calls::BehaviourCallFunction { function },
        );
        Ok(Some(Self::helper_call(id, vec![argument, right.clone()])))
    }
}
