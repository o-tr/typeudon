use super::*;

impl Builder<'_> {
    /// `target.push(...)` with a spread among the arguments, as a call of a function that pushes
    /// each element of the array literal of those arguments and returns the new length.
    /// The literal is the shared reading of a spread (its iteration and hole decisions), and it is
    /// complete before the first push, so a source that is the target is read as it was.
    /// Why a function and not a loop in front of the statement: the call keeps its place among the
    /// operands around it, so it needs no rule for where it stands.
    pub(super) fn push_items(
        &mut self,
        call: &CallExpression<'_>,
        member: &StaticMemberExpression<'_>,
    ) -> Result<h::ExprKind> {
        typeudon_hir::ensure_supported!(
            !call.optional && !member.optional && call.type_arguments.is_none(),
            "a `push` with a spread takes a plain call"
        );
        let span = call.span;
        let element = *self
            .checked
            .arrays
            .array_types
            .get(&typeudon_frontend_registration::site::Site::of_oxc_span(
                span,
            ))
            .ok_or_else(|| anyhow::anyhow!("a `push` with a spread has no element type"))?;
        let receiver = self.expr(&member.object)?;
        let mut values = Vec::with_capacity(call.arguments.len());
        for argument in &call.arguments {
            match argument {
                Argument::SpreadElement(spread) => self.spread_items(spread, None, &mut values)?,
                other => values.push(h::ArrayItem::Element(self.expr(
                    other.as_expression().ok_or_else(|| {
                        typeudon_hir::Unsupported::reject("unsupported argument".to_string())
                    })?,
                )?)),
            }
        }
        let items = self.synthetic(
            h::ExprKind::Array {
                element,
                items: values,
            },
            span,
        );

        let target = self.binding("__push_target", h::ValueType::array(element), false);
        let pushed = self.binding("__push_values", h::ValueType::array(element), false);
        let item = self.binding("__push_item", element.value_type(), false);
        let receives = self.read(&target, span);
        let value = self.read(&item, span);
        let push = self.synthetic(
            h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::ArrayPush),
                receiver: Some(Box::new(receives)),
                arguments: vec![value],
            },
            span,
        );
        let body = self.synthetic_statement(h::StmtKind::Eval(push), span);
        let iterable = self.read(&pushed, span);
        let looped = self.synthetic_statement(
            h::StmtKind::ForOf {
                binding: h::ForOfBinding::new(item),
                iterable,
                body: Box::new(body),
            },
            span,
        );
        let length = self.array_length(&target, span);
        let answer = self.synthetic_statement(h::StmtKind::Return(Some(length)), span);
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
            parameters: vec![parameter(&target), parameter(&pushed)],
            return_kind: h::ReturnKind::Value(h::ValueType::plain(h::ScalarKind::Number)),
            body: h::Block {
                bindings: Vec::new(),
                statements: vec![looped, answer],
            },
            object_shape: None,
            object_fields: None,
            default_locals: Vec::new(),
            never: false,
        };
        self.behaviour_calls.insert(
            ("<push of a spread>".to_owned(), id.0.to_string()),
            calls::BehaviourCallFunction { function },
        );
        Ok(Self::helper_call(id, vec![receiver, items]))
    }
}
