//! An async arrow passed to `map`, `forEach`, `reduce` or `reduceRight` becomes an async function that takes the
//! parameters of the callback and then its captures, which the loop calls once per element.
use super::*;
use typeudon_frontend_registration::site::Site;

impl Builder<'_> {
    /// The started call of the function `arrow` becomes, with the loop's `passed` bindings.
    pub(super) fn async_element_call(
        &mut self,
        arrow: &ArrowFunctionExpression<'_>,
        passed: &[h::Binding],
    ) -> Result<h::Expr> {
        let span = arrow.span;
        let signature = self
            .checked
            .host_calls
            .promise_callbacks
            .get(&Site::of_oxc_arrow(arrow))
            .ok_or_else(|| {
                typeudon_hir::Unsupported::reject(
                    "an async array callback needs plain parameters and a result a Promise can hold",
                )
            })?
            .clone();
        let result = match signature.return_kind {
            check::ReturnKind::Async(Some(value)) => h::ReturnKind::Value(value),
            check::ReturnKind::Async(None) => h::ReturnKind::Void,
            _ => typeudon_hir::bail_unsupported!("an async array callback returns a Promise"),
        };
        let outer: HashSet<_> = self
            .scopes
            .iter()
            .flat_map(|scope| scope.values().map(|binding| binding.id))
            .collect();
        let mut scope = HashMap::default();
        let mut parameters = Vec::new();
        for (parameter, value) in arrow.params.items.iter().zip(passed) {
            let BindingPattern::BindingIdentifier(name) = &parameter.pattern else {
                typeudon_hir::bail_unsupported!("array callback parameters must be plain names");
            };
            let binding = self.binding(name.name.as_str(), value.declared, true);
            scope.insert(name.name.to_string(), binding.clone());
            parameters.push(binding);
        }
        self.scopes.push(scope);
        let lowered = self.async_callback_body(&arrow.body, result, span);
        self.scopes.pop();
        let (mut body, default_locals) = lowered?;
        let (captures, caught, this) = captures::handler(&body, &outer);
        typeudon_hir::ensure_supported!(
            caught.is_empty(),
            "an async array callback that captures a caught value is unsupported"
        );
        // The function takes the object of the enclosing method as its receiver.
        let shape = this.then_some(self.current_shape).flatten();
        // Why not in a constructor: the object is not complete, so it cannot be passed on.
        typeudon_hir::ensure_supported!(
            shape.is_none() || !self.constructing,
            "an async array callback in a constructor or a field initializer that uses `this` is unsupported"
        );
        let snapshots = self.handler_snapshots(span);
        let mut arguments: Vec<h::Expr> = passed
            .iter()
            .take(parameters.len())
            .map(|value| self.read(value, span))
            .collect();
        let mut renames = HashMap::default();
        for id in captures {
            let outer = self
                .scopes
                .iter()
                .flat_map(|scope| scope.values())
                .find(|binding| binding.id == id)
                .cloned()
                .ok_or_else(|| anyhow::anyhow!("a captured binding is in scope"))?;
            typeudon_hir::ensure_supported!(
                !outer.mutable || snapshots.contains(&id),
                "an async array callback captures only bindings that are never assigned again"
            );
            let taken = self.binding("capture", outer.declared, false);
            renames.insert(id, taken.id);
            arguments.push(self.read(&outer, span));
            parameters.push(taken);
        }
        typeudon_hir_passes::lift_promise_handlers::rename_captures(&mut body, &renames);
        let body = match body {
            h::PromiseHandlerBody::Block(block) => block,
            // As `return value;`, which refuses a Promise that the function would adopt.
            h::PromiseHandlerBody::Expression(value) => h::Block {
                bindings: Vec::new(),
                statements: vec![self.synthetic_statement(h::StmtKind::Return(Some(*value)), span)],
            },
        };
        let id = self.reserve_deferred_callable()?;
        let kind = match (this, shape) {
            (true, Some(_)) => h::CallableKind::ObjectMethod,
            (true, None) => h::CallableKind::InstanceMethod,
            (false, _) => h::CallableKind::FreeFunction,
        };
        let function = h::Function {
            id,
            is_async: true,
            kind,
            parameters: parameters
                .iter()
                .map(|binding| h::Parameter {
                    binding: binding.id,
                    name: binding.name.clone(),
                    ty: binding.declared,
                    initialization: h::ParameterInit::Required,
                    stable_reference: false,
                })
                .collect(),
            return_kind: result,
            body,
            object_shape: shape,
            object_fields: None,
            default_locals,
            never: false,
        };
        self.behaviour_calls.insert(
            ("<async element>".to_owned(), id.0.to_string()),
            calls::BehaviourCallFunction { function },
        );
        let receiver = shape.map(|_| Box::new(self.synthetic(h::ExprKind::This, span)));
        let call = self.synthetic(
            h::ExprKind::Call {
                target: h::CallTarget::Project {
                    function: id,
                    kind,
                    shape,
                },
                receiver,
                arguments,
            },
            span,
        );
        // Why `forEach` starts it too: the Promise it drops still runs in its own jobs.
        Ok(self.synthetic(
            h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::PromiseStart),
                receiver: Some(Box::new(call)),
                arguments: Vec::new(),
            },
            span,
        ))
    }
}
