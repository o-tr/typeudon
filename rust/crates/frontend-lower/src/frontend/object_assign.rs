use super::*;
use crate::check::{AssignedProperty, ObjectAssign};

impl Builder<'_> {
    /// An admitted `Object.assign`, as a call of a function that writes each value to its field
    /// of the target, or passes it to its setter, and returns the target. The target and then each value are its arguments, so
    /// they are all evaluated, in source order, before the first write.
    pub(super) fn object_assign(
        &mut self,
        call: &CallExpression<'_>,
        member: &StaticMemberExpression<'_>,
        assign: &ObjectAssign,
    ) -> Result<h::ExprKind> {
        typeudon_hir::ensure_supported!(
            !call.optional && !member.optional && call.type_arguments.is_none(),
            "`Object.assign` takes a plain call"
        );
        let span = call.span;
        let mut sources = call.arguments.iter();
        let target = sources
            .next()
            .and_then(Argument::as_expression)
            .ok_or_else(|| anyhow::anyhow!("`Object.assign` has no target"))?;
        let mut arguments = vec![self.expr(target)?];
        for source in sources {
            let Some(Expression::ObjectExpression(literal)) =
                source.as_expression().map(Expression::get_inner_expression)
            else {
                anyhow::bail!("an admitted `Object.assign` source is an object literal")
            };
            for property in &literal.properties {
                let ObjectPropertyKind::ObjectProperty(property) = property else {
                    anyhow::bail!("an admitted `Object.assign` source has plain properties")
                };
                arguments.push(self.expr(&property.value)?);
            }
        }

        // The values are matched to the fields by position, and `member_write` named the fields.
        ensure!(
            arguments.len() == assign.properties.len() + 1,
            "an `Object.assign` source differs from the writes the check named"
        );

        let object = h::ValueType {
            payload: Some(h::PayloadKind::Object(assign.shape)),
            ..h::ValueType::plain(h::ScalarKind::Number)
        };
        let held = self.binding("__assign_target", object, false);
        let mut parameters = vec![held.clone()];
        let mut statements = Vec::with_capacity(assign.properties.len() + 1);
        for &property in &assign.properties {
            let (AssignedProperty::Field(_, ty) | AssignedProperty::Setter(_, ty)) = property;
            let value = self.binding("__assign_value", ty, false);
            let read = self.read(&value, span);
            let receiver = self.read(&held, span);
            let write = match property {
                AssignedProperty::Field(identity, _) => {
                    let field = h::FieldId(identity);
                    h::ExprKind::Assign {
                        operator: h::AssignmentOperator::Assign,
                        target: h::Place::Field {
                            target: h::FieldTarget::Object {
                                shape: assign.shape,
                                field: self.field_aliases.get(&field).copied().unwrap_or(field),
                            },
                            receiver: Some(Box::new(receiver)),
                        },
                        value: Box::new(read),
                    }
                }
                AssignedProperty::Setter(setter, _) => {
                    let setter = self.overrides.get(&setter).copied().unwrap_or(setter);
                    let Some(&(kind, Some(_))) = self.functions.get(&setter) else {
                        anyhow::bail!("an admitted `Object.assign` setter is an instance method")
                    };
                    h::ExprKind::Call {
                        target: h::CallTarget::Project {
                            function: setter,
                            kind,
                            shape: Some(assign.shape),
                        },
                        receiver: Some(Box::new(receiver)),
                        arguments: vec![read],
                    }
                }
            };
            let write = self.synthetic(write, span);
            statements.push(self.synthetic_statement(h::StmtKind::Eval(write), span));
            parameters.push(value);
        }
        self.record_store_call(
            "<Object.assign>",
            &parameters,
            statements,
            &held,
            arguments,
            span,
        )
    }

    /// The caller evaluates the receiver and operands once, before any field is changed.
    /// Keeping all stores in HIR also exposes their effects to alias and range analysis.
    pub(super) fn record_store_call(
        &mut self,
        name: &str,
        parameters: &[h::Binding],
        mut statements: Vec<h::Stmt>,
        result: &h::Binding,
        arguments: Vec<h::Expr>,
        span: oxc_span::Span,
    ) -> Result<h::ExprKind> {
        let object = result.declared;
        let result = self.read(result, span);
        statements.push(self.synthetic_statement(h::StmtKind::Return(Some(result)), span));
        let id = self.reserve_deferred_callable()?;
        let function = h::Function {
            id,
            is_async: false,
            kind: h::CallableKind::FreeFunction,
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
            return_kind: h::ReturnKind::Value(object),
            body: h::Block {
                bindings: Vec::new(),
                statements,
            },
            object_shape: None,
            object_fields: None,
            default_locals: Vec::new(),
            never: false,
        };
        self.behaviour_calls.insert(
            (name.to_owned(), id.0.to_string()),
            calls::BehaviourCallFunction { function },
        );
        Ok(Self::helper_call(id, arguments))
    }
}
