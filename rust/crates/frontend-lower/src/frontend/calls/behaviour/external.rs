//! A call to a method of a hand-written UdonSharp behaviour, declared in a `.d.ts` file.
//!
//! The callee is a program this compiler did not make, so it exports none of the variables the
//! call of a project behaviour reads: no type id to compare, no listing of its methods, no
//! completion to take over. The call writes the parameters, raises the event and reads the
//! result under the names UdonSharp's own layout gives them, which is all such a program offers.
use super::*;

impl Builder<'_> {
    pub(super) fn external_behaviour_call(
        &mut self,
        call: &CallExpression<'_>,
        member: &StaticMemberExpression<'_>,
        fact: &check::BehaviourCall,
        layout: &check::BehaviourLayout,
        signature: &check::MethodSignature,
        dropped: bool,
    ) -> Result<h::ExprKind> {
        typeudon_hir::ensure_supported!(
            !fact.rest && !matches!(signature.return_kind, check::ReturnKind::Async(_)),
            "{} cannot be called: a declared UdonSharp method takes plain parameters and is not async",
            fact.method
        );
        // A parameter or result travels through one variable the C# program declares with that
        // very type: no presence flag, no copy of an aggregate.
        for (index, parameter) in signature.parameters.iter().enumerate() {
            typeudon_hir::ensure_supported!(
                matches!(
                    catalog::carried_parameter(parameter.ty),
                    Some(catalog::ParameterCarrier::One(..))
                ) && catalog::carried_optional(parameter.ty).is_none(),
                "{} cannot be called: parameter {} ({}) is not one variable of a declared UdonSharp type",
                fact.method,
                index + 1,
                carrier_kind(parameter.ty)
            );
        }
        let result = match signature.return_kind {
            check::ReturnKind::Value(ty) => {
                typeudon_hir::ensure_supported!(
                    catalog::carried(ty).is_some(),
                    "{} cannot be called: a result of this type is not one variable of a declared UdonSharp type",
                    fact.method
                );
                typeudon_hir::ensure_supported!(
                    dropped || !catalog::breaks_when_unwritten(ty),
                    "{} cannot be called: its result is a Unity object that the type says is never null, and a program that did not run leaves none (declare it `T | null` and test it)",
                    fact.method
                );
                Some(ty)
            }
            _ => None,
        };
        typeudon_hir::ensure_supported!(
            !fact.holds_functions,
            "{} cannot be called: {}",
            fact.method,
            check::BehaviourCall::FUNCTION_VALUE_REFUSAL
        );
        ensure!(
            layout.parameters.len() == signature.parameters.len()
                && layout.result.is_some() == result.is_some(),
            "the exported layout of {} disagrees with its declaration",
            fact.method
        );
        let receiver = self.expr(&member.object)?;
        let mut arguments = vec![receiver];
        arguments.extend(self.arguments_with_spreads(&call.arguments, None)?);
        for spread in &mut self.spreads {
            spread.0 += 1;
        }
        // A result nobody reads is not read back.
        let result = result.filter(|_| !dropped);
        let function = self.external_call_function(fact, layout, signature, result)?;
        Ok(h::ExprKind::Call {
            target: h::CallTarget::Project {
                function,
                kind: h::CallableKind::FreeFunction,
                shape: None,
            },
            receiver: None,
            arguments,
        })
    }

    fn external_call_function(
        &mut self,
        fact: &check::BehaviourCall,
        layout: &check::BehaviourLayout,
        signature: &check::MethodSignature,
        result: Option<h::ValueType>,
    ) -> Result<h::FunctionId> {
        // `?` is in no method name: a call that drops the result has a function of its own.
        let dropped = signature.return_kind != check::ReturnKind::Void && result.is_none();
        let key = (
            fact.class.to_owned(),
            format!("{}{}", fact.method, if dropped { "?" } else { "" }),
        );
        if let Some(existing) = self.behaviour_calls.get(&key) {
            return Ok(existing.function.id);
        }
        let id = self.reserve_deferred_callable()?;
        let ty = h::ValueType::native(NativeKind::External(ExternalType(
            self.checked.behaviour_class(fact.class),
        )));
        let target = self.binding("target", ty, false);
        let argument_bindings: Vec<_> = signature
            .parameters
            .iter()
            .enumerate()
            .map(|(index, parameter)| {
                self.binding(&format!("argument{index}"), parameter.ty, false)
            })
            .collect();
        let origin = h::Origin {
            start: id.0,
            end: id.0,
        };
        let string = h::ValueType::plain(h::ScalarKind::String);
        let variables = std::cell::RefCell::new(Vec::new());
        let read = |this: &mut Self, name: &str, result: h::ValueType| {
            variables.borrow_mut().push((name.to_owned(), result));
            let name = this.string_literal(origin, name);
            this.event_receiver_call(
                &target,
                origin,
                "GetProgramVariable",
                "__GetProgramVariable__SystemString__SystemObject",
                vec![string],
                Some(result),
                vec![name],
            )
        };
        let mut statements = Vec::new();
        let bindings = Vec::new();
        for ((name, binding), parameter) in layout
            .parameters
            .iter()
            .zip(&argument_bindings)
            .zip(&signature.parameters)
        {
            let variable = self.string_literal(origin, name);
            let value = self.expr_of(origin, h::ExprKind::Local(binding.id));
            let write = self.argument_write_call(
                &target,
                origin,
                vec![string, parameter.ty],
                vec![variable, value],
            );
            statements.push(self.statement_of(origin, h::StmtKind::Eval(write)));
        }
        let label = self.string_literal(origin, &layout.label);
        let send = self.event_receiver_call(
            &target,
            origin,
            "SendCustomEvent",
            "__SendCustomEvent__SystemString__SystemVoid",
            vec![string],
            None,
            vec![label],
        );
        let send_at = statements.len();
        statements.push(self.statement_of(origin, h::StmtKind::Eval(send)));
        let mut checked = false;
        if let (Some(name), Some(ty)) = (&layout.result, result) {
            checked = guarded_string(ty);
            let value = self.read_variable(origin, &read, name, ty)?;
            statements.push(self.statement_of(origin, h::StmtKind::Return(Some(value))));
        }
        let clears = self.clear_variables(&target, origin, variables.take());
        statements.splice(send_at..send_at, clears);
        let mut parameters = vec![h::Parameter {
            binding: target.id,
            name: target.name.clone(),
            ty,
            initialization: h::ParameterInit::Required,
            stable_reference: false,
        }];
        parameters.extend(argument_bindings.iter().map(|binding| h::Parameter {
            binding: binding.id,
            name: binding.name.clone(),
            ty: binding.declared,
            initialization: h::ParameterInit::Required,
            stable_reference: false,
        }));
        let function = h::Function {
            id,
            is_async: false,
            kind: h::CallableKind::FreeFunction,
            parameters,
            return_kind: result.map_or(h::ReturnKind::Void, h::ReturnKind::Value),
            body: h::Block {
                bindings,
                statements,
            },
            object_shape: None,
            object_fields: None,
            default_locals: Vec::new(),
            never: false,
        };
        self.behaviour_calls
            .insert(key, BehaviourCallFunction { function });
        self.behaviour_call_helpers.insert(id);
        if checked {
            self.checked_results.insert(id);
        }
        Ok(id)
    }
}
