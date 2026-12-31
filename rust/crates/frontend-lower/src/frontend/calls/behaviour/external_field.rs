//! A field of a hand-written UdonSharp behaviour, declared in a `.d.ts` file.
//!
//! UdonSharp exports a field as the program variable of its own name, so a read is
//! `GetProgramVariable(name)` and a write `SetProgramVariable(name, value)` on the behaviour the
//! reference holds. Neither is a call of a declared method, so no event is raised.
use super::*;

impl Builder<'_> {
    /// Whether `member` names a field of a declared UdonSharp behaviour, and the fact if it does.
    pub(in crate::frontend) fn external_field(
        &self,
        member: &StaticMemberExpression<'_>,
    ) -> Option<check::BehaviourField> {
        let fact = self
            .checked
            .project_calls
            .behaviour_fields
            .get(&typeudon_frontend_registration::site::Site::of_oxc(member))?;
        self.type_id_prefixes
            .iter()
            .any(|(class, prefix)| {
                class.as_str() == fact.class && prefix.kind == crate::TypeIdKind::HandWritten
            })
            .then(|| fact.clone())
    }

    pub(in crate::frontend) fn external_field_read(
        &mut self,
        member: &StaticMemberExpression<'_>,
        fact: &check::BehaviourField,
    ) -> Result<h::ExprKind> {
        let ty = self.external_field_type(fact)?;
        typeudon_hir::ensure_supported!(
            catalog::carried(ty).is_some(),
            "{} cannot be read: its type is not one variable of a declared UdonSharp type",
            fact.name
        );
        let receiver = self.expr(&member.object)?;
        let function = self.external_field_function(fact, ty, false)?;
        Ok(h::ExprKind::Call {
            target: h::CallTarget::Project {
                function,
                kind: h::CallableKind::FreeFunction,
                shape: None,
            },
            receiver: None,
            arguments: vec![receiver],
        })
    }

    /// `ref.field = value`, which answers `value` as an assignment does.
    pub(in crate::frontend) fn external_field_write(
        &mut self,
        member: &StaticMemberExpression<'_>,
        fact: &check::BehaviourField,
        value: &Expression<'_>,
    ) -> Result<h::ExprKind> {
        let ty = self.external_field_type(fact)?;
        typeudon_hir::ensure_supported!(
            matches!(
                catalog::carried_parameter(ty),
                Some(catalog::ParameterCarrier::One(..))
            ) && catalog::carried_optional(ty).is_none(),
            "{} cannot be assigned: its type is not one variable of a declared UdonSharp type",
            fact.name
        );
        let receiver = self.expr(&member.object)?;
        let value = self.expr(value)?;
        let function = self.external_field_function(fact, ty, true)?;
        Ok(h::ExprKind::Call {
            target: h::CallTarget::Project {
                function,
                kind: h::CallableKind::FreeFunction,
                shape: None,
            },
            receiver: None,
            arguments: vec![receiver, value],
        })
    }

    fn external_field_type(&self, fact: &check::BehaviourField) -> Result<h::ValueType> {
        fact.ty
            .ok_or_else(|| check::BehaviourField::unsupported_type(&fact.name))
    }

    fn external_field_function(
        &mut self,
        fact: &check::BehaviourField,
        ty: h::ValueType,
        write: bool,
    ) -> Result<h::FunctionId> {
        let key = (
            fact.class.to_owned(),
            format!("{}{}", if write { "set:" } else { "get:" }, fact.name),
        );
        if let Some(existing) = self.behaviour_calls.get(&key) {
            return Ok(existing.function.id);
        }
        let id = self.reserve_deferred_callable()?;
        let present = h::ValueType::native(NativeKind::External(ExternalType(
            self.checked.behaviour_class(fact.class),
        )));
        let target = self.binding("target", present, false);
        let origin = h::Origin {
            start: id.0,
            end: id.0,
        };
        let string = h::ValueType::plain(h::ScalarKind::String);
        let mut statements = Vec::new();
        let bindings = Vec::new();
        let mut parameters = vec![h::Parameter {
            binding: target.id,
            name: target.name.clone(),
            ty: present,
            initialization: h::ParameterInit::Required,
            stable_reference: false,
        }];
        let mut checked = false;
        if write {
            let argument = self.binding("value", ty, false);
            let variable = self.string_literal(origin, &fact.name);
            let value = self.expr_of(origin, h::ExprKind::Local(argument.id));
            let held = self.expr_of(origin, h::ExprKind::Local(target.id));
            let set = self.event_receiver_call_on(
                held,
                origin,
                "__SetProgramVariable__SystemString_SystemObject__SystemVoid",
                vec![string, ty],
                None,
                vec![variable, value],
            );
            statements.push(self.statement_of(origin, h::StmtKind::Eval(set)));
            let answer = self.expr_of(origin, h::ExprKind::Local(argument.id));
            statements.push(self.statement_of(origin, h::StmtKind::Return(Some(answer))));
            parameters.push(h::Parameter {
                binding: argument.id,
                name: argument.name.clone(),
                ty,
                initialization: h::ParameterInit::Required,
                stable_reference: false,
            });
        } else {
            let read = |this: &mut Self, name: &str, result: h::ValueType| {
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
            checked = guarded_string(ty);
            let value = self.read_variable(origin, &read, &fact.name, ty)?;
            statements.push(self.statement_of(origin, h::StmtKind::Return(Some(value))));
        }
        let function = h::Function {
            id,
            is_async: false,
            kind: h::CallableKind::FreeFunction,
            parameters,
            return_kind: h::ReturnKind::Value(ty),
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
