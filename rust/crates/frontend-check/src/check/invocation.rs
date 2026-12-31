//! The call surface survives the original checker. Session-local shape and
//! native IDs cannot cross the link, so only their storage is bound later.
use super::registration::SymbolAt;
use super::types::{Position, SignatureContext, stored_type, value_type};
use super::*;

#[derive(Clone, Debug, PartialEq, Eq)]
enum Domain {
    Value(ValueType),
    Layout { null: bool, undefined: bool },
    Never,
}

impl Domain {
    fn of(ty: P<Type>, udon_int: Option<P<Type>>, defaulted: bool) -> Self {
        if ty.flags() == TypeFlags::Never {
            return Self::Never;
        }
        if let Ok(mut value) = value_type(ty, udon_int) {
            value.undefined |= defaulted;
            return Self::Value(value);
        }
        Self::Layout {
            null: nullability::may_be_null(ty),
            undefined: defaulted || nullability::may_be_undefined(ty),
        }
    }

    fn bind(
        &self,
        checker: &mut Checker,
        context: SignatureContext<'_>,
        storage_types: &super::host_registry::StorageTypes,
        local: impl FnOnce(&mut Checker) -> Option<P<Type>>,
    ) -> Option<ValueType> {
        match *self {
            Self::Value(value) => Some(value),
            Self::Never => Some(ValueType::UNKNOWN),
            Self::Layout { null, undefined } => {
                let ty = local(checker)?;
                // A selected signature can refer back to a retained class. Its
                // linked declaration owns the storage, including the current instance.
                let ty = storage_types.local(checker, ty);
                let storage = stored_type(
                    checker,
                    ty,
                    Position::Signature,
                    context.udon_int,
                    context.array_targets,
                    context.source_shapes,
                    context.records,
                )
                .ok()?;
                Some(ValueType {
                    null,
                    undefined,
                    ..storage
                })
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InvocationContract {
    parameters: Vec<Domain>,
    result: Option<Domain>,
    generic: bool,
    pub optional: bool,
    pub(super) overloaded: bool,
    pub asynchronous: bool,
    pub promise: bool,
    pub holds_functions: bool,
    pub rest: bool,
}

impl InvocationContract {
    pub fn arity(&self) -> usize {
        self.parameters.len()
    }

    pub fn bind(
        &self,
        checker: &mut Checker,
        selected: P<tsrs_checker::Signature>,
        context: SignatureContext<'_>,
        storage_types: &super::host_registry::StorageTypes,
    ) -> Option<MethodSignature> {
        // A call-site instantiation cannot establish a single exported layout.
        if self.generic {
            return None;
        }
        let mut parameters = Vec::new();
        for (index, domain) in self.parameters.iter().enumerate() {
            let ty = domain.bind(checker, context, storage_types, |checker| {
                let parameter = *selected.parameters().get(index)?;
                Some(element_types::symbol_type(checker, parameter))
            })?;
            parameters.push(ParameterSignature {
                ty,
                never: *domain == Domain::Never,
                // A remote declaration proves no local stability of the binding.
                stable_reference: false,
            });
        }
        let result = match &self.result {
            None | Some(Domain::Never) => None,
            Some(domain) => Some(domain.bind(checker, context, storage_types, |checker| {
                let ty = checker.get_return_type_of_signature_exported(selected);
                if self.asynchronous {
                    checker.get_awaited_type(ty)
                } else {
                    Some(ty)
                }
            })?),
        };
        Some(MethodSignature {
            parameters,
            return_kind: if self.asynchronous {
                ReturnKind::Async(result)
            } else {
                result.map_or(ReturnKind::Void, ReturnKind::Value)
            },
            never: !self.asynchronous && self.result == Some(Domain::Never),
        })
    }
}

/// All handles in this inventory belong to the existing project program.
pub struct InvocationInventory {
    host: host_registry::HostRegistry,
    classes: HashSet<P<Node>>,
}

impl InvocationInventory {
    pub fn contains(&self, class: P<Node>) -> bool {
        self.classes.contains(&class)
    }

    pub fn new(
        program: &tsrs_compiler::Program,
        checker: &mut Checker,
        classes: HashSet<P<Node>>,
        interfaces: &HashSet<P<Node>>,
    ) -> Self {
        let mut host = host_registry::HostRegistry::invocation_types(program, checker);
        for &interface in interfaces {
            if let Some(symbol) = interface.name().and_then(|name| checker.symbol_at(name)) {
                host.native
                    .crossing_handles
                    .insert(checker.get_declared_type_of_symbol_exported(symbol));
            }
        }
        Self { host, classes }
    }

    /// Session-local identities for the linker. Only the original checker can
    /// distinguish an inherited selection from a new declaration on the holder.
    pub fn selection(
        &self,
        checker: &mut Checker,
        call: P<Node>,
    ) -> Option<(P<Node>, P<Node>, u32, bool)> {
        if !tsrs_ast::is_call_expression(call) {
            return None;
        }
        let callee = call.as_call_expression().expression();
        let member = registration::MemberAccess::checked(callee, checker)?;
        let receiver = member.receiver_type(checker, registration::in_optional_chain(callee));
        let [held] = receiver.symbol()?.declarations() else {
            return None;
        };
        if !self.classes.contains(held) {
            return None;
        }
        let method = checker
            .get_resolved_signature_exported(call)
            .declaration()?;
        if !tsrs_ast::is_method_declaration(method)
            || tsrs_ast::has_static_modifier(method)
            || !self.classes.contains(&method.parent()?)
        {
            return None;
        }
        let declarations = member.symbol(checker)?.declarations();
        declarations.contains(&method).then_some((
            *held,
            method,
            member.name().global_end()?,
            declarations.len() != 1,
        ))
    }

    pub fn method(
        &self,
        checker: &mut Checker,
        method: P<Node>,
        returned: P<Type>,
    ) -> Option<InvocationContract> {
        if !tsrs_ast::is_method_declaration(method)
            || tsrs_ast::has_static_modifier(method)
            || !self.classes.contains(&method.parent()?)
        {
            return None;
        }
        let symbol = checker.symbol_at(method.name()?)?;
        let signature = checker.get_signature_from_declaration_exported(method);

        let promise = self.host.core.promise_symbol.is_some()
            && returned.object_flags().intersects(ObjectFlags::Reference)
            && returned.target().and_then(|target| target.symbol())
                == self.host.core.promise_symbol;
        let asynchronous =
            method.modifier_flags().contains(ModifierFlags::Async) && method.body().is_some();
        let mut seen = HashSet::default();
        let mut crosses = |checker: &mut Checker, ty| {
            registration::holds_function(checker, &self.host.native, false, ty, &mut seen)
        };
        let mut holds_functions = crosses(checker, returned);
        let udon_int = self.host.core.udon_int;
        let mut parameters = Vec::new();
        for &symbol in signature.parameters() {
            let ty = element_types::symbol_type(checker, symbol);
            holds_functions |= crosses(checker, ty);
            let defaulted = symbol
                .value_declaration()
                .is_some_and(|parameter| parameter.initializer().is_some());
            parameters.push(Domain::of(ty, udon_int, defaulted));
        }
        let result = if asynchronous {
            checker.get_awaited_type(returned)?
        } else {
            returned
        };
        Some(InvocationContract {
            generic: !method.type_parameters().is_empty(),
            parameters,
            result: (!types::returns_void(result)).then(|| Domain::of(result, udon_int, false)),
            optional: method.question_token().is_some(),
            overloaded: symbol.declarations() != [method],
            asynchronous,
            promise,
            holds_functions,
            rest: signature.has_rest_parameter(),
        })
    }
}

/// Both facts belong to the same checked method key. The implementation slot
/// also counts hidden members that cannot themselves be invoked.
#[derive(Clone, Debug)]
pub struct AuthoredMethod {
    /// In an unlinked file there are no project bases. Every selection of
    /// this declaration is held through the declaring class itself.
    pub direct_sites: Vec<(u32, u32)>,
    pub result_slot: bool,
    pub invocation: Option<InvocationContract>,
}
