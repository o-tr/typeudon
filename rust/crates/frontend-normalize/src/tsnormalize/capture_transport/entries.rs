//! Authenticate the actual scalar capture prefix and every generated call
//! against the same checked lift allocation receipts. The result names the
//! original declaration, not a type inferred from a generated parameter.
use super::super::lexical_identity::{LexicalDeclaration, resolved_direct_call, resolved_read};
use super::*;
use crate::hir::FunctionId;
use oxc_allocator::UnstableAddress;
use oxc_syntax::scope::ScopeFlags;

#[derive(Clone, Copy)]
pub(in crate::tsnormalize) struct RetainedParameter {
    pub(in crate::tsnormalize) address: Address,
    pub(in crate::tsnormalize) origin: ParameterOrigin,
}

#[derive(Clone, Copy)]
struct CapturedParameter {
    retained: RetainedParameter,
}

impl CaptureOrigins {
    /// The caller authenticates the actual root function first.
    pub(in crate::tsnormalize) fn retained_parameter(
        &self,
        owner: FunctionId,
        parameter: &FormalParameter<'_>,
        ordinal: usize,
        scope: ScopeId,
        scoping: &Scoping,
    ) -> Option<(LexicalDeclaration, RetainedParameter)> {
        let BindingPattern::BindingIdentifier(binding) = &parameter.pattern else {
            return None;
        };
        let address = binding.unstable_address();
        let origin = self.parameters.get(&address).copied().flatten()?;
        if origin.function != owner
            || origin.ordinal != ordinal
            || parameter.initializer.is_some()
            || parameter.optional
        {
            return None;
        }
        let declaration = LexicalDeclaration::of_parameter(parameter, scope, scoping)?;
        Some((declaration, RetainedParameter { address, origin }))
    }
}

// Each actual generated call reports the checked origin and actual read of
// every prefix argument. A forwarded argument must resolve to a previously
// authenticated capture, not another value with the same type or spelling.
struct Call {
    target: Option<FunctionId>,
    arguments: std::vec::Vec<Option<(Address, SymbolId)>>,
}

struct Census<'s> {
    scoping: &'s Scoping,
    origins: &'s CaptureOrigins,
    scopes: std::vec::Vec<Option<ScopeId>>,
    parameters: HashMap<SymbolId, Option<CapturedParameter>>,
    functions: HashMap<FunctionId, Option<LexicalDeclaration>>,
    calls: HashMap<SymbolId, std::vec::Vec<Call>>,
}

impl<'a> Visit<'a> for Census<'_> {
    fn enter_scope(&mut self, _: ScopeFlags, scope: &std::cell::Cell<Option<ScopeId>>) {
        self.scopes.push(scope.get());
    }

    fn leave_scope(&mut self) {
        self.scopes.pop();
    }

    fn visit_function(&mut self, function: &Function<'a>, flags: ScopeFlags) {
        if let Some(declaration) = LexicalDeclaration::of_function(function, self.scoping)
            && let (Some(id), Some(scope)) = (function.id.as_ref(), function.scope_id.get())
        {
            let function_id = FunctionId(id.span.start);
            if self.origins.functions.contains(&function_id) {
                self.functions
                    .entry(function_id)
                    .and_modify(|old| *old = None)
                    .or_insert(Some(declaration));
                for (ordinal, parameter) in function.params.items.iter().enumerate() {
                    if let Some((declaration, retained)) = self.origins.retained_parameter(
                        function_id,
                        parameter,
                        ordinal,
                        scope,
                        self.scoping,
                    ) {
                        self.parameters
                            .entry(declaration.symbol)
                            .and_modify(|old| *old = None)
                            .or_insert(Some(CapturedParameter { retained }));
                    }
                }
            }
        }
        walk::walk_function(self, function, flags);
    }

    fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
        if let Some(scope) = self.scopes.last().copied().flatten()
            && let Expression::Identifier(callee) = &call.callee
            && let Some(id) = callee.reference_id.get()
            && let Some(target) = resolved_direct_call(call, id, scope, self.scoping)
            && self
                .origins
                .functions
                .contains(&FunctionId(self.scoping.symbol_span(target.symbol).start))
        {
            let arguments = call
                .arguments
                .iter()
                .map(|argument| {
                    let Expression::Identifier(read) =
                        argument.as_expression()?.without_parentheses()
                    else {
                        return None;
                    };
                    let origin = self
                        .origins
                        .arguments
                        .get(&read.unstable_address())
                        .copied()
                        .flatten()?;
                    let actual =
                        resolved_read(read, read.reference_id.get()?, scope, self.scoping)?;
                    Some((origin, actual.symbol))
                })
                .collect();
            self.calls.entry(target.symbol).or_default().push(Call {
                target: self
                    .origins
                    .calls
                    .get(&call.unstable_address())
                    .copied()
                    .flatten(),
                arguments,
            });
        }
        walk::walk_call_expression(self, call);
    }
}

#[derive(Default)]
pub(in crate::tsnormalize) struct RetainedEntries {
    pub(in crate::tsnormalize) parameters: HashMap<SymbolId, RetainedParameter>,
    /// A source declaration was nominated by the checked lift but an actual
    /// retained route cannot be authenticated. Consumers must fail closed.
    pub(in crate::tsnormalize) blocked: HashSet<Address>,
}

impl RetainedEntries {
    pub(in crate::tsnormalize) fn prove(
        program: &Program<'_>,
        scoping: &Scoping,
        origins: &CaptureOrigins,
        sources: &HashMap<Address, SymbolId>,
    ) -> Self {
        if sources.is_empty() || origins.parameters.is_empty() {
            return Self::default();
        }
        let mut census = Census {
            scoping,
            origins,
            scopes: std::vec::Vec::new(),
            parameters: HashMap::default(),
            functions: HashMap::default(),
            calls: HashMap::default(),
        };
        census.visit_program(program);
        let mut waiting = HashMap::default();
        let mut readers: HashMap<SymbolId, std::vec::Vec<SymbolId>> = HashMap::default();
        let mut ready = std::vec::Vec::new();
        for (&symbol, parameter) in &census.parameters {
            let Some(parameter) = parameter else {
                continue;
            };
            let origin = parameter.retained.origin;
            let Some(&source) = sources.get(&origin.declaration) else {
                continue;
            };
            let Some(Some(function)) = census.functions.get(&origin.function) else {
                continue;
            };
            let Some(calls) = census.calls.get(&function.symbol) else {
                continue;
            };
            if calls.is_empty()
                || scoping.get_resolved_references(function.symbol).count() != calls.len()
            {
                continue;
            }
            let dependencies = calls
                .iter()
                .map(|call| {
                    if call.target != Some(origin.function) {
                        return None;
                    }
                    let (actual_origin, actual) =
                        call.arguments.get(origin.ordinal).copied().flatten()?;
                    if actual_origin != origin.declaration {
                        return None;
                    }
                    if actual == source {
                        return Some(None);
                    }
                    let other = census.parameters.get(&actual)?.as_ref()?;
                    (other.retained.origin.declaration == origin.declaration)
                        .then_some(Some(actual))
                })
                .collect::<Option<std::vec::Vec<_>>>();
            let Some(dependencies) = dependencies else {
                continue;
            };
            let mut count = 0;
            for other in dependencies.into_iter().flatten() {
                readers.entry(other).or_default().push(symbol);
                count += 1;
            }
            if count == 0 {
                ready.push(symbol);
            }
            waiting.insert(symbol, count);
        }
        let mut proved = Self::default();
        while let Some(symbol) = ready.pop() {
            let Some(parameter) = census.parameters.get(&symbol).and_then(Option::as_ref) else {
                continue;
            };
            if waiting.remove(&symbol).is_none() {
                continue;
            }
            proved.parameters.insert(symbol, parameter.retained);
            for &reader in readers.get(&symbol).into_iter().flatten() {
                if let Some(count) = waiting.get_mut(&reader) {
                    *count -= 1;
                    if *count == 0 {
                        ready.push(reader);
                    }
                }
            }
        }
        let retained: HashSet<_> = proved.parameters.values().map(|p| p.address).collect();
        for (&address, origin) in &origins.parameters {
            if let Some(origin) = origin
                && sources.contains_key(&origin.declaration)
                && !retained.contains(&address)
            {
                proved.blocked.insert(origin.declaration);
            }
        }
        proved
    }
}
