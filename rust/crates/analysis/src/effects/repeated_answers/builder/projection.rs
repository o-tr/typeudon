//! Read-only projections of a separately certified publication.
use super::*;

impl Publication {
    fn load(&self, mut state: State) -> Option<Values> {
        let Value::Symbol(root) = self.answer else {
            return None;
        };
        if !state.published.contains_key(&root) {
            for (&symbol, &id) in &self.nodes {
                if !state.sealed.insert(symbol) {
                    return None;
                }
                state.published.insert(symbol, (self.owner, id));
                if let Some(array) = self.arrays.get(&symbol) {
                    state.arrays.insert(symbol, array.clone());
                } else {
                    state
                        .objects
                        .insert(symbol, self.objects.get(&symbol)?.clone());
                }
            }
        }
        Some(vec![(state, self.answer.clone())])
    }
}

impl Proof<'_> {
    pub(in super::super) fn array_read(
        &mut self,
        state: State,
        array: &Expr,
        index: Option<&Expr>,
    ) -> Option<Values> {
        let mut paths = Vec::new();
        for (state, value) in self.expr(state, array)? {
            let Value::Symbol(symbol) = value else {
                return None;
            };
            if !state.published.contains_key(&symbol) {
                return None;
            }
            if let Some(index) = index {
                for (state, index) in self.expr(state, index)? {
                    let offset = usize::try_from(index.constant()?.integer()?).ok()?;
                    let value = state.arrays.get(&symbol)?.1.get(offset)?.clone();
                    paths.push((state, value));
                }
            } else {
                let length = state.arrays.get(&symbol)?.1.len();
                paths.push((state, Value::integer(i64::try_from(length).ok()?)));
            }
        }
        self.bound(paths)
    }

    pub(in super::super) fn project(
        &mut self,
        state: State,
        call: ExprId,
        id: FunctionId,
        arity: usize,
    ) -> Option<Values> {
        let builder = self.builder.as_ref()?;
        let index = builder.index;
        let function = index.program().functions.get(&id)?;
        if builder.providers.is_empty()
            || builder.depth >= 8
            || index.recursive(id)
            || !matches!(
                function.kind,
                CallableKind::StaticMethod | CallableKind::FreeFunction
            )
            || function.is_async
            || function.never
            || !function.default_locals.is_empty()
            || !matches!(function.return_kind, ReturnKind::Value(_))
            || arity > function.parameters.len()
        {
            return None;
        }
        let arguments = index.checked_fixed_project_arguments(call, id, function.kind, arity)?;
        if let Some(provider) = builder.providers.get(&id) {
            return provider.publication.as_ref()?.load(state);
        }
        let mut paths = vec![(state, Vec::new())];
        for argument in arguments {
            let mut next = Vec::new();
            for (state, values) in paths {
                for (state, value) in self.expr(state, argument)? {
                    let mut values = values.clone();
                    values.push(value);
                    next.push((state, values));
                }
            }
            paths = self.bound(next)?;
        }
        let mut answers = Vec::new();
        for (mut state, values) in paths {
            // Bindings belong to this invocation. In particular, a missing
            // optional argument cannot inherit a prior loop iteration's value.
            let saved = std::mem::take(&mut state.values);
            for (n, param) in function.parameters.iter().enumerate() {
                let value = match (&param.initialization, values.get(n)) {
                    (ParameterInit::Required | ParameterInit::Optional, Some(value)) => {
                        value.clone()
                    }
                    (ParameterInit::Optional, None) => Value::Undefined,
                    _ => return None,
                };
                state.values.insert(Slot::Local(param.binding), value);
            }
            self.builder.as_mut()?.depth += 1;
            let results = self.run(state, function)?;
            self.builder.as_mut()?.depth -= 1;
            for (mut state, value) in results {
                state.values = saved.clone();
                answers.push((state, value));
            }
        }
        self.bound(answers)
    }
}
