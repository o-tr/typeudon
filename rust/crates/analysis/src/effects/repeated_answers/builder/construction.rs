//! The construction transfer of the shared provider graph, using the
//! existing direct receiver and constructor-effect authority.
use super::*;
use crate::constructor_effects::{direct_receiver, only_stores, without_upcasts};

type ConstructionStates = Vec<(State, HashMap<FieldId, (Origin, Value)>)>;

impl State {
    fn matches_value_type(&self, value: &Value, ty: ValueType) -> bool {
        match (value, ty.payload) {
            (Value::Null, _) => ty.null,
            (Value::Undefined, _) => ty.undefined,
            (Value::Number(_), Some(PayloadKind::Scalar(ScalarKind::Number)))
            | (Value::Int32(_), Some(PayloadKind::Scalar(ScalarKind::UdonInt)))
            | (Value::String(_), Some(PayloadKind::Scalar(ScalarKind::String)))
            | (Value::Boolean(_), Some(PayloadKind::Scalar(ScalarKind::Boolean))) => true,
            (Value::Symbol(symbol), Some(PayloadKind::Array(kind))) => self
                .arrays
                .get(symbol)
                .is_some_and(|(actual, _)| *actual == kind),
            (Value::Symbol(symbol), Some(PayloadKind::Object(shape))) => self
                .objects
                .get(symbol)
                .is_some_and(|object| object.shape == shape),
            _ => false,
        }
    }
}

impl Proof<'_> {
    pub(in super::super) fn construct(
        &mut self,
        state: State,
        expr: &Expr,
        target: NewTarget,
        arguments: &[Expr],
    ) -> Option<Values> {
        let program = self.builder.as_ref()?.index.program();
        let (function, shape) = match target {
            NewTarget::Constructor {
                function,
                shape: Some(shape),
            } => (function, shape),
            NewTarget::Ready(shape) => (*program.objects.constructors.get(&shape)?, shape),
            NewTarget::Constructor { shape: None, .. }
            | NewTarget::TypedArray(_)
            | NewTarget::TypedArrayLiteral(_)
            | NewTarget::NativeArray(_)
            | NewTarget::JoinTexts
            | NewTarget::List(_)
            | NewTarget::ListOf(_)
            | NewTarget::ListFromNative(..)
            | NewTarget::ArrayFromNative(_)
            | NewTarget::ArrayFromNativeNulls
            | NewTarget::NativeArrayOfNulls
            | NewTarget::NativeArrayOfElements(_)
            | NewTarget::NativeArrayOfPositions(_)
            | NewTarget::NativeArrayOfPresence
            | NewTarget::ArrayFromNativeElements(_)
            | NewTarget::BoxedArrayOfElements
            | NewTarget::ArrayFromBoxedElements(_)
            | NewTarget::JaggedPositions
            | NewTarget::JaggedPresence
            | NewTarget::ArrayFromJagged(_)
            | NewTarget::Builtin(..)
            | NewTarget::Map(_)
            | NewTarget::Native(_)
            | NewTarget::Array(_) => return None,
        };
        let constructor = program.functions.get(&function)?;
        if constructor.kind != CallableKind::Constructor
            || constructor.object_shape != Some(shape)
            || program.objects.constructors.get(&shape) != Some(&function)
            || program.objects.owner_reference_shapes.contains(&shape)
            || arguments.len() != constructor.parameters.len()
            || constructor
                .parameters
                .iter()
                .any(|parameter| !matches!(parameter.initialization, ParameterInit::Required))
            || !only_stores(&program.functions, function)
            || expr.origin.end <= expr.origin.start
        {
            return None;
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
        let mut results = Vec::new();
        for (mut state, values) in paths {
            for (parameter, value) in constructor.parameters.iter().zip(values) {
                if !state.matches_value_type(&value, parameter.ty) {
                    return None;
                }
                state.values.insert(Slot::Local(parameter.binding), value);
            }
            results.extend(self.construct_fields(state, expr, shape, constructor)?);
        }
        self.bound(results)
    }

    fn construct_fields(
        &mut self,
        state: State,
        expr: &Expr,
        shape: ShapeId,
        constructor: &Function,
    ) -> Option<Values> {
        let fields = constructor.object_fields.as_ref()?;
        // An empty layout does not give the receipt any authored field
        // provenance; its class identity is not covered by this relation.
        if fields.is_empty() {
            return None;
        }
        let mut states = vec![(state, HashMap::default())];
        for field in fields {
            if let Some(initializer) = &field.initializer {
                states = self.construction_store(states, field, initializer.origin, initializer)?;
            }
        }
        for stmt in &constructor.body.statements {
            let store = stmt.direct_eval()?;
            let write = store.write()?;
            let (target_shape, field, receiver) = match write.target {
                Place::Field {
                    target: FieldTarget::Object { shape, field },
                    receiver,
                } => (shape, field, receiver),
                Place::Field {
                    target:
                        FieldTarget::Builtin(_)
                        | FieldTarget::MapSize(_)
                        | FieldTarget::Behavior(_)
                        | FieldTarget::ObjectPresence { .. }
                        | FieldTarget::Native(_)
                        | FieldTarget::ArrayLength
                        | FieldTarget::StringLength,
                    ..
                }
                | Place::Local(_)
                | Place::Module(_)
                | Place::Index { .. } => return None,
            };
            if *target_shape != shape || !direct_receiver(receiver) {
                return None;
            }
            let field = fields
                .iter()
                .find(|candidate| candidate.identity == *field)?;
            let value = without_upcasts(write.stored?);
            states = self.construction_store(states, field, stmt.origin, value)?;
        }
        let mut result = Vec::new();
        for (mut state, mut stored) in states {
            let fields = fields
                .iter()
                .map(|field| stored.remove(&field.identity))
                .collect::<Option<Vec<_>>>()?;
            for parameter in &constructor.parameters {
                state.values.remove(&Slot::Local(parameter.binding));
            }
            let symbol = state.fresh(self.turn, expr.id);
            state.objects.insert(
                symbol,
                Constructed {
                    shape,
                    origin: expr.origin,
                    fields,
                },
            );
            result.push((state, Value::Symbol(symbol)));
        }
        self.bound(result)
    }

    fn construction_store(
        &mut self,
        states: ConstructionStates,
        field: &ObjectField,
        origin: Origin,
        value: &Expr,
    ) -> Option<ConstructionStates> {
        if origin.end <= origin.start {
            return None;
        }
        let mut next = Vec::new();
        for (state, stored) in states {
            for (state, value) in self.expr(state, value)? {
                if !state.matches_value_type(&value, field.ty) {
                    return None;
                }
                let mut stored = stored.clone();
                stored.insert(field.identity, (origin, value));
                next.push((state, stored));
            }
        }
        self.bound(next)
    }
}
