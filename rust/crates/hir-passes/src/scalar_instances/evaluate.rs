//! What a construction, or a call of a method that only returns one expression, stores and
//! yields, written over the caller's own locals.
//!
//! Every expression this module produces can be evaluated at any point of the statement it came
//! from and never throws, so putting it where the construction or call stood, once per use, cannot
//! be observed. An expression it cannot show that for makes the whole evaluation fail.
use super::super::split_entries::Next;
use typeudon_hir::operators::total_value;
use typeudon_hir::visit::{self, Visit};
use typeudon_hir::*;
use typeudon_hir::{HashMap, HashSet};

/// How many calls and constructions may nest inside one value.
const MAX_DEPTH: usize = 8;
/// The most nodes of a method body that is expanded, and of one value an expansion yields.
const MAX_NODES: usize = 64;
/// The most nodes one evaluation may produce on the way to its result. Why a budget of its own:
/// methods that each call the one below several times grow with every level before any result is
/// large enough to refuse.
pub(super) const STEPS: usize = 1024;

/// A constructor whose whole effect is one store into each field of the new instance.
pub(super) struct Constructor {
    pub shape: ShapeId,
    parameters: Vec<Parameter>,
    /// The value stored into each field, in the order of the stores.
    pub stores: Vec<(FieldId, Expr)>,
    pub types: HashMap<FieldId, ValueType>,
    /// The fields that a store after construction is refused for.
    pub readonly: HashSet<FieldId>,
}

/// A function or method whose body is one returned expression.
pub(super) struct Method {
    parameters: Vec<Parameter>,
    shape: Option<ShapeId>,
    returns: ReturnKind,
    result: Expr,
}

/// The fields of an instance that is not built, as the values stored into them.
pub(super) struct Instance {
    pub class: FunctionId,
    pub fields: Vec<(FieldId, Expr)>,
}

/// What a parameter or `this` stands for in an expanded body.
enum Bound {
    /// An expression of the caller. A local may name an object whose fields the body reads.
    Value(Expr),
    Built(Instance),
}

#[derive(Default)]
struct Scope {
    this: Option<Bound>,
    parameters: HashMap<BindingId, Bound>,
}

pub(super) struct Classes {
    pub constructors: HashMap<FunctionId, Constructor>,
    pub methods: HashMap<FunctionId, Method>,
}

/// Where the test of a conditional construction is evaluated once, ahead of its fields.
pub(super) struct Temporaries<'a> {
    pub next: &'a mut Next,
    pub declarations: Vec<Declaration>,
}

pub(super) struct Evaluator<'a, 't> {
    pub classes: &'a Classes,
    pub locals: &'a HashMap<BindingId, ValueType>,
    /// The locals being replaced, with the constructor of their class.
    pub candidates: &'a HashMap<BindingId, FunctionId>,
    /// Absent where nothing can be declared in front of the value.
    pub temporaries: Option<Temporaries<'t>>,
    /// What is left of `STEPS`.
    pub steps: usize,
    /// The methods whose bodies the evaluation expanded.
    pub expanded: Vec<FunctionId>,
}

#[derive(Default)]
struct Count {
    nodes: usize,
}
impl Visit for Count {
    fn expr(&mut self, expr: &Expr) {
        self.nodes += 1;
        visit::walk_expr(self, expr);
    }
}

fn count<'e>(expressions: impl Iterator<Item = &'e Expr>) -> Count {
    let mut count = Count::default();
    for expr in expressions {
        count.expr(expr);
    }
    count
}

fn like(expr: &Expr, kind: ExprKind) -> Expr {
    Expr {
        id: expr.id,
        origin: expr.origin,
        kind,
    }
}

fn store(statement: &Stmt, shape: ShapeId) -> Option<(FieldId, &Expr)> {
    let StmtKind::Eval(Expr {
        kind:
            ExprKind::Assign {
                operator: AssignmentOperator::Assign,
                target:
                    Place::Field {
                        target:
                            FieldTarget::Object {
                                shape: stored,
                                field,
                            },
                        receiver,
                    },
                value,
            },
        ..
    }) = &statement.kind
    else {
        return None;
    };
    let own = receiver
        .as_deref()
        .is_none_or(|receiver| matches!(receiver.kind, ExprKind::This));
    (own && *stored == shape).then_some((*field, value))
}

fn plain(function: &Function) -> bool {
    !function.is_async
        && !function.never
        && function.default_locals.is_empty()
        && function.body.bindings.is_empty()
        && function.parameters.iter().all(|parameter| {
            matches!(parameter.initialization, ParameterInit::Required)
                && !parameter.stable_reference
        })
}

/// Whether a stored value reads only parameters and literals through operators that `operators`
/// says can neither halt nor throw.
fn stored_value(expr: &Expr, parameters: &HashMap<BindingId, ValueType>) -> bool {
    total_value(expr, &|leaf| match &leaf.kind {
        ExprKind::Local(id) => parameters.get(id).copied(),
        _ => None,
    })
    .is_some()
}

fn constructor(function: &Function) -> Option<Constructor> {
    let shape = function.object_shape?;
    let fields = function.object_fields.as_ref()?;
    if function.kind != CallableKind::Constructor
        || !plain(function)
        || fields.iter().any(|field| field.initializer.is_some())
    {
        return None;
    }
    // Why not BigInt: a shift by a large count throws, after earlier field locals were stored.
    let bigint = ValueType::plain(ScalarKind::BigInt).payload;
    if function.parameters.iter().any(|p| p.ty.payload == bigint)
        || fields.iter().any(|field| field.ty.payload == bigint)
    {
        return None;
    }
    let parameters: HashMap<BindingId, ValueType> = function
        .parameters
        .iter()
        .map(|p| (p.binding, p.ty))
        .collect();
    let types: HashMap<FieldId, ValueType> = fields.iter().map(|f| (f.identity, f.ty)).collect();
    let mut stored = HashSet::default();
    let mut stores = Vec::new();
    for statement in &function.body.statements {
        let (field, value) = store(statement, shape)?;
        if !types.contains_key(&field) || !stored.insert(field) || !stored_value(value, &parameters)
        {
            return None;
        }
        stores.push((field, value.clone()));
    }
    (stored.len() == types.len()).then(|| Constructor {
        shape,
        parameters: function.parameters.clone(),
        stores,
        types,
        readonly: HashSet::default(),
    })
}

fn returned(statement: &Stmt) -> Option<&Expr> {
    match &statement.kind {
        StmtKind::Return(Some(value)) => Some(value),
        StmtKind::Block(block) if block.bindings.is_empty() && block.statements.len() == 1 => {
            returned(&block.statements[0])
        }
        _ => None,
    }
}

/// `return e`, or `if (t) return a; return b` read as `return t ? a : b`.
fn method(function: &Function) -> Option<Method> {
    if !matches!(
        function.kind,
        CallableKind::InstanceMethod
            | CallableKind::ObjectMethod
            | CallableKind::StaticMethod
            | CallableKind::FreeFunction
    ) || !plain(function)
        || function.object_fields.is_some()
    {
        return None;
    }
    let result = match function.body.statements.as_slice() {
        [last] => returned(last)?.clone(),
        [guard, last] => {
            let StmtKind::If {
                test,
                yes,
                no: None,
            } = &guard.kind
            else {
                return None;
            };
            like(
                test,
                ExprKind::Conditional {
                    test: Box::new(test.clone()),
                    yes: Box::new(returned(yes)?.clone()),
                    no: Box::new(returned(last)?.clone()),
                },
            )
        }
        _ => return None,
    };
    // Why not BigInt: a shift by a large count throws.
    let bigint = ValueType::plain(ScalarKind::BigInt).payload;
    if function.parameters.iter().any(|p| p.ty.payload == bigint) {
        return None;
    }
    (count(std::iter::once(&result)).nodes <= MAX_NODES).then(|| Method {
        parameters: function.parameters.clone(),
        shape: function.object_shape,
        returns: function.return_kind,
        result,
    })
}

impl Classes {
    pub fn of(program: &Program) -> Self {
        Self {
            constructors: program
                .functions
                .iter()
                .filter_map(|(&id, function)| {
                    let mut class = constructor(function)?;
                    let layout = program.objects.shapes.get(&class.shape);
                    class.readonly = layout
                        .into_iter()
                        .flatten()
                        .filter_map(|field| match field {
                            ReadyField::ConstructedValue {
                                identity,
                                mutable: false,
                                ..
                            } => Some(*identity),
                            _ => None,
                        })
                        .collect();
                    Some((id, class))
                })
                .collect(),
            methods: program
                .functions
                .iter()
                .filter_map(|(&id, function)| Some((id, method(function)?)))
                .collect(),
        }
    }

    /// The constructor of the instance that `expr` yields, if it yields a new one.
    pub fn class_of(&self, expr: &Expr) -> Option<FunctionId> {
        self.class_within(expr, 0)
    }

    fn class_within(&self, expr: &Expr, depth: usize) -> Option<FunctionId> {
        if depth > MAX_DEPTH {
            return None;
        }
        match &expr.kind {
            ExprKind::New {
                target: NewTarget::Constructor { function, shape },
                ..
            } => (Some(self.constructors.get(function)?.shape) == *shape).then_some(*function),
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                ..
            } => self.class_within(&self.methods.get(function)?.result, depth + 1),
            ExprKind::Conditional { yes, no, .. } => {
                let class = self.class_within(yes, depth + 1)?;
                (self.class_within(no, depth + 1)? == class).then_some(class)
            }
            _ => None,
        }
    }
}

impl Evaluator<'_, '_> {
    fn field_type(&self, shape: ShapeId, field: FieldId) -> Option<ValueType> {
        self.classes
            .constructors
            .values()
            .find(|constructor| constructor.shape == shape)?
            .types
            .get(&field)
            .copied()
    }

    /// The type of a produced expression, where it follows from its parts.
    fn type_of(&self, expr: &Expr) -> Option<ValueType> {
        total_value(expr, &|leaf| match &leaf.kind {
            ExprKind::Local(id) => self.locals.get(id).copied().or_else(|| {
                // A temporary that this evaluation declares.
                let declarations = &self.temporaries.as_ref()?.declarations;
                let found = declarations.iter().find(|d| d.binding.id == *id)?;
                Some(found.binding.declared)
            }),
            ExprKind::Get {
                target: FieldTarget::Object { shape, field },
                ..
            } => self.field_type(*shape, *field),
            _ => None,
        })
    }

    /// The operator over values already taken, when it can neither halt nor throw.
    fn total(&self, expr: &Expr, kind: ExprKind) -> Option<Expr> {
        let value = like(expr, kind);
        self.type_of(&value).is_some().then_some(value)
    }

    fn temporary(&mut self, ty: ValueType, initializer: Expr) -> Option<Expr> {
        let temporaries = self.temporaries.as_mut()?;
        let binding = Binding {
            id: BindingId(temporaries.next.binding_id().ok()?),
            name: "field".to_string(),
            declared: ty,
            mutable: false,
            generated: false,
            label_jump_flag: false,
        };
        let read = like(&initializer, ExprKind::Local(binding.id));
        temporaries.declarations.push(Declaration {
            binding,
            initializer,
        });
        Some(read)
    }

    /// What the parameter stands for, given the argument.
    fn argument(&mut self, argument: Bound, parameter: &Parameter) -> Option<Bound> {
        let Bound::Value(value) = argument else {
            return Some(argument);
        };
        // Why only a variable of the parameter's own type or a literal: whether any other
        // value is present is what `refine` answers, and it has not run here.
        let exact = match &value.kind {
            ExprKind::Local(id) => self.locals.get(id) == Some(&parameter.ty),
            ExprKind::Literal(_) => self.type_of(&value) == Some(parameter.ty),
            _ => false,
        };
        exact.then_some(Bound::Value(value))
    }

    fn arguments(
        &mut self,
        arguments: &[Expr],
        parameters: &[Parameter],
        scope: Option<&Scope>,
        depth: usize,
    ) -> Option<HashMap<BindingId, Bound>> {
        if arguments.len() != parameters.len() {
            return None;
        }
        let mut bound = HashMap::default();
        for (argument, parameter) in arguments.iter().zip(parameters) {
            let value = self.bound(argument, scope, depth)?;
            bound.insert(parameter.binding, self.argument(value, parameter)?);
        }
        Some(bound)
    }

    /// `expr` as an object or a value: `scope` is that of the expanded body it is written in,
    /// absent for the caller's own expressions.
    fn bound(&mut self, expr: &Expr, scope: Option<&Scope>, depth: usize) -> Option<Bound> {
        match (&expr.kind, scope) {
            (ExprKind::Local(_), None) => Some(Bound::Value(expr.clone())),
            (ExprKind::Local(id), Some(scope)) => scope.parameters.get(id)?.duplicate(),
            (ExprKind::This, Some(scope)) => scope.this.as_ref()?.duplicate(),
            _ if self.classes.class_of(expr).is_some() => {
                Some(Bound::Built(self.instance(expr, scope, depth + 1)?))
            }
            _ => Some(Bound::Value(self.value(expr, scope, depth)?)),
        }
    }

    /// The fields of the new instance that `expr` yields.
    fn instance_within(
        &mut self,
        expr: &Expr,
        scope: Option<&Scope>,
        depth: usize,
    ) -> Option<Instance> {
        let classes = self.classes;
        match &expr.kind {
            ExprKind::New { arguments, .. } => {
                let class = classes.class_of(expr)?;
                let constructor = &classes.constructors[&class];
                let parameters =
                    self.arguments(arguments, &constructor.parameters, scope, depth)?;
                let inner = Scope {
                    this: None,
                    parameters,
                };
                let mut fields = Vec::new();
                for (field, stored) in &constructor.stores {
                    fields.push((*field, self.value(stored, Some(&inner), depth)?));
                }
                Some(Instance { class, fields })
            }
            ExprKind::Call { .. } => {
                let (method, inner) = self.enter(expr, scope, depth)?;
                self.instance(&method.result, Some(&inner), depth + 1)
            }
            ExprKind::Conditional { test, yes, no } => {
                let test = self.value(test, scope, depth)?;
                let yes = self.instance(yes, scope, depth + 1)?;
                let no = self.instance(no, scope, depth + 1)?;
                if yes.class != no.class {
                    return None;
                }
                let test = match test.kind {
                    ExprKind::Local(_) => test,
                    // Why a temporary: the test would be evaluated again for every field.
                    _ => self.temporary(ValueType::plain(ScalarKind::Boolean), test)?,
                };
                let fields = yes
                    .fields
                    .into_iter()
                    .map(|(field, value)| {
                        let other = no.fields.iter().find(|(other, _)| *other == field)?;
                        let kind = ExprKind::Conditional {
                            test: Box::new(test.clone()),
                            yes: Box::new(value),
                            no: Box::new(other.1.clone()),
                        };
                        Some((field, like(expr, kind)))
                    })
                    .collect::<Option<Vec<_>>>()?;
                Some(Instance {
                    class: yes.class,
                    fields,
                })
            }
            _ => None,
        }
    }

    fn instance(&mut self, expr: &Expr, scope: Option<&Scope>, depth: usize) -> Option<Instance> {
        if depth > MAX_DEPTH {
            return None;
        }
        let instance = self.instance_within(expr, scope, depth)?;
        let nodes = count(instance.fields.iter().map(|(_, value)| value)).nodes;
        (nodes <= MAX_NODES * instance.fields.len().max(1)).then_some(instance)
    }

    /// The instance that an expression of the caller yields.
    pub fn built(&mut self, expr: &Expr) -> Option<Instance> {
        self.instance(expr, None, 0)
    }

    /// The method that the call `expr` runs, with what its parameters and `this` stand for.
    fn enter<'c>(
        &mut self,
        expr: &Expr,
        scope: Option<&Scope>,
        depth: usize,
    ) -> Option<(&'c Method, Scope)>
    where
        Self: 'c,
    {
        let classes: &'c Classes = self.classes;
        let ExprKind::Call {
            target: CallTarget::Project {
                function, shape, ..
            },
            receiver,
            arguments,
        } = &expr.kind
        else {
            return None;
        };
        let method = classes.methods.get(function)?;
        if depth >= MAX_DEPTH || *shape != method.shape {
            return None;
        }
        let this = match (receiver, method.shape) {
            (Some(receiver), Some(shape)) => {
                let this = self.bound(receiver, scope, depth + 1)?;
                // Why the class must be known: another class may override the method.
                let class = match &this {
                    Bound::Built(instance) => instance.class,
                    Bound::Value(Expr {
                        kind: ExprKind::Local(id),
                        ..
                    }) => *self.candidates.get(id)?,
                    Bound::Value(_) => return None,
                };
                (classes.constructors[&class].shape == shape).then_some(())?;
                Some(this)
            }
            (None, None) => None,
            _ => return None,
        };
        let parameters = self.arguments(arguments, &method.parameters, scope, depth + 1)?;
        self.expanded.push(*function);
        Some((method, Scope { this, parameters }))
    }

    /// The field of the object `receiver` names, as an expression of the caller.
    fn field(
        &mut self,
        expr: &Expr,
        receiver: Bound,
        shape: ShapeId,
        field: FieldId,
    ) -> Option<Expr> {
        match receiver {
            Bound::Built(instance) => {
                (self.classes.constructors[&instance.class].shape == shape).then_some(())?;
                instance
                    .fields
                    .into_iter()
                    .find_map(|(other, value)| (other == field).then_some(value))
            }
            Bound::Value(object) => {
                let ExprKind::Local(id) = object.kind else {
                    return None;
                };
                // Why only replaced instances: a read of any other object can throw.
                let constructor = &self.classes.constructors[self.candidates.get(&id)?];
                (constructor.shape == shape && constructor.types.contains_key(&field))
                    .then_some(())?;
                Some(like(
                    expr,
                    ExprKind::Get {
                        target: FieldTarget::Object { shape, field },
                        receiver: Some(Box::new(object)),
                    },
                ))
            }
        }
    }

    /// `expr` as an expression of the caller that yields a value, not the name of a replaced
    /// instance.
    fn value(&mut self, expr: &Expr, scope: Option<&Scope>, depth: usize) -> Option<Expr> {
        if depth > MAX_DEPTH {
            return None;
        }
        self.steps = self.steps.checked_sub(1)?;
        let kind = match &expr.kind {
            ExprKind::Literal(_) => expr.kind.clone(),
            ExprKind::Local(id) => {
                let value = match scope {
                    None => expr.clone(),
                    Some(scope) => match scope.parameters.get(id)? {
                        Bound::Value(value) => value.clone(),
                        Bound::Built(_) => return None,
                    },
                };
                if let ExprKind::Local(id) = value.kind
                    && self.candidates.contains_key(&id)
                {
                    return None;
                }
                self.steps = self
                    .steps
                    .checked_sub(count(std::iter::once(&value)).nodes)?;
                return Some(value);
            }
            ExprKind::Get {
                target: FieldTarget::Object { shape, field },
                receiver,
            } => {
                let receiver = match (receiver, scope) {
                    (Some(receiver), _) => self.bound(receiver, scope, depth + 1)?,
                    (None, Some(scope)) => scope.this.as_ref()?.duplicate()?,
                    (None, None) => return None,
                };
                return self.field(expr, receiver, *shape, *field);
            }
            ExprKind::Unary { operator, argument } => {
                let kind = ExprKind::Unary {
                    operator: *operator,
                    argument: Box::new(self.value(argument, scope, depth)?),
                };
                return self.total(expr, kind);
            }
            ExprKind::Binary {
                operator,
                left,
                right,
            } => {
                let kind = ExprKind::Binary {
                    operator: *operator,
                    left: Box::new(self.value(left, scope, depth)?),
                    right: Box::new(self.value(right, scope, depth)?),
                };
                return self.total(expr, kind);
            }
            ExprKind::Logical {
                operator,
                left,
                right,
            } => ExprKind::Logical {
                operator: *operator,
                left: Box::new(self.value(left, scope, depth)?),
                right: Box::new(self.value(right, scope, depth)?),
            },
            ExprKind::Conditional { test, yes, no } => ExprKind::Conditional {
                test: Box::new(self.value(test, scope, depth)?),
                yes: Box::new(self.value(yes, scope, depth)?),
                no: Box::new(self.value(no, scope, depth)?),
            },
            ExprKind::Call { .. } => {
                let (method, inner) = self.enter(expr, scope, depth)?;
                let value = self.value(&method.result, Some(&inner), depth + 1)?;
                // Why: a return converts to the result type, which nothing here would do.
                let ReturnKind::Value(returns) = method.returns else {
                    return None;
                };
                return (self.type_of(&value) == Some(returns)).then_some(value);
            }
            _ => return None,
        };
        Some(like(expr, kind))
    }

    /// The value that a call of the caller yields.
    pub fn called(&mut self, expr: &Expr) -> Option<Expr> {
        let value = self.value(expr, None, 0)?;
        (count(std::iter::once(&value)).nodes <= MAX_NODES).then_some(value)
    }
}

impl Bound {
    /// A second copy, for a parameter that is read again.
    fn duplicate(&self) -> Option<Bound> {
        Some(match self {
            Bound::Value(value) => Bound::Value(value.clone()),
            Bound::Built(instance) => Bound::Built(Instance {
                class: instance.class,
                fields: instance.fields.clone(),
            }),
        })
    }
}
