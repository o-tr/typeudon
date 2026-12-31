//! The one lowering of an assignment, a compound assignment, `++` and `--` whose target is not a
//! native place: a property served by a pair of accessor calls, or a field of a record named by a
//! key of a union of literals.
use super::*;
use crate::check::UnionKeyUse;
use oxc_syntax::operator::AssignmentOperator;
use typeudon_frontend_registration::site::{InstanceSpan, Site};

/// What the source does to the property.
#[derive(Clone, Copy)]
pub(super) enum Change<'e, 'a> {
    /// `=`, a compound operator or a logical one, with the right operand.
    Assign(AssignmentOperator, &'e Expression<'a>),
    /// `++` or `--`. `old` asks for the value before the update as the result.
    Step { increment: bool, old: bool },
}

/// The calls that serve a property.
#[derive(Clone, Copy)]
pub(super) enum Served {
    /// The accessor methods of a class.
    Class {
        getter: Option<h::FunctionId>,
        setter: h::FunctionId,
    },
    /// The helpers of a view. The setter helper's result is the stored value.
    View {
        view: h::ViewId,
        member: h::ViewMemberId,
    },
    /// `lastIndex` of a RegExp value. The setter's result is the stored value.
    LastIndex {
        shape: h::ShapeId,
        getter: h::FunctionId,
        setter: h::FunctionId,
    },
}

/// The one evaluation of the receiver: the first call takes the expression that runs it, and the
/// other reads what it gave.
struct Receiver {
    first: Option<h::Expr>,
    spilled: Option<(u32, u32)>,
}

/// The receiver argument of the first accessor call and the key of the variable it declared.
type ClassUpdateReceiver = (Option<h::Expr>, Option<(u32, u32)>);

impl Builder<'_> {
    /// `change` to the property `member`, in ECMAScript order: the receiver, the read, the operand,
    /// the write. `used` says that the value of the whole expression is read.
    pub(super) fn property_change(
        &mut self,
        member: &StaticMemberExpression<'_>,
        served: Served,
        span: oxc_span::Span,
        change: Change<'_, '_>,
        used: bool,
    ) -> Result<h::ExprKind> {
        typeudon_hir::ensure_supported!(!member.optional, "optional accessor writes unsupported");
        let mut receiver = Receiver {
            first: None,
            spilled: None,
        };
        // A logical assignment reads before it names the receiver of the write, and the getter
        // may have assigned the variable that held the receiver by then. The other forms pass
        // the write's receiver before the getter runs.
        let reread = matches!(change, Change::Assign(operator, _) if operator.is_logical())
            && !self.keeps_its_value(&member.object);
        // A plain assignment evaluates the receiver once without a temporary.
        if !matches!(change, Change::Assign(AssignmentOperator::Assign, _)) {
            let (first, spilled) = match served {
                Served::View { .. } => {
                    let (first, spilled) = self.update_receiver(member, reread)?;
                    (Some(first), spilled)
                }
                Served::Class { .. } => self.class_update_receiver(member, served, reread)?,
                // Its receiver is a name, which each call reads.
                Served::LastIndex { .. } => (None, None),
            };
            receiver = Receiver { first, spilled };
        }
        let spilled = receiver.spilled;
        let result = self.changed_property(member, served, receiver, span, change, used);
        if let Some(key) = spilled {
            self.spilled_receivers.remove(&key);
        }
        result
    }

    fn changed_property(
        &mut self,
        member: &StaticMemberExpression<'_>,
        served: Served,
        mut receiver: Receiver,
        span: oxc_span::Span,
        change: Change<'_, '_>,
        used: bool,
    ) -> Result<h::ExprKind> {
        // A setter of a class returns nothing, so where the value is read a function that calls it
        // and returns the value stands for it.
        let holds = (used || self.value_required) && matches!(served, Served::Class { .. });
        match change {
            Change::Assign(operator, right) => {
                if let Some(operator) = operator.to_logical_operator() {
                    // Why the getter takes the receiver: the write may be skipped, and the
                    // receiver still runs once, before the read.
                    let current = self.property_get(member, served, &mut receiver)?;
                    let target = self.property_receiver(member, served, &mut receiver)?;
                    let value = self.expr(right)?;
                    let class = matches!(served, Served::Class { .. });
                    let write = self.property_set(member, served, target, value, class, span)?;
                    return Ok(h::ExprKind::Logical {
                        operator: logical(operator),
                        left: Box::new(current),
                        right: Box::new(self.synthetic(write, span)),
                    });
                }
                let target = self.property_receiver(member, served, &mut receiver)?;
                let value = if operator == AssignmentOperator::Assign {
                    self.expr(right)?
                } else {
                    let operator = operators::compound_operator(operator)?;
                    let spelled = operator;
                    let current = self.property_get(member, served, &mut receiver)?;
                    if let Some(at) = InstanceSpan::from_oxc(member.span) {
                        self.note_target_read(at, current.id);
                    }
                    let operand = self.operand(right, spelled)?;
                    let operator = binary(spelled)?;
                    let operand = self.as_addition_operand(operand, operator, right.span());
                    self.synthetic(
                        h::ExprKind::Binary {
                            operator,
                            left: Box::new(current),
                            right: Box::new(operand),
                        },
                        span,
                    )
                };
                self.property_set(member, served, target, value, holds, span)
            }
            Change::Step { increment, old } => {
                let ty = self.property_type(member, served)?;
                let brand = self
                    .checked
                    .literals
                    .branded_updates
                    .get(&Site::of_oxc_span(member.span))
                    .copied();
                typeudon_hir::ensure_supported!(
                    brand != Some(h::ScalarKind::UdonByte),
                    "UdonByte has no arithmetic, `++` and `--` included: compute a UdonInt and convert it with toUdonByte"
                );
                let typed = |value: u8| match brand {
                    Some(h::ScalarKind::UdonInt) => Some(h::Literal::Int32(value.into())),
                    Some(h::ScalarKind::UdonUInt) => Some(h::Literal::UInt32(value.into())),
                    Some(h::ScalarKind::UdonLong) => Some(h::Literal::Int64(value.into())),
                    Some(h::ScalarKind::UdonULong) => Some(h::Literal::UInt64(value.into())),
                    _ if ty == Some(h::ValueType::plain(h::ScalarKind::BigInt)) => {
                        Some(h::Literal::BigInt(h::literals::BigIntLiteral::from_i128(
                            i128::from(value),
                        )))
                    }
                    _ if ty == Some(h::ValueType::plain(h::ScalarKind::UdonInt)) => {
                        Some(h::Literal::Int32(value.into()))
                    }
                    _ => None,
                };
                // Why `x - -1` for `++` of a number: `+` also takes a string, which a property
                // declared as a union may hold although the checker narrowed it to a number.
                let (operator, step) = match (increment, typed(1)) {
                    (true, Some(one)) => (h::BinaryOperator::Addition, one),
                    (true, None) => (h::BinaryOperator::Subtraction, h::Literal::Number(-1.0)),
                    (false, one) => (
                        h::BinaryOperator::Subtraction,
                        one.unwrap_or(h::Literal::Number(1.0)),
                    ),
                };
                let before = if old && used {
                    Some(self.temporary_value("old#", ty)?)
                } else {
                    None
                };
                let target = self.property_receiver(member, served, &mut receiver)?;
                let mut current = self.property_get(member, served, &mut receiver)?;
                if let Some(at) = InstanceSpan::from_oxc(member.span) {
                    self.narrow_read(at, &mut current);
                }
                if let Some(before) = &before {
                    current = self.stored(before, current, span);
                }
                let one = self.literal(step, span);
                let value = self.synthetic(
                    h::ExprKind::Binary {
                        operator,
                        left: Box::new(current),
                        right: Box::new(one),
                    },
                    span,
                );
                let write = self.property_set(member, served, target, value, holds, span)?;
                Ok(match before {
                    Some(before) => self.then_read(write, &before, span),
                    None => write,
                })
            }
        }
    }

    /// The receiver of a class accessor, or `None` for a static one: the first call's argument,
    /// which holds a receiver that is no variable for the second.
    fn class_update_receiver(
        &mut self,
        member: &StaticMemberExpression<'_>,
        served: Served,
        reread: bool,
    ) -> Result<ClassUpdateReceiver> {
        let Served::Class { setter, .. } = served else {
            unreachable!("the accessor methods of a class");
        };
        let span = member.object.span();
        let key = (span.start, span.end);
        let named = matches!(
            crate::frontend::expressions::transparent(&member.object),
            Expression::Identifier(_) | Expression::ThisExpression(_) | Expression::Super(_)
        );
        if named && !reread || self.spilled_receivers.contains_key(&key) {
            return Ok((None, None));
        }
        let (_, Some(receiver)) = self.accessor_call(member, &setter, "setter", None, false)?
        else {
            return Ok((None, None));
        };
        let Some(shape) = self.functions.get(&setter).and_then(|&(_, shape)| shape) else {
            return Ok((None, None));
        };
        typeudon_hir::ensure_supported!(
            self.temporary_scopes > 0 || self.module_initializer,
            "this access of an accessor needs a variable for its receiver"
        );
        let shape = self
            .checked
            .object_facts
            .accessor_receivers
            .get(&Site::of_oxc(member))
            .copied()
            .unwrap_or(shape);
        let (assignment, spilled) =
            self.spill_receiver(span, h::ValueType::object(shape), |_| Ok(receiver))?;
        Ok((Some(assignment), spilled))
    }

    /// Whether `object` reads the same object however often it is read: `this`, `super`, or a
    /// name that nothing can assign. A name that is not known to be one is taken to change.
    fn keeps_its_value(&self, object: &Expression<'_>) -> bool {
        let object = crate::frontend::expressions::transparent(object);
        if matches!(object, Expression::ThisExpression(_) | Expression::Super(_)) {
            return true;
        }
        matches!(object, Expression::Identifier(name) if self.declared_constant(name) == Some(true))
    }

    /// The receiver argument of the next call: the one evaluation first, then reads of it. `None`
    /// where the call takes no receiver.
    fn property_receiver(
        &mut self,
        member: &StaticMemberExpression<'_>,
        served: Served,
        receiver: &mut Receiver,
    ) -> Result<Option<h::Expr>> {
        if let Some(first) = receiver.first.take() {
            return Ok(Some(first));
        }
        Ok(match served {
            Served::Class { setter, .. } => self
                .accessor_call(member, &setter, "setter", None, false)?
                .1
                .map(|receiver| *receiver),
            Served::View { .. } => Some(self.projected_receiver(&member.object)?),
            Served::LastIndex { shape, .. } => {
                Some(self.regexp_value_receiver(shape, &member.object)?)
            }
        })
    }

    fn property_get(
        &mut self,
        member: &StaticMemberExpression<'_>,
        served: Served,
        receiver: &mut Receiver,
    ) -> Result<h::Expr> {
        let value = self.property_receiver(member, served, receiver)?;
        let kind = match served {
            Served::Class { getter, .. } => {
                // A read of a property without a getter is `undefined`, which the setter's
                // value type does not hold.
                let Some(getter) = getter else {
                    typeudon_hir::bail_unsupported!(
                        "a property with only a setter reads `undefined`, so a compound assignment or update of it is unsupported"
                    );
                };
                let (target, _) = self.accessor_call(member, &getter, "getter", None, false)?;
                h::ExprKind::Call {
                    target,
                    receiver: value.map(Box::new),
                    arguments: Vec::new(),
                }
            }
            Served::View { view, member: id } => {
                let getter = self.view_helper(view, id, None)?;
                Self::helper_call(getter, value.into_iter().collect())
            }
            Served::LastIndex { shape, getter, .. } => {
                let Some(value) = value else {
                    bail!("`lastIndex` is read from a RegExp value");
                };
                return Ok(self.regexp_value_call(shape, getter, value, Vec::new(), member.span));
            }
        };
        Ok(self.synthetic(kind, member.span))
    }

    /// The write of `value`, whose result is `value` where `holds` asks for it of a setter that
    /// returns nothing.
    fn property_set(
        &mut self,
        member: &StaticMemberExpression<'_>,
        served: Served,
        receiver: Option<h::Expr>,
        value: h::Expr,
        holds: bool,
        span: oxc_span::Span,
    ) -> Result<h::ExprKind> {
        Ok(match served {
            Served::Class { setter, .. } => {
                let (target, _) = self.accessor_call(member, &setter, "setter", None, false)?;
                if !holds {
                    return Ok(h::ExprKind::Call {
                        target,
                        receiver: receiver.map(Box::new),
                        arguments: vec![value],
                    });
                }
                let ty = self.property_type(member, served)?;
                self.yielding_setter_call(target, receiver, value, ty, span)?
            }
            Served::View { view, member: id } => {
                let setter = self.view_helper(view, id, Some(member))?;
                Self::helper_call(setter, receiver.into_iter().chain([value]).collect())
            }
            Served::LastIndex { shape, setter, .. } => {
                let Some(receiver) = receiver else {
                    bail!("`lastIndex` is written to a RegExp value");
                };
                self.regexp_value_call(shape, setter, receiver, vec![value], span)
                    .kind
            }
        })
    }

    /// The call of a function that runs the class setter `target` and returns its argument.
    fn yielding_setter_call(
        &mut self,
        target: h::CallTarget,
        receiver: Option<h::Expr>,
        value: h::Expr,
        ty: Option<h::ValueType>,
        span: oxc_span::Span,
    ) -> Result<h::ExprKind> {
        let h::CallTarget::Project {
            function: setter,
            kind,
            shape,
        } = target
        else {
            bail!("a setter is a project method");
        };
        let Some(ty) = ty else {
            typeudon_hir::bail_unsupported!(
                "the value of an assignment to this accessor property has no run-time representation: assign it in a statement and read the property after"
            );
        };
        let by_super = receiver.as_ref().is_some_and(|receiver| {
            matches!(receiver.kind, h::ExprKind::This)
                && self
                    .checked
                    .object_facts
                    .super_receivers
                    .iter()
                    .any(|offset| offset.0 == receiver.origin.start)
        });
        let declaring = shape.and(self.functions.get(&setter).and_then(|&(_, shape)| shape));
        let key = (
            "<yielding setter>".to_owned(),
            format!("{}:{shape:?}:{by_super}:{ty:?}", setter.0),
        );
        let id = match self.behaviour_calls.get(&key) {
            Some(existing) => existing.function.id,
            None => {
                let parameter = self.binding("#setter_value", ty, false);
                // Why a method of the setter's class and not a free function: a class that
                // inherits the accessor gets its own copy of both, so the call on `this`
                // reaches the setter that class answers with.
                let inner = declaring.map(|_| {
                    let mut this = self.synthetic(h::ExprKind::This, span);
                    if by_super && let Some(receiver) = &receiver {
                        this.origin = receiver.origin;
                    }
                    Box::new(this)
                });
                let call = h::ExprKind::Call {
                    target: h::CallTarget::Project {
                        function: setter,
                        kind,
                        shape: declaring,
                    },
                    receiver: inner,
                    arguments: vec![self.read(&parameter, span)],
                };
                let call = self.synthetic(call, span);
                let write = self.synthetic_statement(h::StmtKind::Eval(call), span);
                let result = self.read(&parameter, span);
                let answer = self.synthetic_statement(h::StmtKind::Return(Some(result)), span);
                let id = self.reserve_deferred_callable()?;
                let function = h::Function {
                    id,
                    is_async: false,
                    kind: if declaring.is_some() {
                        h::CallableKind::ObjectMethod
                    } else {
                        h::CallableKind::FreeFunction
                    },
                    parameters: vec![h::Parameter {
                        binding: parameter.id,
                        name: parameter.name.clone(),
                        ty: parameter.declared,
                        initialization: h::ParameterInit::Required,
                        stable_reference: false,
                    }],
                    return_kind: h::ReturnKind::Value(ty),
                    body: h::Block {
                        bindings: Vec::new(),
                        statements: vec![write, answer],
                    },
                    object_shape: declaring,
                    object_fields: None,
                    default_locals: Vec::new(),
                    never: false,
                };
                if let Some(class) = declaring {
                    self.yielding_setters.push((class, id));
                }
                self.behaviour_calls
                    .insert(key, calls::BehaviourCallFunction { function });
                id
            }
        };
        Ok(h::ExprKind::Call {
            target: h::CallTarget::Project {
                function: id,
                kind: if declaring.is_some() {
                    h::CallableKind::ObjectMethod
                } else {
                    h::CallableKind::FreeFunction
                },
                shape,
            },
            receiver: receiver.map(Box::new),
            arguments: vec![value],
        })
    }

    fn property_type(
        &mut self,
        member: &StaticMemberExpression<'_>,
        served: Served,
    ) -> Result<Option<h::ValueType>> {
        Ok(match served {
            Served::Class { .. } => self
                .checked
                .locals
                .expression_types
                .get(&Site::of_oxc_span(member.span))
                .copied(),
            Served::View { view, member: id } => {
                let h::ViewMember::Field { ty, .. } =
                    self.checked.view_facts.views[&view].members[&id]
                else {
                    bail!("an update names a field of a view");
                };
                Some(ty)
            }
            Served::LastIndex { .. } => Some(h::ValueType::plain(h::ScalarKind::Number)),
        })
    }

    /// A local of the statement's block for a value that outlives the call that takes it.
    pub(super) fn temporary_value(
        &mut self,
        name: &str,
        ty: Option<h::ValueType>,
    ) -> Result<h::Binding> {
        let placeholder = ty.and_then(|ty| {
            [
                (h::ScalarKind::Number, h::Literal::Number(0.0)),
                (
                    h::ScalarKind::BigInt,
                    h::Literal::BigInt(h::literals::BigIntLiteral::from_i128(0)),
                ),
                (h::ScalarKind::UdonInt, h::Literal::Int32(0)),
                (h::ScalarKind::String, h::Literal::String(String::new())),
                (h::ScalarKind::Boolean, h::Literal::Boolean(false)),
            ]
            .into_iter()
            .find(|&(kind, _)| ty == h::ValueType::plain(kind))
            .map(|(_, literal)| literal)
        });
        let (Some(ty), Some(placeholder)) = (ty, placeholder) else {
            typeudon_hir::bail_unsupported!(
                "the value of this assignment or update of a property served by an accessor is supported for a `number`, `bigint`, `string`, `boolean` or `UdonInt` property: assign it in a statement and read the property after"
            );
        };
        typeudon_hir::ensure_supported!(
            self.temporary_scopes > 0 || self.module_initializer,
            "the value of this assignment or update needs a block to hold it: assign it in a statement and read the property after"
        );
        let binding = self.binding(name, ty, true);
        self.pending_temporaries
            .push((binding.clone(), placeholder));
        Ok(binding)
    }

    fn stored(&mut self, binding: &h::Binding, value: h::Expr, span: oxc_span::Span) -> h::Expr {
        self.synthetic(
            h::ExprKind::Assign {
                operator: h::AssignmentOperator::Assign,
                target: if self.temporary_scopes > 0 {
                    h::Place::Local(binding.id)
                } else {
                    h::Place::Module(binding.id)
                },
                value: Box::new(value),
            },
            span,
        )
    }

    /// `first`, then the value of `binding`. Why a conditional with the same arm twice: the typed
    /// IR has no sequence of two expressions.
    pub(super) fn then_read(
        &mut self,
        first: h::ExprKind,
        binding: &h::Binding,
        span: oxc_span::Span,
    ) -> h::ExprKind {
        let test = self.synthetic(first, span);
        let id = binding.id;
        let read = |this: &mut Self| {
            let kind = if this.temporary_scopes > 0 {
                h::ExprKind::Local(id)
            } else {
                h::ExprKind::Module(id)
            };
            this.synthetic(kind, span)
        };
        let yes = read(self);
        let no = read(self);
        h::ExprKind::Conditional {
            test: Box::new(test),
            yes: Box::new(yes),
            no: Box::new(no),
        }
    }
}

impl Builder<'_> {
    /// An assignment to `record[key]`, a `key` of a union of literals.
    pub(super) fn key_assignment(
        &mut self,
        v: &AssignmentExpression<'_>,
    ) -> Result<Option<h::ExprKind>> {
        let AssignmentTarget::ComputedMemberExpression(member) = &v.left else {
            return Ok(None);
        };
        self.key_arms(member, v.span, |this, place| {
            this.place_assignment(place, v)
        })
    }

    /// `++` or `--` of `record[key]`, a `key` of a union of literals.
    pub(super) fn key_update(
        &mut self,
        v: &UpdateExpression<'_>,
        unused: bool,
    ) -> Result<Option<h::ExprKind>> {
        let SimpleAssignmentTarget::ComputedMemberExpression(member) = &v.argument else {
            return Ok(None);
        };
        self.key_arms(member, v.span, |this, place| {
            this.place_update(place, v, unused)
        })
    }

    /// `write` of the field the key names: each arm is the write as the source spells it, on the
    /// field's place, and only one runs, so every operand is still evaluated once. The receiver and
    /// the key are read once per tested arm, so both are names or held before the statement.
    fn key_arms(
        &mut self,
        v: &ComputedMemberExpression<'_>,
        span: oxc_span::Span,
        mut write: impl FnMut(&mut Self, h::Place) -> Result<h::ExprKind>,
    ) -> Result<Option<h::ExprKind>> {
        let Some(targets) = self
            .union_key_targets(v, UnionKeyUse::PresentOnly)?
            .map(|targets| targets.to_vec())
        else {
            return Ok(None);
        };
        let held = self.record_key_locals.get(&self.union_key_site(v)).cloned();
        typeudon_hir::ensure_supported!(
            held.is_some() || !self.needs_held_key(v, UnionKeyUse::PresentOnly),
            "a write to a record by a key that is not a name, a field or an element read is unsupported where the statement cannot evaluate it first: bind the key to a local"
        );
        let store = |this: &mut Self,
                     target: &crate::check::ObjectFieldTarget,
                     write: &mut dyn FnMut(&mut Self, h::Place) -> Result<h::ExprKind>|
         -> Result<h::Expr> {
            let receiver = match &held {
                Some((receiver, _)) => this.read(receiver, span),
                None => this.expr(&v.object)?,
            };
            let place = h::Place::Field {
                target: h::FieldTarget::Object {
                    shape: target.shape,
                    field: h::FieldId(target.field),
                },
                receiver: Some(Box::new(receiver)),
            };
            let kind = write(this, place)?;
            Ok(this.synthetic(kind, span))
        };
        let result = self.by_key(
            &targets,
            span,
            |this| match &held {
                Some((_, key)) => Ok(this.read(key, span)),
                None => this.expr(&v.expression),
            },
            |this, target| store(this, &target, &mut write),
            Self::conditional,
        )?;
        Ok(result.map(|result| result.kind))
    }
}
