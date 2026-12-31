use super::tuple_spreads::TuplePart;
use super::*;
use crate::check::{SourceOffset, UnionKeyUse};
use typeudon_frontend_registration::site::InstancePosition;
use typeudon_frontend_registration::site::Site;

impl Builder<'_> {
    pub(super) fn arguments(
        &mut self,
        args: &oxc_allocator::Vec<'_, Argument<'_>>,
    ) -> Result<Vec<h::Expr>> {
        // Only `call` folds a spread into a rest parameter; every other caller of this (a `new`, a
        // view or accessor call) has no place for one, and a note left behind would be taken for
        // an argument of the call around it.
        typeudon_hir::ensure_supported!(
            args.iter()
                .all(|argument| !matches!(argument, Argument::SpreadElement(_))),
            "spread arguments are unsupported: pass the elements one by one"
        );
        self.arguments_with_spreads(args, None)
    }
    /// The arguments of a `new`, with the positions of a spread tuple in place of it, and whether
    /// one was spread. Only a constructor of a project class may take it: another target counts
    /// its written arguments.
    pub(super) fn arguments_expanding_tuples(
        &mut self,
        args: &oxc_allocator::Vec<'_, Argument<'_>>,
    ) -> Result<(Vec<h::Expr>, bool)> {
        let outer = std::mem::replace(&mut self.tuple_spread_expanded, false);
        let lowered = self.arguments_with_spreads(args, None);
        let expanded = std::mem::replace(&mut self.tuple_spread_expanded, outer);
        Ok((lowered?, expanded))
    }
    /// The arguments, with a spread one lowered to its array and noted in `spreads` by position
    /// (a placeholder stands in the list), for `call` to fold into a rest parameter's array; a
    /// callee that cannot take it refuses the call there.
    pub(super) fn arguments_with_spreads(
        &mut self,
        args: &oxc_allocator::Vec<'_, Argument<'_>>,
        skipped: Option<usize>,
    ) -> Result<Vec<h::Expr>> {
        let mut lowered = Vec::with_capacity(args.len());
        for (position, argument) in args.iter().enumerate() {
            if skipped == Some(position) {
                continue;
            }
            match argument {
                Argument::SpreadElement(spread) => match self.tuple_parts(spread)? {
                    Some(parts) => {
                        self.tuple_spread_expanded = true;
                        for part in parts {
                            match part {
                                TuplePart::Position(read) | TuplePart::Optional { read, .. } => {
                                    lowered.push(read);
                                }
                                TuplePart::Rest(array) => {
                                    self.spread_argument(array, spread.span, &mut lowered);
                                }
                            }
                        }
                    }
                    None => {
                        let array = self.expr(&spread.argument)?;
                        self.spread_argument(array, spread.span, &mut lowered);
                    }
                },
                other => lowered.push(self.expr(other.as_expression().ok_or_else(|| {
                    typeudon_hir::Unsupported::reject("unsupported argument".to_string())
                })?)?),
            }
        }
        Ok(lowered)
    }
    fn spread_argument(
        &mut self,
        array: h::Expr,
        span: oxc_span::Span,
        lowered: &mut Vec<h::Expr>,
    ) {
        self.spreads.push((lowered.len(), array));
        lowered.push(self.literal(h::Literal::Undefined, span));
    }
    pub(super) fn static_binding(
        &self,
        member: &StaticMemberExpression<'_>,
    ) -> Result<Option<h::BindingId>> {
        let references = &self.checked.references;
        // `C["x"]` is rewritten to a member whose name has the key literal's span.
        let Some(identity) = references
            .static_references
            .get(&typeudon_frontend_registration::site::Site::of_oxc(member))
            .or_else(|| {
                references.static_key_references.get(
                    &typeudon_frontend_registration::site::Site::of_oxc_span(member.property.span),
                )
            })
        else {
            return Ok(None);
        };
        typeudon_hir::ensure_supported!(
            !member.optional
                && matches!(
                    member.object,
                    Expression::Identifier(_)
                        | Expression::ThisExpression(_)
                        | Expression::Super(_)
                ),
            "static storage requires the class named directly as the receiver"
        );
        Ok(Some(
            self.modules
                .get(identity)
                .ok_or_else(|| anyhow::anyhow!("static declaration has no global storage"))?
                .id,
        ))
    }
    /// The catch binding named by an expression that is a catch variable under assertions.
    pub(super) fn caught_variable(&self, expression: &Expression<'_>) -> Option<h::CatchId> {
        let Expression::Identifier(name) = expression.get_inner_expression() else {
            return None;
        };
        self.checked
            .locals
            .catch_references
            .get(&typeudon_frontend_registration::site::Site::of_oxc_ident(
                name,
            ))
            .copied()
    }
    pub(super) fn member(
        &mut self,
        m: &StaticMemberExpression<'_>,
    ) -> Result<(h::FieldTarget, Option<Box<h::Expr>>)> {
        typeudon_hir::ensure_supported!(!m.optional, "optional member read unsupported");
        typeudon_hir::ensure_supported!(
            self.external_field(m).is_none(),
            "a field of a declared UdonSharp behaviour can be read, or assigned with `=`, and nothing else"
        );
        let p = m.property.span.start;
        typeudon_hir::ensure_supported!(
            !self
                .checked
                .arrays
                .external_array_members
                .contains(&Site::of_oxc(m)),
            "{}",
            h::ValueType::EXTERNAL_ARRAY_READ_ONLY
        );
        let Some(plain) = self
            .checked
            .plain_member(m, &self.generated.parameter_fields)
        else {
            typeudon_hir::bail_unsupported!(
                "the member `{}` has no run-time representation: only a field of a project class or record and the supported members of built-in types can be read",
                m.property.name
            )
        };
        let alias = |field: h::FieldId| self.field_aliases.get(&field).copied().unwrap_or(field);
        let own = |field| match self.current_shape {
            Some(shape) => h::FieldTarget::Object { shape, field },
            None => h::FieldTarget::Behavior(field),
        };
        let target = match plain {
            check::PlainMember::MapSize(kind) => h::FieldTarget::MapSize(kind),
            check::PlainMember::ArrayLength => h::FieldTarget::ArrayLength,
            check::PlainMember::StringLength => h::FieldTarget::StringLength,
            check::PlainMember::Builtin(member) => h::FieldTarget::Builtin(member),
            check::PlainMember::Native(member) => h::FieldTarget::Native(member),
            check::PlainMember::Field(t) => h::FieldTarget::Object {
                shape: t.shape,
                field: alias(h::FieldId(t.field)),
            },
            check::PlainMember::ThisField(t) => {
                let field = alias(h::FieldId(t.field));
                match self.current_shape {
                    Some(_) => h::FieldTarget::Object {
                        shape: t.shape,
                        field,
                    },
                    None => h::FieldTarget::Behavior(field),
                }
            }
            check::PlainMember::OwnerField(field) => h::FieldTarget::Behavior(field),
            check::PlainMember::DeclaredField(field) => own(alias(field)),
        };
        // Why only the message of a caught variable: `read_message_asserted` guards that read
        // with the Error test, so it has a value only where every throw is proved an Error.
        typeudon_hir::ensure_supported!(
            !self
                .checked
                .references
                .unnarrowed_error_reads
                .contains(&typeudon_frontend_registration::site::Site::of_oxc(m))
                || (target == h::FieldTarget::Builtin(h::BuiltinMember::ErrorMessage)
                    && self.caught_variable(&m.object).is_some()),
            "reading message of a caught value requires an `instanceof Error` check, not a type assertion: the value can be a non-Error"
        );
        let receiver = if let h::FieldTarget::Native(h::NativeMember::VectorConstant(kind, _)) =
            target
        {
            let host = match kind {
                h::NativeKind::Vector2 => crate::check::HostSymbol::Vector2,
                _ => crate::check::HostSymbol::Vector3,
            };
            typeudon_hir::ensure_supported!(
                matches!(&m.object, Expression::Identifier(id) if self.checked.references.host_references.get(&typeudon_frontend_registration::site::Site::of_oxc_ident(id)) == Some(&host)),
                "Vector constants require the imported name used directly"
            );
            None
        } else if matches!(
            target,
            h::FieldTarget::Native(h::NativeMember::MathfConstant(_))
        ) {
            typeudon_hir::ensure_supported!(
                matches!(&m.object, Expression::Identifier(id) if self.checked.references.host_references.get(&typeudon_frontend_registration::site::Site::of_oxc_ident(id)) == Some(&crate::check::HostSymbol::Mathf)),
                "Mathf constants require the imported name used directly"
            );
            None
        } else if let h::FieldTarget::Native(h::NativeMember::External(external)) = target
            && external.is_static
        {
            typeudon_hir::ensure_supported!(
                matches!(&m.object, Expression::Identifier(id) if matches!(
                    self.checked.references.host_references.get(&typeudon_frontend_registration::site::Site::of_oxc_ident(id)),
                    Some(crate::check::HostSymbol::External(_))
                )),
                "static Unity members require the class named directly, as imported from the Udon stubs"
            );
            None
        } else if let h::FieldTarget::Native(h::NativeMember::External(external)) = target
            && external.access == h::ExternalAccess::Owner
        {
            typeudon_hir::ensure_supported!(
                matches!(m.object, Expression::ThisExpression(_)),
                "behavior components require this"
            );
            None
        } else if matches!(target, h::FieldTarget::Behavior(_))
            || (matches!(target, h::FieldTarget::Object { .. })
                && matches!(m.object, Expression::ThisExpression(_)))
        {
            if matches!(target, h::FieldTarget::Behavior(_))
                && self
                    .checked
                    .nominal_behaviours
                    .current_held(Site::of_oxc_expr(&m.object))
            {
                Some(Box::new(self.expr(&m.object)?))
            } else {
                typeudon_hir::ensure_supported!(
                    matches!(m.object, Expression::ThisExpression(_)),
                    "behavior field requires this"
                );
                None
            }
        } else if let h::FieldTarget::Native(h::NativeMember::External(external)) = target
            && !external.is_static
            && crate::check::is_behaviour_handle(external.receiver)
        {
            Some(self.behaviour_handle(&m.object, m.span)?)
        } else {
            Some(Box::new(self.expr(&m.object)?))
        };
        let receiver = match (
            self.checked.view_facts.variant_reads.get(&SourceOffset(p)),
            receiver,
        ) {
            (Some((check::variants::Read::Field { shape, .. }, _)), Some(receiver)) => {
                let id = h::ExprId(self.next_expr);
                self.next_expr += 1;
                Some(Box::new(h::Expr {
                    id,
                    origin: Self::origin(m.span),
                    kind: h::ExprKind::ViewDowncast {
                        value: receiver,
                        shape: *shape,
                    },
                }))
            }
            (_, receiver) => receiver,
        };
        Ok((target, receiver))
    }
    /// `this` as the receiver of a behaviour member: the program's own handle, which the VM binds.
    pub(super) fn behaviour_handle(
        &mut self,
        object: &Expression<'_>,
        span: oxc_span::Span,
    ) -> Result<Box<h::Expr>> {
        // Another behaviour is a handle the Inspector assigned: the member runs on that value.
        if !matches!(object, Expression::ThisExpression(_)) {
            return Ok(Box::new(self.expr(object)?));
        }
        Ok(Box::new(self.own_handle(Self::origin(span))))
    }
    /// The program's own behaviour handle, which Udon binds to the component that owns it.
    pub(super) fn own_handle(&mut self, origin: h::Origin) -> h::Expr {
        let id = h::ExprId(self.next_expr);
        self.next_expr += 1;
        h::Expr {
            id,
            origin,
            kind: h::ExprKind::Get {
                target: h::FieldTarget::Native(h::NativeMember::External(
                    crate::check::behaviour_owner(),
                )),
                receiver: None,
            },
        }
    }
    /// Resolve the destination of an identifier write before any spelling-based local lookup.
    fn identifier_place(&self, name: &IdentifierReference<'_>) -> Result<h::Place> {
        let position = typeudon_frontend_registration::site::Site::of_oxc_ident(name);
        // The supported plain assignment is lowered through the catch packet, not a place.
        // Other writes must still never alias an outer place with the same spelling.
        typeudon_hir::ensure_supported!(
            !self.checked.locals.catch_references.contains_key(&position),
            "assignment to a catch binding is not supported"
        );
        if let Some(id) = self.checked.references.module_references.get(
            &typeudon_frontend_registration::site::Site::of_oxc_ident(name),
        ) {
            Ok(h::Place::Module(self.modules[id].id))
        } else {
            Ok(h::Place::Local(self.lookup(name.name.as_str())?.id))
        }
    }

    /// Resolves the same actual native place, retaining a checked receiver-store target only
    /// where this construction emits it. Other places provide no operation receipt.
    pub(super) fn place_with_receiver_operation(
        &mut self,
        p: &AssignmentTarget<'_>,
        expected: Option<crate::tsnormalize::NormalizedReceiverInitialization>,
        receiver_operation: &mut Option<crate::tsnormalize::NormalizedReceiverInitialization>,
    ) -> Result<h::Place> {
        match p {
            AssignmentTarget::AssignmentTargetIdentifier(v) => self.identifier_place(v),
            AssignmentTarget::StaticMemberExpression(v) => {
                if let Some(identity) = self.static_binding(v)? {
                    Ok(h::Place::Module(identity))
                } else {
                    let (target, receiver) = self.member(v)?;
                    if let Some(operation) = expected {
                        typeudon_hir::ensure_supported!(
                            operation.operation == h::ReceiverInitializationOperation::MessageStore
                                && target
                                    == h::FieldTarget::Builtin(h::BuiltinMember::ErrorField(
                                        h::ERROR_MESSAGE_FIELD,
                                        h::ScalarKind::String,
                                    ))
                                && receiver
                                    .as_deref()
                                    .is_some_and(|value| self.is_initializing_receiver(value))
                                && self
                                    .active_receiver_initializer
                                    .is_some_and(|(owner, _)| owner == operation.owner)
                                && receiver_operation.replace(operation).is_none(),
                            "the checked super message requires its actual field and receiver"
                        );
                    }
                    Ok(h::Place::Field { target, receiver })
                }
            }
            AssignmentTarget::ComputedMemberExpression(v) => self.computed_place(v),
            AssignmentTarget::ObjectAssignmentTarget(_) => {
                typeudon_hir::bail_unsupported!(
                    "destructuring assignment to an object pattern is unsupported"
                )
            }
            AssignmentTarget::TSAsExpression(_)
            | AssignmentTarget::TSSatisfiesExpression(_)
            | AssignmentTarget::TSNonNullExpression(_)
            | AssignmentTarget::TSTypeAssertion(_) => {
                typeudon_hir::bail_unsupported!(
                    "a type assertion, `satisfies` or `!` on an assignment target is unsupported"
                )
            }
            AssignmentTarget::ArrayAssignmentTarget(_) => typeudon_hir::bail_unsupported!(
                "an array-pattern assignment is supported only as the statement `[a, b] = [x, y];`"
            ),
            _ => typeudon_hir::bail_unsupported!(
                "internal: an assignment target of this form (a private field) reached `place`, which takes identifiers, member accesses and the forms refused above"
            ),
        }
    }
    /// The field a `target[index]` names when `target` is a tuple of different element types: the
    /// checker recorded it by the index literal, or `target` is a local record (the root a
    /// destructuring pattern creates after checking, which has no checker fact of its own) with a
    /// field of that index.
    pub(super) fn tuple_position(
        &self,
        v: &ComputedMemberExpression<'_>,
    ) -> Option<h::FieldTarget> {
        if let Some(target) = self
            .checked
            .object_facts
            .object_field_references
            .get(&InstancePosition::from_oxc(v.expression.span().start))
        {
            let field = h::FieldId(target.field);
            return Some(h::FieldTarget::Object {
                shape: target.shape,
                field: self.field_aliases.get(&field).copied().unwrap_or(field),
            });
        }
        let Expression::Identifier(root) = &v.object else {
            return None;
        };
        let Expression::NumericLiteral(index) = &v.expression else {
            return None;
        };
        let binding = self.lookup(root.name.as_str()).ok()?;
        let Some(h::PayloadKind::Object(shape)) = binding.declared.payload else {
            return None;
        };
        if binding.declared.nullable() {
            return None;
        }
        let name = h::constant::number_text(index.value);
        let field = self
            .checked
            .object_facts
            .record_shapes
            .get(&shape)?
            .fields
            .iter()
            .find(|field| field.name == name)?;
        Some(h::FieldTarget::Object {
            shape,
            field: h::FieldId(field.identity),
        })
    }
    /// The actual key source after an ordered selected-place snapshot.
    pub(super) fn union_key_site(
        &self,
        v: &ComputedMemberExpression<'_>,
    ) -> Site<typeudon_frontend_registration::site::Expr> {
        self.generated.ordered_place_key_site(v)
    }

    /// The shared checker answer to which fields a finite key can select.
    pub(super) fn union_key_targets(
        &self,
        v: &ComputedMemberExpression<'_>,
        usage: UnionKeyUse,
    ) -> Result<Option<&[(h::Literal, crate::check::ObjectFieldTarget)]>> {
        self.checked
            .object_facts
            .union_key_reads
            .get(&self.union_key_site(v))
            .map(|fields| fields.targets(usage))
            .transpose()
    }

    /// `record[key]` for a `key` of a finite set of literals, as the field the key's value
    /// names: `key === "a" ? record.a : key === "b" ? record.b : record.c`, the last arm needing
    /// no test because the union lists every value. Why only a receiver and key that are plain
    /// reads: the chain reads each of them once per test, which equals one read only when the
    /// read has no effect.
    pub(super) fn union_key_read(
        &mut self,
        v: &ComputedMemberExpression<'_>,
    ) -> Result<Option<h::ExprKind>> {
        let Some(targets) = self
            .union_key_targets(v, UnionKeyUse::Read)?
            .map(|targets| targets.to_vec())
        else {
            return Ok(None);
        };
        let span = v.span;
        let held = self.record_key_locals.get(&self.union_key_site(v)).cloned();
        typeudon_hir::ensure_supported!(
            held.is_some()
                || crate::tsnormalize::repeatable_read(&v.object, self.checked, self.generated)
                    && crate::tsnormalize::repeatable_read(
                        &v.expression,
                        self.checked,
                        self.generated
                    ),
            "a record read by a key that is not a name, a field or an element read is unsupported where the statement cannot evaluate it first: bind the key to a local"
        );
        let read = |this: &mut Self, target: crate::check::ObjectFieldTarget| -> Result<h::Expr> {
            let receiver = match &held {
                Some((receiver, _)) => this.read(receiver, span),
                None => this.expr(&v.object)?,
            };
            Ok(this.synthetic(
                h::ExprKind::Get {
                    target: h::FieldTarget::Object {
                        shape: target.shape,
                        field: h::FieldId(target.field),
                    },
                    receiver: Some(Box::new(receiver)),
                },
                span,
            ))
        };
        let chain = self.by_key(
            &targets,
            span,
            |this| match &held {
                Some((_, key)) => Ok(this.read(key, span)),
                None => this.expr(&v.expression),
            },
            read,
            Self::conditional,
        )?;
        Ok(chain.map(|chain| chain.kind))
    }
    /// The arm of the target the key names among `targets`: the one place a key is
    /// turned into arms. The last needs no test.
    pub(super) fn by_key<T, Target: Copy>(
        &mut self,
        targets: &[(h::Literal, Target)],
        span: oxc_span::Span,
        mut key: impl FnMut(&mut Self) -> Result<h::Expr>,
        mut arm: impl FnMut(&mut Self, Target) -> Result<T>,
        join: impl Fn(&mut Self, h::Expr, T, T, oxc_span::Span) -> T,
    ) -> Result<Option<T>> {
        let mut targets = targets.to_vec();
        // Why a single name is tested all the same: the key has to be read for
        // `analysis::stale_narrowings` to see a narrowing it rests on.
        if let [only] = targets.as_slice() {
            targets.push(only.clone());
        }
        let Some(((_, last), rest)) = targets.split_last() else {
            return Ok(None);
        };
        let mut chain = arm(self, *last)?;
        for (name, target) in rest.iter().rev() {
            let key = key(self)?;
            let literal = self.literal(name.clone(), span);
            let test = self.synthetic(
                h::ExprKind::Binary {
                    operator: h::BinaryOperator::StrictEquality,
                    left: Box::new(key),
                    right: Box::new(literal),
                },
                span,
            );
            let yes = arm(self, *target)?;
            chain = join(self, test, yes, chain, span);
        }
        Ok(Some(chain))
    }
    pub(super) fn branch_by_key(
        &mut self,
        test: h::Expr,
        yes: h::Stmt,
        no: h::Stmt,
        span: oxc_span::Span,
    ) -> h::Stmt {
        self.synthetic_statement(
            h::StmtKind::If {
                test,
                yes: Box::new(yes),
                no: Some(Box::new(no)),
            },
            span,
        )
    }

    pub(super) fn conditional(
        &mut self,
        test: h::Expr,
        yes: h::Expr,
        no: h::Expr,
        span: oxc_span::Span,
    ) -> h::Expr {
        self.arm_reads.insert(span);
        self.synthetic(
            h::ExprKind::Conditional {
                test: Box::new(test),
                yes: Box::new(yes),
                no: Box::new(no),
            },
            span,
        )
    }
    /// A generic method call split into one instance per key, as a chain of tests on the key
    /// whose arms are the call of each instance with the fields the key names. Each arm lowers the
    /// call as written, with its callee moved to the instance and its reads by the key to the
    /// field; only one arm runs, so each operand is still evaluated once.
    pub(super) fn correlated_key_call(
        &mut self,
        call: &CallExpression<'_>,
        chain: bool,
    ) -> Result<Option<h::ExprKind>> {
        let Expression::StaticMemberExpression(member) = &call.callee else {
            return Ok(None);
        };
        let member = SourceOffset(member.property.span.start);
        if self
            .split_arm
            .as_ref()
            .is_some_and(|arm| arm.member == member)
        {
            return Ok(None);
        }
        let Some(split) = self
            .checked
            .project_calls
            .correlated_calls
            .get(&member)
            .cloned()
        else {
            return Ok(None);
        };
        let span = call.span;
        let argument =
            |position: usize| call.arguments.get(position).and_then(|a| a.as_expression());
        let Some(key) = argument(split.key) else {
            return Ok(None);
        };
        let numeric = split.numeric;
        let reads: Vec<u32> = split
            .reads
            .iter()
            .filter_map(|&read| match argument(read) {
                Some(Expression::ComputedMemberExpression(read)) => {
                    Some(self.union_key_site(read).start())
                }
                _ => None,
            })
            .collect();
        typeudon_hir::ensure_supported!(
            reads.len() == split.reads.len(),
            "a generic method argument that depends on the key must be a read by that key"
        );
        let mut arms = Vec::with_capacity(split.arms.len());
        for (name, instance) in split.arms {
            let outer = self.split_arm.replace(super::SplitArm {
                member,
                reads: reads.clone(),
                key: name.clone(),
            });
            let mut receiver_operation = None;
            let lowered = self.call(call, chain, &mut receiver_operation);
            self.split_arm = outer;
            let mut lowered = lowered?;
            typeudon_hir::ensure_supported!(
                receiver_operation.is_none(),
                "a receiver initialization cannot be split into generic key arms"
            );
            let h::ExprKind::Call {
                target: h::CallTarget::Project { function, .. },
                ..
            } = &mut lowered
            else {
                typeudon_hir::bail_unsupported!(
                    "a generic method called with a read by its key must be a method of this program"
                );
            };
            let instance = h::FunctionId(typeudon_frontend_registration::site::shift_offset(
                typeudon_frontend_registration::site::text_offset(function.0),
                instance,
            ));
            *function = self.overrides.get(&instance).copied().unwrap_or(instance);
            arms.push((name, self.synthetic(lowered, span)));
        }
        let Some((_, mut result)) = arms.pop() else {
            return Ok(None);
        };
        while let Some((name, arm)) = arms.pop() {
            let tested = self.expr(key)?;
            let literal = if numeric {
                let number = name
                    .parse::<f64>()
                    .map_err(|_| anyhow::anyhow!("a numeric correlated key is not a number"))?;
                self.literal(h::Literal::Number(number), span)
            } else {
                self.literal(h::Literal::String(name), span)
            };
            let test = self.synthetic(
                h::ExprKind::Binary {
                    operator: h::BinaryOperator::StrictEquality,
                    left: Box::new(tested),
                    right: Box::new(literal),
                },
                span,
            );
            result = self.synthetic(
                h::ExprKind::Conditional {
                    test: Box::new(test),
                    yes: Box::new(arm),
                    no: Box::new(result),
                },
                span,
            );
        }
        Ok(Some(result.kind))
    }
    /// A split call whose value is discarded, as a chain of `if` statements: its arms may return
    /// nothing, which no conditional expression holds.
    pub(super) fn split_call_statement(
        &mut self,
        expression: &Expression<'_>,
    ) -> Result<Option<h::StmtKind>> {
        let Expression::CallExpression(call) = expression else {
            return Ok(None);
        };
        let Some(split) = self.correlated_key_call(call, false)? else {
            return Ok(None);
        };
        let split = self.synthetic(split, call.span);
        Ok(Some(self.split_branches(split, call.span).kind))
    }
    fn split_branches(&mut self, expression: h::Expr, span: oxc_span::Span) -> h::Stmt {
        match expression.kind {
            h::ExprKind::Conditional { test, yes, no } => {
                let yes = self.split_branches(*yes, span);
                let no = self.split_branches(*no, span);
                self.branch_by_key(*test, yes, no, span)
            }
            kind => {
                let call = self.synthetic(kind, span);
                self.synthetic_statement(h::StmtKind::Eval(call), span)
            }
        }
    }
    /// `record[key]` as an argument of the arm of a split call, where `key` has the arm's value.
    pub(super) fn split_arm_read(
        &mut self,
        v: &ComputedMemberExpression<'_>,
    ) -> Result<Option<h::ExprKind>> {
        let start = self.union_key_site(v).start();
        let Some(name) = self
            .split_arm
            .as_ref()
            .filter(|arm| arm.reads.contains(&start))
            .map(|arm| arm.key.clone())
        else {
            return Ok(None);
        };
        let target = self
            .union_key_targets(v, UnionKeyUse::Read)?
            .and_then(|targets| {
                targets.iter().find(|(field, _)| match field {
                    h::Literal::String(text) => *text == name,
                    h::Literal::Number(value) => {
                        name.parse::<f64>().is_ok_and(|number| number == *value)
                    }
                    _ => false,
                })
            })
            .map(|(_, target)| *target);
        let Some(target) = target else {
            typeudon_hir::bail_unsupported!(
                "a generic method called with a record read by the same key needs the record's declared field for that key"
            );
        };
        let receiver = self.expr(&v.object)?;
        Ok(Some(h::ExprKind::Get {
            target: h::FieldTarget::Object {
                shape: target.shape,
                field: h::FieldId(target.field),
            },
            receiver: Some(Box::new(receiver)),
        }))
    }
    /// Whether `record[key]` is a read by a key of a union of literals that the chain cannot
    /// lower in place: its receiver or key may have an effect, so each is evaluated once into a
    /// local before the statement.
    pub(super) fn needs_held_key(
        &self,
        v: &ComputedMemberExpression<'_>,
        usage: UnionKeyUse,
    ) -> bool {
        self.checked
            .object_facts
            .union_key_reads
            .get(&self.union_key_site(v))
            .is_some_and(|fields| fields.supports(usage))
            && !(crate::tsnormalize::repeatable_read(&v.object, self.checked, self.generated)
                && crate::tsnormalize::repeatable_read(&v.expression, self.checked, self.generated))
    }
    /// The receiver and the key of `record[key]` in locals, in the order the source evaluates
    /// them, for `union_key_read` to test and read.
    pub(super) fn hold_record_key(
        &mut self,
        v: &ComputedMemberExpression<'_>,
        usage: UnionKeyUse,
    ) -> Result<super::callbacks::CallbackLoop> {
        let site = self.union_key_site(v);
        let fields = &self.checked.object_facts.union_key_reads[&site];
        let shape = fields.targets(usage)?[0].1.shape;
        let key_kind = fields.key_kind();
        let span = v.span;
        let receiver = self.binding("#record_receiver", h::ValueType::object(shape), false);
        let key = self.binding("#record_key", h::ValueType::plain(key_kind), false);
        let receiver_value = self.expr(&v.object)?;
        let key_value = self.expr(&v.expression)?;
        let statements = vec![
            self.declare(&receiver, receiver_value, span),
            self.declare(&key, key_value, span),
        ];
        self.record_key_locals
            .insert(site, (receiver.clone(), key.clone()));
        Ok(super::callbacks::CallbackLoop {
            bindings: vec![receiver, key],
            statements,
            result: None,
        })
    }
    /// `record[key] = value;` for a `key` of a union of string literals, as the receiver, the key
    /// and the value held in locals, in the order the source evaluates them, and then one
    /// assignment to the field the key's value names. Why locals: the value would otherwise be
    /// lowered once per field, and the key tested once per field.
    pub(super) fn union_key_write(
        &mut self,
        expression: &Expression<'_>,
    ) -> Result<Option<h::StmtKind>> {
        let Expression::AssignmentExpression(assignment) = expression else {
            return Ok(None);
        };
        // A compound assignment is lowered with its arms (`key_arms`), which reads the target.
        let AssignmentTarget::ComputedMemberExpression(v) = &assignment.left else {
            return Ok(None);
        };
        if assignment.operator != oxc_syntax::operator::AssignmentOperator::Assign {
            return Ok(None);
        }
        let Some(fields) = self
            .checked
            .object_facts
            .union_key_reads
            .get(&self.union_key_site(v))
        else {
            return Ok(None);
        };
        let key_kind = fields.key_kind();
        let targets = fields.targets(UnionKeyUse::PresentOnly)?.to_vec();
        let span = assignment.span;
        let shape = targets[0].1.shape;
        let field_type = |this: &Self, field: u32| {
            this.checked.object_facts.record_shapes[&shape]
                .fields
                .iter()
                .find(|candidate| candidate.identity == field)
                .map(|candidate| candidate.ty)
        };
        let Some(value_type) = field_type(self, targets[0].1.field) else {
            return Ok(None);
        };
        // Why one type for the value: the record's fields of one `Record<K, V>` share `V`.
        typeudon_hir::ensure_supported!(
            targets
                .iter()
                .all(|(_, target)| field_type(self, target.field) == Some(value_type)),
            "a write to a record by a key of a union of literals needs fields of one type"
        );
        let receiver = self.binding("#record_receiver", h::ValueType::object(shape), false);
        let key = self.binding("#record_key", h::ValueType::plain(key_kind), false);
        let value = self.binding("#record_value", value_type, false);
        let receiver_value = self.expr(&v.object)?;
        let key_value = self.expr(&v.expression)?;
        let value_value = self.assigned_operand(&assignment.right, assignment.operator)?;
        let mut statements = vec![
            self.declare(&receiver, receiver_value, span),
            self.declare(&key, key_value, span),
            self.declare(&value, value_value, span),
        ];
        let store = |this: &mut Self, target: crate::check::ObjectFieldTarget| -> h::Stmt {
            let receiver = this.read(&receiver, span);
            let value = this.read(&value, span);
            let assign = this.synthetic(
                h::ExprKind::Assign {
                    operator: h::AssignmentOperator::Assign,
                    target: h::Place::Field {
                        target: h::FieldTarget::Object {
                            shape: target.shape,
                            field: h::FieldId(target.field),
                        },
                        receiver: Some(Box::new(receiver)),
                    },
                    value: Box::new(value),
                },
                span,
            );
            this.synthetic_statement(h::StmtKind::Eval(assign), span)
        };
        let Some(chain) = self.by_key(
            &targets,
            span,
            |this| Ok(this.read(&key, span)),
            |this, target| Ok(store(this, target)),
            Self::branch_by_key,
        )?
        else {
            return Ok(None);
        };
        statements.push(chain);
        Ok(Some(h::StmtKind::Block(h::Block {
            bindings: vec![receiver, key, value],
            statements,
        })))
    }
    /// `target[index]`: the field of a tuple of different element types when the index names a
    /// position of it, otherwise an element of an array.
    fn computed_place(&mut self, v: &ComputedMemberExpression<'_>) -> Result<h::Place> {
        typeudon_hir::ensure_supported!(
            self.union_key_targets(v, UnionKeyUse::PresentOnly)?
                .is_none(),
            "a record is written by a key of a union of literals only by the statement `record[key] = value;`"
        );
        typeudon_hir::ensure_supported!(
            !self.checked.arrays.list_indexes.contains_key(
                &typeudon_frontend_registration::site::Site::of_oxc_span(v.span)
            ),
            "a UdonList element is written only by `list[i] = value;` as a statement; use set() for other forms"
        );
        if let Some(target) = self.tuple_position(v) {
            return Ok(h::Place::Field {
                target,
                receiver: Some(Box::new(self.expr(&v.object)?)),
            });
        }
        Ok(h::Place::Index {
            array: Box::new(self.expr(&v.object)?),
            index: Box::new(self.expr(&v.expression)?),
        })
    }
    pub(super) fn simple_place(&mut self, p: &SimpleAssignmentTarget<'_>) -> Result<h::Place> {
        match p {
            SimpleAssignmentTarget::AssignmentTargetIdentifier(v) => self.identifier_place(v),
            SimpleAssignmentTarget::StaticMemberExpression(v) => {
                if let Some(identity) = self.static_binding(v)? {
                    Ok(h::Place::Module(identity))
                } else {
                    let (target, receiver) = self.member(v)?;
                    let place = h::Place::Field { target, receiver };
                    Ok(place)
                }
            }
            SimpleAssignmentTarget::ComputedMemberExpression(v) => self.computed_place(v),
            SimpleAssignmentTarget::TSAsExpression(_)
            | SimpleAssignmentTarget::TSSatisfiesExpression(_)
            | SimpleAssignmentTarget::TSNonNullExpression(_)
            | SimpleAssignmentTarget::TSTypeAssertion(_) => typeudon_hir::bail_unsupported!(
                "a type assertion, `satisfies` or `!` on an update target is unsupported"
            ),
            _ => typeudon_hir::bail_unsupported!(
                "internal: an update target of this form (a private field) reached `simple_place`, which takes identifiers, member accesses and the forms refused above"
            ),
        }
    }
}

impl Builder<'_> {
    /// Whether `expression` is `[t1, t2, ...] = [e1, e2, ...]`: an array pattern assigned from an
    /// array literal.
    pub(super) fn is_pattern_assignment(&self, expression: &Expression<'_>) -> bool {
        matches!(
            expression,
            Expression::AssignmentExpression(assign)
                if assign.operator == AssignmentOperator::Assign
                    && matches!(assign.left, AssignmentTarget::ArrayAssignmentTarget(_))
        )
    }
    /// `[t1, t2] = [e1, e2];` as a statement: every right-hand element is evaluated into a
    /// temporary, left to right, and then the targets are assigned from them, left to right. Why
    /// temporaries: `[a, b] = [b, a]` reads the old `a` after `a` is assigned otherwise. Why only a
    /// statement: the value of the assignment is the right-hand array, which is not built.
    pub(super) fn pattern_assignment(
        &mut self,
        expression: &Expression<'_>,
        span: oxc_span::Span,
    ) -> Result<h::StmtKind> {
        let Expression::AssignmentExpression(assign) = expression else {
            unreachable!()
        };
        let AssignmentTarget::ArrayAssignmentTarget(pattern) = &assign.left else {
            unreachable!()
        };
        let mut right = &assign.right;
        while let Expression::ParenthesizedExpression(inner) = right {
            right = &inner.expression;
        }
        let Expression::ArrayExpression(values) = right else {
            return self.pattern_assignment_from_array(pattern, &assign.right, span);
        };
        typeudon_hir::ensure_supported!(
            pattern.rest.is_none()
                && pattern.elements.len() == values.elements.len()
                && !pattern.elements.is_empty(),
            "an array pattern is assigned from an array literal of the same length, without a rest"
        );
        let mut bindings = Vec::new();
        let mut statements = Vec::new();
        let mut places = Vec::new();
        for (index, (target, value)) in pattern.elements.iter().zip(&values.elements).enumerate() {
            let Some(target) = target
                .as_ref()
                .and_then(|target| target.as_assignment_target())
            else {
                typeudon_hir::bail_unsupported!(
                    "an array pattern assignment names every target, without a default"
                );
            };
            let Some(simple) = target.as_simple_assignment_target() else {
                typeudon_hir::bail_unsupported!("an array pattern assignment names plain targets");
            };
            let value = match value {
                ArrayExpressionElement::SpreadElement(_) | ArrayExpressionElement::Elision(_) => {
                    typeudon_hir::bail_unsupported!(
                        "an array pattern is assigned from an array literal of plain elements"
                    )
                }
                other => other.as_expression().ok_or_else(|| {
                    typeudon_hir::Unsupported::reject("unsupported element".to_string())
                })?,
            };
            let ty = *self
                .checked
                .locals
                .expression_types
                .get(&typeudon_frontend_registration::site::Site::<
                    typeudon_frontend_registration::site::Expr,
                >::of_oxc_span(value.span()))
                .ok_or_else(|| {
                    typeudon_hir::Unsupported::reject(
                        "an array pattern assignment moves values of a supported type",
                    )
                })?;
            let temporary = self.binding(&format!("swap {index}#"), ty, false);
            let initializer = self.expr(value)?;
            statements.push(self.declare(&temporary, initializer, span));
            let target = self.pattern_target(simple)?;
            places.push((target, temporary.clone()));
            bindings.push(temporary);
        }
        for (target, temporary) in places {
            let read = self.synthetic(h::ExprKind::Local(temporary.id), span);
            let assign = match target {
                PatternTarget::Place {
                    place,
                    span: target_span,
                } => {
                    let store = self.synthetic(
                        h::ExprKind::Assign {
                            operator: h::AssignmentOperator::Assign,
                            target: place,
                            value: Box::new(read),
                        },
                        target_span,
                    );
                    self.note_store_at(target_span, &store);
                    store
                }
                PatternTarget::ViewSetter {
                    function,
                    receiver,
                    span: target_span,
                } => {
                    let call = Self::helper_call(function, vec![receiver, read]);
                    let store = self.synthetic(call, target_span);
                    self.note_store_at(target_span, &store);
                    store
                }
            };
            statements.push(self.synthetic_statement(h::StmtKind::Eval(assign), span));
        }
        Ok(h::StmtKind::Block(h::Block {
            bindings,
            statements,
        }))
    }

    /// The target of an element of an array pattern: a field of a view is written through the
    /// view's setter, any other target is a place.
    fn pattern_target(&mut self, target: &SimpleAssignmentTarget<'_>) -> Result<PatternTarget> {
        if let SimpleAssignmentTarget::StaticMemberExpression(member) = target {
            match self.checked.write_reach(member) {
                WriteReach::View { view, member: id } => {
                    let function = self.view_helper(view, id, Some(member))?;
                    let receiver = self.projected_receiver(&member.object)?;
                    return Ok(PatternTarget::ViewSetter {
                        function,
                        receiver,
                        span: member.span,
                    });
                }
                // `place` names none of these and refuses them.
                WriteReach::Arms(_) | WriteReach::Setter { .. } | WriteReach::Place => {}
            }
        }
        Ok(PatternTarget::Place {
            place: self.simple_place(target)?,
            span: oxc_span::GetSpan::span(target),
        })
    }

    /// `[t1, , t3] = array;` as a statement: the array is evaluated once into a temporary, then
    /// each target is assigned in order. Quiet targets can read independent positions; a target
    /// that runs code must consume the same live iterator step as a held array iterator, including
    /// elisions and permanent exhaustion. Why a literal is not routed here: its
    /// elements must be evaluated before any target is assigned, which `pattern_assignment` does.
    fn pattern_assignment_from_array(
        &mut self,
        pattern: &ArrayAssignmentTarget<'_>,
        source: &Expression<'_>,
        span: oxc_span::Span,
    ) -> Result<h::StmtKind> {
        typeudon_hir::ensure_supported!(
            pattern.rest.is_none() && !pattern.elements.is_empty(),
            "an array pattern assigned from an array value has no rest"
        );
        let ty = *self
            .checked
            .locals
            .expression_types
            .get(&typeudon_frontend_registration::site::Site::<
                typeudon_frontend_registration::site::Expr,
            >::of_oxc_span(source.span()))
            .ok_or_else(|| {
                typeudon_hir::Unsupported::reject(
                    "an array pattern assignment reads an array of a supported type",
                )
            })?;
        typeudon_hir::ensure_supported!(
            matches!(ty.payload, Some(h::PayloadKind::Array(_))) && !ty.undefined && !ty.null,
            "an array pattern assignment reads a present array"
        );
        let root = self.binding("destructure#", ty, false);
        let initializer = self.expr(source)?;
        let mut statements = vec![self.declare(&root, initializer, span)];
        let mut places = Vec::with_capacity(pattern.elements.len());
        let mut all_quiet = true;
        for target in &pattern.elements {
            let Some(target) = target else {
                places.push(None);
                continue;
            };
            let Some(simple) = target
                .as_assignment_target()
                .and_then(|target| target.as_simple_assignment_target())
            else {
                typeudon_hir::bail_unsupported!("an array pattern assignment names plain targets");
            };
            // Independent reads are safe only on the existing quiet path. Once an effectful
            // target can change the array, exhaustion must be sticky even across an elision.
            let lowered = self.pattern_target(simple)?;
            let quiet = match &lowered {
                PatternTarget::Place { place, .. } => h::actions::writes_storage_through(
                    place,
                    &self.path_views(&|view| self.listed_late(view)),
                ),
                // The helper runs a setter unless every class holds the property in a field.
                PatternTarget::ViewSetter {
                    function, receiver, ..
                } => h::actions::helper_writes_storage(
                    *function,
                    receiver,
                    &self.path_views(&|view| self.listed_late(view)),
                ),
            };
            all_quiet &= quiet;
            places.push(Some(lowered));
        }
        let cursor = if all_quiet {
            None
        } else {
            let position = self.binding(
                "destructurePosition#",
                h::ValueType::plain(h::ScalarKind::Number),
                true,
            );
            let zero = self.literal(h::Literal::Number(0.0), span);
            statements.push(self.declare(&position, zero, span));
            Some(position)
        };
        for (index, target) in places.into_iter().enumerate() {
            let Some(target) = target else {
                if let Some(position) = &cursor {
                    let step = self.iterator_discard_step(&root, position, true, span);
                    statements.push(self.synthetic_statement(h::StmtKind::Eval(step), span));
                }
                continue;
            };
            // The ordinary assignment evaluates its place before this value, and a view helper
            // evaluates its receiver argument before the step argument.
            let read = if let Some(position) = &cursor {
                self.iterator_value_step(
                    (&root, position),
                    false,
                    super::set_iterators::IteratorRead::BoundaryChecked,
                    true,
                    None,
                    span,
                )?
            } else {
                let position = self.literal(h::Literal::Number(index as f64), span);
                super::element_read::ElementSource::boundary_checked(&root).at(self, position, span)
            };
            let assign = match target {
                PatternTarget::Place {
                    place,
                    span: target_span,
                } => {
                    let store = self.synthetic(
                        h::ExprKind::Assign {
                            operator: h::AssignmentOperator::Assign,
                            target: place,
                            value: Box::new(read),
                        },
                        target_span,
                    );
                    self.note_store_at(target_span, &store);
                    store
                }
                PatternTarget::ViewSetter {
                    function,
                    receiver,
                    span: target_span,
                } => {
                    let call = Self::helper_call(function, vec![receiver, read]);
                    let store = self.synthetic(call, target_span);
                    self.note_store_at(target_span, &store);
                    store
                }
            };
            statements.push(self.synthetic_statement(h::StmtKind::Eval(assign), span));
        }
        let mut bindings = vec![root];
        bindings.extend(cursor);
        Ok(h::StmtKind::Block(h::Block {
            bindings,
            statements,
        }))
    }
}

/// Where an element of an array pattern assignment is written.
enum PatternTarget {
    Place {
        place: h::Place,
        span: oxc_span::Span,
    },
    ViewSetter {
        function: h::FunctionId,
        receiver: h::Expr,
        span: oxc_span::Span,
    },
}
