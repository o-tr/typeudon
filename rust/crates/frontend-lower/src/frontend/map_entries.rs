//! `for (const [key, value] of map) body` as a loop over the keys of the map, with the value of
//! each key read at the start of the iteration. The loop over the keys walks the key list live, so the
//! key is always present when it is reached and the value read there is the entry the iteration is on.
use super::callback_body;
use super::*;

impl Builder<'_> {
    /// The iterated map expression, when it names a binding that cannot be assigned. Any other
    /// expression is evaluated once before the loop (see `entry_loop`): the entries are read from
    /// the map again in every iteration, so a body that replaced the variable would make them
    /// come from another map than the keys do.
    fn fixed_map<'e, 'a>(&self, expression: &'e Expression<'a>) -> Option<&'e Expression<'a>> {
        match expression.without_parentheses() {
            Expression::Identifier(name) => (self.declared_constant(name) == Some(true))
                .then(|| expression.without_parentheses()),
            _ => None,
        }
    }
}

impl Builder<'_> {
    pub(super) fn is_map_entries_loop(&self, statement: &ForOfStatement<'_>) -> bool {
        self.checked.host_calls.map_entry_loops.contains_key(
            &typeudon_frontend_registration::site::Site::of_oxc_expr(&statement.right),
        )
    }

    pub(super) fn entry_receiver<'e, 'a>(
        &self,
        expression: &'e Expression<'a>,
        is_set: bool,
    ) -> Result<&'e Expression<'a>> {
        let entries_call = self.checked.host_calls.map_entries_call_loops.contains(
            &typeudon_frontend_registration::site::Site::of_oxc_expr(expression),
        );
        Ok(if is_set || entries_call {
            let Expression::CallExpression(call) = expression else {
                bail!("a registered Set entries loop is a call");
            };
            typeudon_hir::ensure_supported!(
                !call.optional && call.type_arguments.is_none() && call.arguments.is_empty(),
                "Set.entries requires an immediate ordinary call"
            );
            let Expression::StaticMemberExpression(member) = &call.callee else {
                bail!("a registered Set entries call has a property receiver");
            };
            typeudon_hir::ensure_supported!(!member.optional, "optional Set.entries unsupported");
            &member.object
        } else {
            expression
        })
    }

    pub(super) fn map_entries_loop(
        &mut self,
        statement: &ForOfStatement<'_>,
    ) -> Result<h::StmtKind> {
        let (kind, is_set) = *self
            .checked
            .host_calls
            .map_entry_loops
            .get(&typeudon_frontend_registration::site::Site::of_oxc_expr(
                &statement.right,
            ))
            .ok_or_else(|| anyhow::anyhow!("a Map or Set entry loop is registered"))?;
        let map = self.entry_receiver(&statement.right, is_set)?;
        let ForStatementLeft::VariableDeclaration(declaration) = &statement.left else {
            anyhow::bail!(
                "for-of requires a declaration before `of`: write `for (const item of items)` and assign the item inside the loop"
            )
        };
        anyhow::ensure!(
            declaration.declarations.len() == 1 && declaration.declarations[0].init.is_none(),
            "for-of requires one binding"
        );
        let span = statement.span;
        let mutable = declaration.kind != VariableDeclarationKind::Const;
        let pattern = match &declaration.declarations[0].id {
            BindingPattern::ArrayPattern(pattern) => pattern,
            BindingPattern::BindingIdentifier(name) => {
                return self.entry_record_loop(
                    (kind, is_set),
                    map,
                    name,
                    mutable,
                    span,
                    &statement.body,
                );
            }
            _ => bail!("a Map entry loop has an array pattern"),
        };
        let mut names = Vec::new();
        for element in &pattern.elements {
            names.push(match element {
                None => None,
                Some(BindingPattern::BindingIdentifier(name)) => {
                    let ty = *self
                        .checked
                        .locals
                        .local_types
                        .get(&typeudon_frontend_registration::site::Site::of_oxc_binding(
                            name,
                        ))
                        .ok_or_else(|| anyhow::anyhow!("binding lacks checked type"))?;
                    Some((name.name.to_string(), ty))
                }
                Some(_) => typeudon_hir::bail_unsupported!("a Map entry is bound to plain names"),
            });
        }
        let key = names.first().cloned().flatten();
        let value = names.get(1).cloned().flatten();
        self.entry_loop(kind, map, is_set, key, value, mutable, span, |this| {
            let body = this.statement(&statement.body)?;
            Ok(this.stepped_body(&statement.body, body))
        })
    }

    /// Each checked Map or Set entry is built as a fresh value of its tuple type.
    fn entry_record_loop(
        &mut self,
        (kind, is_set): (h::MapType, bool),
        map: &Expression<'_>,
        name: &BindingIdentifier<'_>,
        mutable: bool,
        span: oxc_span::Span,
        source: &Statement<'_>,
    ) -> Result<h::StmtKind> {
        let ty = *self
            .checked
            .locals
            .local_types
            .get(&typeudon_frontend_registration::site::Site::of_oxc_binding(
                name,
            ))
            .ok_or_else(|| anyhow::anyhow!("binding lacks checked type"))?;
        let entry_name = name.name.to_string();
        self.entry_loop(
            kind,
            map,
            is_set,
            Some(("#entry_key".to_owned(), kind.key_type())),
            Some((
                "#entry_value".to_owned(),
                if is_set {
                    kind.key_type()
                } else {
                    kind.value_type()
                },
            )),
            false,
            span,
            |this| {
                let key = this.lookup("#entry_key")?;
                let value = this.lookup("#entry_value")?;
                let key = this.read(&key, span);
                let value = this.read(&value, span);
                let record = this.pair_value(ty.payload, key, value, span)?;
                let entry = this.binding(&entry_name, ty, mutable);
                this.scopes
                    .last_mut()
                    .expect("the loop scope")
                    .insert(entry_name.clone(), entry.clone());
                let declaration = this.declare(&entry, record, span);
                let body = this.statement(source)?;
                let body = this.stepped_body(source, body);
                Ok(this.synthetic_statement(
                    h::StmtKind::Block(h::Block {
                        bindings: vec![entry],
                        statements: vec![declaration, body],
                    }),
                    span,
                ))
            },
        )
    }

    /// Map entries read the present value for each key. Set entries must instead repeat the key:
    /// the Set's map stores true, not the second value returned by Set.entries().
    #[allow(clippy::too_many_arguments)]
    pub(super) fn entry_loop(
        &mut self,
        kind: h::MapType,
        map: &Expression<'_>,
        copy_key_as_value: bool,
        key_name: Option<(String, h::ValueType)>,
        value_name: Option<(String, h::ValueType)>,
        mutable: bool,
        span: oxc_span::Span,
        body: impl FnOnce(&mut Self) -> Result<h::Stmt>,
    ) -> Result<h::StmtKind> {
        // The map is read before the names of the entry are in scope: a parameter named like the
        // map hides it in the body, not in the loop that reads it. Unless it is a name nothing
        // assigns, it is evaluated once into a local, as Node evaluates the iterated object once.
        let hoisted = if self.fixed_map(map).is_some() {
            None
        } else {
            let value = self.expr(map)?;
            let binding = self.binding("__map", h::ValueType::map(kind), false);
            let declaration = self.declare(&binding, value, span);
            Some((binding, declaration))
        };
        let receiver = |this: &mut Self| match &hoisted {
            Some((binding, _)) => Ok(this.read(binding, span)),
            None => this.expr(map),
        };
        let iterable_receiver = receiver(self)?;
        let value_receiver = if value_name.is_some() && !copy_key_as_value {
            Some(receiver(self)?)
        } else {
            None
        };
        self.scopes.push(HashMap::default());
        let lowered = (|| -> Result<h::StmtKind> {
            let key = match &key_name {
                Some((name, ty)) => self.binding(name, *ty, mutable),
                None => self.binding("__key", kind.key_type(), false),
            };
            if let Some((name, _)) = &key_name {
                self.scopes
                    .last_mut()
                    .expect("the loop scope")
                    .insert(name.clone(), key.clone());
            }
            let iterable = self.synthetic(
                h::ExprKind::Call {
                    target: h::CallTarget::Host(h::HostCall::MapLoop(
                        kind,
                        h::MapProjection::Keys,
                        h::MapWalk::Local,
                    )),
                    receiver: Some(Box::new(iterable_receiver)),
                    arguments: Vec::new(),
                },
                map.span(),
            );
            let mut bindings = Vec::new();
            let mut statements = Vec::new();
            if let Some((name, ty)) = &value_name {
                let value = self.binding(name, *ty, mutable);
                self.scopes
                    .last_mut()
                    .expect("the loop scope")
                    .insert(name.clone(), value.clone());
                let entry = if copy_key_as_value {
                    self.read(&key, span)
                } else {
                    let at = self.read(&key, span);
                    self.synthetic(
                        h::ExprKind::Call {
                            target: h::CallTarget::Host(h::HostCall::Map(
                                kind,
                                h::MapMember::GetPresent,
                            )),
                            receiver: Some(Box::new(
                                value_receiver.expect("Map value entry uses a receiver"),
                            )),
                            arguments: vec![at],
                        },
                        span,
                    )
                };
                statements.push(self.declare(&value, entry, span));
                bindings.push(value);
            }
            statements.push(body(self)?);
            let body = self.synthetic_statement(
                h::StmtKind::Block(h::Block {
                    bindings,
                    statements,
                }),
                span,
            );
            Ok(h::StmtKind::ForOf {
                binding: h::ForOfBinding::new(key),
                iterable,
                body: Box::new(body),
            })
        })();
        self.scopes.pop();
        let looped = lowered?;
        Ok(match hoisted {
            None => looped,
            Some((binding, declaration)) => {
                let looped = self.synthetic_statement(looped, span);
                h::StmtKind::Block(h::Block {
                    bindings: vec![binding],
                    statements: vec![declaration, looped],
                })
            }
        })
    }

    /// `map.forEach((value, key) => body)` as a statement: the entry loop with the callback body
    /// inlined. The callback is an arrow function written in place that neither returns early nor
    /// reads `arguments`, and the map is a const name, as for the entry loop.
    pub(super) fn map_for_each(
        &mut self,
        expression: &Expression<'_>,
    ) -> Result<Option<h::StmtKind>> {
        let Expression::CallExpression(call) = expression else {
            return Ok(None);
        };
        let Expression::StaticMemberExpression(member) = &call.callee else {
            return Ok(None);
        };
        let Some(&(kind, is_set)) = self
            .checked
            .host_calls
            .map_for_each_calls
            .get(&typeudon_frontend_registration::site::Site::of_oxc(member))
        else {
            return Ok(None);
        };
        typeudon_hir::ensure_supported!(
            !call.optional && !member.optional && call.type_arguments.is_none(),
            "a Map forEach takes its callback directly"
        );
        let [argument] = call.arguments.as_slice() else {
            typeudon_hir::bail_unsupported!("a Map forEach takes the callback only");
        };
        let Some(Expression::ArrowFunctionExpression(arrow)) = argument.as_expression() else {
            typeudon_hir::bail_unsupported!(
                "a Map forEach takes an arrow function written in place"
            );
        };
        let map = &member.object;
        let parameters = &arrow.params;
        typeudon_hir::ensure_supported!(
            !arrow.r#async
                && arrow.type_parameters.is_none()
                && parameters.rest.is_none()
                && parameters.items.len() <= 2,
            "a Map forEach callback takes a value and optionally a key"
        );
        let mut names = Vec::new();
        for parameter in &parameters.items {
            let BindingPattern::BindingIdentifier(name) = &parameter.pattern else {
                typeudon_hir::bail_unsupported!(
                    "Map forEach callback parameters must be plain names"
                );
            };
            typeudon_hir::ensure_supported!(
                parameter.initializer.is_none() && !parameter.optional,
                "Map forEach callback parameters must be plain names"
            );
            names.push(name.name.to_string());
        }
        typeudon_hir::ensure_supported!(
            !matches!(kind.value, h::MapValueKind::Unknown),
            "a Map forEach needs a known value type"
        );
        typeudon_hir::ensure_supported!(
            !callback_body::uses_own_frame(arrow),
            "a Map forEach callback cannot await, yield or read arguments"
        );
        // A Map callback gets the value and then the key. A Set callback gets the element twice,
        // and the Set is its map from element to `true`, so the element is the key of the loop and
        // the second parameter, when there is one, is a copy of it.
        let (value, key, again) = if is_set {
            (
                None,
                names.first().map(|name| (name.clone(), kind.key_type())),
                names.get(1).cloned(),
            )
        } else {
            (
                names.first().map(|name| (name.clone(), kind.value_type())),
                names.get(1).map(|name| (name.clone(), kind.key_type())),
                None,
            )
        };
        let span = call.span;
        Ok(Some(self.entry_loop(
            kind,
            map,
            false,
            key,
            value,
            true,
            span,
            |this| {
                let copy = match &again {
                    Some(name) => {
                        let key = this.lookup(&names[0])?;
                        let second = this.binding(name, kind.key_type(), true);
                        this.scopes
                            .last_mut()
                            .expect("the loop scope")
                            .insert(name.clone(), second.clone());
                        let current = this.read(&key, span);
                        Some((this.declare(&second, current, span), second))
                    }
                    None => None,
                };
                let (block, tail) =
                    this.callback_body(arrow, callback_body::CallbackResult::Discard)?;
                let mut block = block;
                // An expression body is evaluated for its effects only.
                if let Some(tail) = tail {
                    let evaluation = this.synthetic_statement(h::StmtKind::Eval(tail), span);
                    block.statements.push(evaluation);
                }
                let body = this.synthetic_statement(h::StmtKind::Block(block), arrow.span);
                Ok(match copy {
                    Some((declaration, second)) => this.synthetic_statement(
                        h::StmtKind::Block(h::Block {
                            bindings: vec![second],
                            statements: vec![declaration, body],
                        }),
                        span,
                    ),
                    None => body,
                })
            },
        )?))
    }
}
