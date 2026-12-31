//! Construction consumes the same checked entries as a loop. Only a fresh list of
//! fresh pairs can be inserted inline: a later operand can mutate an earlier tuple.
use super::callbacks::CallbackLoop;
use super::*;
use oxc_span::Span;
use typeudon_frontend_registration::site::Site;

impl Builder<'_> {
    fn literal_entry(&mut self, pair: &ArrayExpression<'_>) -> Result<[h::Expr; 2]> {
        let [key, entry] = pair.elements.as_slice() else {
            typeudon_hir::bail_unsupported!("a Map entry has a key and a value")
        };
        let (Some(key), Some(entry)) = (key.as_expression(), entry.as_expression()) else {
            typeudon_hir::bail_unsupported!("a Map entry has a key and a value")
        };
        Ok([self.expr(key)?, self.expr(entry)?])
    }

    /// The field initializer and expression paths have no statement in which to
    /// place a loop. A list with no stored entries is already a sequence of adds.
    pub(super) fn collection(
        &mut self,
        new: &NewExpression<'_>,
        kind: h::MapType,
    ) -> Result<h::ExprKind> {
        let span = new.span;
        if let Some(result) = self.hoisted.remove(&span.start) {
            return Ok(h::ExprKind::Local(result));
        }
        let mut value = h::ExprKind::New {
            target: h::NewTarget::Map(kind),
            arguments: Vec::new(),
        };
        if new.arguments.is_empty() {
            return Ok(value);
        }
        typeudon_hir::ensure_supported!(
            new.arguments.len() == 1,
            "Map and Set construction takes one list of entries"
        );
        let Some(list) = self.inline_entries(new) else {
            typeudon_hir::bail_unsupported!(
                "collection construction needs a checked iterable in evaluation order"
            )
        };
        let set = self
            .checked
            .host_calls
            .set_constructors
            .contains(&Site::of_oxc_span(span));
        for item in &list.elements {
            let Some(element) = item.as_expression() else {
                typeudon_hir::bail_unsupported!("array holes syntax unsupported")
            };
            let [key, entry] = if set {
                [
                    self.expr(element)?,
                    self.literal(h::Literal::Boolean(true), span),
                ]
            } else {
                let Expression::ArrayExpression(pair) = element else {
                    typeudon_hir::bail_unsupported!("a Map entry needs checked tuple positions")
                };
                self.literal_entry(pair)?
            };
            let receiver = self.synthetic(value, span);
            value = Self::add_entry(kind, receiver, key, entry);
        }
        Ok(value)
    }

    fn inline_entries<'e, 'a>(
        &self,
        new: &'e NewExpression<'a>,
    ) -> Option<&'e ArrayExpression<'a>> {
        let [argument] = new.arguments.as_slice() else {
            return None;
        };
        let Expression::ArrayExpression(list) = argument.as_expression()? else {
            return None;
        };
        // Registration omits the storage layout exactly when the constructor is
        // the only observer and the list can be consumed inline.
        (!self
            .checked
            .arrays
            .array_types
            .contains_key(&Site::of_oxc_span(list.span)))
        .then_some(list)
    }

    pub(super) fn collection_source<'e, 'a>(
        &self,
        expression: &'e Expression<'a>,
    ) -> Option<&'e Expression<'a>> {
        let Expression::NewExpression(new) = expression.without_parentheses() else {
            return None;
        };
        self.checked
            .host_calls
            .map_constructors
            .get(&Site::of_oxc_span(new.span))?;
        let [argument] = new.arguments.as_slice() else {
            return None;
        };
        if self.inline_entries(new).is_some() {
            return None;
        }
        Some(self.iterated(argument.as_expression()?))
    }

    pub(super) fn hoist_collection(
        &mut self,
        expression: &Expression<'_>,
    ) -> Result<Option<CallbackLoop>> {
        let Some(source) = self.collection_source(expression) else {
            return Ok(None);
        };
        let span = expression.without_parentheses().span();
        let site = Site::of_oxc_span(span);
        let calls = &self.checked.host_calls;
        let kind = calls.map_constructors[&site];
        let is_set = calls.set_constructors.contains(&site);
        let pair = calls
            .map_entry_elements
            .get(&site)
            .copied()
            .or_else(|| self.array_iterator(source)?.fact.pair);
        let result = self.binding("__collection", h::ValueType::map(kind), false);
        let empty = self.synthetic(
            h::ExprKind::New {
                target: h::NewTarget::Map(kind),
                arguments: Vec::new(),
            },
            span,
        );
        let mut statements = vec![self.declare(&result, empty, span)];
        if is_set {
            statements.push(self.consume_list(source, &result, kind, None, span)?);
        } else {
            typeudon_hir::ensure_supported!(
                !matches!(kind.value, h::MapValueKind::Unknown),
                "a Map copy needs a known value type"
            );
            if self.is_entry_source(source) {
                statements.push(self.copy_entries(source, &result, kind, span)?);
            } else if let Some(pair) = pair {
                statements.push(self.consume_list(source, &result, kind, Some(pair), span)?);
            } else {
                return Ok(None);
            }
        }
        self.hoisted.insert(span.start, result.id);
        Ok(Some(CallbackLoop {
            bindings: vec![result.clone()],
            statements,
            result: Some(result),
        }))
    }

    pub(super) fn is_entry_source(&self, source: &Expression<'_>) -> bool {
        self.checked
            .host_calls
            .map_entry_loops
            .contains_key(&Site::of_oxc_expr(source))
    }

    fn copy_entries(
        &mut self,
        source: &Expression<'_>,
        result: &h::Binding,
        kind: h::MapType,
        span: Span,
    ) -> Result<h::Stmt> {
        let Some(&(from, is_set)) = self
            .checked
            .host_calls
            .map_entry_loops
            .get(&Site::of_oxc_expr(source))
        else {
            typeudon_hir::bail_unsupported!("a Map merge needs checked entry sources")
        };
        typeudon_hir::ensure_supported!(
            from.key_type() == kind.key_type()
                && (if is_set {
                    from.key_type()
                } else {
                    from.value_type()
                }) == kind.value_type(),
            "a Map copies a Map with the same key and value types"
        );
        let map = self.entry_receiver(source, is_set)?;
        let looped = self.entry_loop(
            from,
            map,
            is_set,
            Some(("#key".to_owned(), kind.key_type())),
            Some(("#value".to_owned(), kind.value_type())),
            false,
            span,
            |this| {
                let key = this.lookup("#key")?;
                let value = this.lookup("#value")?;
                let key = this.read(&key, span);
                let value = this.read(&value, span);
                Ok(this.insert_entry(result, kind, key, value, span))
            },
        )?;
        Ok(self.synthetic_statement(looped, span))
    }

    fn consume_list(
        &mut self,
        source: &Expression<'_>,
        result: &h::Binding,
        kind: h::MapType,
        pair: Option<h::ArrayElementKind>,
        span: Span,
    ) -> Result<h::Stmt> {
        let list = self.expr(source)?;
        let item = h::Binding {
            generated: true,
            ..self.binding(
                "__member",
                pair.map_or_else(|| kind.key_type(), |pair| pair.value_type()),
                false,
            )
        };
        let [key, value] = match pair {
            None => [
                self.read(&item, span),
                self.literal(h::Literal::Boolean(true), span),
            ],
            Some(h::ArrayElementKind::Object(shape)) => {
                let mut read = |name: &str, ty| -> Result<h::Expr> {
                    let field = self.checked.object_facts.record_shapes[&shape]
                        .field_named(name)
                        .filter(|field| field.ty == ty && !field.may_be_absent())
                        .ok_or_else(|| {
                            typeudon_hir::Unsupported::reject(
                                "a Map entry needs matching tuple positions",
                            )
                        })?;
                    let field = h::FieldId(field.identity);
                    let receiver = self.read(&item, span);
                    Ok(self.synthetic(
                        h::ExprKind::Get {
                            target: h::FieldTarget::Object { shape, field },
                            receiver: Some(Box::new(receiver)),
                        },
                        span,
                    ))
                };
                [read("0", kind.key_type())?, read("1", kind.value_type())?]
            }
            Some(h::ArrayElementKind::Array(_)) => {
                let array = self.read(&item, span);
                [
                    self.tuple_array_position(&array, 0, span)?,
                    self.tuple_array_position(&array, 1, span)?,
                ]
            }
            _ => typeudon_hir::bail_unsupported!("a Map entry needs a pair"),
        };
        let body = self.insert_entry(result, kind, key, value, span);
        Ok(self.synthetic_statement(
            h::StmtKind::ForOf {
                binding: h::ForOfBinding::new(item),
                iterable: list,
                body: Box::new(body),
            },
            span,
        ))
    }

    fn insert_entry(
        &mut self,
        result: &h::Binding,
        kind: h::MapType,
        key: h::Expr,
        value: h::Expr,
        span: Span,
    ) -> h::Stmt {
        let held = self.read(result, span);
        let set = self.synthetic(Self::add_entry(kind, held, key, value), span);
        self.synthetic_statement(h::StmtKind::Eval(set), span)
    }

    fn add_entry(kind: h::MapType, receiver: h::Expr, key: h::Expr, value: h::Expr) -> h::ExprKind {
        h::ExprKind::Call {
            target: h::CallTarget::Host(h::HostCall::Map(kind, h::MapMember::Set)),
            receiver: Some(Box::new(receiver)),
            arguments: vec![key, value],
        }
    }
}
