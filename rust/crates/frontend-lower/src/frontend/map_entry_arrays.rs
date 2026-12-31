//! Materialize Map entries as [key, value] and Set.entries() as [value, value].
//! A mixed-type Map uses tuple records; equal-type pairs and all supported Set entries use
//! length-two arrays. The entry loop is hoisted before its consuming expression.
use super::callbacks::CallbackLoop;
use super::*;

impl Builder<'_> {
    fn entry_key_element(map: h::MapType) -> Result<h::ArrayElementKind> {
        Ok(match map.key {
            h::MapValueKind::Mixed(_) => {
                typeudon_hir::bail_unsupported!(
                    "a Map key of a union of primitive kinds is unsupported: the table holds one token type per key"
                )
            }
            h::MapValueKind::Scalar(scalar) if map.null_key => {
                h::ArrayElementKind::NullHoles(scalar)
            }
            h::MapValueKind::Object(shape) if map.null_key => {
                h::ArrayElementKind::NullableObject(shape)
            }
            h::MapValueKind::View(view) if map.null_key => h::ArrayElementKind::NullableView(view),
            h::MapValueKind::Array(element) if map.null_key => element
                .nested(1)
                .and_then(h::ArrayElementKind::with_nullable_outer)
                .ok_or_else(|| {
                    typeudon_hir::Unsupported::reject(
                        "Map or Set nullable array key nesting is unsupported",
                    )
                })?,
            h::MapValueKind::TypedArray(_) if map.null_key => {
                typeudon_hir::bail_unsupported!(
                    "the entries of a Map or Set whose key may be null are not available when the key is a typed array"
                )
            }
            h::MapValueKind::Scalar(scalar) => h::ArrayElementKind::Scalar(scalar),
            h::MapValueKind::Object(shape) => h::ArrayElementKind::Object(shape),
            h::MapValueKind::View(view) => h::ArrayElementKind::View(view),
            h::MapValueKind::TypedArray(kind) => h::ArrayElementKind::TypedArray(kind),
            h::MapValueKind::Array(element) => element.nested(1).ok_or_else(|| {
                typeudon_hir::Unsupported::reject("Map or Set entry array nesting is unsupported")
            })?,
            h::MapValueKind::Unknown => {
                typeudon_hir::bail_unsupported!("Map keys need a present type")
            }
            h::MapValueKind::Promise => {
                typeudon_hir::bail_unsupported!("a Promise cannot be a Map or Set key")
            }
        })
    }

    fn entry_spread(
        &mut self,
        result: &h::Binding,
        spread: &SpreadElement<'_>,
        entry: h::ArrayElementKind,
    ) -> Result<h::Stmt> {
        let source = &spread.argument;
        let span = spread.span;
        if let Some(&(kind, is_set)) = self.checked.host_calls.map_entry_loops.get(
            &typeudon_frontend_registration::site::Site::of_oxc_expr(source),
        ) {
            let map = self.entry_receiver(source, is_set)?;
            return self.append_entries(result, map, kind, is_set, entry, span);
        }
        // Keep the normal spread's density and representation requirements.
        let mut items = Vec::new();
        self.spread_items(spread, Some(entry), &mut items)?;
        let iterable = self.synthetic(
            h::ExprKind::Array {
                element: entry,
                items,
            },
            span,
        );
        let binding = self.binding("__pair", entry.value_type(), false);
        let value = self.read(&binding, span);
        let body = self.append_entry(result, value, span);
        Ok(self.synthetic_statement(
            h::StmtKind::ForOf {
                binding: h::ForOfBinding::new(binding),
                iterable,
                body: Box::new(body),
            },
            span,
        ))
    }

    pub(super) fn hoist_map_entries(
        &mut self,
        expression: &Expression<'_>,
    ) -> Result<Option<CallbackLoop>> {
        if let Expression::ArrayExpression(list) = expression
            && list.elements.iter().any(|item| {
                matches!(item, ArrayExpressionElement::SpreadElement(spread) if self.is_entry_source(&spread.argument))
            })
            && let Some(&entry) = self.checked.arrays.array_types.get(
                &typeudon_frontend_registration::site::Site::of_oxc_span(list.span))
        {
            return self.entry_array(list.span.start, entry, list.span, |this, result| {
                let mut statements = Vec::new();
                for item in &list.elements {
                    let statement = match item {
                        ArrayExpressionElement::SpreadElement(spread) => this.entry_spread(result, spread, entry)?,
                        _ => {
                            let Some(value) = item.as_expression() else {
                                typeudon_hir::bail_unsupported!("array holes syntax unsupported")
                            };
                            let value = this.expr(value)?;
                            this.append_entry(result, value, list.span)
                        }
                    };
                    statements.push(statement);
                }
                Ok(statements)
            }).map(Some);
        }
        let (key, source) = match expression {
            Expression::ArrayExpression(array) => {
                let [ArrayExpressionElement::SpreadElement(spread)] = array.elements.as_slice()
                else {
                    return Ok(None);
                };
                (array.span.start, &spread.argument)
            }
            Expression::CallExpression(call) => {
                if !self.checked.host_calls.array_from_calls.contains(
                    &typeudon_frontend_registration::site::Site::of_oxc_call(call),
                ) {
                    return Ok(None);
                }
                let [argument] = call.arguments.as_slice() else {
                    return Ok(None);
                };
                let Some(argument) = argument.as_expression() else {
                    return Ok(None);
                };
                (callbacks::hoist_key(call), argument)
            }
            _ => return Ok(None),
        };
        let Some(&(kind, shape, is_set, via_entries)) =
            self.checked.host_calls.map_entry_arrays.get(
                &typeudon_frontend_registration::site::Site::of_oxc_expr(expression),
            )
        else {
            return Ok(None);
        };
        let map = self.entry_receiver(source, via_entries)?;
        // The Map is read once for its keys and once more for each value.
        let read = self.expr(map)?;
        typeudon_hir::ensure_supported!(
            h::actions::reads_storage_through(
                &read,
                &self.path_views(&|view| self.listed_late(view))
            ),
            "the entries of a Map are taken from a name or a property of one: copy the Map into a local first"
        );
        let span = expression.span();
        Self::entry_key_element(kind)?;
        let entry = match shape {
            Some(shape) => h::ArrayElementKind::Object(shape),
            None => {
                // A pair of one type is an array of two, so the result is an array of arrays.
                if !is_set {
                    typeudon_hir::ensure_supported!(
                        kind.key == kind.value,
                        "a pair of one type has one key and value representation"
                    );
                }
                Self::entry_key_element(kind)?.nested(1).ok_or_else(|| {
                    typeudon_hir::Unsupported::reject(
                        "Map or Set entry array nesting is unsupported",
                    )
                })?
            }
        };
        self.entry_array(key, entry, span, |this, result| {
            Ok(vec![
                this.append_entries(result, map, kind, is_set, entry, span)?,
            ])
        })
        .map(Some)
    }

    // Each spread finishes before the next operand runs. The resulting array
    // contains references to the pairs until the constructor consumes it.
    fn entry_array(
        &mut self,
        key: u32,
        entry: h::ArrayElementKind,
        span: oxc_span::Span,
        fill: impl FnOnce(&mut Self, &h::Binding) -> Result<Vec<h::Stmt>>,
    ) -> Result<CallbackLoop> {
        let result = self.binding("__entries", h::ValueType::array(entry), true);
        let empty = self.synthetic(
            h::ExprKind::Array {
                element: entry,
                items: Vec::new(),
            },
            span,
        );
        let declare = self.declare(&result, empty, span);
        let mut statements = vec![declare];
        statements.extend(fill(self, &result)?);
        self.hoisted.insert(key, result.id);
        Ok(CallbackLoop {
            bindings: vec![result.clone()],
            statements,
            result: Some(result),
        })
    }

    fn append_entry(
        &mut self,
        result: &h::Binding,
        entry: h::Expr,
        span: oxc_span::Span,
    ) -> h::Stmt {
        let target = self.read(result, span);
        let push = self.synthetic(
            h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::ArrayPush),
                receiver: Some(Box::new(target)),
                arguments: vec![entry],
            },
            span,
        );
        self.synthetic_statement(h::StmtKind::Eval(push), span)
    }

    fn append_entries(
        &mut self,
        result: &h::Binding,
        map: &Expression<'_>,
        kind: h::MapType,
        is_set: bool,
        entry: h::ArrayElementKind,
        span: oxc_span::Span,
    ) -> Result<h::Stmt> {
        let key_type = kind.key_type();
        let value_type = if is_set { key_type } else { kind.value_type() };
        // Why `#`: the loop's names are looked up by string in the scope its body is lowered in,
        // and no source identifier can spell one, where `__entry_key` could shadow a user binding.
        let looped = self.entry_loop(
            kind,
            map,
            is_set,
            Some(("#entry_key".to_owned(), key_type)),
            Some(("#entry_value".to_owned(), value_type)),
            false,
            span,
            |this| {
                let key = this.lookup("#entry_key")?;
                let value = this.lookup("#entry_value")?;
                let key = this.read(&key, span);
                let value = this.read(&value, span);
                let record = this.pair_value(entry.value_type().payload, key, value, span)?;
                Ok(this.append_entry(result, record, span))
            },
        )?;
        Ok(self.synthetic_statement(looped, span))
    }
}
