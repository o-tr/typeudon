use super::tuple_spreads::TuplePart;
use super::*;
use crate::check::{FieldRole, SourceOffset, SpreadSource, TupleConversion};
use typeudon_frontend_registration::site::InstancePosition;
use typeudon_frontend_registration::site::Site;
use typeudon_frontend_registration::wrappers;
use typeudon_frontend_support::syntax_effects::reads_only;
use typeudon_semantics::property_name::property_name;

impl Builder<'_> {
    pub(super) fn regexp_value_constructor_call(
        &mut self,
        arguments: &[Argument<'_>],
        span: oxc_span::Span,
    ) -> Result<Option<h::ExprKind>> {
        let (pattern, flags): (String, String) = if let Some((pattern, flags)) =
            self.regexp_constructor_strings.get(&span.start)
        {
            (pattern.to_owned(), flags.to_owned())
        } else {
            let mut arguments = arguments.iter().map(Argument::as_expression);
            let Some(Some(Expression::StringLiteral(pattern))) = arguments.next() else {
                return Ok(None);
            };
            let pattern = pattern.value.as_str().ok_or_else(|| {
                typeudon_hir::Unsupported::reject(
                    "RegExp construction needs plain pattern text".to_string(),
                )
            })?;
            let flags = match arguments.next() {
                None => "",
                Some(Some(Expression::StringLiteral(flags))) => {
                    flags.value.as_str().ok_or_else(|| {
                        typeudon_hir::Unsupported::reject(
                            "RegExp construction needs plain flags text".to_string(),
                        )
                    })?
                }
                _ => typeudon_hir::bail_unsupported!("RegExp construction needs literal flags"),
            };
            if arguments.next().is_some() {
                typeudon_hir::bail_unsupported!("RegExp construction takes one or two arguments");
            }
            (pattern.to_owned(), flags.to_owned())
        };
        let (compiled, source, ordered) =
            typeudon_frontend_regexp::regexp_lower::compile_constructor(&pattern, &flags)
                .ok_or_else(|| {
                    typeudon_hir::Unsupported::reject(
                        "RegExp construction pattern is unsupported".to_string(),
                    )
                })?
                .into_value_parts();
        Ok(Some(
            self.regexp_value_construct(compiled, source, ordered, span)?,
        ))
    }

    pub(super) fn construction(&mut self, v: &NewExpression<'_>) -> Result<h::ExprKind> {
        if self
            .checked
            .host_calls
            .promise_executors
            .contains_key(&typeudon_frontend_registration::site::Site::of_oxc_new(v))
        {
            if let Some(binding) = self.hoisted.remove(&v.span.start) {
                return Ok(h::ExprKind::Local(binding));
            }
            typeudon_hir::bail_unsupported!(
                "Promise executor construction must be evaluated in a statement before other effects"
            );
        }
        typeudon_hir::ensure_supported!(
            v.arguments.iter().all(|a| match a {
                Argument::SpreadElement(spread) => self.is_tuple_spread(spread),
                other => other.as_expression().is_some(),
            }),
            "spread constructor arguments are unsupported"
        );
        if self
            .checked
            .regexp_value_constructions
            .contains(&typeudon_frontend_registration::site::Site::of_oxc_new(v))
            && let Some(kind) = self.regexp_value_constructor_call(&v.arguments, v.span)?
        {
            return Ok(kind);
        }
        if let Some(kind) = self
            .checked
            .arrays
            .list_constructors
            .get(&typeudon_frontend_registration::site::Site::of_oxc_new(v))
            .or_else(|| {
                self.generated
                    .default_list_constructions
                    .get(&SourceOffset(v.span.start))
            })
        {
            return Ok(h::ExprKind::New {
                target: h::NewTarget::List(*kind),
                arguments: Vec::new(),
            });
        }
        if let Some(kind) = self.checked.arrays.typed_array_literals.get(
            &typeudon_frontend_registration::site::Site::of_oxc_span(v.span),
        ) && let [argument] = v.arguments.as_slice()
            && let Some(Expression::ArrayExpression(array)) = argument.as_expression()
        {
            typeudon_hir::ensure_supported!(
                v.type_arguments.is_none(),
                "a typed array literal takes no type arguments"
            );
            let mut elements = Vec::with_capacity(array.elements.len());
            for element in &array.elements {
                let element = element
                    .as_expression()
                    .ok_or_else(|| anyhow::anyhow!("a typed array literal takes plain elements"))?;
                elements.push(self.expr(element)?);
            }
            return Ok(h::ExprKind::New {
                target: h::NewTarget::TypedArrayLiteral(*kind),
                arguments: elements,
            });
        }
        let target = if let Some(kind) = self.checked.host_calls.map_constructors.get(
            &typeudon_frontend_registration::site::Site::of_oxc_span(v.span),
        ) {
            return self.collection(v, *kind);
        } else if let Some(kind) = self
            .checked
            .arrays
            .typed_array_constructors
            .get(&typeudon_frontend_registration::site::Site::of_oxc_new(v))
        {
            typeudon_hir::ensure_supported!(
                v.arguments.len() == 1 && v.type_arguments.is_none(),
                "Uint8Array supports exactly one length argument"
            );
            h::NewTarget::TypedArray(*kind)
        } else if let Some(kind) = self.checked.arrays.array_constructors.get(
            &typeudon_frontend_registration::site::Site::of_oxc_span(v.span),
        ) {
            // Why refused: the checker types each element as the object, and a `for of` hands a
            // hole on as one.
            typeudon_hir::ensure_supported!(
                !(v.arguments.len() == 1
                    && matches!(kind, h::ArrayElementKind::External(class) if class.0.behaviour.is_some())),
                "`new Array<T>(n)` of a behaviour is unsupported: its elements are missing until stored. Write `new Array<T | null>(n)` and test each element, or `[value]` for one element"
            );
            h::NewTarget::Array(*kind)
        } else if let Some(kind) = self.checked.host_calls.builtin_constructors.get(
            &typeudon_frontend_registration::site::Site::of_oxc_span(v.span),
        ) {
            // The checker has already matched the arguments of a project subclass to its
            // constructor, whose parameter properties follow the message.
            typeudon_hir::ensure_supported!(
                (v.arguments.len() <= 1
                    || self
                        .checked
                        .host_calls
                        .error_subclass_constructions
                        .contains_key(&typeudon_frontend_registration::site::Site::of_oxc_span(
                            v.span
                        )))
                    && v.type_arguments.is_none(),
                "builtin Error supports at most one message argument"
            );
            h::NewTarget::Builtin(kind.0, kind.1)
        } else if let Some(kind) = self.checked.host_calls.native_constructors.get(
            &typeudon_frontend_registration::site::Site::of_oxc_span(v.span),
        ) {
            typeudon_hir::ensure_supported!(
                v.type_arguments.is_none(),
                "generic native constructor unsupported"
            );
            h::NewTarget::Native(*kind)
        } else if let Some(function) = self
            .checked
            .project_calls
            .constructor_calls
            .get(&typeudon_frontend_registration::site::Site::of_oxc_new(v))
        {
            typeudon_hir::ensure_supported!(
                v.type_arguments.is_none(),
                "generic project construction unsupported"
            );
            let shape = self
                .checked
                .object_facts
                .object_new_shapes
                .get(&InstancePosition::from_oxc(v.span.start))
                .copied()
                .filter(|s| self.shapes.contains(s));
            h::NewTarget::Constructor {
                function: *function,
                shape,
            }
        } else if let Some(shape) = self
            .checked
            .object_facts
            .object_new_shapes
            .get(&InstancePosition::from_oxc(v.span.start))
        {
            typeudon_hir::ensure_supported!(
                v.arguments.is_empty() && v.type_arguments.is_none(),
                "implicit constructor takes no arguments"
            );
            ensure!(self.shapes.contains(shape), "object shape is not Ready");
            if self.generated.default_constructors.contains(shape) {
                h::NewTarget::Constructor {
                    function: h::FunctionId(shape.0),
                    shape: Some(*shape),
                }
            } else {
                h::NewTarget::Ready(*shape)
            }
        } else {
            typeudon_hir::bail_unsupported!(
                "`new` of this class or expression is unsupported: construct a class declared in the project, or use a supported built-in or Udon type"
            )
        };
        let (mut arguments, expanded) = self.arguments_expanding_tuples(&v.arguments)?;
        typeudon_hir::ensure_supported!(
            !expanded
                || matches!(
                    target,
                    h::NewTarget::Constructor { .. } | h::NewTarget::Ready(_)
                ),
            "spread constructor arguments are unsupported"
        );
        if matches!(target, h::NewTarget::Array(_)) && arguments.is_empty() {
            // `new Array()` and `new Array(0)` both build an empty array in Node.
            let id = h::ExprId(self.next_expr);
            self.next_expr += 1;
            arguments.push(h::Expr {
                id,
                origin: Self::origin(v.span),
                kind: h::ExprKind::Literal(h::Literal::Number(0.0)),
            });
        }
        if let Some(construction) = self.checked.host_calls.error_subclass_constructions.get(
            &typeudon_frontend_registration::site::Site::of_oxc_span(v.span),
        ) {
            arguments = self.error_subclass_cells(v.span, construction, &target, arguments)?;
        }
        Ok(h::ExprKind::New { target, arguments })
    }

    /// The cells of an Error subclass construction: the message, the class tag, the name and the
    /// properties.
    fn error_subclass_cells(
        &mut self,
        span: oxc_span::Span,
        construction: &crate::check::ErrorSubclassNew,
        target: &h::NewTarget,
        arguments: Vec<h::Expr>,
    ) -> Result<Vec<h::Expr>> {
        let h::NewTarget::Builtin(_, base) = target else {
            unreachable!("an Error subclass builds a builtin Error")
        };
        let message = arguments.into_iter().next();
        // The normalization takes the arguments of a class with a constructor to the call of it.
        typeudon_hir::ensure_supported!(
            construction.message_param || message.is_none(),
            "an Error subclass constructor takes the arguments of `new`"
        );
        let mut cells = vec![
            message.unwrap_or_else(|| self.literal(h::Literal::Undefined, span)),
            self.literal(h::Literal::Number(f64::from(construction.tag)), span),
            self.literal(h::Literal::String(base.text().into()), span),
        ];
        // Each property is a cell number and its value.
        for (cell, initial) in &construction.fields {
            let value = match initial {
                crate::check::builtins::Initial::Number(number) => {
                    self.literal(h::Literal::Number(*number), span)
                }
                crate::check::builtins::Initial::String(text) => {
                    let value = match String::from_utf16(text) {
                        Ok(text) => h::Literal::String(text),
                        Err(_) => h::Literal::LoneSurrogateString(text.as_slice().into()),
                    };
                    self.literal(value, span)
                }
                crate::check::builtins::Initial::Boolean(flag) => {
                    self.literal(h::Literal::Boolean(*flag), span)
                }
            };
            cells.push(self.literal(h::Literal::Int32(*cell), span));
            cells.push(value);
        }
        Ok(cells)
    }
    /// Whether the spread operand is a conditional whose branches are record expressions with
    /// layouts recorded by the checker.
    fn has_spread_choice(&self, expression: &Expression<'_>) -> bool {
        let expression = wrappers::typed(expression);
        match expression {
            Expression::ConditionalExpression(conditional) => {
                self.has_spread_choice(&conditional.consequent)
                    && self.has_spread_choice(&conditional.alternate)
            }
            _ => self
                .checked
                .object_facts
                .spread_arm_shapes
                .contains_key(&Site::of_oxc_expr(expression)),
        }
    }
    /// Copies each branch of a conditional spread into one temporary record of the joined
    /// layout, so the test and the chosen branch each run once and the spread reads fields of
    /// that layout with its presence flags.
    fn spread_choice_value(
        &mut self,
        expression: &Expression<'_>,
        merged: h::ShapeId,
    ) -> Result<h::Expr> {
        let expression = wrappers::typed(expression);
        if let Expression::ConditionalExpression(conditional) = expression {
            let test = self.expr(&conditional.test)?;
            let yes = self.spread_choice_value(&conditional.consequent, merged)?;
            let no = self.spread_choice_value(&conditional.alternate, merged)?;
            return Ok(self.synthetic(
                h::ExprKind::Conditional {
                    test: Box::new(test),
                    yes: Box::new(yes),
                    no: Box::new(no),
                },
                expression.span(),
            ));
        }
        let site = Site::of_oxc_expr(expression);
        let stored_arm = *self
            .checked
            .object_facts
            .spread_arm_shapes
            .get(&site)
            .ok_or_else(|| anyhow::anyhow!("conditional spread branch lacks a layout"))?;
        let span = crate::check::SourceSpan {
            start: expression.span().start,
            end: expression.span().end,
        };
        self.skip_view_coercions.push(span);
        let value = self.expr(expression);
        self.skip_view_coercions.pop();
        let value = value?;
        // A literal branch may be laid out for its contextual record rather than the fresh arm
        // type the check recorded; the record expression carries the layout it is built with.
        let arm = match value.kind {
            h::ExprKind::Record { shape, .. } => shape,
            _ => stored_arm,
        };
        let merged_fields = self.checked.object_facts.record_shapes[&merged]
            .fields
            .clone();
        let arm_fields = self.checked.object_facts.record_shapes[&arm]
            .enumerable_fields()
            .ok_or_else(|| anyhow::anyhow!("a joined spread branch needs finite own keys"))?;
        let mut mapping = Vec::new();
        let mut seen = HashSet::default();
        for field in arm_fields {
            let target = merged_fields
                .iter()
                .find(|target| target.name == field.name)
                .ok_or_else(|| anyhow::anyhow!("spread branch key absent from joined layout"))?;
            seen.insert(target.identity);
            mapping.push((h::FieldId(field.identity), h::FieldId(target.identity)));
        }
        let mut items = vec![h::RecordItem::Spread {
            value,
            shape: arm,
            fields: mapping,
        }];
        for field in &merged_fields {
            if seen.contains(&field.identity) {
                continue;
            }
            typeudon_hir::ensure_supported!(
                field.optional,
                "a missing branch key must be optional in the joined spread layout"
            );
            let identity = h::FieldId(field.identity);
            let missing = self.literal(h::Literal::Undefined, expression.span());
            let absent = self.literal(h::Literal::Boolean(false), expression.span());
            items.push(h::RecordItem::Field(identity, missing));
            items.push(h::RecordItem::Presence(identity, absent));
        }
        Ok(self.synthetic(
            h::ExprKind::Record {
                shape: merged,
                fields: items,
            },
            expression.span(),
        ))
    }
    pub(super) fn record_literal(&mut self, v: &ObjectExpression<'_>) -> Result<h::ExprKind> {
        let checked = self.checked;
        let shape = *checked
            .object_facts
            .record_literals
            .get(&Site::of_oxc_span(v.span))
            .ok_or_else(|| {
                typeudon_hir::Unsupported::reject("object literal requires a declared record type: annotate the value with an interface or type".to_string())
            })?;
        let contract = &checked.object_facts.record_shapes[&shape];
        let mut fields = Vec::new();
        let mut seen = HashSet::default();
        for property in &v.properties {
            let property = match property {
                ObjectPropertyKind::ObjectProperty(property) => property,
                ObjectPropertyKind::SpreadProperty(spread) => {
                    let Some(projection) = checked
                        .object_facts
                        .record_spreads
                        .get(&Site::of_oxc_spread(spread))
                    else {
                        typeudon_hir::bail_unsupported!(
                            "spread requires a present data record or an exact class instance with initialized own fields"
                        )
                    };
                    let mut mapping = Vec::new();
                    let mut copy = |name: &str, identity, optional: bool| -> Result<()> {
                        let target = contract
                            .fields
                            .iter()
                            .find(|target| target.name == name)
                            .ok_or_else(|| {
                                typeudon_hir::Unsupported::reject(
                                    "spread property is absent from destination shape".to_string(),
                                )
                            })?;
                        // A required slot needs one definite value, which can come
                        // before or after an optional spread. Keep both in evaluation order.
                        if !optional || target.optional {
                            seen.insert(target.identity);
                        }
                        mapping.push((h::FieldId(identity), h::FieldId(target.identity)));
                        Ok(())
                    };
                    let source = match projection {
                        SpreadSource::Record(shape) => {
                            let properties = checked.object_facts.record_shapes[shape]
                                .enumerable_fields()
                                .ok_or_else(|| typeudon_hir::Unsupported::reject(
                                    "a tuple rest has a runtime number of keys and cannot be spread into an object",
                                ))?;
                            for field in properties {
                                copy(&field.name, field.identity, field.may_be_absent())?;
                            }
                            *shape
                        }
                        SpreadSource::Instance {
                            shape,
                            class,
                            fields,
                        } => {
                            for (key, field) in class.keys.own.iter().zip(fields) {
                                copy(key, *field, false)?;
                            }
                            self.class_keys_relied_on.push(class.clone());
                            *shape
                        }
                    };
                    let value = if self.has_spread_choice(&spread.argument) {
                        self.spread_choice_value(&spread.argument, source)?
                    } else {
                        self.expr(&spread.argument)?
                    };
                    fields.push(h::RecordItem::Spread {
                        value,
                        shape: source,
                        fields: mapping,
                    });
                    continue;
                }
            };
            if property.method
                && let PropertyKey::StaticIdentifier(name) = &property.key
                && checked
                    .accessors
                    .literal_methods
                    .get(&SourceOffset(name.span.start))
                    == Some(&shape)
            {
                // Why here and not after the other properties: the record lists its keys in the
                // order it writes them.
                if let Some(field) = contract
                    .fields
                    .iter()
                    .find(|field| field.name == name.name.as_str() && !field.optional)
                {
                    seen.insert(field.identity);
                    fields.push(h::RecordItem::Field(
                        h::FieldId(field.identity),
                        self.literal(h::Literal::Number(0.0), v.span),
                    ));
                }
                continue;
            }
            typeudon_hir::ensure_supported!(
                property.kind == PropertyKind::Init && !property.method,
                "records require ordinary named data properties"
            );
            let ordinary;
            let name = if property.computed {
                checked
                    .literal_keys
                    .numeric_properties
                    .get(&Site::of_oxc_span(property.key.span()))
                    .ok_or_else(|| {
                        typeudon_hir::Unsupported::reject(
                            "records require ordinary named data properties".to_string(),
                        )
                    })?
                    .as_str()
            } else {
                ordinary = property_name(&property.key).ok_or_else(|| {
                    typeudon_hir::Unsupported::reject(
                        "a record key must be a written name that is well formed UTF-16",
                    )
                })?;
                &*ordinary
            };
            typeudon_hir::ensure_supported!(
                name != "__proto__",
                "prototype changes are unsupported"
            );
            let field = contract
                .fields
                .iter()
                .find(|field| field.name == name)
                .ok_or_else(|| {
                    // The checked carrier must hold every actual data property;
                    // dropping any would change later alias, spread or key observations.
                    typeudon_hir::Unsupported::reject(format!(
                        "object literal property `{name}` is not a property of the record it is held as"
                    ))
                })?;
            seen.insert(field.identity);
            fields.push(h::RecordItem::Field(
                h::FieldId(field.identity),
                self.expr(&property.value)?,
            ));
        }
        for field in &contract.fields {
            if seen.contains(&field.identity) {
                continue;
            }
            if field.optional {
                let id = h::ExprId(self.next_expr);
                self.next_expr += 1;
                fields.push(h::RecordItem::Field(
                    h::FieldId(field.identity),
                    h::Expr {
                        id,
                        origin: Self::origin(v.span),
                        kind: h::ExprKind::Literal(h::Literal::Undefined),
                    },
                ));
                fields.push(h::RecordItem::Presence(
                    h::FieldId(field.identity),
                    self.literal(h::Literal::Boolean(false), v.span),
                ));
                seen.insert(field.identity);
            }
        }
        typeudon_hir::ensure_supported!(
            seen.len() == contract.fields.len(),
            "record literal must initialize every field"
        );
        Ok(h::ExprKind::Record { shape, fields })
    }
    pub(super) fn array_literal(&mut self, v: &ArrayExpression<'_>) -> Result<h::ExprKind> {
        if let [ArrayExpressionElement::SpreadElement(spread)] = v.elements.as_slice()
            && let Some(at) = self.generated.tuple_snapshot_site(&spread.argument)
        {
            let tuple = self
                .checked
                .object_facts
                .tuple_spreads
                .get(&at)
                .ok_or_else(|| {
                    typeudon_hir::Unsupported::reject("tuple snapshot lacks a checked spread")
                })?;
            let shape = tuple.shape;
            let fields = self.checked.object_facts.record_shapes[&shape]
                .fields
                .iter()
                .map(|field| (h::FieldId(field.identity), h::FieldId(field.identity)))
                .collect();
            let value = self.expr(&spread.argument)?;
            return Ok(h::ExprKind::Record {
                shape,
                fields: vec![h::RecordItem::Spread {
                    value,
                    shape,
                    fields,
                }],
            });
        }
        // The entries of a Map, built by a loop in front of the statement.
        if let Some(result) = self.hoisted.remove(&v.span.start) {
            return Ok(h::ExprKind::Local(result));
        }
        if let Some(&shape) = self
            .checked
            .object_facts
            .record_literals
            .get(&Site::of_oxc_span(v.span))
        {
            return self.tuple_literal(v, shape);
        }
        let element = *self
            .checked
            .arrays
            .array_types
            .get(&typeudon_frontend_registration::site::Site::of_oxc_span(v.span))
            .or_else(|| {
                self.generated
                    .default_array_literals
                    .get(&SourceOffset(v.span.start))
            })
            .ok_or_else(|| {
                typeudon_hir::Unsupported::reject(
                    "array literals of Unity objects are supported only as the empty default of a @SerializeField array field",
                )
            })?;
        let mut items = Vec::new();
        for item in &v.elements {
            items.push(match item {
                ArrayExpressionElement::SpreadElement(spread) => {
                    self.spread_items(spread, Some(element), &mut items)?;
                    continue;
                }
                ArrayExpressionElement::Elision(_) => {
                    typeudon_hir::bail_unsupported!("array holes syntax unsupported")
                }
                _ => {
                    h::ArrayItem::Element(self.expr(item.as_expression().ok_or_else(|| {
                        typeudon_hir::Unsupported::reject("unsupported array element".to_string())
                    })?)?)
                }
            });
        }
        Ok(h::ExprKind::Array { element, items })
    }
    /// The item a spread element of an array literal or of a call's arguments stands for.
    pub(super) fn spread_items(
        &mut self,
        spread: &SpreadElement<'_>,
        element: Option<h::ArrayElementKind>,
        items: &mut Vec<h::ArrayItem>,
    ) -> Result<()> {
        // `[...map.keys()]` is `Array.from(map.keys())`: the keys or values as an array.
        if let Expression::CallExpression(call) = &spread.argument
            && let Expression::StaticMemberExpression(member) = &call.callee
            && let Some(&(kind, projection)) = self
                .checked
                .host_calls
                .map_projections
                .get(&typeudon_frontend_registration::site::Site::of_oxc(member))
        {
            typeudon_hir::ensure_supported!(
                !call.optional
                    && !member.optional
                    && call.type_arguments.is_none()
                    && call.arguments.is_empty(),
                "Map projection must be an ordinary zero-argument call"
            );
            let receiver = self.expr(&member.object)?;
            items.push(h::ArrayItem::Spread(self.synthetic(
                h::ExprKind::Call {
                    target: h::CallTarget::Host(h::HostCall::MapToArray(kind, projection)),
                    receiver: Some(Box::new(receiver)),
                    arguments: Vec::new(),
                },
                spread.span,
            )));
            return Ok(());
        }
        if let Some(parts) = self.tuple_parts(spread)? {
            return self.tuple_items(spread, parts, element, items);
        }
        if self.string_chars.is_none()
            && self.checked.host_calls.string_spreads.contains(
                &typeudon_frontend_registration::site::Site::of_oxc_expr(&spread.argument),
            )
        {
            return Err(typeudon_hir::Unsupported::ask(
                typeudon_hir::DYNAMIC_STRING_CHARS,
            ));
        }
        if let Some(element) = element
            && let Some(guarded) = self.guarded_spread(spread, element)?
        {
            items.push(guarded);
            return Ok(());
        }
        let value = self.expr(self.iterated(&spread.argument))?;
        // The elements of a Set are the keys of its map, spread as an array of them.
        let item = match self
            .checked
            .host_calls
            .set_spreads
            .get(&typeudon_frontend_registration::site::Site::of_oxc_expr(
                &spread.argument,
            ))
            .copied()
        {
            Some(kind) => h::ArrayItem::Spread(self.synthetic(
                h::ExprKind::Call {
                    target: h::CallTarget::Host(h::HostCall::MapToArray(
                        kind,
                        h::MapProjection::Keys,
                    )),
                    receiver: Some(Box::new(value)),
                    arguments: Vec::new(),
                },
                spread.span,
            )),
            None => h::ArrayItem::Spread(value),
        };
        items.push(item);
        Ok(())
    }
    pub(super) fn tuple_positions(&self, shape: h::ShapeId) -> usize {
        self.checked.object_facts.record_shapes[&shape]
            .fields
            .iter()
            .filter(|field| !matches!(field.role, FieldRole::TupleLength | FieldRole::TupleRest))
            .count()
    }
    /// The items the parts of a spread tuple stand for: an optional position gives zero or one.
    fn tuple_items(
        &mut self,
        spread: &SpreadElement<'_>,
        parts: Vec<TuplePart>,
        element: Option<h::ArrayElementKind>,
        items: &mut Vec<h::ArrayItem>,
    ) -> Result<()> {
        for part in parts {
            items.push(match part {
                TuplePart::Position(read) => h::ArrayItem::Element(read),
                TuplePart::Optional { read, position } => {
                    let Some(kind) = element else {
                        typeudon_hir::bail_unsupported!(
                            "a tuple with an optional element is spread into an array literal only: write `[...tuple]` first"
                        );
                    };
                    h::ArrayItem::Guarded {
                        test: self.tuple_covers(spread, position)?,
                        when: true,
                        value: read,
                        kind,
                    }
                }
                // Why a spread of the array itself: its length, density and element conversions
                // are then checked by the same copy as an array operand, before the next item runs.
                TuplePart::Rest(array) => h::ArrayItem::Spread(array),
            });
        }
        Ok(())
    }

    /// One checked branch of a handwritten guarded spread: a fresh direct array literal of the
    /// destination's element kind holding either nothing or one direct element expression.
    fn guarded_array_branch<'e, 'a>(
        &self,
        expression: &'e Expression<'a>,
        kind: h::ArrayElementKind,
    ) -> Option<Option<&'e Expression<'a>>> {
        let Expression::ArrayExpression(array) = wrappers::typed(expression) else {
            return None;
        };
        let site = Site::of_oxc_span(array.span);
        if self
            .checked
            .object_facts
            .record_literals
            .contains_key(&site)
        {
            return None;
        }
        let branch_kind = *self.checked.arrays.array_types.get(&site)?;
        if branch_kind != kind {
            return None;
        }
        match array.elements.as_slice() {
            [] => Some(None),
            [element] => {
                if matches!(
                    element,
                    ArrayExpressionElement::SpreadElement(_) | ArrayExpressionElement::Elision(_)
                ) {
                    return None;
                }
                Some(Some(element.as_expression()?))
            }
            _ => None,
        }
    }
    /// Project a handwritten conditional spread whose fresh literal branches choose at most one
    /// direct element of the destination kind, without building the intermediate arrays and
    /// conditional. Any other branch shape stays an ordinary spread.
    fn guarded_spread(
        &mut self,
        spread: &SpreadElement<'_>,
        element: h::ArrayElementKind,
    ) -> Result<Option<h::ArrayItem>> {
        let Expression::ConditionalExpression(conditional) = wrappers::typed(&spread.argument)
        else {
            return Ok(None);
        };
        let Some(yes) = self.guarded_array_branch(&conditional.consequent, element) else {
            return Ok(None);
        };
        let Some(no) = self.guarded_array_branch(&conditional.alternate, element) else {
            return Ok(None);
        };
        let (when, chosen) = match (yes, no) {
            (Some(value), None) => (true, value),
            (None, Some(value)) => (false, value),
            _ => return Ok(None),
        };
        let test = self.expr(&conditional.test)?;
        let value = self.expr(chosen)?;
        Ok(Some(h::ArrayItem::Guarded {
            test,
            when,
            value,
            kind: element,
        }))
    }
    /// `array` read as the record tuple its place expects: each position the array holds gets
    /// the element of that index, an omitted optional position gets `undefined`, and a record
    /// that holds its length gets the array's.
    pub(super) fn tuple_conversion(
        &mut self,
        array: h::Expr,
        conversion: TupleConversion,
        span: oxc_span::Span,
    ) -> Result<h::Expr> {
        let shape_fields = &self.checked.object_facts.record_shapes[&conversion.shape].fields;
        let length_field = shape_fields
            .iter()
            .find(|field| field.role == FieldRole::TupleLength)
            .map(|field| field.identity);
        let positions = self.tuple_positions(conversion.shape);
        let mut items = Vec::new();
        for index in 0..positions {
            let value = if index < conversion.length {
                self.tuple_array_position(&array, index, span)?
            } else {
                self.literal(h::Literal::Undefined, span)
            };
            self.tuple_item(
                &mut items,
                conversion.shape,
                index,
                conversion.length,
                value,
                span,
            )?;
        }
        if let Some(identity) = length_field {
            let length = self.literal(h::Literal::Number(conversion.length as f64), span);
            items.push(h::RecordItem::Field(h::FieldId(identity), length));
        }
        Ok(self.synthetic(
            h::ExprKind::Record {
                shape: conversion.shape,
                fields: items,
            },
            span,
        ))
    }
    pub(super) fn tuple_array_position(
        &mut self,
        array: &h::Expr,
        index: usize,
        span: oxc_span::Span,
    ) -> Result<h::Expr> {
        // Why a new node per read: expression ids are unique, and the analyses key on them.
        let h::ExprKind::Local(binding) = array.kind else {
            typeudon_hir::bail_unsupported!(
                "a tuple of one element type is converted to a tuple whose positions differ in type only from a local variable"
            );
        };
        let receiver = self.synthetic(h::ExprKind::Local(binding), span);
        let position = self.literal(h::Literal::Number(index as f64), span);
        Ok(self.synthetic(
            h::ExprKind::boundary_checked_index(receiver, position),
            span,
        ))
    }

    /// Both producers fill a dense prefix. Supplying undefined still initializes a property.
    fn tuple_item(
        &mut self,
        items: &mut Vec<h::RecordItem>,
        shape: h::ShapeId,
        index: usize,
        length: usize,
        value: h::Expr,
        span: oxc_span::Span,
    ) -> Result<()> {
        let field = &self.checked.object_facts.record_shapes[&shape].fields[index];
        let id = h::FieldId(field.identity);
        items.push(h::RecordItem::Field(id, value));
        if index >= length {
            typeudon_hir::ensure_supported!(
                field.role == FieldRole::TupleOptional(index),
                "a tuple literal initializes every required position"
            );
            let absent = self.literal(h::Literal::Boolean(false), span);
            items.push(h::RecordItem::Presence(id, absent));
        }
        Ok(())
    }

    /// The literal of a tuple whose elements differ in type: each position initializes the field
    /// of that index.
    pub(super) fn tuple_literal(
        &mut self,
        v: &ArrayExpression<'_>,
        shape: h::ShapeId,
    ) -> Result<h::ExprKind> {
        for (index, item) in v.elements.iter().enumerate() {
            let ArrayExpressionElement::SpreadElement(spread) = item else {
                continue;
            };
            let at = self.generated.tuple_spread_site(&spread.argument);
            let Some(segment) = self
                .checked
                .object_facts
                .tuple_literal_segments
                .get(&at)
                .filter(|segment| segment.may_append)
                .copied()
            else {
                continue;
            };
            // The shared length barrier prepares effectful prefix items first.
            // A second varying segment would need an independent snapshot.
            typeudon_hir::ensure_supported!(
                v.elements[..index]
                    .iter()
                    .all(|item| item.as_expression().is_some_and(reads_only))
                    && v.elements[index + 1..]
                        .iter()
                        .all(|item| !matches!(item, ArrayExpressionElement::SpreadElement(_))),
                "a tuple literal cannot spread a growing segment without ordered operands"
            );
            let receiver = self.expr(&spread.argument)?;
            let length = self.synthetic(
                h::ExprKind::Get {
                    target: h::FieldTarget::ArrayLength,
                    receiver: Some(Box::new(receiver)),
                },
                spread.span,
            );
            let initial = self.literal(h::Literal::Number(segment.initial as f64), spread.span);
            let test = self.synthetic(
                h::ExprKind::Binary {
                    operator: h::BinaryOperator::GreaterThan,
                    left: Box::new(length),
                    right: Box::new(initial),
                },
                spread.span,
            );
            let hoisted = self.hoisted.clone();
            let short = self.tuple_variant(v, shape, false)?;
            self.hoisted = hoisted;
            let long = self.tuple_variant(v, shape, true)?;
            return Ok(h::ExprKind::Conditional {
                test: Box::new(test),
                yes: Box::new(self.synthetic(long, v.span)),
                no: Box::new(self.synthetic(short, v.span)),
            });
        }
        self.tuple_variant(v, shape, false)
    }

    fn tuple_variant(
        &mut self,
        v: &ArrayExpression<'_>,
        shape: h::ShapeId,
        appended: bool,
    ) -> Result<h::ExprKind> {
        let contract = &self.checked.object_facts.record_shapes[&shape];
        let positions = self.tuple_positions(shape);
        let has_length = contract
            .fields
            .iter()
            .any(|field| field.role == FieldRole::TupleLength);
        let rest = contract
            .fields
            .iter()
            .find(|field| field.role == FieldRole::TupleRest)
            .map(|field| field.identity);
        let mut values = Vec::new();
        for item in v.elements.iter().take(if rest.is_some() {
            positions
        } else {
            v.elements.len()
        }) {
            match item {
                ArrayExpressionElement::SpreadElement(spread) => {
                    let at = self.generated.tuple_spread_site(&spread.argument);
                    let Some(&segment) = self
                        .checked
                        .object_facts
                        .tuple_literal_segments
                        .get(&at)
                        .filter(|_| rest.is_none())
                    else {
                        typeudon_hir::bail_unsupported!(
                            "a tuple literal cannot spread without a proven dense segment"
                        )
                    };
                    let array = self.expr(&spread.argument)?;
                    // Record fields evaluate in order. Keep these reads between the prefix
                    // and suffix, even when the suffix runs user code.
                    let count = segment.initial + usize::from(appended && segment.may_append);
                    for position in 0..count {
                        values.push(self.tuple_array_position(&array, position, spread.span)?);
                    }
                }
                ArrayExpressionElement::Elision(_) => {
                    typeudon_hir::bail_unsupported!("array holes syntax unsupported")
                }
                item => {
                    let expression = item.as_expression().ok_or_else(|| {
                        typeudon_hir::Unsupported::reject("unsupported tuple element".to_string())
                    })?;
                    values.push(self.expr(expression)?);
                }
            }
        }
        let mut length = values.len();
        typeudon_hir::ensure_supported!(
            length == positions || (has_length && length < positions),
            "a tuple literal initializes every position"
        );
        let mut fields = Vec::new();
        let mut values = values.into_iter();
        for index in 0..positions {
            let value = values
                .next()
                .unwrap_or_else(|| self.literal(h::Literal::Undefined, v.span));
            self.tuple_item(&mut fields, shape, index, length, value, v.span)?;
        }
        if let Some(identity) = rest {
            let element = *self
                .checked
                .object_facts
                .rest_tuple_literals
                .get(&Site::of_oxc_span(v.span))
                .ok_or_else(|| anyhow::anyhow!("a rest tuple literal has no array kind"))?;
            let mut items = Vec::new();
            for item in &v.elements[positions..] {
                items.push(match item {
                    ArrayExpressionElement::SpreadElement(_) => {
                        typeudon_hir::bail_unsupported!("a tuple literal cannot spread")
                    }
                    ArrayExpressionElement::Elision(_) => {
                        typeudon_hir::bail_unsupported!("array holes syntax unsupported")
                    }
                    _ => h::ArrayItem::Element(self.expr(item.as_expression().ok_or_else(
                        || {
                            typeudon_hir::Unsupported::reject(
                                "unsupported tuple element".to_string(),
                            )
                        },
                    )?)?),
                });
            }
            length += items.len();
            let array = self.synthetic(h::ExprKind::Array { element, items }, v.span);
            fields.push(h::RecordItem::Field(h::FieldId(identity), array));
        }
        if has_length {
            let field = self.checked.object_facts.record_shapes[&shape]
                .fields
                .iter()
                .find(|field| field.role == FieldRole::TupleLength)
                .ok_or_else(|| anyhow::anyhow!("tuple length is absent from its record shape"))?
                .identity;
            let length = self.synthetic(
                h::ExprKind::Literal(h::Literal::Number(length as f64)),
                v.span,
            );
            fields.push(h::RecordItem::Field(h::FieldId(field), length));
        }
        Ok(h::ExprKind::Record { shape, fields })
    }
    pub(super) fn template_literal(&mut self, v: &TemplateLiteral<'_>) -> Result<h::ExprKind> {
        let quasis = v
            .quasis
            .iter()
            .map(|q| {
                let cooked = q.value.cooked.as_ref().ok_or_else(|| {
                    typeudon_hir::Unsupported::reject("invalid template cooked string".to_string())
                })?;
                Ok(h::literals::StringLiteral::from_text_or_units(
                    cooked.as_str(),
                    || cooked.encode_utf16().collect(),
                ))
            })
            .collect::<Result<_>>()?;
        let expressions = v
            .expressions
            .iter()
            .map(|e| self.expr(e))
            .collect::<Result<_>>()?;
        Ok(h::ExprKind::Template {
            quasis,
            expressions,
        })
    }
}
