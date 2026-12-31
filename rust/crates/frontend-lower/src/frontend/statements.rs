use super::callbacks::CallbackLoop;
use super::*;
use crate::check::SourceOffset;
use oxc_allocator::UnstableAddress;
use typeudon_frontend_registration::site::InstancePosition;

struct RegexpMetadataCall<'r, 'a> {
    subject: &'r Expression<'a>,
    compiled: typeudon_frontend_regexp::regexp_program::Compiled,
    pattern_span: oxc_span::Span,
    stateful_receiver: Option<&'r Expression<'a>>,
}

struct CarriedMetadata {
    input: h::Expr,
    index: h::Expr,
    groups: Option<h::Expr>,
    present: h::Expr,
}

struct RegexpMatchValues {
    input: h::Expr,
    result: h::Expr,
    index: h::Expr,
    index_after_result: bool,
}

struct MatchAllLoop {
    iterable: h::Expr,
    bindings: Vec<h::Binding>,
    declarations: Vec<h::Stmt>,
    starts: h::Binding,
    counter: h::Binding,
    index: h::Binding,
    subject: h::Binding,
}

impl Builder<'_> {
    /// The local of a match binding's `groups`, in a program that reads any.
    fn regexp_groups_local(&mut self, ty: h::ValueType) -> Option<h::Binding> {
        let read = !self.checked.regexp_groups_patterns.is_empty()
            || self
                .checked
                .regexp_metadata_reads
                .values()
                .any(|member| *member == crate::check::RegexpMetadataMember::Groups);
        let Some(h::PayloadKind::Array(element)) = ty.payload else {
            return None;
        };
        read.then(|| {
            let base = self.next_binding;
            // Why not the binding's own type: the copy is never null, so a read from it needs
            // no proof of its own where the program has tested the match.
            self.binding(
                &format!("__typeudon_regexp_groups_{base}"),
                h::ValueType::array(element),
                true,
            )
        })
    }

    fn regexp_metadata_call<'r, 'a>(
        &self,
        kind: crate::check::RegexpMetadataKind,
        init: &'r Expression<'a>,
        pattern: &crate::check::ConstantPattern,
    ) -> Result<RegexpMetadataCall<'r, 'a>> {
        let Expression::CallExpression(call) = init.get_inner_expression() else {
            bail!("a regexp metadata binding is initialized by a call");
        };
        ensure!(
            !call.optional && call.type_arguments.is_none() && call.arguments.len() == 1,
            "a regexp metadata binding is a direct one-argument call"
        );
        let Expression::StaticMemberExpression(member) = &call.callee else {
            bail!("a regexp metadata binding is a member call");
        };
        ensure!(!member.optional, "a regexp metadata call is not optional");
        let subject = match kind {
            crate::check::RegexpMetadataKind::Match => &member.object,
            crate::check::RegexpMetadataKind::Exec => call.arguments[0]
                .as_expression()
                .ok_or_else(|| anyhow::anyhow!("exec metadata needs a subject"))?,
        };
        let (compiled, _) =
            typeudon_frontend_regexp::regexp_lower::compile_constant(pattern, true, true, true)
                .ok_or_else(|| {
                    typeudon_hir::Unsupported::reject(
                        "regexp metadata pattern is outside the matcher subset".to_string(),
                    )
                })?;
        // A held object's `lastIndex` is where its next `exec` starts.
        let stateful_receiver = (kind == crate::check::RegexpMetadataKind::Exec
            && pattern.held
            && (compiled.global || compiled.sticky))
            .then_some(&member.object);
        Ok(RegexpMetadataCall {
            subject,
            compiled,
            pattern_span: call.span,
            stateful_receiver,
        })
    }

    fn regexp_metadata_index(
        &mut self,
        call: &RegexpMetadataCall<'_, '_>,
        input: &h::Binding,
        span: oxc_span::Span,
    ) -> Result<h::Expr> {
        let items = call
            .compiled
            .program
            .iter()
            .map(|instruction| {
                h::ArrayItem::Element(self.literal(
                    h::Literal::Number(f64::from(*instruction)),
                    call.pattern_span,
                ))
            })
            .collect();
        let program = self.synthetic(
            h::ExprKind::Array {
                element: h::ArrayElementKind::Scalar(h::ScalarKind::Number),
                items,
            },
            call.pattern_span,
        );
        let subject = self.synthetic(h::ExprKind::Local(input.id), span);
        let (function, groups) = if call.compiled.backtracks {
            (self.regexp_search_groups, true)
        } else {
            (self.regexp_search, false)
        };
        let function =
            function.ok_or_else(|| anyhow::anyhow!("regexp metadata search helper is missing"))?;
        let mut arguments = vec![program, subject];
        if groups {
            arguments.push(self.synthetic(
                h::ExprKind::Literal(h::Literal::Number((2 * (call.compiled.groups + 1)) as f64)),
                call.pattern_span,
            ));
        }
        Ok(self.synthetic(
            h::ExprKind::Call {
                target: h::CallTarget::Project {
                    function,
                    kind: h::CallableKind::FreeFunction,
                    shape: None,
                },
                receiver: None,
                arguments,
            },
            span,
        ))
    }

    fn ensure_lexical(d: &VariableDeclaration<'_>) -> Result<()> {
        typeudon_hir::ensure_supported!(
            matches!(
                d.kind,
                VariableDeclarationKind::Const | VariableDeclarationKind::Let
            ),
            "var declarations unsupported"
        );
        Ok(())
    }
    fn reserve_scope_binding(
        &mut self,
        id: &BindingIdentifier<'_>,
        ty: h::ValueType,
        mutable: bool,
    ) -> Result<h::Binding> {
        let b = self.binding(id.name.as_str(), ty, mutable);
        typeudon_hir::ensure_supported!(
            self.scopes
                .last_mut()
                .unwrap()
                .insert(id.name.to_string(), b.clone())
                .is_none(),
            "duplicate lexical binding"
        );
        Ok(b)
    }

    fn groups_pattern_entries<'p, 'a>(
        pattern: &'p ObjectPattern<'a>,
    ) -> Result<
        Vec<(
            String,
            &'p BindingIdentifier<'a>,
            Option<&'p Expression<'a>>,
        )>,
    > {
        let mut entries = Vec::new();
        for property in &pattern.properties {
            if property.computed {
                return Err(unsupported(
                    "a computed groups member is unsupported".to_owned(),
                    property.span,
                ));
            }
            let PropertyKey::StaticIdentifier(key) = &property.key else {
                return Err(unsupported(
                    "a groups member needs a static name".to_owned(),
                    property.span,
                ));
            };
            let (id, default) = match &property.value {
                BindingPattern::BindingIdentifier(id) => {
                    let id: &BindingIdentifier<'_> = id;
                    (id, None)
                }
                BindingPattern::AssignmentPattern(assigned) => {
                    let BindingPattern::BindingIdentifier(id) = &assigned.left else {
                        return Err(unsupported(
                            "a nested groups pattern is unsupported".to_owned(),
                            property.span,
                        ));
                    };
                    let id: &BindingIdentifier<'_> = id;
                    (id, Some(&assigned.right))
                }
                _ => {
                    return Err(unsupported(
                        "a nested groups pattern is unsupported".to_owned(),
                        property.span,
                    ));
                }
            };
            entries.push((key.name.to_string(), id, default));
        }
        Ok(entries)
    }

    fn reserve_regexp_groups_pattern(
        &mut self,
        kind: &crate::check::RegexpGroupsPattern,
        mutable: bool,
        pattern: &ObjectPattern<'_>,
        out: &mut Vec<h::Binding>,
    ) -> Result<()> {
        let entries = Self::groups_pattern_entries(pattern)?;
        match kind {
            crate::check::RegexpGroupsPattern::Alias { target } => {
                let [(_, id, None)] = entries.as_slice() else {
                    return Err(unsupported(
                        "a groups alias pattern takes one binding".to_owned(),
                        pattern.span,
                    ));
                };
                if InstancePosition::from_oxc(id.span.start) != *target {
                    return Err(unsupported(
                        "the groups alias binding differs from its checked binding".to_owned(),
                        id.span,
                    ));
                }
                let mut ty =
                    h::ValueType::array(h::ArrayElementKind::Scalar(h::ScalarKind::String));
                ty.undefined = true;
                let ty = self
                    .checked
                    .locals
                    .local_types
                    .get(&typeudon_frontend_registration::site::Site::of_oxc_binding(
                        id,
                    ))
                    .copied()
                    .unwrap_or(ty);
                out.push(self.reserve_scope_binding(id, ty, mutable)?);
            }
            crate::check::RegexpGroupsPattern::Fields { .. } => {
                let ty = h::ValueType::array(h::ArrayElementKind::Scalar(h::ScalarKind::String));
                let root = self.binding(
                    &format!("__typeudon_regexp_groups_{}", self.next_binding),
                    ty,
                    true,
                );
                self.regexp_groups_pattern_roots
                    .insert(InstancePosition::from_oxc(pattern.span.start), root.clone());
                out.push(root);
                for (_, id, default) in entries {
                    if default.is_some() {
                        let mut ty = h::ValueType::plain(h::ScalarKind::String);
                        ty.undefined = true;
                        let temp = self.binding(
                            &format!("__typeudon_regexp_group_{}", self.next_binding),
                            ty,
                            true,
                        );
                        self.regexp_groups_default_temps
                            .insert(InstancePosition::from_oxc(id.span.start), temp.clone());
                        out.push(temp);
                    }
                    let ty = self
                        .checked
                        .locals
                        .local_types
                        .get(&typeudon_frontend_registration::site::Site::of_oxc_binding(
                            id,
                        ))
                        .copied()
                        .unwrap_or_else(|| h::ValueType::plain(h::ScalarKind::String));
                    out.push(self.reserve_scope_binding(id, ty, mutable)?);
                }
            }
        }
        Ok(())
    }

    fn binding_type(&mut self, id: &BindingIdentifier<'_>) -> Result<h::ValueType> {
        let ty = if let Some(g) = id
            .symbol_id
            .get()
            .and_then(|s| self.generated.locals.get(&s))
        {
            use crate::tsnormalize::SyntheticBinding;
            match *g {
                SyntheticBinding::Native(kind) => h::ValueType::native(kind),
                SyntheticBinding::FirstPass => h::ValueType::plain(h::ScalarKind::Boolean),
                SyntheticBinding::TemplateStrings => {
                    h::ValueType::array(h::ArrayElementKind::Scalar(h::ScalarKind::String))
                }
                SyntheticBinding::FunctionValue { view }
                | SyntheticBinding::ViewDestructureRoot { view } => h::ValueType::view(view),
                SyntheticBinding::Spilled { origin, value } => self.spilled_type(origin, value)?,
                SyntheticBinding::ConvertedText => h::ValueType::plain(h::ScalarKind::String),
                SyntheticBinding::Receiver(receiver) => receiver.storage_type(self.checked)?,
                SyntheticBinding::Constructed { origin, shape } => {
                    ensure!(
                        !origin.is_empty()
                            && self
                                .checked
                                .object_facts
                                .object_new_shapes
                                .get(&InstancePosition::from_oxc(origin.start))
                                == Some(&shape),
                        "synthetic binding lacks a construction origin"
                    );
                    // A built base is also its view type: the `new` initializer is coerced to
                    // that view, so the binding that holds it has the view as its type too.
                    if let Some(view) = self
                        .checked
                        .view_facts
                        .class_views
                        .iter()
                        .find(|(_, class)| class.base == shape)
                        .map(|(view, _)| *view)
                    {
                        h::ValueType::view(view)
                    } else {
                        h::ValueType::object(shape)
                    }
                }
                SyntheticBinding::DestructureRoot { origin } => h::ValueType::object(
                    *self
                        .checked
                        .locals
                        .destructuring_shapes
                        .get(&origin)
                        .ok_or_else(|| anyhow::anyhow!("destructuring root lacks checked shape"))?,
                ),
                SyntheticBinding::ArrayDestructureRoot { origin } => *self
                    .checked
                    .locals
                    .array_pattern_roots
                    .get(&origin)
                    .ok_or_else(|| {
                        anyhow::anyhow!("array destructuring root lacks checked type")
                    })?,
                SyntheticBinding::ArrayElementValue { origin, index }
                    if let Some(&field) = self
                        .checked
                        .locals
                        .array_pattern_fields
                        .get(&origin)
                        .and_then(|positions| positions.get(index)) =>
                {
                    // An optional position that was never written reads `undefined`.
                    h::ValueType {
                        undefined: true,
                        ..field
                    }
                }
                SyntheticBinding::ArrayElementValue { origin, .. } => {
                    let root = self
                        .checked
                        .locals
                        .array_pattern_roots
                        .get(&origin)
                        .ok_or_else(|| {
                            anyhow::anyhow!("array destructuring root lacks checked type")
                        })?;
                    let Some(h::PayloadKind::Array(kind)) = root.payload else {
                        bail!("an array pattern with defaults reads an array");
                    };
                    // Why `null` joins it: a default applies to `undefined` only, so a stored
                    // `null` element reaches the temporary.
                    h::ValueType {
                        undefined: true,
                        null: kind.null_payload(),
                        ..kind.value_type()
                    }
                }
                SyntheticBinding::DestructureValue { property } => {
                    self.checked
                        .locals
                        .destructuring_fields
                        .get(&property)
                        .ok_or_else(|| anyhow::anyhow!("destructuring value lacks checked field"))?
                        .1
                }
            }
        } else {
            *self
                .checked
                .locals
                .local_types
                .get(&typeudon_frontend_registration::site::Site::of_oxc_binding(id))
                .ok_or_else(|| {
                    if self.generated.unlifted_lexical_binding(id.unstable_address()) {
                        typeudon_hir::Unsupported::reject_at(
                            h::Origin { start: id.span.start, end: id.span.end },
                            "a direct local function reads an enclosing lexical declaration that the shared lift cannot carry",
                        )
                    } else if self.checked.locals.deferred_callable_storage.contains(
                        &typeudon_frontend_registration::site::Site::of_oxc_binding(id),
                    ) {
                        typeudon_hir::Unsupported::reject_at(
                            h::Origin { start: id.span.start, end: id.span.end },
                            "a deferred local callable has no proven direct lift or held representation",
                        )
                    } else {
                        anyhow::anyhow!("binding {} lacks checked type", id.name)
                    }
                })?
        };
        Ok(ty)
    }

    /// What the consumer of a generator observes, for a variable that hands it an element of the
    /// array the generator walks.
    fn observed_element(
        &self,
        id: &oxc_ast::ast::BindingIdentifier<'_>,
    ) -> Option<h::IterationObservation> {
        id.symbol_id
            .get()
            .and_then(|symbol| self.generated.observed_elements.get(&symbol))
            .copied()
    }

    pub(super) fn reserve(&mut self, d: &VariableDeclaration<'_>) -> Result<Vec<h::Binding>> {
        Self::ensure_lexical(d)?;
        let mut out = Vec::new();
        for v in &d.declarations {
            if let BindingPattern::ObjectPattern(pattern) = &v.id
                && let Some(kind) = self
                    .checked
                    .regexp_groups_patterns
                    .get(&InstancePosition::from_oxc(pattern.span.start))
                    .cloned()
            {
                self.reserve_regexp_groups_pattern(
                    &kind,
                    d.kind != VariableDeclarationKind::Const,
                    pattern,
                    &mut out,
                )?;
                continue;
            }
            let BindingPattern::BindingIdentifier(id) = &v.id else {
                return Err(unsupported("destructuring unsupported".to_owned(), v.span));
            };
            if self
                .checked
                .set_iterators
                .declarations
                .contains(&SourceOffset(v.span.start))
            {
                out.extend(self.reserve_set_iterator(v, id)?);
                continue;
            }
            if self
                .checked
                .set_iterators
                .results
                .contains_key(&SourceOffset(v.span.start))
            {
                out.extend(self.reserve_set_result(v, id)?);
                continue;
            }
            let mut ty = self.binding_type(id)?;
            if self.observed_element(id).is_some() {
                ty.undefined = true;
            }
            let b = self.binding(
                id.name.as_str(),
                ty,
                d.kind != VariableDeclarationKind::Const,
            );
            self.reserve_regexp_match_locals(
                InstancePosition::from_oxc(id.span.start),
                &b,
                &mut out,
            )?;
            if self.checked.locals.never_locals.contains(
                &typeudon_frontend_registration::site::Site::of_oxc_binding(id),
            ) {
                self.never_bindings.insert(b.id);
            }
            typeudon_hir::ensure_supported!(
                self.scopes
                    .last_mut()
                    .unwrap()
                    .insert(id.name.to_string(), b.clone())
                    .is_none(),
                "duplicate lexical binding"
            );
            if let Some(crate::tsnormalize::SyntheticBinding::ArrayDestructureRoot { origin }) = id
                .symbol_id
                .get()
                .and_then(|s| self.generated.locals.get(&s))
                && let Some(&length) = self.checked.tuple_pattern_roots.get(origin)
            {
                self.tuple_roots.insert(b.id, length as usize);
            }
            if self
                .checked
                .set_iterators
                .live_sets
                .contains(&SourceOffset(v.span.start))
            {
                let held = out.len();
                out.extend(self.reserve_live_set(SourceOffset(v.span.start), id, &b)?);
                out.insert(held, b);
                continue;
            }
            out.push(b);
        }
        Ok(out)
    }
    /// The locals kept beside the variable `binding`, declared at `start`, where it carries a
    /// match.
    fn reserve_regexp_match_locals(
        &mut self,
        start: InstancePosition,
        binding: &h::Binding,
        out: &mut Vec<h::Binding>,
    ) -> Result<()> {
        if self.temporary_scopes == 0 {
            return Ok(());
        }
        let Some((patterns, includes_plain)) = self
            .checked
            .regexp_match_holders
            .get(&start)
            .and_then(|origins| origins.records())
        else {
            return Ok(());
        };
        let mut groups_of = Vec::new();
        for pattern in patterns {
            let (compiled, _) =
                typeudon_frontend_regexp::regexp_lower::compile_constant(pattern, true, true, true)
                    .ok_or_else(|| {
                        typeudon_hir::Unsupported::reject(
                            "regexp metadata pattern is outside the matcher subset".to_string(),
                        )
                    })?;
            groups_of.push(compiled.names);
        }
        // A plain array cannot provide a named-group snapshot. Keep the existing
        // refusal for incompatible group layouts even when only one pattern has names.
        if includes_plain {
            groups_of.push(Vec::new());
        }
        groups_of.dedup();
        let names = (groups_of.len() == 1).then(|| groups_of.remove(0));
        let base = self.next_binding;
        let input = self.binding(
            &format!("__typeudon_regexp_input_{base}"),
            h::ValueType::plain(h::ScalarKind::String),
            true,
        );
        let index = self.binding(
            &format!("__typeudon_regexp_index_{}", base + 1),
            h::ValueType::plain(h::ScalarKind::Number),
            true,
        );
        let present = includes_plain.then(|| {
            self.binding(
                &format!("__typeudon_regexp_present_{base}"),
                h::ValueType::plain(h::ScalarKind::Boolean),
                true,
            )
        });
        let named = names.as_ref().is_some_and(|names| !names.is_empty());
        let groups = named
            .then(|| self.regexp_groups_local(binding.declared))
            .flatten();
        let base = self.next_binding;
        let result = self.binding(
            &format!("__typeudon_regexp_result_{base}"),
            binding.declared,
            true,
        );
        out.extend(present.clone());
        out.extend([input.clone(), index.clone()]);
        out.extend(groups.clone());
        out.push(result.clone());
        self.regexp_match_locals.insert(
            start,
            RegexpMatchLocals {
                present,
                binding: binding.clone(),
                input,
                index,
                groups,
                result,
                names,
            },
        );
        Ok(())
    }

    /// The locals beside the variable declared at `start`, where its name still means it here.
    pub(super) fn regexp_match_visible(
        &self,
        start: InstancePosition,
    ) -> Option<RegexpMatchLocals> {
        let locals = self.regexp_match_locals.get(&start)?;
        let visible = self.lookup(&locals.binding.name).ok()?;
        (visible.id == locals.binding.id).then(|| locals.clone())
    }

    /// What the declaration or write at `target` gives `binding`, where it carries a match.
    pub(super) fn regexp_match_write(
        &self,
        target: InstancePosition,
        binding: h::BindingId,
    ) -> Option<(RegexpMatchLocals, crate::check::RegexpMatchSource)> {
        let (holder, source) = self.checked.regexp_match_writes.get(&target)?;
        let locals = self.regexp_match_visible(*holder)?;
        (locals.binding.id == binding).then(|| (locals, source.clone()))
    }

    /// The subject, result and index of the match or `exec` call `init`, whose values are stored
    /// in that order except that a stateful `exec` gives its index after its result.
    fn regexp_match_call_values(
        &mut self,
        init: &Expression<'_>,
        subject_binding: &h::Binding,
        call: &crate::check::RegexpMatchCall,
        span: oxc_span::Span,
    ) -> Result<RegexpMatchValues> {
        let metadata = self.regexp_metadata_call(call.kind, init, &call.pattern)?;
        let stateful_receiver = metadata.stateful_receiver;
        let input = self.expr(metadata.subject)?;
        let result = if call.pattern.held
            && call.kind == crate::check::RegexpMetadataKind::Exec
            && stateful_receiver.is_none()
        {
            let subject = self.synthetic(h::ExprKind::Local(subject_binding.id), span);
            self.regexp_metadata_result_call(call.kind, &metadata.compiled, subject, span)?
        } else {
            // Why the call reads `input`: the subject was evaluated into it.
            let span = metadata.subject.span();
            let key = (span.start, span.end);
            self.held_operands.insert(key, subject_binding.id);
            let lowered = self.expr(init)?;
            ensure!(
                self.held_operands.remove(&key).is_none(),
                "a match call did not take its evaluated subject"
            );
            lowered
        };
        let index = if let Some(receiver) = stateful_receiver {
            self.regexp_value_exec_index_call(receiver, span)?
        } else {
            self.regexp_metadata_index(&metadata, subject_binding, span)?
        };
        Ok(RegexpMatchValues {
            input,
            result,
            index,
            index_after_result: stateful_receiver.is_some(),
        })
    }

    /// The declarations of a variable that carries the match its initializer calls for.
    fn regexp_match_call_declarations(
        &mut self,
        v: &VariableDeclarator<'_>,
        init: &Expression<'_>,
        locals: RegexpMatchLocals,
        call: &crate::check::RegexpMatchCall,
    ) -> Result<Vec<h::Declaration>> {
        let values = self.regexp_match_call_values(init, &locals.input, call, v.span)?;
        let locals_result = locals.result;
        let groups = locals.groups.map(|groups| h::Declaration {
            initializer: self.regexp_groups_copy(&locals.binding, &groups, v.span),
            binding: groups,
        });
        let input = h::Declaration {
            binding: locals.input,
            initializer: values.input,
        };
        let index = h::Declaration {
            binding: locals.index,
            initializer: values.index,
        };
        let binding = h::Declaration {
            binding: locals.binding.clone(),
            initializer: values.result,
        };
        let mut declarations = if values.index_after_result {
            vec![input, binding, index]
        } else {
            vec![input, index, binding]
        };
        declarations.extend(groups);
        if let Some(binding) = locals.present {
            declarations.push(h::Declaration {
                binding,
                initializer: self.literal(h::Literal::Boolean(true), v.span),
            });
        }
        declarations.push(self.regexp_match_held_declaration(
            &locals.binding,
            locals_result,
            v.span,
        ));
        Ok(declarations)
    }

    /// The first value of the local that holds a written value: the variable's own, so that the
    /// local holds the arrays the variable does.
    fn regexp_match_held_declaration(
        &mut self,
        of: &h::Binding,
        binding: h::Binding,
        span: oxc_span::Span,
    ) -> h::Declaration {
        h::Declaration {
            initializer: self.read(of, span),
            binding,
        }
    }

    /// The input, index and groups that a variable takes from another one, or from `null` or
    /// `undefined`, which leaves nothing to read.
    fn regexp_match_carried(
        &mut self,
        locals: &RegexpMatchLocals,
        source: &crate::check::RegexpMatchSource,
        span: oxc_span::Span,
    ) -> Result<CarriedMetadata> {
        let from = match source {
            crate::check::RegexpMatchSource::Copy(from) => Some(
                self.regexp_match_visible(*from)
                    .ok_or_else(|| anyhow::anyhow!("a copied match lacks its locals"))?,
            ),
            crate::check::RegexpMatchSource::Absent | crate::check::RegexpMatchSource::Plain => {
                None
            }
            crate::check::RegexpMatchSource::Call(_)
            | crate::check::RegexpMatchSource::Element(_) => {
                bail!("a match is carried from a variable or from nothing")
            }
        };
        let input = match &from {
            Some(from) => self.synthetic(h::ExprKind::Local(from.input.id), span),
            None => self.literal(h::Literal::String(String::new()), span),
        };
        let index = match &from {
            Some(from) => self.synthetic(h::ExprKind::Local(from.index.id), span),
            None => self.literal(h::Literal::Number(0.0), span),
        };
        let groups = locals.groups.as_ref().map(|groups| {
            match from.as_ref().and_then(|from| from.groups.as_ref()) {
                Some(held) => self.synthetic(h::ExprKind::Local(held.id), span),
                None => self.regexp_groups_none(groups, span),
            }
        });
        let present = match from.as_ref().and_then(|from| from.present.as_ref()) {
            Some(binding) => self.read(binding, span),
            None => self.literal(h::Literal::Boolean(from.is_some()), span),
        };
        Ok(CarriedMetadata {
            input,
            index,
            groups,
            present,
        })
    }

    fn regexp_match_carried_declarations(
        &mut self,
        locals: &RegexpMatchLocals,
        source: &crate::check::RegexpMatchSource,
        span: oxc_span::Span,
    ) -> Result<Vec<h::Declaration>> {
        let CarriedMetadata {
            input,
            index,
            groups,
            present,
        } = self.regexp_match_carried(locals, source, span)?;
        let mut declarations = vec![
            h::Declaration {
                binding: locals.input.clone(),
                initializer: input,
            },
            h::Declaration {
                binding: locals.index.clone(),
                initializer: index,
            },
        ];
        if let Some(binding) = locals.present.clone() {
            declarations.push(h::Declaration {
                binding,
                initializer: present,
            });
        }
        if let (Some(binding), Some(initializer)) = (locals.groups.clone(), groups) {
            declarations.push(h::Declaration {
                binding,
                initializer,
            });
        }
        Ok(declarations)
    }

    /// A boolean that stores `assignment` where it is evaluated. Why not the array itself as the
    /// helper's argument: its parameter would have to hold every match array of the program.
    fn stored_test(&mut self, assignment: h::Expr, span: oxc_span::Span) -> h::Expr {
        let null = self.literal(h::Literal::Null, span);
        self.synthetic(
            h::ExprKind::Binary {
                operator: h::BinaryOperator::StrictInequality,
                left: Box::new(assignment),
                right: Box::new(null),
            },
            span,
        )
    }

    /// `v`, which stores a match, or another variable's, into a variable that carries one.
    /// `None` for `null` and `undefined`, which leave nothing to read.
    ///
    /// Why a helper call: what is kept beside the variable is stored within the expression, whose
    /// value is the assigned one, and the arguments of a call are evaluated in order. Why the
    /// value is read from a local and not returned by the helper: it has the variable's own type.
    pub(super) fn regexp_match_assignment(
        &mut self,
        locals: &RegexpMatchLocals,
        source: &crate::check::RegexpMatchSource,
        v: &AssignmentExpression<'_>,
    ) -> Result<Option<h::ExprKind>> {
        let span = v.span;
        let held = &locals.result;
        let (subject, result, metadata) = match source {
            crate::check::RegexpMatchSource::Absent => return Ok(None),
            crate::check::RegexpMatchSource::Call(call) => {
                // A throwing RHS must leave the old match and all its members together.
                let temp =
                    self.temporary_value("__typeudon_regexp_subject", Some(locals.input.declared))?;
                let values = self.regexp_match_call_values(&v.right, &temp, call, span)?;
                let groups = locals
                    .groups
                    .as_ref()
                    .map(|groups| self.regexp_groups_copy(held, groups, span));
                let subject = self.assign_value(&temp, values.input, span);
                (
                    subject,
                    values.result,
                    CarriedMetadata {
                        input: self.read(&temp, span),
                        index: values.index,
                        groups,
                        present: self.literal(h::Literal::Boolean(true), span),
                    },
                )
            }
            crate::check::RegexpMatchSource::Copy(_) | crate::check::RegexpMatchSource::Plain => {
                let metadata = self.regexp_match_carried(locals, source, span)?;
                (
                    self.literal(h::Literal::String(String::new()), span),
                    self.expr(&v.right)?,
                    metadata,
                )
            }
            crate::check::RegexpMatchSource::Element(_) => {
                bail!("an element of `matchAll` is given to its loop's variable alone")
            }
        };
        let CarriedMetadata {
            input,
            index,
            groups,
            present,
        } = metadata;
        let result = self.assign_value(held, result, span);
        let result = self.stored_test(result, span);
        let input = self.assign_value(&locals.input, input, span);
        let present = match &locals.present {
            Some(binding) => self.assign_value(binding, present, span),
            None => present,
        };
        let index = self.assign_value(&locals.index, index, span);
        let groups = match (&locals.groups, groups) {
            (Some(binding), Some(value)) => {
                let groups = self.assign_value(binding, value, span);
                self.stored_test(groups, span)
            }
            _ => self.literal(h::Literal::Boolean(false), span),
        };
        let function = self
            .regexp_held
            .ok_or_else(|| anyhow::anyhow!("regexp held helper is missing"))?;
        let stored = h::ExprKind::Call {
            target: h::CallTarget::Project {
                function,
                kind: h::CallableKind::FreeFunction,
                shape: None,
            },
            receiver: None,
            arguments: vec![subject, result, input, present, index, groups],
        };
        let kind = self.then_read(stored, held, span);
        let value = self.synthetic(kind, span);
        Ok(Some(h::ExprKind::Assign {
            operator: h::AssignmentOperator::Assign,
            target: h::Place::Local(locals.binding.id),
            value: Box::new(value),
        }))
    }

    pub(super) fn declarations(
        &mut self,
        d: &VariableDeclaration<'_>,
    ) -> Result<Vec<h::Declaration>> {
        d.declarations
            .iter()
            .map(|v| {
                if let BindingPattern::ObjectPattern(pattern) = &v.id {
                    let Some(kind) = self
                        .checked
                        .regexp_groups_patterns
                        .get(&InstancePosition::from_oxc(pattern.span.start))
                        .cloned()
                    else {
                        return Err(unsupported("destructuring unsupported".to_owned(), v.span));
                    };
                    return self.regexp_groups_pattern_declarations(
                        d.kind,
                        v,
                        pattern,
                        &kind,
                    );
                }
                let BindingPattern::BindingIdentifier(id) = &v.id else {
                    return Err(unsupported("destructuring unsupported".to_owned(), v.span));
                };
                if self
                    .checked
                    .set_iterators
                    .declarations
                    .contains(&SourceOffset(v.span.start))
                {
                    return self.set_iterator_declarations(v);
                }
                if self
                    .checked
                    .set_iterators
                    .results
                    .contains_key(&SourceOffset(v.span.start))
                {
                    return self.set_result_declarations(v);
                }
                let binding = self.lookup(id.name.as_str())?.clone();
                let Some(init) = v.init.as_ref() else {
                    // Ordered branches assign before use. An explicit void initializer
                    // would constrain the printed local to undefined in strict TS.
                    use crate::tsnormalize::SyntheticBinding;
                    let generated = id.symbol_id.get().and_then(|symbol| self.generated.locals.get(&symbol));
                    if matches!(generated, Some(SyntheticBinding::Spilled { .. }))
                        || binding.declared.undefined && matches!(generated, Some(SyntheticBinding::Receiver(_)))
                    {
                        let initializer = self.synthetic(h::ExprKind::Literal(h::Literal::Undefined), v.span);
                        return Ok(vec![h::Declaration { binding, initializer }]);
                    }
                    return Err(unsupported(
                        "a local declaration needs an initial value: write `let x = ...` or give the type `| undefined` and start from undefined".to_owned(),
                        v.span,
                    ));
                };
                if let Some((locals, source)) =
                    self.regexp_match_write(InstancePosition::from_oxc(id.span.start), binding.id)
                {
                    match source {
                        crate::check::RegexpMatchSource::Call(call) => {
                            return self.regexp_match_call_declarations(v, init, locals, &call);
                        }
                        source => {
                            let mut declarations =
                                self.regexp_match_carried_declarations(&locals, &source, v.span)?;
                            let initializer = self.expr(init)?;
                            let held = self.regexp_match_held_declaration(
                                &binding,
                                locals.result,
                                v.span,
                            );
                            declarations.push(h::Declaration {
                                binding,
                                initializer,
                            });
                            declarations.push(held);
                            return Ok(declarations);
                        }
                    }
                }
                let rest = self
                    .checked
                    .locals
                    .object_rests
                    .get(&typeudon_frontend_registration::site::Site::of_oxc_binding(id))
                    .cloned();
                let initializer = if let Some(rest) = rest {
                    self.object_rest_initializer(init, &rest, v.span)?
                } else if id.symbol_id.get().is_some_and(|symbol| {
                    matches!(
                        self.generated.locals.get(&symbol),
                        Some(crate::tsnormalize::SyntheticBinding::TemplateStrings)
                    )
                }) {
                    // Why not `self.expr`: the literal was written by the normalization, so the
                    // checker has no fact for it; it holds string literals and nothing else.
                    self.frozen_arrays.push(binding.id);
                    self.template_strings(init, v.span)?
                } else {
                    self.expr(init)?
                };
                let initializer = if d.kind == VariableDeclarationKind::Const
                    && v.type_annotation.is_none()
                    && self.checked.locals.local_types.get(&typeudon_frontend_registration::site::Site::of_oxc_binding(id))
                        == Some(&binding.declared)
                    && !id.symbol_id.get().is_some_and(|symbol| self.generated.locals.contains_key(&symbol))
                {
                    self.stored_view_snapshot(initializer, binding.declared, init.span())
                } else {
                    initializer
                };
                // A `const` that holds a bigint literal is read as that literal where an operator
                // needs it; TypeScript has fixed its value.
                if d.kind == VariableDeclarationKind::Const
                    && v.type_annotation.as_ref().is_none_or(|annotation| {
                        matches!(annotation.type_annotation, TSType::TSBigIntKeyword(_))
                    })
                {
                    let value_expression = super::expressions::transparent(init);
                    let value = match value_expression {
                        Expression::BigIntLiteral(literal) => {
                            self.bigint_literal(value_expression, literal).ok()
                        }
                        Expression::UnaryExpression(unary)
                            if unary.operator == oxc_syntax::operator::UnaryOperator::UnaryNegation =>
                        {
                            match super::expressions::transparent(&unary.argument) {
                                Expression::BigIntLiteral(literal) => {
                                    crate::frontend::declarations::bigint_decimal(literal, true)
                                        .ok()
                                        .map(h::Literal::BigInt)
                                }
                                _ => None,
                            }
                        }
                        _ => None,
                    };
                    if let Some(value) = value {
                        self.bigint_constants.insert(binding.id, value);
                    }
                }
                if matches!(initializer.kind, h::ExprKind::Index(_))
                    && matches!(binding.declared.payload, Some(h::PayloadKind::Object(_)))
                    && !binding.declared.nullable()
                {
                    self.element_locals.insert(binding.id);
                }
                if !binding.mutable
                    && self.generated.ordinary_scalar_binding(id.unstable_address())
                    && let Some(value) = h::constant::evaluate(&initializer, &mut |leaf| {
                        self.literals.ordinary_constants.get(&leaf.id).cloned()
                    })
                    && matches!(value, h::constant::Constant::Number(_) | h::constant::Constant::Boolean(_) | h::constant::Constant::String(_))
                {
                    self.ordinary_constant_bindings.insert(binding.id, (id.unstable_address(), value));
                }
                Ok(vec![h::Declaration {
                    binding,
                    initializer,
                }])
            })
            .collect::<Result<Vec<_>>>()
            .map(|declarations| declarations.into_iter().flatten().collect())
    }

    fn object_rest_initializer(
        &mut self,
        init: &Expression<'_>,
        rest: &check::ObjectRest,
        span: Span,
    ) -> Result<h::Expr> {
        // `...rest` of an object pattern: a record of its own holding copies of the
        // fields of the source that the pattern did not name. The initializer is the
        // object literal of reads that the normalized program spells out; its facts
        // are not the checker's, so the reads are built from the shapes here, from
        // the record the literal's first read names.
        let Expression::ObjectExpression(literal) = init else {
            return Err(unsupported(
                "an object rest is declared from its copy".to_owned(),
                span,
            ));
        };
        let source = literal
            .properties
            .iter()
            .find_map(|property| match property {
                ObjectPropertyKind::ObjectProperty(property) => match &property.value {
                    Expression::StaticMemberExpression(member) => Some(&member.object),
                    _ => None,
                },
                _ => None,
            })
            .ok_or_else(|| unsupported("an object rest copies a record".to_owned(), span))?;
        let mut fields = Vec::new();
        for copy in &rest.copies {
            let receiver = self.expr(source)?;
            let read = self.synthetic(
                h::ExprKind::Get {
                    target: h::FieldTarget::Object {
                        shape: rest.source,
                        field: h::FieldId(copy.from),
                    },
                    receiver: Some(Box::new(receiver)),
                },
                span,
            );
            fields.push(h::RecordItem::Field(h::FieldId(copy.to), read));
        }
        self.copied_shapes.insert(rest.shape);
        Ok(self.synthetic(
            h::ExprKind::Record {
                shape: rest.shape,
                fields,
            },
            span,
        ))
    }

    fn regexp_groups_pattern_declarations(
        &mut self,
        _kind: VariableDeclarationKind,
        v: &VariableDeclarator<'_>,
        pattern: &ObjectPattern<'_>,
        kind: &crate::check::RegexpGroupsPattern,
    ) -> Result<Vec<h::Declaration>> {
        let Some(init) = v.init.as_ref() else {
            return Err(unsupported(
                "a groups pattern needs an initializer".to_owned(),
                v.span,
            ));
        };
        let entries = Self::groups_pattern_entries(pattern)?;
        match kind {
            crate::check::RegexpGroupsPattern::Alias { target } => {
                let [(_, id, None)] = entries.as_slice() else {
                    return Err(unsupported(
                        "a groups alias pattern takes one binding".to_owned(),
                        pattern.span,
                    ));
                };
                ensure!(
                    InstancePosition::from_oxc(id.span.start) == *target,
                    "groups alias binding differs from its fact"
                );
                let binding = self.lookup(id.name.as_str())?;
                let Expression::Identifier(_) = init.get_inner_expression() else {
                    return Err(unsupported(
                        "a groups alias pattern takes a match binding".to_owned(),
                        pattern.span,
                    ));
                };
                let origin = *self
                    .checked
                    .regexp_groups_bindings
                    .get(&InstancePosition::from_oxc(id.span.start))
                    .ok_or_else(|| anyhow::anyhow!("groups alias lacks its origin"))?;
                let locals = self.regexp_match_visible(origin).ok_or_else(|| {
                    anyhow::anyhow!("a groups alias reads a match of the same function")
                })?;
                // A match of a pattern that names no group has no `groups` object.
                let initializer = match &locals.groups {
                    Some(groups) => h::ExprKind::Local(groups.id),
                    None if locals.group_names()?.is_empty() => {
                        h::ExprKind::Literal(h::Literal::Undefined)
                    }
                    None => bail!("a match with named groups lacks their copy"),
                };
                let initializer = self.synthetic(initializer, init.span());
                Ok(vec![h::Declaration {
                    binding,
                    initializer,
                }])
            }
            crate::check::RegexpGroupsPattern::Fields { origin } => {
                let root = self
                    .regexp_groups_pattern_roots
                    .get(&InstancePosition::from_oxc(pattern.span.start))
                    .cloned()
                    .ok_or_else(|| anyhow::anyhow!("groups pattern lacks its root"))?;
                let initializer = self.expr(init)?;
                let names = self
                    .regexp_match_visible(*origin)
                    .ok_or_else(|| {
                        anyhow::anyhow!("a groups pattern reads a match of the same function")
                    })?
                    .group_names()?;
                let mut declarations = vec![h::Declaration {
                    binding: root.clone(),
                    initializer,
                }];
                for (property, id, default) in entries {
                    let property = property.as_str();
                    let binding = self.lookup(id.name.as_str())?;
                    let read = |this: &mut Self| {
                        this.regexp_group_read_on(&root, &names, property, id.span)
                    };
                    let value = if let Some(default) = default {
                        let temp = self
                            .regexp_groups_default_temps
                            .get(&InstancePosition::from_oxc(id.span.start))
                            .cloned()
                            .ok_or_else(|| anyhow::anyhow!("groups default lacks its temp"))?;
                        let temp_read = self.regexp_group_read_on(&root, &names, property, id.span);
                        declarations.push(h::Declaration {
                            binding: temp.clone(),
                            initializer: temp_read,
                        });
                        let local = self.synthetic(h::ExprKind::Local(temp.id), id.span);
                        let undefined =
                            self.synthetic(h::ExprKind::Literal(h::Literal::Undefined), id.span);
                        let test = self.synthetic(
                            h::ExprKind::Binary {
                                operator: h::BinaryOperator::StrictEquality,
                                left: Box::new(local),
                                right: Box::new(undefined),
                            },
                            id.span,
                        );
                        let yes = self.expr(default)?;
                        let no = self.synthetic(h::ExprKind::Local(temp.id), id.span);
                        self.synthetic(
                            h::ExprKind::Conditional {
                                test: Box::new(test),
                                yes: Box::new(yes),
                                no: Box::new(no),
                            },
                            id.span,
                        )
                    } else {
                        read(self)
                    };
                    declarations.push(h::Declaration {
                        binding,
                        initializer: value,
                    });
                }
                Ok(declarations)
            }
        }
    }
    /// Materialize the checked layout of an inferred const snapshot of a stored view.
    /// View membership only permits asking for the projection; the backend's existing
    /// flow certificate must still establish this exact field's presence and header.
    fn stored_view_snapshot(
        &mut self,
        initializer: h::Expr,
        declared: h::ValueType,
        span: Span,
    ) -> h::Expr {
        let Some(h::PayloadKind::Object(wanted)) = declared.payload else {
            return initializer;
        };
        let h::ExprKind::Get {
            target: h::FieldTarget::Object { shape, field },
            ..
        } = &initializer.kind
        else {
            return initializer;
        };
        let Some(slot) = self
            .checked
            .object_facts
            .record_shapes
            .get(shape)
            .and_then(|record| record.fields.iter().find(|entry| entry.identity == field.0))
        else {
            return initializer;
        };
        let Some(h::PayloadKind::View(view)) = slot.ty.payload else {
            return initializer;
        };
        if declared.nullable()
            || slot.optional
            || self
                .checked
                .object_facts
                .closed_local_view_slots
                .get(&(*shape, field.0))
                != Some(&view)
            || !self
                .checked
                .view_facts
                .views
                .get(&view)
                .is_some_and(|carrier| carrier.implementations.contains_key(&wanted))
        {
            return initializer;
        }
        self.synthetic(
            h::ExprKind::ViewDowncast {
                value: Box::new(initializer),
                shape: wanted,
            },
            span,
        )
    }
    /// The array of cooked strings a tagged template passes to its tag.
    fn template_strings(&mut self, init: &Expression<'_>, span: Span) -> Result<h::Expr> {
        let Expression::ArrayExpression(list) = init else {
            bail!("the strings of a tagged template are an array literal");
        };
        let mut items = Vec::with_capacity(list.elements.len());
        for element in &list.elements {
            let Some(Expression::StringLiteral(text)) = element.as_expression() else {
                bail!("the strings of a tagged template are string literals");
            };
            let Some(plain) = text.value.as_str() else {
                bail!("the strings of a tagged template are plain text");
            };
            let text = self.literal(h::Literal::String(plain.to_owned()), text.span);
            items.push(h::ArrayItem::Element(text));
        }
        Ok(self.synthetic(
            h::ExprKind::Array {
                element: h::ArrayElementKind::Scalar(h::ScalarKind::String),
                items,
            },
            span,
        ))
    }
    /// The value of a parameter default. It is no statement, so the temporaries of its
    /// expressions are locals of the function that are declared by no statement.
    pub(super) fn default_value(&mut self, value: &Expression<'_>) -> Result<h::Expr> {
        let outer = std::mem::take(&mut self.pending_temporaries);
        self.temporary_scopes += 1;
        let lowered = self.expr(value);
        self.temporary_scopes -= 1;
        for (temporary, _) in std::mem::replace(&mut self.pending_temporaries, outer) {
            self.tag_receivers.push(temporary);
        }
        lowered
    }
    /// Declares the temporaries that the expressions lowered since the last call introduced, in
    /// front of the statement that holds them. Why an initializer that is never read: an assignment inside an
    /// expression cannot declare, and every read follows the assignment that gives the value.
    pub(super) fn bind_temporaries(
        &mut self,
        bindings: &mut Vec<h::Binding>,
        statements: &mut Vec<h::Stmt>,
        span: oxc_span::Span,
    ) {
        for (temporary, initial) in std::mem::take(&mut self.pending_temporaries) {
            let initial = self.literal(initial, span);
            statements.push(self.declare(&temporary, initial, span));
            bindings.push(temporary);
        }
    }
    /// `bind_temporaries` for the initializers of the module, which no block holds.
    pub(super) fn declare_module_temporaries(
        &mut self,
        declarations: &mut Vec<h::Declaration>,
        span: oxc_span::Span,
    ) {
        for (binding, initial) in std::mem::take(&mut self.pending_temporaries) {
            let initializer = self.literal(initial, span);
            declarations.push(h::Declaration {
                binding,
                initializer,
            });
        }
    }
    pub(super) fn block(&mut self, ss: &[Statement<'_>]) -> Result<h::Block> {
        Ok(self.block_with_tail(ss, None)?.0)
    }
    /// A block, and the value of `tail` evaluated after its statements in the block's scope. A
    /// statement that uses the result of an array callback method follows that method's loop.
    pub(super) fn block_with_tail(
        &mut self,
        ss: &[Statement<'_>],
        tail: Option<&Expression<'_>>,
    ) -> Result<(h::Block, Option<h::Expr>)> {
        self.scopes.push(HashMap::default());
        let outer_temporaries = std::mem::take(&mut self.pending_temporaries);
        self.temporary_scopes += 1;
        let mut bindings = Vec::new();
        for s in ss {
            if let Statement::VariableDeclaration(d) = s {
                bindings.extend(self.reserve(d)?);
            }
        }
        let lone_block = ss
            .iter()
            .filter(|s| matches!(s, Statement::BlockStatement(_)))
            .count()
            == 1;
        let mut statements = Vec::new();
        for (at, s) in ss.iter().enumerate() {
            if let Some(lowered) = self.hoist_callback(s)? {
                self.bind_temporaries(&mut bindings, &mut statements, s.span());
                bindings.extend(lowered.bindings);
                statements.extend(lowered.statements);
            }
            if let Some(guarded) = self.guard_return(s, &ss[at + 1..])? {
                self.bind_temporaries(&mut bindings, &mut statements, s.span());
                statements.push(guarded);
                break;
            }
            let statement = self.statement(s)?;
            self.bind_temporaries(&mut bindings, &mut statements, s.span());
            match statement.kind {
                // A statement that does nothing (`;`, a type declaration) is no statement of the
                // block: passes read what stands next to a statement, and must see the same
                // program with or without one.
                h::StmtKind::Empty
                    if !self.active_receiver_initializer.is_some_and(|(owner, _)| {
                        self.receiver_initializers
                            .get(&h::FunctionId(owner.0))
                            .is_some_and(|receipt| receipt.statements.contains_key(&statement.id))
                    }) => {}
                // Why one statement per declarator: a backend plans the carrier of a local from the
                // statements that follow its declaration, and the destructured names of
                // `const [a, b] = row` are declarators of one statement that would share one plan.
                h::StmtKind::Declare(declarations) if declarations.len() > 1 => {
                    let mut declarations = declarations.into_iter();
                    if let Some(first) = declarations.next() {
                        statements.push(h::Stmt {
                            kind: h::StmtKind::Declare(vec![first]),
                            ..statement
                        });
                    }
                    for declaration in declarations {
                        statements.push(self.synthetic_statement(
                            h::StmtKind::Declare(vec![declaration]),
                            s.span(),
                        ));
                    }
                }
                // A block of the source that declares nothing is its statements, so that a loop in
                // one still follows whatever precedes the block. So is the only block among its
                // siblings, as in `{ { body } i++ }`, whatever it declares. Why not every block
                // that declares: sibling blocks end their names one after another, and merging
                // the names of many of them into one scope has grown a program.
                h::StmtKind::Block(block)
                    if matches!(s, Statement::BlockStatement(_))
                        && (block.bindings.is_empty() || lone_block) =>
                {
                    bindings.extend(block.bindings);
                    statements.extend(block.statements);
                }
                kind => statements.push(h::Stmt { kind, ..statement }),
            }
            if let Statement::VariableDeclaration(d) = s {
                for v in &d.declarations {
                    statements.extend(self.live_set_setup(v)?);
                }
            }
        }
        if let Some(lowered) = tail
            .map(|e| self.hoist_expression(e))
            .transpose()?
            .flatten()
        {
            self.bind_temporaries(
                &mut bindings,
                &mut statements,
                tail.map_or_else(Default::default, |t| t.span()),
            );
            bindings.extend(lowered.bindings);
            statements.extend(lowered.statements);
        }
        let value = tail.map(|expression| self.expr(expression)).transpose()?;
        self.bind_temporaries(
            &mut bindings,
            &mut statements,
            tail.map_or_else(Default::default, |t| t.span()),
        );
        self.pending_temporaries = outer_temporaries;
        self.temporary_scopes -= 1;
        self.scopes.pop();
        Ok((
            h::Block {
                bindings,
                statements,
            },
            value,
        ))
    }
    /// The body of a loop, as `body_statement` gives it.
    pub(super) fn loop_body(&mut self, s: &Statement<'_>) -> Result<h::Stmt> {
        // Why: braces around one expression statement change nothing, and passes that read the
        // body of a loop must answer the same with and without them.
        if let Statement::BlockStatement(block) = s
            && let [only @ Statement::ExpressionStatement(_)] = block.body.as_slice()
        {
            return self.body_statement(only);
        }
        self.body_statement(s)
    }
    /// The statement that is the whole body of an `if`, an `else` or a loop. When it uses the result
    /// of an array callback method, the loop of that method goes in front of it inside a block of
    /// its own, so it runs exactly when the body does.
    pub(super) fn body_statement(&mut self, s: &Statement<'_>) -> Result<h::Stmt> {
        if matches!(s, Statement::BlockStatement(_)) {
            return self.statement(s);
        }
        let Some(CallbackLoop {
            mut statements,
            bindings,
            result: _,
        }) = self.hoist_callback(s)?
        else {
            return self.statement(s);
        };
        statements.push(self.statement(s)?);
        Ok(self.synthetic_statement(
            h::StmtKind::Block(h::Block {
                bindings,
                statements,
            }),
            s.span(),
        ))
    }
    /// A conditional whose value is discarded runs one branch as a statement: a branch may call
    /// something that returns nothing, which has no value to give a conditional expression. The
    /// optional call `h?.(x)` is written as such a conditional by the normalization.
    fn discarded_conditional(&mut self, expression: &Expression<'_>) -> Result<h::StmtKind> {
        let Expression::ConditionalExpression(conditional) = expression.get_inner_expression()
        else {
            if let Expression::ChainExpression(chain) = expression.get_inner_expression()
                && let ChainElement::CallExpression(call) = &chain.expression
                && call.optional
            {
                self.discards_optional_call = Some(call.span.start);
                let lowered = self.expr(expression);
                self.discards_optional_call = None;
                let call = lowered?;
                return Ok(match self.optional_void_test.take() {
                    Some(test) => {
                        let span = expression.span();
                        let yes = self.synthetic_statement(h::StmtKind::Eval(call), span);
                        h::StmtKind::If {
                            test,
                            yes: Box::new(yes),
                            no: None,
                        }
                    }
                    None => h::StmtKind::Eval(call),
                });
            }
            if let Some(dispatch) = self.event_dispatch(expression)? {
                return Ok(dispatch);
            }
            return Ok(match self.array_for_each(expression)? {
                Some(statement) => statement,
                None => match self.map_for_each(expression)? {
                    Some(statement) => statement,
                    None => h::StmtKind::Eval(self.discarded_async_call(expression)?),
                },
            });
        };
        let test = self.expr(&conditional.test)?;
        let yes = self.discarded_branch(&conditional.consequent)?;
        let no = self.discarded_branch(&conditional.alternate)?;
        Ok(h::StmtKind::If {
            test,
            yes: Box::new(yes),
            no: Some(Box::new(no)),
        })
    }
    /// Whether `expression` is an optional call of a member of an interface view, which a
    /// statement runs under the member's presence test.
    fn optional_view_call(&self, expression: &Expression<'_>) -> bool {
        let Expression::ChainExpression(chain) = expression.get_inner_expression() else {
            return false;
        };
        let ChainElement::CallExpression(call) = &chain.expression else {
            return false;
        };
        typeudon_frontend_registration::site::InstanceSpan::from_oxc(call.span)
            .is_some_and(|site| self.checked.view_facts.view_calls.contains_key(&site))
    }
    /// Whether the conditional has a branch that is a call. Other branches are left to the
    /// expression path: a field assigned in both branches of a constructor's conditional is not
    /// proven to be initialized by it, and run as an `if` it would be.
    fn conditional_calls(expression: &Expression<'_>) -> bool {
        let Expression::ConditionalExpression(conditional) = expression.get_inner_expression()
        else {
            return matches!(
                expression.get_inner_expression(),
                Expression::CallExpression(_)
            );
        };
        Self::conditional_calls(&conditional.consequent)
            || Self::conditional_calls(&conditional.alternate)
    }
    fn discarded_branch(&mut self, expression: &Expression<'_>) -> Result<h::Stmt> {
        let kind = self.discarded_conditional(expression)?;
        Ok(self.synthetic_statement(kind, expression.span()))
    }
    /// Why a throw of `undefined`: the analyses that prove narrowing and presence know a throw as a
    /// path that ends, as `after_never_call` does.
    pub(super) fn dead_path_end(&mut self, span: oxc_span::Span) -> h::Stmt {
        let end = self.unentered_end(span);
        self.assumed_ends.insert(end.id);
        end
    }
    /// The end of a body that nothing enters, written like `dead_path_end`.
    pub(super) fn unentered_end(&mut self, span: oxc_span::Span) -> h::Stmt {
        let undefined = self.synthetic(h::ExprKind::Literal(h::Literal::Undefined), span);
        self.synthetic_statement(h::StmtKind::Throw(undefined), span)
    }
    pub(super) fn statement(&mut self, s: &Statement<'_>) -> Result<h::Stmt> {
        self.statement_inner(s)
            .map_err(|error| located(error, "statement", s.span()))
    }
    /// Lowers `try`, `catch` and `finally`, with the waits of the returns the finalizer adopts.
    fn try_statement(&mut self, v: &TryStatement<'_>) -> Result<h::StmtKind> {
        Ok({
            let before = self.label_jumps();
            let adopting = self.adopting_returns;
            let finalizing = usize::from(v.finalizer.is_some());
            let outermost = finalizing == 1 && self.finalizing == 0;
            let returning = self.cell_returns;
            self.finalizing += finalizing;
            self.tries += 1;
            let catch = if let Some(handler) = &v.handler {
                if let Some(parameter) = &handler.param {
                    let BindingPattern::BindingIdentifier(name) = &parameter.pattern else {
                        typeudon_hir::bail_unsupported!(
                            "catch requires an omitted or identifier binding"
                        );
                    };
                    ensure!(
                        self.checked.locals.catch_bindings.contains(
                            &typeudon_frontend_registration::site::Site::of_oxc_binding(name)
                        ),
                        "catch binding has no recognized declaration"
                    );
                }
                Some(self.block(&handler.body.body))
            } else {
                None
            };
            let body = self.block(&v.block.body);
            self.finalizing -= finalizing;
            self.tries -= 1;
            let catch = catch.transpose()?;
            let body = body?;
            let adopted = self.adopting_returns > adopting;
            let returned = self.cell_returns > returning;
            let catch = catch.map(|block| self.passing_return(returned, block, v.span));
            let finalizer = v
                .finalizer
                .as_ref()
                .map(|block| self.block(&block.body))
                .transpose()?
                .map(|block| self.guarded_completions(&before, adopted, returned, block, v.span));
            let lowered = h::StmtKind::Try {
                body,
                catch,
                catch_binding: v
                    .handler
                    .as_ref()
                    .and_then(|handler| handler.param.as_ref())
                    .and_then(|parameter| {
                        if let BindingPattern::BindingIdentifier(name) = &parameter.pattern {
                            Some(h::CatchId(name.span.start))
                        } else {
                            None
                        }
                    }),
                finalizer,
            };
            self.after_try(lowered, outermost, adopted, returned, v.span)
        })
    }

    /// What a `finally` sets aside while it runs: see each guard.
    pub(super) fn guarded_completions(
        &mut self,
        before: &[usize],
        adopted: bool,
        returned: bool,
        finalizer: h::Block,
        span: oxc_span::Span,
    ) -> h::Block {
        let finalizer = self.guarded_finalizer(before, finalizer, span);
        let finalizer = self.guarded_adoption(adopted, finalizer, span);
        self.guarded_return(returned, finalizer, span)
    }

    /// The waits and adoption that follow a `try` statement a returned Promise left.
    pub(super) fn after_try(
        &mut self,
        lowered: h::StmtKind,
        outermost: bool,
        adopted: bool,
        returned: bool,
        span: oxc_span::Span,
    ) -> h::StmtKind {
        let lowered = if outermost && adopted {
            self.with_adoption_waits(lowered, span)
        } else {
            lowered
        };
        if self.tries == 0 && returned {
            self.with_returned_cell(lowered, span)
        } else {
            lowered
        }
    }

    fn statement_inner(&mut self, s: &Statement<'_>) -> Result<h::Stmt> {
        let mut receiver_operation = None;
        let kind = match s {
            Statement::BlockStatement(v) => h::StmtKind::Block(self.block(&v.body)?),
            // A block reserves its declarations first, so this arm is reached unreserved only for
            // the direct body of an `if` or a loop, where JavaScript allows `var` and nothing else.
            Statement::VariableDeclaration(v) => {
                Self::ensure_lexical(v)?;
                let outer = std::mem::take(&mut self.iterator_requirements);
                let declarations = self.declarations(v)?;
                let required = std::mem::replace(&mut self.iterator_requirements, outer);
                self.declared_and_required(declarations, required, v.span)
            }
            Statement::ExpressionStatement(v)
                if self
                    .checked
                    .suspension_points
                    .contains(&crate::check::SourceSpan {
                        start: v.span.start,
                        end: v.span.end,
                    }) =>
            {
                let mark = self.expr(&v.expression)?;
                self.suspensions.insert(mark.id);
                h::StmtKind::Eval(mark)
            }
            Statement::ExpressionStatement(v)
                if let Some(field) = self.checked.checked_delete_at(
                    typeudon_frontend_registration::site::Site::of_oxc_span(v.expression.span()),
                ) =>
            {
                self.record_delete_statement(v, field?)?
            }
            Statement::ExpressionStatement(v)
                if let Some(assignment) = self.set_result_assignment(&v.expression)? =>
            {
                assignment
            }
            Statement::ExpressionStatement(v)
                if let Some(add) = self.live_set_add(&v.expression)? =>
            {
                add
            }
            Statement::ExpressionStatement(v)
                if let Some(split) = self.split_call_statement(&v.expression)? =>
            {
                split
            }
            Statement::ExpressionStatement(v)
                if let Some(write) = self.table_write(&v.expression)? =>
            {
                write
            }
            Statement::ExpressionStatement(v)
                if let Some(write) = self.union_key_write(&v.expression)? =>
            {
                write
            }
            Statement::ExpressionStatement(v) if self.is_pattern_assignment(&v.expression) => {
                self.pattern_assignment(&v.expression, v.span)?
            }
            Statement::ExpressionStatement(v)
                if self.awaited_rejection(&v.expression).is_some() =>
            {
                self.rejection_statement(&v.expression)?
            }
            Statement::ExpressionStatement(v)
                if matches!(
                    v.expression.get_inner_expression(),
                    Expression::ChainExpression(chain)
                        if matches!(&chain.expression, ChainElement::CallExpression(call) if call.optional)
                ) && self.optional_view_call(&v.expression) =>
            {
                self.discarded_conditional(&v.expression)?
            }
            Statement::ExpressionStatement(v)
                if matches!(
                    v.expression.get_inner_expression(),
                    Expression::ConditionalExpression(_)
                ) && Self::conditional_calls(&v.expression) =>
            {
                self.discarded_conditional(&v.expression)?
            }
            Statement::ExpressionStatement(v)
                if matches!(
                    &v.expression,
                    Expression::AssignmentExpression(assignment)
                        if assignment.operator == oxc_syntax::operator::AssignmentOperator::Assign
                            && (self.checked.arrays.list_stores.contains(&typeudon_frontend_registration::site::Site::of_oxc_span(assignment.span))
                                || self.generated.list_stores.contains(&typeudon_frontend_registration::site::Site::of_oxc_span(assignment.span)))
                ) =>
            {
                self.list_store_statement(v)?
            }
            Statement::ExpressionStatement(v) => {
                self.expression_statement(v, &mut receiver_operation)?
            }
            Statement::EmptyStatement(v) => self.empty_statement(v, &mut receiver_operation)?,
            Statement::TSInterfaceDeclaration(_) | Statement::TSTypeAliasDeclaration(_) => {
                h::StmtKind::Empty
            }
            Statement::ThrowStatement(v) => {
                self.authored_raises.insert((v.span.start, v.span.end));
                let value = if let Expression::Identifier(name) = &v.argument
                    && let Some(binding) = self.checked.locals.catch_references.get(
                        &typeudon_frontend_registration::site::Site::of_oxc_ident(name),
                    ) {
                    let value = h::Expr {
                        id: h::ExprId(self.next_expr),
                        origin: Self::origin(name.span),
                        kind: h::ExprKind::Caught(*binding),
                    };
                    self.next_expr += 1;
                    value
                } else {
                    self.expr(&v.argument)?
                };
                h::StmtKind::Throw(value)
            }
            Statement::TryStatement(v) => self.try_statement(v)?,
            Statement::IfStatement(v) => h::StmtKind::If {
                test: self.expr(&v.test)?,
                yes: Box::new(self.body_statement(&v.consequent)?),
                no: v
                    .alternate
                    .as_ref()
                    .map(|v| self.body_statement(v).map(Box::new))
                    .transpose()?,
            },
            Statement::WhileStatement(v) => self.breakable(
                |this| {
                    let Some(tested) = this.hoist_loop_test(&v.test)? else {
                        return Ok(h::StmtKind::While {
                            test: this.expr(&v.test)?,
                            body: Box::new(this.loop_body(&v.body)?),
                        });
                    };
                    let body = this.loop_body(&v.body)?;
                    let (test, body) = this.tested_body(tested, body, v.test.span());
                    Ok(h::StmtKind::While {
                        test,
                        body: Box::new(body),
                    })
                },
                v.span,
            )?,
            Statement::DoWhileStatement(v) => self.breakable(
                |this| {
                    Ok(h::StmtKind::DoWhile {
                        body: Box::new(this.loop_body(&v.body)?),
                        test: this.expr(&v.test)?,
                    })
                },
                v.span,
            )?,
            Statement::ForStatement(v) => self.breakable(|this| this.for_loop(v), v.span)?,
            Statement::ForInStatement(v)
                if self.checked.object_facts.for_in_arrays.contains_key(
                    &typeudon_frontend_registration::site::Site::of_oxc_for_in(v),
                ) =>
            {
                self.breakable(|this| this.for_in_array_loop(v), v.span)?
            }
            Statement::ForInStatement(v)
                if self.checked.object_facts.for_in_listings.contains_key(
                    &typeudon_frontend_registration::site::Site::of_oxc_for_in(v),
                ) =>
            {
                self.breakable(|this| this.for_in_object_loop(v), v.span)?
            }
            Statement::ForInStatement(_) => typeudon_hir::bail_unsupported!(
                "for...in lists only the positions of an array whose elements cannot be `undefined`; the keys of any other value are not known at compile time"
            ),
            Statement::ForOfStatement(v) if v.r#await => {
                self.breakable(|this| this.for_await_loop(v), v.span)?
            }
            Statement::ForOfStatement(v) if self.is_map_entries_loop(v) => {
                self.breakable(|this| this.map_entries_loop(v), v.span)?
            }
            Statement::ForOfStatement(v) if self.is_array_positions_loop(v) => {
                self.breakable(|this| this.array_positions_loop(v), v.span)?
            }
            Statement::ForOfStatement(v) if self.held_iterator_loop_declaration(v).is_some() => {
                let declaration = self
                    .held_iterator_loop_declaration(v)
                    .expect("a held iterator loop names its declaration");
                self.breakable(|this| this.held_iterator_loop(v, declaration), v.span)?
            }
            Statement::ForOfStatement(v) => self.breakable(|this| this.for_of_loop(v), v.span)?,
            Statement::SwitchStatement(v) => self.breakable(
                |this| {
                    let discriminant = this.expr(&v.discriminant)?;
                    let cases = v
                        .cases
                        .iter()
                        .map(|c| {
                            typeudon_hir::ensure_supported!(
                                !c.consequent
                                    .iter()
                                    .any(|s| matches!(s, Statement::VariableDeclaration(_))),
                                "case lexical declarations require explicit blocks"
                            );
                            Ok(h::SwitchCase {
                                test: c.test.as_ref().map(|e| this.expr(e)).transpose()?,
                                body: c
                                    .consequent
                                    .iter()
                                    .map(|s| this.body_statement(s))
                                    .collect::<Result<_>>()?,
                            })
                        })
                        .collect::<Result<_>>()?;
                    Ok(h::StmtKind::Switch {
                        discriminant,
                        cases,
                    })
                },
                v.span,
            )?,
            Statement::BreakStatement(v) => match &v.label {
                Some(label) => self.labeled_jump(label.name.as_str(), true, v.span)?,
                None => h::StmtKind::Break,
            },
            Statement::ContinueStatement(v) => match &v.label {
                Some(label) => self.labeled_jump(label.name.as_str(), false, v.span)?,
                None => h::StmtKind::Continue,
            },
            Statement::LabeledStatement(v) => self.labeled(v)?,
            Statement::ReturnStatement(v) if self.callback_return.is_some() => {
                self.callback_return_statement(v)?
            }
            Statement::ReturnStatement(v) if self.returned_resolve(v).is_some() => {
                self.resolved_return_statement(v)?
            }
            Statement::ReturnStatement(v) if self.returned_reject(v).is_some() => {
                self.rejected_return_statement(v)?
            }
            Statement::ReturnStatement(v)
                if v.argument
                    .as_ref()
                    .is_some_and(|argument| self.awaited_rejection(argument).is_some()) =>
            {
                self.rejection_statement(v.argument.as_ref().unwrap())?
            }
            Statement::ReturnStatement(v)
                if self.checked.host_calls.returned_cells.contains_key(
                    &typeudon_frontend_registration::site::Site::of_oxc_return(v),
                ) =>
            {
                self.returned_cell_statement(v)?
            }
            Statement::ReturnStatement(v)
                if v.argument
                    .as_ref()
                    .is_some_and(|argument| self.is_never_call(argument)) =>
            {
                let argument = v.argument.as_ref().unwrap();
                let call = h::StmtKind::Eval(self.discarded_async_call(argument)?);
                self.after_never_call(argument, call, v.span)?
            }
            Statement::ReturnStatement(v) => {
                h::StmtKind::Return(v.argument.as_ref().map(|e| self.expr(e)).transpose()?)
            }
            Statement::DebuggerStatement(_) => {
                typeudon_hir::bail_unsupported!("a `debugger` statement is unsupported")
            }
            Statement::ClassDeclaration(_) => typeudon_hir::bail_unsupported!(
                "a class declared inside a function or block is unsupported: declare it at module level"
            ),
            _ => typeudon_hir::bail_unsupported!("this statement is unsupported"),
        };
        let id = h::StmtId(self.next_stmt);
        self.next_stmt += 1;
        self.record_receiver_initializer(s.span(), id, receiver_operation)?;
        Ok(h::Stmt {
            id,
            origin: Self::origin(s.span()),
            kind,
        })
    }

    /// The ordinary expression-statement construction, including the shared callback routes.
    /// A receiver operation can be associated only with the exact value evaluated by this path.
    fn expression_statement(
        &mut self,
        v: &ExpressionStatement<'_>,
        receiver_operation: &mut Option<crate::tsnormalize::NormalizedReceiverInitialization>,
    ) -> Result<h::StmtKind> {
        if let Some(dispatch) = self.event_dispatch(&v.expression)? {
            return Ok(dispatch);
        }
        Ok(match self.array_for_each(&v.expression)? {
            Some(statement) => statement,
            None => match self.typed_set_array(&v.expression)? {
                Some(statement) => statement,
                None => match self.map_for_each(&v.expression)? {
                    Some(statement) => statement,
                    None => {
                        // Why here and not in the check: comma lists are split into
                        // statements after it.
                        self.statement_awaits = matches!(
                            v.expression.without_parentheses(),
                            Expression::AwaitExpression(_)
                        );
                        let value = self.discarded_async_call(&v.expression)?;
                        if let Some(operation) = self.receiver_operations.remove(&value.id) {
                            typeudon_hir::ensure_supported!(
                                !self.is_never_call(&v.expression)
                                    && receiver_operation.replace(operation).is_none(),
                                "a checked receiver operation requires its direct evaluation statement"
                            );
                        }
                        let call = h::StmtKind::Eval(value);
                        self.after_never_call(&v.expression, call, v.span)?
                    }
                },
            },
        })
    }

    /// An actual empty statement emits the marker only when normalization retained this allocation.
    fn empty_statement(
        &self,
        v: &EmptyStatement,
        receiver_operation: &mut Option<crate::tsnormalize::NormalizedReceiverInitialization>,
    ) -> Result<h::StmtKind> {
        if let Some(operation) = self
            .normalized
            .receiver_initialization(v.unstable_address())
        {
            typeudon_hir::ensure_supported!(
                operation.operation == h::ReceiverInitializationOperation::Empty
                    && receiver_operation.replace(operation).is_none(),
                "a checked empty receiver operation requires its retained marker"
            );
        }
        Ok(h::StmtKind::Empty)
    }

    /// Attach the actual constructed operation to its final statement identity. The checked
    /// source site and lexical owner bind the retained normalization allocation to this body;
    /// the operation itself has already been authenticated at its construction.
    fn record_receiver_initializer(
        &mut self,
        span: oxc_span::Span,
        id: h::StmtId,
        operation: Option<crate::tsnormalize::NormalizedReceiverInitialization>,
    ) -> Result<()> {
        let Some((owner, _)) = self.active_receiver_initializer else {
            typeudon_hir::ensure_supported!(
                operation.is_none(),
                "a checked receiver operation requires its constructor body"
            );
            return Ok(());
        };
        let site = typeudon_frontend_registration::site::Site::of_oxc_span(span);
        let checked = self
            .checked
            .project_calls
            .error_super_owner(site)
            .is_some_and(|at| at.oxc_offset() == owner.0);
        let Some(operation) = operation else {
            typeudon_hir::ensure_supported!(
                !checked,
                "the checked super call requires a unique lowered receiver initialization"
            );
            return Ok(());
        };
        typeudon_hir::ensure_supported!(
            checked
                && operation.owner == owner
                && operation.site == site
                && self.consumed_super_sites.insert(site),
            "the checked super call requires a unique lowered receiver initialization"
        );
        typeudon_hir::ensure_supported!(
            self.receiver_initializers
                .get_mut(&h::FunctionId(owner.0))
                .ok_or_else(|| typeudon_hir::Unsupported::reject(
                    "a checked constructor requires its actual receiver receipt"
                ))?
                .statements
                .insert(id, operation.operation)
                .is_none(),
            "a constructor requires distinct receiver initialization statements"
        );
        Ok(())
    }

    fn record_delete_statement(
        &mut self,
        v: &ExpressionStatement<'_>,
        field: crate::check::ObjectFieldTarget,
    ) -> Result<h::StmtKind> {
        Ok({
            let Expression::UnaryExpression(delete) = &v.expression else {
                unreachable!()
            };
            let Expression::StaticMemberExpression(member) = delete.argument.get_inner_expression()
            else {
                unreachable!()
            };
            let binding = self.binding("deletedRecord", h::ValueType::object(field.shape), false);
            let initializer = self.expr(&member.object)?;
            let origin = Self::origin(v.span);
            let mut statements = vec![self.statement_of(
                origin,
                h::StmtKind::Declare(vec![h::Declaration {
                    binding: binding.clone(),
                    initializer,
                }]),
            )];
            for (target, literal) in [
                (
                    h::FieldTarget::Object {
                        shape: field.shape,
                        field: h::FieldId(field.field),
                    },
                    h::Literal::Undefined,
                ),
                (
                    h::FieldTarget::ObjectPresence {
                        shape: field.shape,
                        field: h::FieldId(field.field),
                        effect: h::PropertyPresenceEffect::CheckedRecordDelete,
                    },
                    h::Literal::Boolean(false),
                ),
            ] {
                let receiver = self.expr_of(origin, h::ExprKind::Local(binding.id));
                let value = self.expr_of(origin, h::ExprKind::Literal(literal));
                let assign = self.expr_of(
                    origin,
                    h::ExprKind::Assign {
                        operator: h::AssignmentOperator::Assign,
                        target: h::Place::Field {
                            target,
                            receiver: Some(Box::new(receiver)),
                        },
                        value: Box::new(value),
                    },
                );
                // The walk follows this store for the reads the checker narrows by the `delete`.
                self.note_store_at(delete.span, &assign);
                statements.push(self.statement_of(origin, h::StmtKind::Eval(assign)));
            }
            h::StmtKind::Block(h::Block {
                bindings: vec![binding],
                statements,
            })
        })
    }

    fn list_store_statement(&mut self, v: &ExpressionStatement<'_>) -> Result<h::StmtKind> {
        Ok({
            let Expression::AssignmentExpression(assignment) = &v.expression else {
                unreachable!("matched above");
            };
            let AssignmentTarget::ComputedMemberExpression(target) = &assignment.left else {
                typeudon_hir::bail_unsupported!("a list store names an element");
            };
            let call = h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::List(h::ListOp::Set)),
                receiver: Some(Box::new(self.expr(&target.object)?)),
                arguments: vec![
                    self.expr(&target.expression)?,
                    self.expr(&assignment.right)?,
                ],
            };
            h::StmtKind::Eval(self.synthetic(call, assignment.span))
        })
    }

    /// What an iterator requires stands after the statement that declares it.
    pub(super) fn ensure_iterator_requirements_placed(&self) -> Result<()> {
        typeudon_hir::ensure_supported!(
            self.iterator_requirements.is_empty(),
            "an iterator of an array that yields elements at a type without `undefined` is declared by a statement of its own, not in a `for` header or at module level"
        );
        Ok(())
    }

    /// The declarations of a statement, followed by what the iterators among them require of
    /// their arrays.
    fn declared_and_required(
        &mut self,
        declarations: Vec<h::Declaration>,
        required: Vec<h::Stmt>,
        span: oxc_span::Span,
    ) -> h::StmtKind {
        let declare = h::StmtKind::Declare(declarations);
        if required.is_empty() {
            return declare;
        }
        let mut statements = vec![self.synthetic_statement(declare, span)];
        statements.extend(required);
        h::StmtKind::Block(h::Block {
            bindings: Vec::new(),
            statements,
        })
    }

    fn for_loop(&mut self, v: &ForStatement<'_>) -> Result<h::StmtKind> {
        self.scopes.push(HashMap::default());
        let init = match &v.init {
            Some(ForStatementInit::VariableDeclaration(d)) => {
                self.reserve(d)?;
                let declarations = self.declarations(d)?;
                self.ensure_iterator_requirements_placed()?;
                Some(h::ForInit::Declarations(declarations))
            }
            Some(e) => Some(h::ForInit::Expression(self.expr(
                e.as_expression().ok_or_else(|| {
                    typeudon_hir::Unsupported::reject("unsupported for initializer".to_string())
                })?,
            )?)),
            None => None,
        };
        let tested = match &v.test {
            Some(test) => self.hoist_loop_test(test)?.map(|tested| (test, tested)),
            None => None,
        };
        let out = match tested {
            Some((test, tested)) => {
                let update = self.for_update(v.update.as_ref(), false)?;
                let body = self.loop_body(&v.body)?;
                let (_, body) = self.tested_body(tested, body, test.span());
                h::StmtKind::For {
                    init,
                    test: None,
                    update,
                    body: Box::new(body),
                }
            }
            None => h::StmtKind::For {
                init,
                test: v.test.as_ref().map(|v| self.expr(v)).transpose()?,
                update: self.for_update(v.update.as_ref(), true)?,
                body: Box::new(self.loop_body(&v.body)?),
            },
        };
        self.scopes.pop();
        Ok(out)
    }

    /// The update of a `for`, whose value nobody reads but which the loop holds as one value.
    fn for_update(
        &mut self,
        update: Option<&Expression<'_>>,
        discarded: bool,
    ) -> Result<Option<h::Expr>> {
        let outer = std::mem::replace(&mut self.value_required, true);
        let lowered = update
            .map(|update| {
                if discarded {
                    self.discarded_async_call(update)
                } else {
                    self.expr(update)
                }
            })
            .transpose();
        self.value_required = outer;
        lowered
    }

    pub(super) fn for_of_loop(&mut self, v: &ForOfStatement<'_>) -> Result<h::StmtKind> {
        self.scopes.push(HashMap::default());
        let ForStatementLeft::VariableDeclaration(d) = &v.left else {
            anyhow::bail!(
                "for-of requires a declaration before `of`: write `for (const item of items)` and assign the item inside the loop"
            )
        };
        anyhow::ensure!(
            d.declarations.len() == 1 && d.declarations[0].init.is_none(),
            "for-of requires one binding"
        );
        let mut reserved = self.reserve(d)?;
        let locals = match &d.declarations[0].id {
            BindingPattern::BindingIdentifier(id) => self
                .regexp_match_locals
                .get(&InstancePosition::from_oxc(id.span.start))
                .cloned(),
            _ => None,
        };
        // Why the last: the locals kept beside a match are reserved before the variable.
        let binding = if locals.is_some() {
            reserved
                .pop()
                .ok_or_else(|| anyhow::anyhow!("for-of reserved no binding"))?
        } else {
            reserved.remove(0)
        };
        let match_all = self.match_all_loop_prepare(&v.right, v.span)?;
        let iterable = if let Some(prepared) = &match_all {
            prepared.iterable.clone()
        } else if let Expression::CallExpression(call) = &v.right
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
                "Map iteration requires an immediate ordinary keys or values call"
            );
            let receiver = self.expr(&member.object)?;
            let id = h::ExprId(self.next_expr);
            self.next_expr += 1;
            h::Expr {
                id,
                origin: Self::origin(call.span),
                kind: h::ExprKind::Call {
                    target: h::CallTarget::Host(h::HostCall::MapLoop(
                        kind,
                        projection,
                        h::MapWalk::Local,
                    )),
                    receiver: Some(Box::new(receiver)),
                    arguments: Vec::new(),
                },
            }
        } else if let Some(&kind) = self.checked.host_calls.set_loops.get(
            &typeudon_frontend_registration::site::Site::of_oxc_expr(&v.right),
        ) {
            // A Set is its map from element to `true`, so its elements are the keys.
            let receiver = self.expr(&v.right)?;
            let id = h::ExprId(self.next_expr);
            self.next_expr += 1;
            h::Expr {
                id,
                origin: Self::origin(v.right.span()),
                kind: h::ExprKind::Call {
                    target: h::CallTarget::Host(h::HostCall::MapLoop(
                        kind,
                        h::MapProjection::Keys,
                        h::MapWalk::Local,
                    )),
                    receiver: Some(Box::new(receiver)),
                    arguments: Vec::new(),
                },
            }
        } else {
            self.expr(self.iterated(&v.right))?
        };
        let body = self.loop_body(&v.body)?;
        let body = self.stepped_body(&v.body, body);
        self.scopes.pop();
        let iterated = v.right.span();
        if let Some(iterated) =
            typeudon_frontend_registration::site::InstanceSpan::from_oxc(iterated)
            && let Some(&iterator) = self.checked.held_iterators.loops.get(&iterated)
        {
            return self.iterator_loop(&iterator, iterable, binding, body, v.span);
        }
        if let Some(prepared) = match_all {
            let span = v.span;
            let counter = self.read(&prepared.counter, span);
            let starts = self.read(&prepared.starts, span);
            let start = self.synthetic(h::ExprKind::boundary_checked_index(starts, counter), span);
            let zero = self.literal(h::Literal::Number(0.0), span);
            let start = self.synthetic(
                h::ExprKind::Logical {
                    operator: h::LogicalOperator::Coalesce,
                    left: Box::new(start),
                    right: Box::new(zero),
                },
                span,
            );
            let set_index = self.assign(&prepared.index, start, span);
            let counter = self.read(&prepared.counter, span);
            let one = self.literal(h::Literal::Number(1.0), span);
            let next = self.synthetic(
                h::ExprKind::Binary {
                    operator: h::BinaryOperator::Addition,
                    left: Box::new(counter),
                    right: Box::new(one),
                },
                span,
            );
            let increment = self.assign(&prepared.counter, next, span);
            let mut statements = vec![set_index, increment];
            let mut kept_in_body = Vec::new();
            if let Some(locals) = &locals {
                let subject = self.read(&prepared.subject, span);
                statements.push(self.declare(&locals.input, subject, span));
                let index = self.read(&prepared.index, span);
                statements.push(self.declare(&locals.index, index, span));
                if let Some(groups) = &locals.groups {
                    let copy = self.regexp_groups_copy(&binding, groups, span);
                    statements.push(self.declare(groups, copy, span));
                }
                let element = self.read(&binding, span);
                statements.push(self.declare(&locals.result, element, span));
                if let Some(present) = &locals.present {
                    let yes = self.literal(h::Literal::Boolean(true), span);
                    statements.push(self.declare(present, yes, span));
                    kept_in_body.push(present.clone());
                }
                kept_in_body.extend([locals.input.clone(), locals.index.clone()]);
                kept_in_body.extend(locals.groups.clone());
                kept_in_body.push(locals.result.clone());
            }
            statements.push(body);
            let body = self.synthetic_statement(
                h::StmtKind::Block(h::Block {
                    bindings: kept_in_body,
                    statements,
                }),
                span,
            );
            let loop_statement = self.synthetic_statement(
                h::StmtKind::ForOf {
                    binding: h::ForOfBinding::new(binding),
                    iterable,
                    body: Box::new(body),
                },
                span,
            );
            let mut statements = prepared.declarations;
            statements.push(loop_statement);
            return Ok(h::StmtKind::Block(h::Block {
                bindings: prepared.bindings,
                statements,
            }));
        }
        let observation = match &d.declarations[0].id {
            BindingPattern::BindingIdentifier(id) => self
                .checked
                .locals
                .observed_iterations
                .get(&typeudon_frontend_registration::site::Site::of_oxc_binding(
                    id,
                ))
                .copied()
                .or_else(|| self.observed_element(id)),
            _ => None,
        };
        Ok(h::StmtKind::ForOf {
            binding: h::ForOfBinding::with_observation(binding, observation),
            iterable,
            body: Box::new(body),
        })
    }

    /// `while (true) { const r = iterator.next(); if (r.done) break; const x = r.value; body }`:
    /// the loop runs to its end (`held_body::loops`), so nothing has to close the iterator.
    fn iterator_loop(
        &mut self,
        iterator: &check::held_iterators::Iterator,
        iterable: h::Expr,
        binding: h::Binding,
        body: h::Stmt,
        span: oxc_span::Span,
    ) -> Result<h::StmtKind> {
        let next = self.view_helper(iterator.view, iterator.next, None)?;
        let result = h::Binding {
            generated: true,
            ..self.binding("__result", h::ValueType::view(iterator.result), false)
        };
        let next = self.synthetic(Self::helper_call(next, vec![iterable]), span);
        let resume = self.declare(&result, next, span);
        let held = Box::new(self.read(&result, span));
        let headers = self.arm_headers(iterator.finished);
        let test = self.synthetic(
            h::ExprKind::ViewIs {
                value: held,
                headers,
                member: true,
            },
            span,
        );
        let leave = self.synthetic_statement(h::StmtKind::Break, span);
        let leave = self.synthetic_statement(
            h::StmtKind::If {
                test,
                yes: Box::new(leave),
                no: None,
            },
            span,
        );
        let held = Box::new(self.read(&result, span));
        let yielded = self.synthetic(
            h::ExprKind::ViewDowncast {
                value: held,
                shape: iterator.yielded,
            },
            span,
        );
        let value = self.synthetic(
            h::ExprKind::Get {
                target: h::FieldTarget::Object {
                    shape: iterator.yielded,
                    field: iterator.value_field,
                },
                receiver: Some(Box::new(yielded)),
            },
            span,
        );
        let element = self.declare(&binding, value, span);
        let body = self.synthetic_statement(
            h::StmtKind::Block(h::Block {
                bindings: vec![result, binding],
                statements: vec![resume, leave, element, body],
            }),
            span,
        );
        let always = self.literal(h::Literal::Boolean(true), span);
        Ok(h::StmtKind::While {
            test: always,
            body: Box::new(body),
        })
    }

    pub(super) fn regexp_program_array(
        &mut self,
        program: &[i32],
        span: oxc_span::Span,
    ) -> h::Expr {
        let items = program
            .iter()
            .map(|instruction| {
                h::ArrayItem::Element(
                    self.literal(h::Literal::Number(f64::from(*instruction)), span),
                )
            })
            .collect();
        self.synthetic(
            h::ExprKind::Array {
                element: h::ArrayElementKind::Scalar(h::ScalarKind::Number),
                items,
            },
            span,
        )
    }

    fn match_all_loop_prepare(
        &mut self,
        right: &Expression<'_>,
        span: oxc_span::Span,
    ) -> Result<Option<MatchAllLoop>> {
        let Expression::CallExpression(call) = right.without_parentheses() else {
            return Ok(None);
        };
        if call.optional || call.type_arguments.is_some() {
            return Ok(None);
        }
        let Expression::StaticMemberExpression(member) = &call.callee else {
            return Ok(None);
        };
        if member.optional
            || !self.checked.regexp_string_match_alls.contains(
                &typeudon_frontend_registration::site::Site::of_oxc_call(call),
            )
        {
            return Ok(None);
        }
        let [argument] = call.arguments.as_slice() else {
            return Ok(None);
        };
        let Some(argument) = argument.as_expression() else {
            return Ok(None);
        };
        let Some(constant) = self.constant_pattern(
            &typeudon_frontend_registration::site::Site::of_oxc_call(call),
        ) else {
            return Ok(None);
        };
        let held = (!constant.initialized).then_some(argument);
        let pattern_span = argument.span();
        let Some((compiled, _)) =
            typeudon_frontend_regexp::regexp_lower::compile_constant(&constant, true, true, true)
        else {
            return Ok(None);
        };
        if !compiled.global {
            return Ok(None);
        }
        let function = if compiled.optional_groups.contains(&true) {
            self.regexp_match_all_optional
        } else {
            self.regexp_match_all
        };
        let (Some(function), Some(starts_function)) = (function, self.regexp_match_all_starts)
        else {
            return Ok(None);
        };
        let subject = self.binding(
            "__typeudon_match_all_subject#",
            h::ValueType::plain(h::ScalarKind::String),
            false,
        );
        let starts = self.binding(
            "__typeudon_match_all_starts#",
            h::ValueType::array(h::ArrayElementKind::Scalar(h::ScalarKind::Number)),
            false,
        );
        let counter = self.binding(
            "__typeudon_match_all_counter#",
            h::ValueType::plain(h::ScalarKind::Number),
            true,
        );
        let index = self.binding(
            "__typeudon_match_all_index#",
            h::ValueType::plain(h::ScalarKind::Number),
            true,
        );
        let subject_init = self.expr(&member.object)?;
        let program = self.pattern_value(held, pattern_span, |builder| {
            builder
                .regexp_program_array(&compiled.program, pattern_span)
                .kind
        })?;
        let subject_arg = self.read(&subject, span);
        let slots = self.literal(
            h::Literal::Number((2 * (compiled.groups + 1)) as f64),
            pattern_span,
        );
        let memo = self.literal(h::Literal::Boolean(!compiled.memo_blocked), pattern_span);
        let iterable = self.synthetic(
            h::ExprKind::Call {
                target: h::CallTarget::Project {
                    function,
                    kind: h::CallableKind::FreeFunction,
                    shape: None,
                },
                receiver: None,
                arguments: vec![program, subject_arg, slots, memo],
            },
            span,
        );
        let program = self.pattern_value(held, pattern_span, |builder| {
            builder
                .regexp_program_array(&compiled.program, pattern_span)
                .kind
        })?;
        let subject_arg = self.read(&subject, span);
        let slots = self.literal(
            h::Literal::Number((2 * (compiled.groups + 1)) as f64),
            pattern_span,
        );
        let memo = self.literal(h::Literal::Boolean(!compiled.memo_blocked), pattern_span);
        let starts_init = self.synthetic(
            h::ExprKind::Call {
                target: h::CallTarget::Project {
                    function: starts_function,
                    kind: h::CallableKind::FreeFunction,
                    shape: None,
                },
                receiver: None,
                arguments: vec![program, subject_arg, slots, memo],
            },
            span,
        );
        let zero_counter = self.literal(h::Literal::Number(0.0), span);
        let zero_index = self.literal(h::Literal::Number(0.0), span);
        let declarations = vec![
            self.declare(&subject, subject_init, span),
            self.declare(&starts, starts_init, span),
            self.declare(&counter, zero_counter, span),
            self.declare(&index, zero_index, span),
        ];
        Ok(Some(MatchAllLoop {
            iterable,
            bindings: vec![
                subject.clone(),
                starts.clone(),
                counter.clone(),
                index.clone(),
            ],
            declarations,
            starts,
            counter,
            index,
            subject,
        }))
    }
}

impl Builder<'_> {
    pub(super) fn is_never_call(&self, expression: &Expression<'_>) -> bool {
        matches!(expression, Expression::CallExpression(call) if self
            .checked
            .locals
            .never_calls
            .contains(&typeudon_frontend_registration::site::Site::of_oxc_call(call)))
    }

    /// Why a throw follows a call of a `never` function: the call never returns, and the analyses
    /// that prove narrowing and presence only know a throw as a path that ends.
    fn after_never_call(
        &mut self,
        expression: &Expression<'_>,
        call: h::StmtKind,
        span: oxc_span::Span,
    ) -> Result<h::StmtKind> {
        if !self.is_never_call(expression) {
            return Ok(call);
        }
        let h::StmtKind::Eval(h::Expr {
            kind:
                h::ExprKind::Call {
                    target: h::CallTarget::Project { function, .. },
                    ..
                },
            ..
        }) = &call
        else {
            typeudon_hir::bail_unsupported!(
                "a never-typed call requires a proven non-returning project target"
            );
        };
        self.nonreturning_calls.insert(*function);
        let call = self.synthetic_statement(call, span);
        let end = self.dead_path_end(span);
        Ok(h::StmtKind::Block(h::Block {
            bindings: Vec::new(),
            statements: vec![call, end],
        }))
    }
}
