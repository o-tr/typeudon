//! Held iterators (`check::set_iterators`) as an array and a position in it: the array itself for
//! an iterator of an array, a snapshot for a stable collection, or the insertion log of a changing Set.
//!
//! A live iterator that has ended stays ended, although its source may grow again, so ending
//! moves its position past every length.
use super::callbacks::CallbackLoop;
use super::element_read::ElementSource;
use super::*;
use crate::check::set_iterators::{Read, ReadSite, ResultRead};
use crate::check::{ArrayIteration, ArrayIteratorCall, SourceOffset, SourceSpan};
use oxc_span::Span;

#[derive(Clone, Copy)]
pub(super) struct HeldArray {
    fact: ArrayIteratorCall,
    source: ElementSource,
}

#[derive(Clone, Copy)]
pub(super) enum IteratorRead {
    BoundaryChecked,
    Array(HeldArray),
}

/// The representation of the `value` a held iterator result keeps: one element, or the pair of
/// an `entries()` iterator.
#[derive(Clone, Copy)]
enum ResultKind {
    Element(h::ArrayElementKind),
    Pair(h::ArrayElementKind),
}

impl ResultKind {
    fn value_type(self) -> h::ValueType {
        match self {
            Self::Element(element) => element.value_type(),
            Self::Pair(pair) => pair.value_type(),
        }
    }
}

pub(super) struct ReservedArray {
    held: HeldArray,
    checks: Vec<h::Stmt>,
}

#[derive(Clone)]
pub(super) struct MapEntryIterator {
    source: h::Binding,
    kind: h::MapType,
    key_element: h::ArrayElementKind,
    shape: Option<h::ShapeId>,
}

impl Builder<'_> {
    /// The member call `s.values()` or `s.keys()` an iterator is made from, with the kind of the
    /// table and the projection to walk.
    fn set_iterator_source<'a, 'b>(
        &self,
        v: &'b VariableDeclarator<'a>,
    ) -> Result<(&'b StaticMemberExpression<'a>, h::MapType, h::MapProjection)> {
        let Some(Expression::CallExpression(call)) =
            v.init.as_ref().map(super::expressions::transparent)
        else {
            anyhow::bail!("a set iterator is made by a call");
        };
        let Expression::StaticMemberExpression(member) = &call.callee else {
            anyhow::bail!("a set iterator is made by a member call");
        };
        let start = SourceOffset(v.span.start);
        if self.checked.set_iterators.pairs.contains(&start)
            || self.checked.set_iterators.map_entries.contains_key(&start)
        {
            // `entries` is no projection of the table; the collection is a local and its table
            // kind is the one of its binding.
            return Ok((
                member,
                self.collection_source_kind(&member.object)?,
                h::MapProjection::Keys,
            ));
        }
        let (kind, projection) = self
            .checked
            .host_calls
            .map_projections
            .get(&typeudon_frontend_registration::site::Site::of_oxc(member))
            .copied()
            .ok_or_else(|| anyhow::anyhow!("a set iterator lacks its checked set"))?;
        Ok((member, kind, projection))
    }

    /// The selected checked collection binding of an iterator source.
    fn collection_source_kind(&self, receiver: &Expression<'_>) -> Result<h::MapType> {
        let Expression::Identifier(set) = super::expressions::transparent(receiver) else {
            anyhow::bail!("an iterator source is a checked local or module collection");
        };
        let declared = match self.lookup(set.name.as_str()) {
            Ok(binding) => Some(binding.declared),
            Err(_) => self
                .checked
                .references
                .module_references
                .get(&typeudon_frontend_registration::site::Site::of_oxc_ident(
                    set,
                ))
                .and_then(|id| self.modules.get(id))
                .map(|binding| binding.declared),
        };
        let Some(h::PayloadKind::Map(kind)) = declared.and_then(|ty| ty.payload) else {
            anyhow::bail!("an iterator lacks its checked collection");
        };
        Ok(kind)
    }

    /// A checked alias of an iterator or a held result has no storage of its own.
    fn iterator_alias(&self, v: &VariableDeclarator<'_>) -> Result<bool> {
        let Some(root) = self
            .checked
            .set_iterators
            .aliases
            .get(&SourceOffset(v.span.start))
        else {
            return Ok(false);
        };
        anyhow::ensure!(
            self.set_iterators.contains_key(root) || self.set_results.contains_key(root),
            "checked iterator alias lacks its root"
        );
        Ok(true)
    }

    /// The array and the position of an iterator, which stand where the iterator would be.
    pub(super) fn reserve_set_iterator(
        &mut self,
        v: &VariableDeclarator<'_>,
        id: &BindingIdentifier<'_>,
    ) -> Result<Vec<h::Binding>> {
        if self.iterator_alias(v)? {
            return Ok(Vec::new());
        }
        if let Some(fact) = v.init.as_ref().and_then(|init| self.array_iterator(init)) {
            let fact = fact.fact;
            let (items, position) = self.iterator_locals(v, id, fact.array)?;
            // The block reserves all cursors first. Keep checks with the cursor
            // until the declaring statement owns their placement.
            let mut checks = Vec::new();
            let source = ElementSource::capture(
                self,
                &items,
                super::element_read::iterator_presence(fact),
                &mut checks,
                v.span,
            );
            self.array_iterator_locals.insert(
                SourceOffset(v.span.start),
                ReservedArray {
                    held: HeldArray { fact, source },
                    checks,
                },
            );
            return Ok(vec![items, position]);
        }
        let (_, kind, projection) = self.set_iterator_source(v)?;
        let start = SourceOffset(v.span.start);
        if let Some(&shape) = self.checked.set_iterators.map_entries.get(&start) {
            let key_element = kind.array_element(h::MapProjection::Keys).ok_or_else(|| {
                anyhow::anyhow!("the keys of this Map have no array representation")
            })?;
            let source = self.binding("mapIteratorSource", h::ValueType::map(kind), false);
            let (items, position) =
                self.iterator_locals(v, id, h::ValueType::array(key_element))?;
            self.map_iterator_entries.insert(
                start,
                MapEntryIterator {
                    source: source.clone(),
                    kind,
                    key_element,
                    shape,
                },
            );
            return Ok(vec![source, items, position]);
        }
        if self
            .checked
            .set_iterators
            .live_iterators
            .contains_key(&start)
        {
            // The log of the set the iterator walks stands for its array.
            let set = self.checked.set_iterators.live_iterators[&SourceOffset(v.span.start)];
            let log = self.live_state_of(set)?.log;
            let position = self.binding(
                "setIteratorPosition",
                h::ValueType::plain(h::ScalarKind::Number),
                true,
            );
            let scope = self.scopes.last_mut().unwrap();
            anyhow::ensure!(
                scope
                    .insert(format!("{} position", id.name), position.clone())
                    .is_none(),
                "duplicate lexical binding"
            );
            self.set_iterators
                .insert(SourceOffset(v.span.start), (log, position.clone()));
            return Ok(vec![position]);
        }
        let element = kind.array_element(projection).ok_or_else(|| {
            anyhow::anyhow!("this collection projection has no array representation")
        })?;
        let (items, position) = self.iterator_locals(v, id, h::ValueType::array(element))?;
        Ok(vec![items, position])
    }

    /// The two locals of an iterator that walks an array of type `array`.
    fn iterator_locals(
        &mut self,
        v: &VariableDeclarator<'_>,
        id: &BindingIdentifier<'_>,
        array: h::ValueType,
    ) -> Result<(h::Binding, h::Binding)> {
        let items = self.binding(id.name.as_str(), array, false);
        let position = self.binding(
            "setIteratorPosition",
            h::ValueType::plain(h::ScalarKind::Number),
            true,
        );
        let scope = self.scopes.last_mut().unwrap();
        anyhow::ensure!(
            scope.insert(id.name.to_string(), items.clone()).is_none()
                && scope
                    .insert(format!("{} position", id.name), position.clone())
                    .is_none(),
            "duplicate lexical binding"
        );
        self.set_iterators.insert(
            SourceOffset(v.span.start),
            (items.clone(), position.clone()),
        );
        Ok((items, position))
    }

    pub(super) fn set_iterator_declarations(
        &mut self,
        v: &VariableDeclarator<'_>,
    ) -> Result<Vec<h::Declaration>> {
        if self.iterator_alias(v)? {
            return Ok(Vec::new());
        }
        let (items, position) = self.set_iterators[&SourceOffset(v.span.start)].clone();
        let span = v.span;
        if let Some(reserved) = self
            .array_iterator_locals
            .get_mut(&SourceOffset(v.span.start))
        {
            let checks = std::mem::take(&mut reserved.checks);
            let receiver = v
                .init
                .as_ref()
                .and_then(|init| self.array_iterator_receiver(init))
                .ok_or_else(|| anyhow::anyhow!("an array iterator has a receiver"))?;
            let array = self.expr(receiver)?;
            self.iterator_requirements.extend(checks);
            let zero = self.literal(h::Literal::Number(0.0), span);
            return Ok(vec![
                h::Declaration {
                    binding: items,
                    initializer: array,
                },
                h::Declaration {
                    binding: position,
                    initializer: zero,
                },
            ]);
        }
        let (member, kind, projection) = self.set_iterator_source(v)?;
        let start = SourceOffset(v.span.start);
        if let Some(entry) = self.map_iterator_entries.get(&start).cloned() {
            let receiver = self.expr(&member.object)?;
            let source = h::Declaration {
                binding: entry.source.clone(),
                initializer: receiver,
            };
            let keys_receiver = self.read(&entry.source, span);
            let keys = self.synthetic(
                h::ExprKind::Call {
                    target: h::CallTarget::Host(h::HostCall::MapToArray(kind, projection)),
                    receiver: Some(Box::new(keys_receiver)),
                    arguments: Vec::new(),
                },
                span,
            );
            let zero = self.literal(h::Literal::Number(0.0), span);
            return Ok(vec![
                source,
                h::Declaration {
                    binding: items,
                    initializer: keys,
                },
                h::Declaration {
                    binding: position,
                    initializer: zero,
                },
            ]);
        }
        if self
            .checked
            .set_iterators
            .live_iterators
            .contains_key(&start)
        {
            let zero = self.literal(h::Literal::Number(0.0), span);
            return Ok(vec![h::Declaration {
                binding: position,
                initializer: zero,
            }]);
        }
        let receiver = self.expr(&member.object)?;
        let keys = self.synthetic(
            h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::MapToArray(kind, projection)),
                receiver: Some(Box::new(receiver)),
                arguments: Vec::new(),
            },
            span,
        );
        let zero = self.literal(h::Literal::Number(0.0), span);
        Ok(vec![
            h::Declaration {
                binding: items,
                initializer: keys,
            },
            h::Declaration {
                binding: position,
                initializer: zero,
            },
        ])
    }

    /// `position < length ? position++ < 0 : true`: false and a step while an element remains,
    /// true once the position is at the end.
    fn iterator_done(
        &mut self,
        items: &h::Binding,
        position: &h::Binding,
        ends: bool,
        span: Span,
    ) -> h::Expr {
        let test = self.below_live_length(position, items, span);
        let step = self.synthetic(
            h::ExprKind::Update {
                operator: h::UpdateOperator::Increment,
                target: h::Place::Local(position.id),
                prefix: false,
            },
            span,
        );
        let zero = self.literal(h::Literal::Number(0.0), span);
        let stepped = self.synthetic(
            h::ExprKind::Binary {
                operator: h::BinaryOperator::LessThan,
                left: Box::new(step),
                right: Box::new(zero),
            },
            span,
        );
        let done = if ends {
            self.iterator_end(position, span)
        } else {
            self.literal(h::Literal::Boolean(true), span)
        };
        self.synthetic(
            h::ExprKind::Conditional {
                test: Box::new(test),
                yes: Box::new(stepped),
                no: Box::new(done),
            },
            span,
        )
    }

    /// `(position = END) >= 0`: true, having moved the position past every length.
    fn iterator_end(&mut self, position: &h::Binding, span: Span) -> h::Expr {
        let end = self.literal(h::Literal::Number(f64::from(i32::MAX)), span);
        let ended = self.assign_value(position, end, span);
        let zero = self.literal(h::Literal::Number(0.0), span);
        self.synthetic(
            h::ExprKind::Binary {
                operator: h::BinaryOperator::GreaterEqualThan,
                left: Box::new(ended),
                right: Box::new(zero),
            },
            span,
        )
    }

    /// `undefined`, which also ends an array iterator.
    fn iterator_past(&mut self, position: &h::Binding, ends: bool, span: Span) -> h::Expr {
        let undefined = self.literal(h::Literal::Undefined, span);
        if !ends {
            return undefined;
        }
        let test = self.iterator_end(position, span);
        let other = self.literal(h::Literal::Undefined, span);
        self.synthetic(
            h::ExprKind::Conditional {
                test: Box::new(test),
                yes: Box::new(undefined),
                no: Box::new(other),
            },
            span,
        )
    }

    fn iterator_read(&self, declaration: SourceOffset) -> IteratorRead {
        match self.array_iterator_locals.get(&declaration) {
            Some(reserved) => IteratorRead::Array(reserved.held),
            None => IteratorRead::BoundaryChecked,
        }
    }

    /// The element at the position, stepping past it when `advance`; for `entries()` the pair
    /// `[items[position], items[position++]]`, whose left read sees the position the right read
    /// then steps past.
    fn iterator_element(
        &mut self,
        (items, position): (&h::Binding, &h::Binding),
        pairs: bool,
        read: IteratorRead,
        advance: bool,
        map_entry: Option<&MapEntryIterator>,
        span: Span,
    ) -> Result<h::Expr> {
        let h::PayloadKind::Array(element) = items
            .declared
            .payload
            .ok_or_else(|| anyhow::anyhow!("an iterator holds its keys as an array"))?
        else {
            anyhow::bail!("an iterator holds its keys as an array");
        };
        if let Some(entry) = map_entry {
            let key_source = match read {
                IteratorRead::BoundaryChecked => ElementSource::boundary_checked(items),
                IteratorRead::Array(held) => held.source,
            };
            let key_index = self.read(position, span);
            let key = key_source.at(self, key_index, span);
            let argument_index = if advance {
                self.synthetic(
                    h::ExprKind::Update {
                        operator: h::UpdateOperator::Increment,
                        target: h::Place::Local(position.id),
                        prefix: false,
                    },
                    span,
                )
            } else {
                self.read(position, span)
            };
            let argument = key_source.at(self, argument_index, span);
            let receiver = self.read(&entry.source, span);
            let value = self.iterator_map_value(entry.kind, receiver, argument, span);
            let payload = match entry.shape {
                Some(shape) => Some(h::PayloadKind::Object(shape)),
                None => Some(h::PayloadKind::Array(entry.key_element)),
            };
            return self.pair_value(payload, key, value, span);
        }
        let at = |this: &mut Self, advance: bool| {
            let source = match read {
                IteratorRead::BoundaryChecked => ElementSource::boundary_checked(items),
                IteratorRead::Array(held) => held.source,
            };
            let index = if advance {
                this.synthetic(
                    h::ExprKind::Update {
                        operator: h::UpdateOperator::Increment,
                        target: h::Place::Local(position.id),
                        prefix: false,
                    },
                    span,
                )
            } else {
                this.read(position, span)
            };
            source.at(this, index, span)
        };
        let step = |this: &mut Self| {
            if advance {
                this.synthetic(
                    h::ExprKind::Update {
                        operator: h::UpdateOperator::Increment,
                        target: h::Place::Local(position.id),
                        prefix: false,
                    },
                    span,
                )
            } else {
                this.read(position, span)
            }
        };
        if let IteratorRead::Array(HeldArray { fact, .. }) = read {
            match fact.iteration {
                ArrayIteration::Keys => return Ok(step(self)),
                ArrayIteration::Values => {}
                ArrayIteration::Entries => {
                    let pair = fact.pair.ok_or_else(|| {
                        typeudon_hir::Unsupported::reject(
                            "the entries of this array are not available as an array",
                        )
                    })?;
                    let first = self.read(position, span);
                    let second = at(self, advance);
                    return self.pair_value(pair.value_type().payload, first, second, span);
                }
            }
        }
        let last = at(self, advance);
        if !pairs {
            return Ok(last);
        }
        let first = at(self, false);
        Ok(self.synthetic(
            h::ExprKind::Array {
                element,
                items: vec![h::ArrayItem::Element(first), h::ArrayItem::Element(last)],
            },
            span,
        ))
    }

    /// The value of one iterator step; exhausting an array keeps it exhausted.
    pub(super) fn iterator_value_step(
        &mut self,
        (items, position): (&h::Binding, &h::Binding),
        pairs: bool,
        read: IteratorRead,
        ends: bool,
        map_entry: Option<&MapEntryIterator>,
        span: Span,
    ) -> Result<h::Expr> {
        // `position < length ? items[position++] : undefined`
        let test = self.below_live_length(position, items, span);
        let element =
            self.iterator_element((items, position), pairs, read, true, map_entry, span)?;
        let undefined = self.iterator_past(position, ends, span);
        Ok(self.synthetic(
            h::ExprKind::Conditional {
                test: Box::new(test),
                yes: Box::new(element),
                no: Box::new(undefined),
            },
            span,
        ))
    }

    /// A step whose value is discarded, including an elision in an array pattern.
    pub(super) fn iterator_discard_step(
        &mut self,
        items: &h::Binding,
        position: &h::Binding,
        ends: bool,
        span: Span,
    ) -> h::Expr {
        if ends {
            // `position = position < length ? position + 1 : END`
            let test = self.below_live_length(position, items, span);
            let at = self.read(position, span);
            let one = self.literal(h::Literal::Number(1.0), span);
            let next = self.synthetic(
                h::ExprKind::Binary {
                    operator: h::BinaryOperator::Addition,
                    left: Box::new(at),
                    right: Box::new(one),
                },
                span,
            );
            let end = self.literal(h::Literal::Number(f64::from(i32::MAX)), span);
            let to = self.synthetic(
                h::ExprKind::Conditional {
                    test: Box::new(test),
                    yes: Box::new(next),
                    no: Box::new(end),
                },
                span,
            );
            self.assign_value(position, to, span)
        } else {
            // `position += position < length ? 1 : 0`
            let test = self.below_live_length(position, items, span);
            let one = self.literal(h::Literal::Number(1.0), span);
            let zero = self.literal(h::Literal::Number(0.0), span);
            let by = self.synthetic(
                h::ExprKind::Conditional {
                    test: Box::new(test),
                    yes: Box::new(one),
                    no: Box::new(zero),
                },
                span,
            );
            self.synthetic(
                h::ExprKind::Assign {
                    operator: h::AssignmentOperator::Addition,
                    target: h::Place::Local(position.id),
                    value: Box::new(by),
                },
                span,
            )
        }
    }

    /// The declaration of the held iterator that `expression` consumes by a spread,
    /// `Array.from` or `new Set`, if it is one.
    pub(super) fn held_iterator_consumer(
        &self,
        expression: &Expression<'_>,
    ) -> Option<SourceOffset> {
        let expression = super::expressions::transparent(expression);
        let span = expression.span();
        self.checked
            .set_iterators
            .consumers
            .get(&SourceSpan {
                start: span.start,
                end: span.end,
            })
            .copied()
    }

    /// The declaration of the held iterator that `statement` walks by `for...of`, if it is
    /// one.
    pub(super) fn held_iterator_loop_declaration(
        &self,
        statement: &ForOfStatement<'_>,
    ) -> Option<SourceOffset> {
        let expression = super::expressions::transparent(&statement.right);
        let span = expression.span();
        self.checked
            .set_iterators
            .loops
            .get(&SourceSpan {
                start: span.start,
                end: span.end,
            })
            .copied()
    }

    /// `position = END`, ending a held iterator once no position remains.
    fn iterator_finish(&mut self, position: &h::Binding, span: Span) -> h::Expr {
        let end = self.literal(h::Literal::Number(f64::from(i32::MAX)), span);
        self.assign_value(position, end, span)
    }

    /// Walks a held iterator to its end, calling `step` once for each remaining element;
    /// the position advances as each element is taken and ends once no position remains.
    fn held_iterator_walk(
        &mut self,
        declaration: SourceOffset,
        span: Span,
        step: impl FnOnce(&mut Self, h::Expr) -> Result<h::Block>,
    ) -> Result<h::Stmt> {
        let (items, position) = self
            .set_iterators
            .get(&declaration)
            .cloned()
            .ok_or_else(|| anyhow::anyhow!("a held iterator lacks its array and position"))?;
        let mut statements = Vec::new();
        if self
            .checked
            .set_iterators
            .live_iterators
            .contains_key(&declaration)
        {
            statements.push(self.skip_dead_entries(declaration, &items, &position, span)?);
        }
        let inside = self.below_live_length(&position, &items, span);
        let outside = self.synthetic(
            h::ExprKind::Unary {
                operator: h::UnaryOperator::LogicalNot,
                argument: Box::new(inside),
            },
            span,
        );
        let finish = self.iterator_finish(&position, span);
        let finish = self.synthetic_statement(h::StmtKind::Eval(finish), span);
        let leave = self.synthetic_statement(h::StmtKind::Break, span);
        let stop_body = self.synthetic_statement(
            h::StmtKind::Block(h::Block {
                bindings: Vec::new(),
                statements: vec![finish, leave],
            }),
            span,
        );
        let stop = self.synthetic_statement(
            h::StmtKind::If {
                test: outside,
                yes: Box::new(stop_body),
                no: None,
            },
            span,
        );
        statements.push(stop);
        let entry = self.map_iterator_entries.get(&declaration).cloned();
        let value = self.iterator_element(
            (&items, &position),
            self.checked.set_iterators.pairs.contains(&declaration),
            self.iterator_read(declaration),
            true,
            entry.as_ref(),
            span,
        )?;
        let iteration = step(self, value)?;
        let iteration = self.synthetic_statement(h::StmtKind::Block(iteration), span);
        statements.push(iteration);
        let always = self.literal(h::Literal::Boolean(true), span);
        let body = self.synthetic_statement(
            h::StmtKind::Block(h::Block {
                bindings: Vec::new(),
                statements,
            }),
            span,
        );
        Ok(self.synthetic_statement(
            h::StmtKind::While {
                test: always,
                body: Box::new(body),
            },
            span,
        ))
    }

    /// Materializes the remaining elements of a held iterator into a fresh array and
    /// advances the iterator in evaluation order. Returns the loop that fills `result`.
    pub(super) fn hoist_held_iterator_positions(
        &mut self,
        declaration: SourceOffset,
        span: Span,
    ) -> Result<CallbackLoop> {
        let items = self
            .set_iterators
            .get(&declaration)
            .map(|(items, _)| items.clone())
            .ok_or_else(|| anyhow::anyhow!("a held iterator lacks its array and position"))?;
        let (ResultKind::Element(element) | ResultKind::Pair(element)) =
            self.result_kind(&items, declaration)?;
        let result = self.binding("__held_values", h::ValueType::array(element), false);
        let empty = self.synthetic(
            h::ExprKind::Array {
                element,
                items: Vec::new(),
            },
            span,
        );
        let declare = self.declare(&result, empty, span);
        let looped = self.held_iterator_walk(declaration, span, |this, value| {
            let target = this.read(&result, span);
            let push = this.synthetic(
                h::ExprKind::Call {
                    target: h::CallTarget::Host(h::HostCall::ArrayPush),
                    receiver: Some(Box::new(target)),
                    arguments: vec![value],
                },
                span,
            );
            Ok(h::Block {
                bindings: Vec::new(),
                statements: vec![this.synthetic_statement(h::StmtKind::Eval(push), span)],
            })
        })?;
        self.held_operands.insert((span.start, span.end), result.id);
        Ok(CallbackLoop {
            bindings: vec![result.clone()],
            statements: vec![declare, looped],
            result: Some(result),
        })
    }

    /// `for (const item of it) body` for a held iterator: each step takes the element at the
    /// current position, advances the position, binds the loop variable and runs the body.
    pub(super) fn held_iterator_loop(
        &mut self,
        statement: &ForOfStatement<'_>,
        declaration: SourceOffset,
    ) -> Result<h::StmtKind> {
        let ForStatementLeft::VariableDeclaration(binding) = &statement.left else {
            anyhow::bail!(
                "for-of requires a declaration before `of`: write `for (const item of items)` and assign the item inside the loop"
            );
        };
        anyhow::ensure!(
            binding.declarations.len() == 1 && binding.declarations[0].init.is_none(),
            "for-of requires one binding"
        );
        let span = statement.span;
        self.scopes.push(HashMap::default());
        let lowered = (|| -> Result<h::StmtKind> {
            let binding = self
                .reserve(binding)?
                .into_iter()
                .next()
                .ok_or_else(|| anyhow::anyhow!("for-of reserved no binding"))?;
            let walked = self.held_iterator_walk(declaration, span, |this, value| {
                let declare = this.declare(&binding, value, span);
                let body = this.loop_body(&statement.body)?;
                let body = this.stepped_body(&statement.body, body);
                Ok(h::Block {
                    bindings: vec![binding.clone()],
                    statements: vec![declare, body],
                })
            })?;
            Ok(walked.kind)
        })();
        self.scopes.pop();
        lowered
    }

    /// The actual acquisition in a checked immediate terminal. Both the
    /// ordinary first-key fact and shared ReadSite use this one projection.
    pub(super) fn immediate_iterator_acquisition<'e, 'a>(
        terminal: &'e StaticMemberExpression<'a>,
    ) -> Result<&'e Expression<'a>> {
        let Expression::CallExpression(next) = super::expressions::transparent(&terminal.object)
        else {
            anyhow::bail!("checked immediate iterator has no next call");
        };
        let Expression::StaticMemberExpression(member) = &next.callee else {
            anyhow::bail!("checked immediate iterator has no selected next member");
        };
        typeudon_hir::ensure_supported!(
            !terminal.optional
                && !next.optional
                && !member.optional
                && next.arguments.is_empty()
                && next.type_arguments.is_none(),
            "an immediate iterator requires an ordinary zero-argument next call"
        );
        Ok(super::expressions::transparent(&member.object))
    }

    pub(super) fn immediate_collection_receiver<'e, 'a>(
        acquisition: &'e Expression<'a>,
    ) -> Result<&'e Expression<'a>> {
        let Expression::CallExpression(projection) = acquisition else {
            anyhow::bail!("checked immediate collection acquisition is not a call");
        };
        let Expression::StaticMemberExpression(member) = &projection.callee else {
            anyhow::bail!("checked immediate collection acquisition has no member");
        };
        typeudon_hir::ensure_supported!(
            !projection.optional
                && !member.optional
                && projection.arguments.is_empty()
                && projection.type_arguments.is_none(),
            "an immediate collection iterator requires an ordinary zero-argument acquisition"
        );
        Ok(&member.object)
    }

    /// A fresh first step has no retained cursor; the source remains one
    /// ordered operand, and the same checked projection chooses its result.
    fn immediate_iterator_read(
        &mut self,
        e: &Expression<'_>,
        fact: crate::check::set_iterators::ImmediateRead,
    ) -> Result<h::Expr> {
        use crate::check::set_iterators::ImmediateSource;
        let span = e.span();
        let Expression::StaticMemberExpression(done) = e else {
            anyhow::bail!("checked immediate iterator terminal is not a member");
        };
        let acquisition = Self::immediate_iterator_acquisition(done)?;
        anyhow::ensure!(
            acquisition.span().start == fact.acquisition.start
                && acquisition.span().end == fact.acquisition.end,
            "checked immediate iterator acquisition changed"
        );
        if fact.read == Read::Value {
            return self.immediate_iterator_value(acquisition, fact.source, span);
        }
        let (receiver, target) = match fact.source {
            ImmediateSource::Array => (
                self.array_iterator_receiver(acquisition)
                    .ok_or_else(|| anyhow::anyhow!("immediate iterator lacks its checked array"))?,
                h::FieldTarget::ArrayLength,
            ),
            ImmediateSource::Collection { .. } => {
                let receiver = Self::immediate_collection_receiver(acquisition)?;
                (
                    receiver,
                    h::FieldTarget::MapSize(self.collection_source_kind(receiver)?),
                )
            }
        };
        let receiver = self.expr(receiver)?;
        let size = self.synthetic(
            h::ExprKind::Get {
                target,
                receiver: Some(Box::new(receiver)),
            },
            span,
        );
        let zero = self.literal(h::Literal::Number(0.0), span);
        Ok(self.synthetic(
            h::ExprKind::Binary {
                operator: h::BinaryOperator::StrictEquality,
                left: Box::new(size),
                right: Box::new(zero),
            },
            span,
        ))
    }

    fn immediate_iterator_value(
        &mut self,
        acquisition: &Expression<'_>,
        source: crate::check::set_iterators::ImmediateSource,
        span: Span,
    ) -> Result<h::Expr> {
        use crate::check::set_iterators::{ImmediateCollectionValue, ImmediateSource};
        match source {
            ImmediateSource::Array => {
                let iterator = self
                    .array_iterator(acquisition)
                    .ok_or_else(|| anyhow::anyhow!("immediate iterator lacks its checked array"))?;
                let receiver =
                    self.expr(self.array_iterator_receiver(acquisition).ok_or_else(|| {
                        anyhow::anyhow!("immediate iterator lacks its checked array")
                    })?)?;
                let fact = iterator.fact;
                match fact.iteration {
                    ArrayIteration::Values => {
                        let zero = self.literal(h::Literal::Number(0.0), span);
                        Ok(self
                            .synthetic(h::ExprKind::boundary_checked_index(receiver, zero), span))
                    }
                    ArrayIteration::Keys => {
                        let length = self.synthetic(
                            h::ExprKind::Get {
                                target: h::FieldTarget::ArrayLength,
                                receiver: Some(Box::new(receiver)),
                            },
                            span,
                        );
                        let zero = self.literal(h::Literal::Number(0.0), span);
                        let test = self.synthetic(
                            h::ExprKind::Binary {
                                operator: h::BinaryOperator::GreaterThan,
                                left: Box::new(length),
                                right: Box::new(zero),
                            },
                            span,
                        );
                        let key = self.literal(h::Literal::Number(0.0), span);
                        Ok(self.first_or_undefined(test, key, span))
                    }
                    ArrayIteration::Entries => {
                        let pair = fact.pair.ok_or_else(|| {
                            typeudon_hir::Unsupported::reject(
                                "the entries of this array are not available as an array",
                            )
                        })?;
                        let items = self.binding("firstArray", fact.array, false);
                        let position = self.binding(
                            "firstPosition",
                            h::ValueType::plain(h::ScalarKind::Number),
                            false,
                        );
                        let zero = self.literal(h::Literal::Number(0.0), span);
                        let start = self.declare(&position, zero, span);
                        let mut statements = vec![start];
                        let source = ElementSource::capture(
                            self,
                            &items,
                            super::element_read::iterator_presence(fact),
                            &mut statements,
                            span,
                        );
                        let read = IteratorRead::Array(HeldArray { fact, source });
                        let test = self.below_live_length(&position, &items, span);
                        let value = self.iterator_element(
                            (&items, &position),
                            false,
                            read,
                            false,
                            None,
                            span,
                        )?;
                        let result = self.first_or_undefined(test, value, span);
                        self.first_value_helper(
                            items,
                            receiver,
                            h::Block {
                                bindings: vec![position],
                                statements,
                            },
                            result,
                            pair.value_type(),
                            span,
                        )
                    }
                }
            }
            ImmediateSource::Collection { value: Some(value) } => {
                let source = Self::immediate_collection_receiver(acquisition)?;
                let kind = self.collection_source_kind(source)?;
                let receiver = self.expr(source)?;
                if value == ImmediateCollectionValue::Projection(h::MapProjection::Keys) {
                    return Ok(self.first_collection_key(kind, receiver, span));
                }
                let items = self.binding("firstCollection", h::ValueType::map(kind), false);
                let key = self.binding(
                    "firstKey",
                    kind.key_type().join(h::ValueType::UNDEFINED)?,
                    false,
                );
                let read = self.read(&items, span);
                let first = self.first_collection_key(kind, read, span);
                let start = self.declare(&key, first, span);
                let read_key = self.read(&key, span);
                let absent = self.literal(h::Literal::Undefined, span);
                let test = self.synthetic(
                    h::ExprKind::Binary {
                        operator: h::BinaryOperator::StrictInequality,
                        left: Box::new(read_key),
                        right: Box::new(absent),
                    },
                    span,
                );
                let (value, ty) = match value {
                    ImmediateCollectionValue::Projection(h::MapProjection::Values) => (
                        self.first_map_value(kind, &items, &key, span),
                        kind.value_type(),
                    ),
                    ImmediateCollectionValue::Pair { pair, set } => {
                        let first = self.read(&key, span);
                        let second = if set {
                            self.read(&key, span)
                        } else {
                            self.first_map_value(kind, &items, &key, span)
                        };
                        (
                            self.pair_value(pair.value_type().payload, first, second, span)?,
                            pair.value_type(),
                        )
                    }
                    _ => unreachable!("key projection returned above"),
                };
                let result = self.first_or_undefined(test, value, span);
                self.first_value_helper(
                    items,
                    receiver,
                    h::Block {
                        bindings: vec![key],
                        statements: vec![start],
                    },
                    result,
                    ty,
                    span,
                )
            }
            _ => anyhow::bail!("checked first iterator value lacks its projection"),
        }
    }

    pub(super) fn first_collection_key_kind(kind: h::MapType, receiver: h::Expr) -> h::ExprKind {
        h::ExprKind::Call {
            target: h::CallTarget::Host(h::HostCall::MapFirstKey(kind)),
            receiver: Some(Box::new(receiver)),
            arguments: Vec::new(),
        }
    }

    fn first_collection_key(&mut self, kind: h::MapType, receiver: h::Expr, span: Span) -> h::Expr {
        self.synthetic(Self::first_collection_key_kind(kind, receiver), span)
    }

    fn first_map_value(
        &mut self,
        kind: h::MapType,
        items: &h::Binding,
        key: &h::Binding,
        span: Span,
    ) -> h::Expr {
        let receiver = self.read(items, span);
        let key = self.read(key, span);
        self.iterator_map_value(kind, receiver, key, span)
    }

    fn iterator_map_value(
        &mut self,
        kind: h::MapType,
        receiver: h::Expr,
        key: h::Expr,
        span: Span,
    ) -> h::Expr {
        self.synthetic(
            h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::Map(kind, h::MapMember::GetPresent)),
                receiver: Some(Box::new(receiver)),
                arguments: vec![key],
            },
            span,
        )
    }

    fn first_or_undefined(&mut self, test: h::Expr, value: h::Expr, span: Span) -> h::Expr {
        let absent = self.literal(h::Literal::Undefined, span);
        self.synthetic(
            h::ExprKind::Conditional {
                test: Box::new(test),
                yes: Box::new(value),
                no: Box::new(absent),
            },
            span,
        )
    }

    /// An immediate pair or values projection observes the same captured
    /// receiver more than once. The ordinary helper call owns that evaluation
    /// and all locals; nothing persists beyond the first result.
    fn first_value_helper(
        &mut self,
        parameter: h::Binding,
        receiver: h::Expr,
        mut body: h::Block,
        value: h::Expr,
        ty: h::ValueType,
        span: Span,
    ) -> Result<h::Expr> {
        body.statements
            .push(self.synthetic_statement(h::StmtKind::Return(Some(value)), span));
        let id = self.reserve_deferred_callable()?;
        let function = h::Function {
            id,
            is_async: false,
            kind: h::CallableKind::FreeFunction,
            parameters: vec![h::Parameter {
                binding: parameter.id,
                name: parameter.name,
                ty: parameter.declared,
                initialization: h::ParameterInit::Required,
                stable_reference: false,
            }],
            return_kind: h::ReturnKind::Value(ty.join(h::ValueType::UNDEFINED)?),
            body,
            object_shape: None,
            object_fields: None,
            default_locals: Vec::new(),
            never: false,
        };
        self.behaviour_calls.insert(
            ("<first iterator value>".to_owned(), id.0.to_string()),
            calls::BehaviourCallFunction { function },
        );
        Ok(self.synthetic(Self::helper_call(id, vec![receiver]), span))
    }

    /// A `next()` of a snapshot iterator read as `done` or `value`, or discarded; a read of a held
    /// result; or the value materialized for a spread, `Array.from` or `new Set` of a held
    /// iterator.
    pub(super) fn set_iterator_read(&mut self, e: &Expression<'_>) -> Result<Option<h::Expr>> {
        let span = e.span();
        let key = crate::check::SourceSpan {
            start: span.start,
            end: span.end,
        };
        if self.held_iterator_consumer(e).is_some() {
            if let Some(held) = self.held_operands.remove(&(span.start, span.end)) {
                return Ok(Some(self.synthetic(h::ExprKind::Local(held), span)));
            }
            typeudon_hir::bail_unsupported!(
                "a held iterator consumed by a spread, Array.from or new Set is advanced before anything else in the statement has an effect"
            );
        }
        if let Some(&(result, read)) = self.checked.set_iterators.result_reads.get(&key) {
            let (done, value, _) = self.set_results[&result].clone();
            return Ok(Some(match read {
                ResultRead::Done => self.read(&done, span),
                ResultRead::Value => self.read(&value, span),
                ResultRead::Undefined => self.literal(h::Literal::Undefined, span),
                ResultRead::Maybe => {
                    let test = self.read(&done, span);
                    let present = self.read(&value, span);
                    let undefined = self.literal(h::Literal::Undefined, span);
                    self.synthetic(
                        h::ExprKind::Conditional {
                            test: Box::new(test),
                            yes: Box::new(undefined),
                            no: Box::new(present),
                        },
                        span,
                    )
                }
            }));
        }
        let Some(&site) = self.checked.set_iterators.reads.get(&key) else {
            return Ok(None);
        };
        let (declaration, read) = match site {
            ReadSite::Held { declaration, read } => (declaration, read),
            ReadSite::Immediate(fact) => {
                return self.immediate_iterator_read(e, fact).map(Some);
            }
        };
        let pairs = self.checked.set_iterators.pairs.contains(&declaration);
        let map_entry = self.map_iterator_entries.get(&declaration).cloned();
        self.live_next_read(declaration, e)?;
        let state = self.set_iterators[&declaration].clone();
        let (items, position) = state;
        let source = self.iterator_read(declaration);
        let ends = matches!(source, IteratorRead::Array(_));
        let expression = match read {
            Read::Done => self.iterator_done(&items, &position, ends, span),
            Read::Value => self.iterator_value_step(
                (&items, &position),
                pairs,
                source,
                ends,
                map_entry.as_ref(),
                span,
            )?,
            Read::Discarded => self.iterator_discard_step(&items, &position, ends, span),
        };
        Ok(Some(expression))
    }

    /// The representation a held result's `value` stores: the element itself, or the `[index,
    /// element]` pair of `entries()`. A key of an array is a number.
    fn result_kind(&self, items: &h::Binding, iterator: SourceOffset) -> Result<ResultKind> {
        if let IteratorRead::Array(held) = self.iterator_read(iterator) {
            match held.fact.iteration {
                ArrayIteration::Keys => {
                    return Ok(ResultKind::Element(h::ArrayElementKind::Scalar(
                        h::ScalarKind::Number,
                    )));
                }
                ArrayIteration::Entries => {
                    let pair = held.fact.pair.ok_or_else(|| {
                        typeudon_hir::Unsupported::reject(
                            "the entries of this array are not available as a pair",
                        )
                    })?;
                    typeudon_hir::ensure_supported!(
                        matches!(
                            pair,
                            h::ArrayElementKind::Array(_) | h::ArrayElementKind::Object(_)
                        ),
                        "a held entries iterator result needs a supported pair"
                    );
                    return Ok(ResultKind::Pair(pair));
                }
                ArrayIteration::Values => {}
            }
        }
        let Some(h::PayloadKind::Array(element)) = items.declared.payload else {
            anyhow::bail!("an iterator holds its keys as an array");
        };
        if let Some(entry) = self.map_iterator_entries.get(&iterator) {
            let pair = match entry.shape {
                Some(shape) => h::ArrayElementKind::Object(shape),
                None => entry.key_element.nested(1).ok_or_else(|| {
                    typeudon_hir::Unsupported::reject(
                        "the entries of this Map are not available as a pair",
                    )
                })?,
            };
            return Ok(ResultKind::Pair(pair));
        }
        if self.checked.set_iterators.pairs.contains(&iterator) {
            let pair = element.nested(1).ok_or_else(|| {
                typeudon_hir::Unsupported::reject(
                    "the entries of this snapshot iterator are not available as a pair",
                )
            })?;
            return Ok(ResultKind::Pair(pair));
        }
        Ok(ResultKind::Element(element))
    }

    /// The starting value of a held result's `value`, read only once the iterator has ended.
    fn result_start(&mut self, kind: ResultKind, span: Span) -> Result<h::Expr> {
        match kind {
            ResultKind::Element(element) => self.element_start(element, span),
            ResultKind::Pair(pair) => {
                let ty = pair.value_type();
                let Some(h::PayloadKind::Array(element)) = ty.payload else {
                    let h::ArrayElementKind::Object(_) = pair else {
                        typeudon_hir::bail_unsupported!(
                            "a held entries iterator result needs an array or record pair"
                        );
                    };
                    let Some(value) = self.absent_value(ty, span, &mut Vec::new(), &mut 256) else {
                        typeudon_hir::bail_unsupported!(
                            "a held entries iterator result needs a record pair to start from"
                        );
                    };
                    return Ok(self.synthetic(value, span));
                };
                let first = self.element_start(element, span)?;
                let second = self.element_start(element, span)?;
                self.pair_value(ty.payload, first, second, span)
            }
        }
    }

    fn element_start(&mut self, element: h::ArrayElementKind, span: Span) -> Result<h::Expr> {
        let literal = match element {
            h::ArrayElementKind::Scalar(h::ScalarKind::Number) => h::Literal::Number(0.0),
            h::ArrayElementKind::Scalar(h::ScalarKind::String) => h::Literal::String(String::new()),
            h::ArrayElementKind::Scalar(h::ScalarKind::Boolean) => h::Literal::Boolean(false),
            _ => typeudon_hir::bail_unsupported!(
                "a held iterator result needs a number, string or boolean element"
            ),
        };
        Ok(self.literal(literal, span))
    }

    /// The two locals of a held result, which stand where the result would be: `done`, and the
    /// element it holds (the pair for `entries()`), which keeps its last value once the walk has
    /// ended because every read of it is typed as present only before that.
    pub(super) fn reserve_set_result(
        &mut self,
        v: &VariableDeclarator<'_>,
        id: &BindingIdentifier<'_>,
    ) -> Result<Vec<h::Binding>> {
        let iterator = self.checked.set_iterators.results[&SourceOffset(v.span.start)];
        let (items, _) = self.set_iterators[&iterator].clone();
        let kind = self.result_kind(&items, iterator)?;
        if let ResultKind::Element(element) = kind {
            typeudon_hir::ensure_supported!(
                matches!(
                    element,
                    h::ArrayElementKind::Scalar(
                        h::ScalarKind::Number | h::ScalarKind::String | h::ScalarKind::Boolean
                    )
                ),
                "a held iterator result needs a number, string or boolean element"
            );
        }
        let done = self.binding(
            &format!("{} done", id.name),
            h::ValueType::plain(h::ScalarKind::Boolean),
            true,
        );
        let value = self.binding(&format!("{} value", id.name), kind.value_type(), true);
        let scope = self.scopes.last_mut().unwrap();
        anyhow::ensure!(
            scope
                .insert(format!("{} done", id.name), done.clone())
                .is_none()
                && scope
                    .insert(format!("{} value", id.name), value.clone())
                    .is_none(),
            "duplicate lexical binding"
        );
        self.set_results.insert(
            SourceOffset(v.span.start),
            (done.clone(), value.clone(), iterator),
        );
        Ok(vec![done, value])
    }

    /// The first element of the walk and whether it has ended: the element is read before the
    /// done flag steps the position.
    fn set_result_values(
        &mut self,
        result: SourceOffset,
        span: Span,
    ) -> Result<[(h::Binding, h::Expr); 2]> {
        let (done, value, iterator) = self.set_results[&result].clone();
        let state = self.set_iterators[&iterator].clone();
        let pairs = self.checked.set_iterators.pairs.contains(&iterator);
        let map_entry = self.map_iterator_entries.get(&iterator).cloned();
        let (items, position) = state;
        let read = self.iterator_read(iterator);
        let test = self.below_live_length(&position, &items, span);
        let element = self.iterator_element(
            (&items, &position),
            pairs,
            read,
            false,
            map_entry.as_ref(),
            span,
        )?;
        let kind = self.result_kind(&items, iterator)?;
        let start = self.result_start(kind, span)?;
        let value_expression = self.synthetic(
            h::ExprKind::Conditional {
                test: Box::new(test),
                yes: Box::new(element),
                no: Box::new(start),
            },
            span,
        );
        let done_expression = self.iterator_done(
            &items,
            &position,
            matches!(read, IteratorRead::Array(_)),
            span,
        );
        Ok([(value, value_expression), (done, done_expression)])
    }

    pub(super) fn set_result_declarations(
        &mut self,
        v: &VariableDeclarator<'_>,
    ) -> Result<Vec<h::Declaration>> {
        let iterator = self.checked.set_iterators.results[&SourceOffset(v.span.start)];
        if let Some(init) = &v.init {
            self.live_next_read(iterator, init)?;
        }
        let values = self.set_result_values(SourceOffset(v.span.start), v.span)?;
        Ok(values
            .into_iter()
            .map(|(binding, initializer)| h::Declaration {
                binding,
                initializer,
            })
            .collect())
    }

    /// The statement `r = it.next();` of a held result: its two locals are set in turn.
    pub(super) fn set_result_assignment(
        &mut self,
        e: &Expression<'_>,
    ) -> Result<Option<h::StmtKind>> {
        let span = e.span();
        let Some(&result) =
            self.checked
                .set_iterators
                .result_assignments
                .get(&crate::check::SourceSpan {
                    start: span.start,
                    end: span.end,
                })
        else {
            return Ok(None);
        };
        if let Expression::AssignmentExpression(assignment) = e.get_inner_expression() {
            let iterator = self.set_results[&result].2;
            self.live_next_read(iterator, &assignment.right)?;
        }
        let mut statements = Vec::new();
        for (binding, value) in self.set_result_values(result, span)? {
            statements.push(self.assign(&binding, value, span));
        }
        Ok(Some(h::StmtKind::Block(h::Block {
            bindings: Vec::new(),
            statements,
        })))
    }
}
