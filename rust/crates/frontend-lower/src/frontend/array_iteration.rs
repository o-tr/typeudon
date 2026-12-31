//! The iterators of an array (`keys()`, `values()`, `entries()`), apart from what consumes them.
//!
//! An iterator of values that is consumed where it is made is the array itself: both are walked by
//! position, with the length read again by every step. A `for...of` over keys or entries is a loop
//! over the positions; a spread, `Array.from` or `new Set` of one takes the array that such a loop
//! builds in front of the statement. Why that array is safe: nothing of the author's runs between
//! the steps of those three.
use super::callbacks::CallbackLoop;
use super::element_read::{ElementSource, Presence};
use super::*;
use crate::check::{ArrayIteration, ArrayIteratorCall};
use typeudon_frontend_registration::site::Site;

/// `receiver.keys()` and the like, with what the checker knows of it.
#[derive(Clone, Copy)]
pub(super) struct ArrayIterator<'e, 'a> {
    call: &'e CallExpression<'a>,
    receiver: &'e Expression<'a>,
    pub(super) fact: ArrayIteratorCall,
}

impl Builder<'_> {
    pub(super) fn array_iterator<'e, 'a>(
        &self,
        expression: &'e Expression<'a>,
    ) -> Option<ArrayIterator<'e, 'a>> {
        let Expression::CallExpression(call) = super::expressions::transparent(expression) else {
            return None;
        };
        let Expression::StaticMemberExpression(member) = &call.callee else {
            return None;
        };
        let fact = *self
            .checked
            .host_calls
            .array_iterator_calls
            .get(&Site::of_oxc(member))?;
        (!call.optional && !member.optional && call.arguments.is_empty()).then_some(ArrayIterator {
            call,
            receiver: &member.object,
            fact,
        })
    }

    pub(super) fn array_iterator_receiver<'e, 'a>(
        &self,
        expression: &'e Expression<'a>,
    ) -> Option<&'e Expression<'a>> {
        self.array_iterator(expression)
            .map(|iterator| iterator.receiver)
    }

    /// What a consumer that walks `expression` to its end walks: the array of a `values()` call,
    /// and otherwise the expression itself.
    pub(super) fn iterated<'e, 'a>(&self, expression: &'e Expression<'a>) -> &'e Expression<'a> {
        match self.array_iterator(expression) {
            Some(iterator) if iterator.fact.iteration == ArrayIteration::Values => {
                iterator.receiver
            }
            _ => expression,
        }
    }

    /// The keys or entries iterator that `statement` walks.
    fn walked_positions<'e, 'a>(
        &self,
        statement: &'e ForOfStatement<'a>,
    ) -> Option<ArrayIterator<'e, 'a>> {
        self.array_iterator(&statement.right)
            .filter(|iterator| iterator.fact.iteration != ArrayIteration::Values)
    }

    pub(super) fn is_array_positions_loop(&self, statement: &ForOfStatement<'_>) -> bool {
        self.walked_positions(statement).is_some()
    }

    /// A loop over the positions of the array of `iterator`. `step` writes what one iteration
    /// does with the position and the array.
    fn position_loop(
        &mut self,
        iterator: ArrayIterator<'_, '_>,
        span: oxc_span::Span,
        presence: Presence,
        step: impl FnOnce(
            &mut Self,
            &h::Binding,
            &mut dyn FnMut(&mut Self) -> h::Expr,
        ) -> Result<h::Stmt>,
    ) -> Result<h::StmtKind> {
        let number = h::ValueType::plain(h::ScalarKind::Number);
        let array = self.binding("__array", iterator.fact.array, false);
        let position = self.binding("__position", number, true);
        let receiver = self.expr(iterator.receiver)?;
        let capture = self.declare(&array, receiver, span);
        let zero = self.literal(h::Literal::Number(0.0), span);
        let start = h::Declaration {
            binding: position.clone(),
            initializer: zero,
        };
        let test = self.below_live_length(&position, &array, span);
        let update = self.synthetic(
            h::ExprKind::Update {
                operator: h::UpdateOperator::Increment,
                target: h::Place::Local(position.id),
                prefix: false,
            },
            span,
        );
        let mut statements = vec![capture];
        // An elided entry slot consumes no element, even for a required element type.
        let mut source = None;
        let body = step(self, &position, &mut |builder| {
            let source = source.get_or_insert_with(|| {
                ElementSource::capture(builder, &array, presence, &mut statements, span)
            });
            source.at_position(builder, &position, span)
        })?;
        let looped = self.synthetic_statement(
            h::StmtKind::For {
                init: Some(h::ForInit::Declarations(vec![start])),
                test: Some(test),
                update: Some(update),
                body: Box::new(body),
            },
            span,
        );
        statements.push(looped);
        Ok(h::StmtKind::Block(h::Block {
            bindings: vec![array, position],
            statements,
        }))
    }

    /// The statement that asks the layout analysis for `requirement` of `array`.
    pub(super) fn require_of_array(
        &mut self,
        requirement: h::HostCall,
        array: &h::Binding,
        span: oxc_span::Span,
    ) -> h::Stmt {
        let held = self.read(array, span);
        let required = self.synthetic(
            h::ExprKind::Call {
                target: h::CallTarget::Host(requirement),
                receiver: Some(Box::new(held)),
                arguments: Vec::new(),
            },
            span,
        );
        self.synthetic_statement(h::StmtKind::Eval(required), span)
    }

    /// `[first, second]` as a value of the tuple whose representation is `payload`: its record, or
    /// the array that a pair of one type is.
    pub(super) fn pair_value(
        &mut self,
        payload: Option<h::PayloadKind>,
        first: h::Expr,
        second: h::Expr,
        span: oxc_span::Span,
    ) -> Result<h::Expr> {
        let built = match payload {
            Some(h::PayloadKind::Object(shape)) => {
                let fields = &self.checked.object_facts.record_shapes[&shape].fields;
                let field = |position: &str| {
                    fields
                        .iter()
                        .find(|field| field.name == position)
                        .map(|field| h::FieldId(field.identity))
                        .ok_or_else(|| {
                            anyhow::anyhow!("an entry tuple has the position {position}")
                        })
                };
                h::ExprKind::Record {
                    shape,
                    fields: vec![
                        h::RecordItem::Field(field("0")?, first),
                        h::RecordItem::Field(field("1")?, second),
                    ],
                }
            }
            Some(h::PayloadKind::Array(element)) => h::ExprKind::Array {
                element,
                items: vec![h::ArrayItem::Element(first), h::ArrayItem::Element(second)],
            },
            _ => bail!("an entry is a tuple"),
        };
        Ok(self.synthetic(built, span))
    }

    /// `for (const i of xs.keys()) body` and `for (const [i, x] of xs.entries()) body`, or with
    /// the entry bound to one name. The element is read at the start of its iteration, so a hole
    /// is read as the absent element it is.
    pub(super) fn array_positions_loop(
        &mut self,
        statement: &ForOfStatement<'_>,
    ) -> Result<h::StmtKind> {
        let Some(iterator) = self.walked_positions(statement) else {
            bail!("a positions loop walks keys or entries");
        };
        let ForStatementLeft::VariableDeclaration(declaration) = &statement.left else {
            bail!("a loop declares what it binds");
        };
        anyhow::ensure!(
            declaration.declarations.len() == 1 && declaration.declarations[0].init.is_none(),
            "for-of requires one binding"
        );
        let mutable = declaration.kind != VariableDeclarationKind::Const;
        let span = statement.span;
        self.scopes.push(HashMap::default());
        let presence = super::element_read::iterator_presence(iterator.fact);
        let lowered = self.position_loop(iterator, span, presence, |this, position, read| {
            let mut bindings = Vec::new();
            let mut statements = Vec::new();
            if iterator.fact.iteration == ArrayIteration::Keys {
                let key = this.reserve(declaration)?.remove(0);
                let current = this.read(position, span);
                statements.push(this.declare(&key, current, span));
                bindings.push(key);
            } else {
                match &declaration.declarations[0].id {
                    BindingPattern::ArrayPattern(pattern) => {
                        typeudon_hir::ensure_supported!(
                            pattern.rest.is_none() && pattern.elements.len() <= 2,
                            "an entries loop binds at most the index and the element"
                        );
                        for (slot, element) in pattern.elements.iter().enumerate() {
                            let Some(element) = element else { continue };
                            let BindingPattern::BindingIdentifier(name) = element else {
                                typeudon_hir::bail_unsupported!("an entry is bound to plain names");
                            };
                            let binding = this.entry_name(name, mutable)?;
                            let value = if slot == 0 {
                                this.read(position, span)
                            } else {
                                read(this)
                            };
                            statements.push(this.declare(&binding, value, span));
                            bindings.push(binding);
                        }
                    }
                    BindingPattern::BindingIdentifier(name) => {
                        let binding = this.entry_name(name, mutable)?;
                        let first = this.read(position, span);
                        let second = read(this);
                        let value =
                            this.pair_value(binding.declared.payload, first, second, span)?;
                        statements.push(this.declare(&binding, value, span));
                        bindings.push(binding);
                    }
                    _ => typeudon_hir::bail_unsupported!(
                        "an entry is bound to a name or an array pattern"
                    ),
                }
            }
            let body = this.statement(&statement.body)?;
            statements.push(this.stepped_body(&statement.body, body));
            Ok(this.synthetic_statement(
                h::StmtKind::Block(h::Block {
                    bindings,
                    statements,
                }),
                span,
            ))
        });
        self.scopes.pop();
        lowered
    }

    /// `for (const i in array) body`: a loop over the positions there were when it started, which
    /// skips those the array no longer has. A key added meanwhile need not be visited.
    pub(super) fn for_in_array_loop(
        &mut self,
        statement: &ForInStatement<'_>,
    ) -> Result<h::StmtKind> {
        let ForStatementLeft::VariableDeclaration(declaration) = &statement.left else {
            anyhow::bail!("for-in requires declaration")
        };
        anyhow::ensure!(
            declaration.declarations.len() == 1 && declaration.declarations[0].init.is_none(),
            "for-in requires one binding"
        );
        let span = statement.span;
        let number = h::ValueType::plain(h::ScalarKind::Number);
        let kind = *self
            .checked
            .object_facts
            .for_in_arrays
            .get(&Site::of_oxc_for_in(statement))
            .ok_or_else(|| anyhow::anyhow!("the array of a for-in is registered"))?;
        let receiver = self.expr(&statement.right)?;
        let array = self.binding("__array", kind, false);
        let count = self.binding("__count", number, false);
        let position = self.binding("__position", number, true);
        let capture = self.declare(&array, receiver, span);
        let length = self.array_length(&array, span);
        let measure = self.declare(&count, length, span);
        let zero = self.literal(h::Literal::Number(0.0), span);
        let start = h::Declaration {
            binding: position.clone(),
            initializer: zero,
        };
        let test = self.below(&position, &count, span);
        let update = self.synthetic(
            h::ExprKind::Update {
                operator: h::UpdateOperator::Increment,
                target: h::Place::Local(position.id),
                prefix: false,
            },
            span,
        );
        self.scopes.push(HashMap::default());
        let lowered = (|| -> Result<h::Stmt> {
            let key = self.reserve(declaration)?.remove(0);
            let at = self.read(&position, span);
            let text = Self::number_text_kind(at);
            let text = self.synthetic(text, span);
            let copy = self.declare(&key, text, span);
            let body = self.statement(&statement.body)?;
            let body = self.stepped_body(&statement.body, body);
            Ok(self.synthetic_statement(
                h::StmtKind::Block(h::Block {
                    bindings: vec![key],
                    statements: vec![copy, body],
                }),
                span,
            ))
        })();
        self.scopes.pop();
        let body = lowered?;
        let length = self.array_length(&array, span);
        let size = self.binding("__length", number, false);
        let shrunk = self.declare(&size, length, span);
        let inside = self.below(&position, &size, span);
        let element = ElementSource::boundary_checked(&array).at_position(self, &position, span);
        let undefined = self.literal(h::Literal::Undefined, span);
        let held = self.synthetic(
            h::ExprKind::Binary {
                operator: h::BinaryOperator::StrictInequality,
                left: Box::new(element),
                right: Box::new(undefined),
            },
            span,
        );
        let present = self.synthetic(
            h::ExprKind::Logical {
                operator: h::LogicalOperator::And,
                left: Box::new(inside),
                right: Box::new(held),
            },
            span,
        );
        let guarded = self.synthetic_statement(
            h::StmtKind::If {
                test: present,
                yes: Box::new(body),
                no: None,
            },
            span,
        );
        let iteration = self.synthetic_statement(
            h::StmtKind::Block(h::Block {
                bindings: vec![size],
                statements: vec![shrunk, guarded],
            }),
            span,
        );
        let looped = self.synthetic_statement(
            h::StmtKind::For {
                init: Some(h::ForInit::Declarations(vec![start])),
                test: Some(test),
                update: Some(update),
                body: Box::new(iteration),
            },
            span,
        );
        let require_keys =
            self.require_of_array(h::HostCall::ArrayRequireIndexOnlyKeys, &array, span);
        let require_holes =
            self.require_of_array(h::HostCall::ArrayRequireNoUndefinedStoredHere, &array, span);
        Ok(h::StmtKind::Block(h::Block {
            bindings: vec![array, count, position],
            statements: vec![capture, require_keys, require_holes, measure, looped],
        }))
    }

    fn below(&mut self, left: &h::Binding, right: &h::Binding, span: oxc_span::Span) -> h::Expr {
        let left = self.read(left, span);
        let right = self.read(right, span);
        self.synthetic(
            h::ExprKind::Binary {
                operator: h::BinaryOperator::LessThan,
                left: Box::new(left),
                right: Box::new(right),
            },
            span,
        )
    }

    /// The binding of a name an entries loop declares, in the scope of the loop.
    fn entry_name(&mut self, name: &BindingIdentifier<'_>, mutable: bool) -> Result<h::Binding> {
        let ty = *self
            .checked
            .locals
            .local_types
            .get(&Site::of_oxc_binding(name))
            .ok_or_else(|| anyhow::anyhow!("binding lacks checked type"))?;
        let binding = self.binding(name.name.as_str(), ty, mutable);
        self.scopes
            .last_mut()
            .expect("the loop scope")
            .insert(name.name.to_string(), binding.clone());
        Ok(binding)
    }

    /// The array of the keys or entries of `source`, which a spread, `Array.from` or `new Set`
    /// reads in place of the iterator.
    pub(super) fn hoist_array_positions(
        &mut self,
        source: &Expression<'_>,
    ) -> Result<Option<CallbackLoop>> {
        let Some(iterator) = self
            .array_iterator(source)
            .filter(|iterator| iterator.fact.iteration != ArrayIteration::Values)
        else {
            return Ok(None);
        };
        let element = if iterator.fact.iteration == ArrayIteration::Keys {
            h::ArrayElementKind::Scalar(h::ScalarKind::Number)
        } else {
            iterator.fact.pair.ok_or_else(|| {
                typeudon_hir::Unsupported::reject(
                    "the entries of this array are not available as an array",
                )
            })?
        };
        let span = iterator.call.span;
        let result = self.binding("__entries", h::ValueType::array(element), false);
        let empty = self.synthetic(
            h::ExprKind::Array {
                element,
                items: Vec::new(),
            },
            span,
        );
        let declare = self.declare(&result, empty, span);
        let presence = super::element_read::iterator_presence(iterator.fact);
        let looped = self.position_loop(iterator, span, presence, |this, position, read| {
            let first = this.read(position, span);
            let item = if iterator.fact.iteration == ArrayIteration::Keys {
                first
            } else {
                let second = read(this);
                this.pair_value(element.value_type().payload, first, second, span)?
            };
            let target = this.read(&result, span);
            let push = this.synthetic(
                h::ExprKind::Call {
                    target: h::CallTarget::Host(h::HostCall::ArrayPush),
                    receiver: Some(Box::new(target)),
                    arguments: vec![item],
                },
                span,
            );
            Ok(this.synthetic_statement(h::StmtKind::Eval(push), span))
        })?;
        let looped = self.synthetic_statement(looped, span);
        self.hoisted
            .insert(callbacks::hoist_key(iterator.call), result.id);
        Ok(Some(CallbackLoop {
            bindings: vec![result.clone()],
            statements: vec![declare, looped],
            result: Some(result),
        }))
    }
}
