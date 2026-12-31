//! `xs.join(separator)` of a number array as a loop that appends the text of each element, so a
//! Number that no proof names reaches the exact Number printer through a call the analyses see.
//! Why not the backend's join: it joins strings and booleans only, and a call made from inside it
//! would be one no analysis saw.
use super::*;

impl Builder<'_> {
    pub(super) fn join_loop(&mut self, found: &Found<'_, '_>) -> Result<CallbackLoop> {
        let Found { call, member, fact } = *found;
        typeudon_hir::ensure_supported!(
            !call.optional && !member.optional && call.type_arguments.is_none(),
            "join takes its separator directly"
        );
        self.join_loop_over(call.span, &member.object, call.arguments.as_slice(), fact)
    }

    /// The `join` loop of an array that a template, `+` or `+=` converts to text: the same loop
    /// as `array.join()`.
    pub(super) fn text_loop(
        &mut self,
        operand: &Expression<'_>,
        fact: ArrayCallback,
    ) -> Result<CallbackLoop> {
        self.join_loop_over(operand.span(), operand, &[], fact)
    }

    fn join_loop_over(
        &mut self,
        span: oxc_span::Span,
        receiver: &Expression<'_>,
        arguments: &[Argument<'_>],
        fact: ArrayCallback,
    ) -> Result<CallbackLoop> {
        let string = h::ValueType::plain(h::ScalarKind::String);
        let number = h::ValueType::plain(h::ScalarKind::Number);
        let array = self.binding("__array", fact.array, false);
        let separator = self.binding("__separator", string, false);
        let length = self.binding("__length", number, false);
        let position = self.binding("__position", number, true);
        let parts = h::Binding {
            generated: true,
            ..self.binding(
                "__parts",
                h::ValueType::native_array(h::NativeArrayKind::String),
                false,
            )
        };
        let result = self.binding("__result", string, false);
        // The receiver, then the separator, then the length, as in ECMAScript.
        let receiver = self.expr(receiver)?;
        let capture = self.declare(&array, receiver, span);
        let separator_value = match arguments {
            [] => self.literal(h::Literal::String(",".into()), span),
            [argument] => {
                let Some(argument) = argument.as_expression() else {
                    typeudon_hir::bail_unsupported!("join takes a separator, not a spread");
                };
                // An explicit `undefined` selects the default, as an omitted argument does.
                let given = self.expr(argument)?;
                let default = self.literal(h::Literal::String(",".into()), span);
                self.synthetic(
                    h::ExprKind::Logical {
                        operator: h::LogicalOperator::Coalesce,
                        left: Box::new(given),
                        right: Box::new(default),
                    },
                    span,
                )
            }
            _ => typeudon_hir::bail_unsupported!("join takes at most one separator"),
        };
        let separate = self.declare(&separator, separator_value, span);
        let size = self.array_length(&array, span);
        let snapshot = self.declare(&length, size, span);
        // Why not a concatenation per element: each one copies the text so far. The texts are
        // stored at their positions and joined once; a position left null joins as empty.
        let size = self.read(&length, span);
        let empty = self.synthetic(
            h::ExprKind::New {
                target: h::NewTarget::JoinTexts,
                arguments: vec![size],
            },
            span,
        );
        let collect = self.declare(&parts, empty, span);

        // A hole reads as `undefined`, a `null` element is a present value of the array, and both
        // contribute the empty string.
        let typed = matches!(fact.array.payload, Some(h::PayloadKind::TypedArray(_)));
        let mut maybe_absent = fact.element;
        maybe_absent.undefined = !typed;
        let item = self.binding("__item", maybe_absent, false);
        let source = self.read(&array, span);
        let at = self.read(&position, span);
        let fetched = self.synthetic(h::ExprKind::boundary_checked_index(source, at), span);
        let load = self.declare(&item, fetched, span);
        let element = self.binding("__element", number, false);
        let copy = self.read(&item, span);
        let take = self.declare(&element, copy, span);
        let value = self.read(&element, span);
        // The printer is a call only when the driver added it. Without it the lowering asks for it
        // here, as for any other operand of a conversion, and not after the backend has run.
        let text = match self.number_text {
            Some(_) => self.synthetic(Self::number_text_kind(value), span),
            None if self.ask_printer_for_conversions => {
                return Err(typeudon_hir::Unsupported::ask(
                    typeudon_hir::DYNAMIC_NUMBER_TEXT,
                ));
            }
            None => value,
        };
        let receiver = self.read(&parts, span);
        let at = self.read(&position, span);
        let stored = self.synthetic(
            h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::JoinStore),
                receiver: Some(Box::new(receiver)),
                arguments: vec![at, text],
            },
            span,
        );
        let append_element = self.synthetic_statement(h::StmtKind::Eval(stored), span);
        let body = self.synthetic_statement(
            h::StmtKind::Block(h::Block {
                bindings: vec![element.clone()],
                statements: vec![take, append_element],
            }),
            span,
        );
        let mut present = {
            let value = self.read(&item, span);
            let undefined = self.literal(h::Literal::Undefined, span);
            self.synthetic(
                h::ExprKind::Binary {
                    operator: h::BinaryOperator::StrictInequality,
                    left: Box::new(value),
                    right: Box::new(undefined),
                },
                span,
            )
        };
        if fact.element.null {
            let value = self.read(&item, span);
            let null = self.literal(h::Literal::Null, span);
            let not_null = self.synthetic(
                h::ExprKind::Binary {
                    operator: h::BinaryOperator::StrictInequality,
                    left: Box::new(value),
                    right: Box::new(null),
                },
                span,
            );
            present = self.synthetic(
                h::ExprKind::Logical {
                    operator: h::LogicalOperator::And,
                    left: Box::new(present),
                    right: Box::new(not_null),
                },
                span,
            );
        }
        // A typed array has no holes: every element is a Number.
        let guarded = if typed {
            body
        } else {
            self.synthetic_statement(
                h::StmtKind::If {
                    test: present,
                    yes: Box::new(body),
                    no: None,
                },
                span,
            )
        };
        let iteration = self.synthetic_statement(
            h::StmtKind::Block(h::Block {
                bindings: vec![item.clone()],
                statements: vec![load, guarded],
            }),
            span,
        );

        let zero = self.literal(h::Literal::Number(0.0), span);
        let start = h::Declaration {
            binding: position.clone(),
            initializer: zero,
        };
        let left = self.read(&position, span);
        let right = self.read(&length, span);
        let test = self.synthetic(
            h::ExprKind::Binary {
                operator: h::BinaryOperator::LessThan,
                left: Box::new(left),
                right: Box::new(right),
            },
            span,
        );
        let update = self.synthetic(
            h::ExprKind::Update {
                operator: h::UpdateOperator::Increment,
                target: h::Place::Local(position.id),
                prefix: false,
            },
            span,
        );
        let looping = self.synthetic_statement(
            h::StmtKind::For {
                init: Some(h::ForInit::Declarations(vec![start])),
                test: Some(test),
                update: Some(update),
                body: Box::new(iteration),
            },
            span,
        );
        let collected = self.read(&parts, span);
        let glue = self.read(&separator, span);
        let joined = self.synthetic(
            h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::JoinStored),
                receiver: Some(Box::new(collected)),
                arguments: vec![glue],
            },
            span,
        );
        let finish = self.declare(&result, joined, span);
        Ok(CallbackLoop {
            bindings: vec![array, separator, length, position, parts, result.clone()],
            statements: vec![capture, separate, snapshot, collect, looping, finish],
            result: Some(result),
        })
    }
}
