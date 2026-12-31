use super::*;

impl Builder<'_> {
    /// `bytes.set(values, offset?);` of an array of numbers, as a statement: a range check and a
    /// loop of element stores, each of which converts as a store into the typed array does.
    /// Why not the typed-array copy: the source here is an array of numbers, whose storage is not
    /// the target's, so every element needs its own conversion.
    /// Why the range is tested before the offset is truncated: where the room that remains is not
    /// negative, `x > -1 && x - 1 < room` holds exactly when `trunc(x)` is between 0 and that
    /// room, and it keeps an offset past the Int32 range (which `x | 0` would wrap) a
    /// `RangeError`. A NaN offset is 0.
    pub(super) fn typed_set_array(
        &mut self,
        expression: &Expression<'_>,
    ) -> Result<Option<h::StmtKind>> {
        let Expression::CallExpression(call) = expression.get_inner_expression() else {
            return Ok(None);
        };
        let Expression::StaticMemberExpression(member) = &call.callee else {
            return Ok(None);
        };
        let Some(&(typed, element)) = self
            .checked
            .host_calls
            .typed_array_set_array_calls
            .get(&typeudon_frontend_registration::site::Site::of_oxc(member))
        else {
            return Ok(None);
        };
        typeudon_hir::ensure_supported!(
            !call.optional && !member.optional && call.type_arguments.is_none(),
            "a typed array `set` of an array takes a plain call"
        );
        let span = call.span;
        let number = h::ValueType::plain(h::ScalarKind::Number);
        let generated = |binding: h::Binding| h::Binding {
            generated: true,
            ..binding
        };
        let target = generated(self.binding("__set_target", typed, false));
        let source = generated(self.binding("__set_source", h::ValueType::array(element), false));
        let offset = generated(self.binding("__set_offset", number, true));
        let position = generated(self.binding("__set_position", number, true));
        let mut statements = Vec::new();
        let held = self.expr(&member.object)?;
        statements.push(self.declare(&target, held, span));
        let values = call
            .arguments
            .first()
            .and_then(Argument::as_expression)
            .ok_or_else(|| anyhow::anyhow!("a typed array `set` takes a source"))?;
        let values = self.expr(values)?;
        statements.push(self.declare(&source, values, span));
        let requested =
            match call.arguments.get(1) {
                Some(argument) => self.expr(argument.as_expression().ok_or_else(|| {
                    anyhow::anyhow!("a typed array `set` takes plain arguments")
                })?)?,
                None => self.literal(h::Literal::Number(0.0), span),
            };
        statements.push(self.declare(&offset, requested, span));
        // A NaN offset is 0.
        let nan = {
            let left = self.read(&offset, span);
            let right = self.read(&offset, span);
            self.synthetic(
                h::ExprKind::Binary {
                    operator: h::BinaryOperator::StrictInequality,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
            )
        };
        let zero = self.literal(h::Literal::Number(0.0), span);
        let reset = self.assign(&offset, zero, span);
        statements.push(self.synthetic_statement(
            h::StmtKind::If {
                test: nan,
                yes: Box::new(reset),
                no: None,
            },
            span,
        ));
        let room = |this: &mut Self| {
            let target_length = this.array_length(&target, span);
            let source_length = this.array_length(&source, span);
            this.synthetic(
                h::ExprKind::Binary {
                    operator: h::BinaryOperator::Subtraction,
                    left: Box::new(target_length),
                    right: Box::new(source_length),
                },
                span,
            )
        };
        let above = {
            let read = self.read(&offset, span);
            let floor = self.literal(h::Literal::Number(-1.0), span);
            self.synthetic(
                h::ExprKind::Binary {
                    operator: h::BinaryOperator::GreaterThan,
                    left: Box::new(read),
                    right: Box::new(floor),
                },
                span,
            )
        };
        let below = {
            let room = room(self);
            let read = self.read(&offset, span);
            let one = self.literal(h::Literal::Number(1.0), span);
            let reduced = self.synthetic(
                h::ExprKind::Binary {
                    operator: h::BinaryOperator::Subtraction,
                    left: Box::new(read),
                    right: Box::new(one),
                },
                span,
            );
            self.synthetic(
                h::ExprKind::Binary {
                    operator: h::BinaryOperator::LessThan,
                    left: Box::new(reduced),
                    right: Box::new(room),
                },
                span,
            )
        };
        // A source longer than the target fits at no offset.
        let long_enough = {
            let left = room(self);
            let floor = self.literal(h::Literal::Number(-1.0), span);
            self.synthetic(
                h::ExprKind::Binary {
                    operator: h::BinaryOperator::GreaterThan,
                    left: Box::new(left),
                    right: Box::new(floor),
                },
                span,
            )
        };
        let inside = self.synthetic(
            h::ExprKind::Logical {
                operator: h::LogicalOperator::And,
                left: Box::new(above),
                right: Box::new(below),
            },
            span,
        );
        let fits = self.synthetic(
            h::ExprKind::Logical {
                operator: h::LogicalOperator::And,
                left: Box::new(inside),
                right: Box::new(long_enough),
            },
            span,
        );
        let misfit = self.synthetic(
            h::ExprKind::Unary {
                operator: h::UnaryOperator::LogicalNot,
                argument: Box::new(fits),
            },
            span,
        );
        let message = self.literal(
            h::Literal::String("offset is out of bounds".to_owned()),
            span,
        );
        let error = self.synthetic(
            h::ExprKind::New {
                target: h::NewTarget::Builtin(h::BuiltinKind::Error, h::ErrorName::RangeError),
                arguments: vec![message],
            },
            span,
        );
        let throw = self.synthetic_statement(h::StmtKind::Throw(error), span);
        statements.push(self.synthetic_statement(
            h::StmtKind::If {
                test: misfit,
                yes: Box::new(throw),
                no: None,
            },
            span,
        ));
        // The offset is now an integer inside the room.
        let read = self.read(&offset, span);
        let zero = self.literal(h::Literal::Number(0.0), span);
        let truncated = self.synthetic(
            h::ExprKind::Binary {
                operator: h::BinaryOperator::BitwiseOR,
                left: Box::new(read),
                right: Box::new(zero),
            },
            span,
        );
        statements.push(self.assign(&offset, truncated, span));
        let start = h::Declaration {
            binding: position.clone(),
            initializer: self.literal(h::Literal::Number(0.0), span),
        };
        let test = self.below_live_length(&position, &source, span);
        let update = self.synthetic(
            h::ExprKind::Update {
                operator: h::UpdateOperator::Increment,
                target: h::Place::Local(position.id),
                prefix: false,
            },
            span,
        );
        let store = {
            let destination = self.read(&target, span);
            let at = self.read(&offset, span);
            let values = self.read(&source, span);
            let from = self.read(&position, span);
            let value = self.synthetic(h::ExprKind::boundary_checked_index(values, from), span);
            let store = self.synthetic(
                h::ExprKind::Assign {
                    operator: h::AssignmentOperator::Assign,
                    target: h::Place::Index {
                        array: Box::new(destination),
                        index: Box::new(at),
                    },
                    value: Box::new(value),
                },
                span,
            );
            let advance = self.synthetic(
                h::ExprKind::Update {
                    operator: h::UpdateOperator::Increment,
                    target: h::Place::Local(offset.id),
                    prefix: false,
                },
                span,
            );
            let store = self.synthetic_statement(h::StmtKind::Eval(store), span);
            let advance = self.synthetic_statement(h::StmtKind::Eval(advance), span);
            self.synthetic_statement(
                h::StmtKind::Block(h::Block {
                    bindings: Vec::new(),
                    statements: vec![store, advance],
                }),
                span,
            )
        };
        statements.push(self.synthetic_statement(
            h::StmtKind::For {
                init: Some(h::ForInit::Declarations(vec![start])),
                test: Some(test),
                update: Some(update),
                body: Box::new(store),
            },
            span,
        ));
        Ok(Some(h::StmtKind::Block(h::Block {
            bindings: vec![target, source, offset, position],
            statements,
        })))
    }
}
