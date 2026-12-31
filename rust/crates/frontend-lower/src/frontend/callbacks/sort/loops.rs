//! The loops of `sort`: runs of `RUN` elements are ordered by insertion, then runs twice as long
//! are merged bottom-up through one scratch copy, keeping the left element of two equal ones. Why
//! insertion below `RUN`: it needs no allocation and fewer instructions on short arrays.
use super::*;
use std::cell::Cell;
use typeudon_hir::visit::{Visit, walk_expr};

/// The length of the runs ordered by insertion, a power of two.
const RUN: f64 = 16.0;

/// The comparison to inline and the elements it is given.
pub(super) struct Comparison<'e, 'a> {
    pub(super) names: Vec<String>,
    /// `None` for the default order.
    pub(super) arrow: Option<&'e ArrowFunctionExpression<'a>>,
    pub(super) element: h::ValueType,
    /// An `undefined` element is ordered last without reaching the comparison.
    pub(super) absent_last: bool,
    /// Set once a copy of the lowered comparison is recorded for the proof of its order.
    pub(super) proved: Cell<bool>,
    /// Set once the lowered comparison is found to be able to read the array being sorted.
    pub(super) on_copy: Cell<bool>,
}

/// Whether the comparison calls something or reads an element, either of which may reach the array
/// being sorted (`a.peers[0]`).
fn may_see_the_array(body: &h::Block, value: &h::Expr) -> bool {
    struct Sees(bool);
    impl Visit for Sees {
        fn expr(&mut self, expression: &h::Expr) {
            self.0 |= matches!(
                expression.kind,
                h::ExprKind::Call { .. } | h::ExprKind::Index(_)
            );
            walk_expr(self, expression);
        }
    }
    let mut sees = Sees(false);
    for statement in &body.statements {
        sees.stmt(statement);
    }
    sees.expr(value);
    sees.0
}

/// A comparison inlined at one place: the copies of the elements it sees, and whether the later
/// element goes before the earlier one.
struct Inlined {
    bindings: Vec<h::Binding>,
    statements: Vec<h::Stmt>,
    before: h::Expr,
}

impl Builder<'_> {
    /// `later` before `earlier`, two elements in the order they now stand. A comparison that is
    /// zero or `NaN` answers no, which keeps equal elements in order.
    fn inline_comparison(
        &mut self,
        comparison: &Comparison<'_, '_>,
        later: h::Expr,
        earlier: h::Expr,
        span: oxc_span::Span,
    ) -> Result<Inlined> {
        let element = comparison.element;
        let number = h::ValueType::plain(h::ScalarKind::Number);
        let first = self.binding(&comparison.names[0], element, false);
        let second = self.binding(&comparison.names[1], element, false);
        let mut scope = HashMap::default();
        scope.insert(comparison.names[0].clone(), first.clone());
        scope.insert(comparison.names[1].clone(), second.clone());
        self.scopes.push(scope);
        let lowered = match comparison.arrow {
            Some(arrow) => self
                .callback_body(arrow, callback_body::CallbackResult::Value(number))
                .and_then(|(body, value)| {
                    let value = value.ok_or_else(|| anyhow::anyhow!("a comparison has a value"))?;
                    Ok((body, value))
                }),
            None => self
                .default_string_order(&first, &second, element, span)
                .map(|value| {
                    let body = h::Block {
                        bindings: Vec::new(),
                        statements: Vec::new(),
                    };
                    (body, value)
                }),
        };
        self.scopes.pop();
        let (body, value) = lowered?;
        // The default order is left out: what it calls is the compiler's own.
        if comparison.arrow.is_some() && may_see_the_array(&body, &value) {
            comparison.on_copy.set(true);
        }
        // The comparison is a block of its own, which the proof of its order finds again in the
        // program, and in every copy of it.
        let order = self.binding("__order", number, true);
        let initial = self.literal(h::Literal::Number(0.0), span);
        let elements = vec![
            self.declare(&first, later, span),
            self.declare(&second, earlier, span),
        ];
        let mut compared = body.statements;
        compared.push(self.assign(&order, value, span));
        if comparison.absent_last {
            // They read the elements, so they run only where both are present.
            let ordered = self.sort_block(Vec::new(), compared, span);
            let inner = self.present(&second, span);
            let inner = self.when(inner, ordered, span);
            let outer = self.present(&first, span);
            let unordered = self.literal(h::Literal::Number(0.0), span);
            let unordered = self.undefined_last(unordered, &first, &second, span);
            compared = vec![
                self.assign(&order, unordered, span),
                self.when(outer, inner, span),
            ];
        }
        let mut bindings = vec![first, second];
        bindings.extend(body.bindings);
        let mut statements = elements;
        statements.extend(compared);
        let block = self.sort_block(bindings, statements, span);
        // The default order is the compiler's own.
        if comparison.arrow.is_some() && !comparison.proved.replace(true) {
            self.sort_comparisons.push((block.id, order.id));
        }
        let statements = vec![self.declare(&order, initial, span), block];
        let value = self.read(&order, span);
        let zero = self.literal(h::Literal::Number(0.0), span);
        let before = self.sort_binary(h::BinaryOperator::LessThan, value, zero, span);
        Ok(Inlined {
            bindings: vec![order],
            statements,
            before,
        })
    }

    fn present(&mut self, binding: &h::Binding, span: oxc_span::Span) -> h::Expr {
        let read = self.read(binding, span);
        let none = self.literal(h::Literal::Undefined, span);
        self.sort_binary(h::BinaryOperator::StrictInequality, read, none, span)
    }

    /// Orders each run of `RUN` elements by insertion. Also gives the position binding, which the
    /// caller declares.
    pub(super) fn sort_runs(
        &mut self,
        array: &h::Binding,
        comparison: &Comparison<'_, '_>,
        span: oxc_span::Span,
    ) -> Result<(h::Binding, h::Stmt)> {
        let number = h::ValueType::plain(h::ScalarKind::Number);
        let outer = self.binding("__position", number, true);
        let key = self.binding("__key", comparison.element, false);
        let cursor = self.binding("__cursor", number, true);
        let floor = self.binding("__floor", number, false);

        // Stop once the key is not before the element, else shift the element one place up.
        let later = self.read(&key, span);
        let at = self.read(&cursor, span);
        let earlier = self.element_of(array, at, span);
        let mut step = self.inline_comparison(comparison, later, earlier, span)?;
        let not_before = self.not(step.before, span);
        let stop = self.synthetic_statement(h::StmtKind::Break, span);
        step.statements.push(self.when(not_before, stop, span));
        let at = self.read(&cursor, span);
        let moved = self.element_of(array, at, span);
        let above = self.offset(&cursor, 1.0, span);
        step.statements.push(self.store(array, above, moved, span));
        step.statements.push(self.bump(&cursor, -1.0, span));
        let body = self.sort_block(step.bindings, step.statements, span);
        let at = self.read(&cursor, span);
        let low = self.read(&floor, span);
        let within = self.sort_binary(h::BinaryOperator::GreaterEqualThan, at, low, span);
        let scan = self.while_loop(within, body, span);

        // One insertion: take the key, scan down to the start of its run, and drop it in the
        // place that opened.
        let at = self.read(&outer, span);
        let taken = self.element_of(array, at, span);
        let take = self.declare(&key, taken, span);
        let start = self.offset(&outer, -1.0, span);
        let start = self.declare(&cursor, start, span);
        let at = self.read(&outer, span);
        let mask = self.literal(h::Literal::Number(-RUN), span);
        let run_start = self.sort_binary(h::BinaryOperator::BitwiseAnd, at, mask, span);
        let bound = self.declare(&floor, run_start, span);
        let place = self.offset(&cursor, 1.0, span);
        let stored = self.read(&key, span);
        let drop = self.store(array, place, stored, span);
        let insertion = self.sort_block(
            vec![key, cursor, floor],
            vec![take, start, bound, scan, drop],
            span,
        );

        let one = self.literal(h::Literal::Number(1.0), span);
        let init = h::Declaration {
            binding: outer.clone(),
            initializer: one,
        };
        // The test reads the length of the array itself: that is the header the array-loop
        // analysis proves the cursor accesses from.
        let left = self.read(&outer, span);
        let right = self.array_length(array, span);
        let test = self.sort_binary(h::BinaryOperator::LessThan, left, right, span);
        let update = self.synthetic(
            h::ExprKind::Update {
                operator: h::UpdateOperator::Increment,
                target: h::Place::Local(outer.id),
                prefix: false,
            },
            span,
        );
        let sorting = self.synthetic_statement(
            h::StmtKind::For {
                init: Some(h::ForInit::Declarations(vec![init])),
                test: Some(test),
                update: Some(update),
                body: Box::new(insertion),
            },
            span,
        );
        Ok((outer, sorting))
    }

    /// Merges the sorted runs, for an array longer than one run.
    pub(super) fn merge_runs(
        &mut self,
        array: &h::Binding,
        comparison: &Comparison<'_, '_>,
        array_type: h::ValueType,
        span: oxc_span::Span,
    ) -> Result<h::Stmt> {
        let number = h::ValueType::plain(h::ScalarKind::Number);
        let scratch = self.binding("__scratch", array_type, false);
        let width = self.binding("__width", number, true);
        let low = self.binding("__low", number, true);

        let merge = self.merge_pair(array, &scratch, &width, &low, comparison, span)?;
        let at = self.read(&low, span);
        let by = self.read(&width, span);
        let mid = self.sort_binary(h::BinaryOperator::Addition, at, by, span);
        let length = self.array_length(array, span);
        let more = self.sort_binary(h::BinaryOperator::LessThan, mid, length, span);
        let by = self.read(&width, span);
        let two = self.literal(h::Literal::Number(2.0), span);
        let pair = self.sort_binary(h::BinaryOperator::Multiplication, by, two, span);
        let next = self.advance(&low, pair, span);
        let zero = self.literal(h::Literal::Number(0.0), span);
        let pairs = self.sort_for(&low, zero, more, next, merge, span);

        let by = self.read(&width, span);
        let length = self.array_length(array, span);
        let more = self.sort_binary(h::BinaryOperator::LessThan, by, length, span);
        let by = self.read(&width, span);
        let double = self.advance(&width, by, span);
        let first = self.literal(h::Literal::Number(RUN), span);
        let pairs = self.sort_block(vec![low], vec![pairs], span);
        let passes = self.sort_for(&width, first, more, double, pairs, span);

        let held = self.read(array, span);
        let copy = self.synthetic(
            h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::ArraySlice),
                receiver: Some(Box::new(held)),
                arguments: Vec::new(),
            },
            span,
        );
        let allocate = self.declare(&scratch, copy, span);
        let body = self.sort_block(vec![scratch, width], vec![allocate, passes], span);
        let length = self.array_length(array, span);
        let run = self.literal(h::Literal::Number(RUN), span);
        let long = self.sort_binary(h::BinaryOperator::GreaterThan, length, run, span);
        Ok(self.when(long, body, span))
    }

    /// Merges the run at `low` with the one after it, each `width` long (the second may be
    /// shorter): the first is copied out, then the two are written back over both.
    fn merge_pair(
        &mut self,
        array: &h::Binding,
        scratch: &h::Binding,
        width: &h::Binding,
        low: &h::Binding,
        comparison: &Comparison<'_, '_>,
        span: oxc_span::Span,
    ) -> Result<h::Stmt> {
        let number = h::ValueType::plain(h::ScalarKind::Number);
        let mid = self.binding("__mid", number, false);
        let high = self.binding("__high", number, true);
        let copied = self.binding("__copied", number, true);
        let taken = self.binding("__taken", number, true);
        let right = self.binding("__right", number, true);
        let at = self.binding("__at", number, true);
        let source = self.binding("__source", number, false);

        let from = self.read(low, span);
        let by = self.read(width, span);
        let middle = self.sort_binary(h::BinaryOperator::Addition, from, by, span);
        let set_mid = self.declare(&mid, middle, span);

        // Runs already in order are left as they are, so sorted input stays linear.
        let first_right = self.read(&mid, span);
        let later = self.element_of(array, first_right, span);
        let last_left = self.offset(&mid, -1.0, span);
        let earlier = self.element_of(array, last_left, span);
        let mut check = self.inline_comparison(comparison, later, earlier, span)?;
        let in_order = self.not(check.before, span);
        let skip = self.synthetic_statement(h::StmtKind::Continue, span);
        check.statements.push(self.when(in_order, skip, span));

        let from = self.read(&mid, span);
        let by = self.read(width, span);
        let end = self.sort_binary(h::BinaryOperator::Addition, from, by, span);
        let set_high = self.declare(&high, end, span);

        // Copy the first run out. The loop that stores runs to the length of the array it
        // stores into, the header the array-loop analysis proves a store from.
        let copy_done = self.stop_at(&copied, width, span);
        let from = self.read(low, span);
        let offset = self.read(&copied, span);
        let sum = self.sort_binary(h::BinaryOperator::Addition, from, offset, span);
        let set_source = self.declare(&source, sum, span);
        let outside = self.stop_past(&source, array, span);
        let at_source = self.read(&source, span);
        let value = self.element_of(array, at_source, span);
        let place = self.read(&copied, span);
        let copy = self.store(scratch, place, value, span);
        let copy = self.sort_block(
            vec![source.clone()],
            vec![copy_done, set_source, outside, copy],
            span,
        );
        let zero = self.literal(h::Literal::Number(0.0), span);
        let copy_out = self.walk(&copied, zero, scratch, copy, span);

        // Take from the second run only an element that goes before the next copied one.
        let at_right = self.read(&right, span);
        let later = self.element_of(array, at_right, span);
        let at_taken = self.read(&taken, span);
        let earlier = self.element_of(scratch, at_taken, span);
        let mut choose = self.inline_comparison(comparison, later, earlier, span)?;
        let at_right = self.read(&right, span);
        let value = self.element_of(array, at_right, span);
        let place = self.read(&at, span);
        let from_right = vec![
            self.store(array, place, value, span),
            self.bump(&right, 1.0, span),
            self.synthetic_statement(h::StmtKind::Continue, span),
        ];
        let from_right = self.sort_block(Vec::new(), from_right, span);
        choose
            .statements
            .push(self.when(choose.before, from_right, span));
        let choose = self.sort_block(choose.bindings, choose.statements, span);
        let index = self.read(&right, span);
        let end = self.read(&high, span);
        let in_run = self.sort_binary(h::BinaryOperator::LessThan, index, end, span);
        let index = self.read(&right, span);
        let length = self.array_length(array, span);
        let in_array = self.sort_binary(h::BinaryOperator::LessThan, index, length, span);
        let remaining = self.synthetic(
            h::ExprKind::Logical {
                operator: h::LogicalOperator::And,
                left: Box::new(in_run),
                right: Box::new(in_array),
            },
            span,
        );
        let choose = self.when(remaining, choose, span);
        let index = self.read(&taken, span);
        let value = self.element_of(scratch, index, span);
        let place = self.read(&at, span);
        let take_left = vec![
            self.stop_at(&taken, width, span),
            self.stop_past(&taken, scratch, span),
            choose,
            self.store(array, place, value, span),
            self.bump(&taken, 1.0, span),
        ];
        let take_left = self.sort_block(Vec::new(), take_left, span);
        let from = self.read(low, span);
        let weave = self.walk(&at, from, array, take_left, span);

        let zero = self.literal(h::Literal::Number(0.0), span);
        let start_taken = self.declare(&taken, zero, span);
        let from = self.read(&mid, span);
        let start_right = self.declare(&right, from, span);

        let mut bindings = vec![mid, high, copied, taken, right, at];
        bindings.append(&mut check.bindings);
        let mut statements = vec![set_mid];
        statements.append(&mut check.statements);
        statements.extend([set_high, copy_out, start_taken, start_right, weave]);
        Ok(self.sort_block(bindings, statements, span))
    }

    /// `if (index >= limit) break;`.
    fn stop_at(&mut self, index: &h::Binding, limit: &h::Binding, span: oxc_span::Span) -> h::Stmt {
        let index = self.read(index, span);
        let limit = self.read(limit, span);
        let past = self.sort_binary(h::BinaryOperator::GreaterEqualThan, index, limit, span);
        let stop = self.synthetic_statement(h::StmtKind::Break, span);
        self.when(past, stop, span)
    }

    /// `if (index >= array.length) break;`, which no run reaches: the index of a read that the
    /// loop around it does not bound.
    fn stop_past(
        &mut self,
        index: &h::Binding,
        array: &h::Binding,
        span: oxc_span::Span,
    ) -> h::Stmt {
        let index = self.read(index, span);
        let length = self.array_length(array, span);
        let past = self.sort_binary(h::BinaryOperator::GreaterEqualThan, index, length, span);
        let stop = self.synthetic_statement(h::StmtKind::Break, span);
        self.when(past, stop, span)
    }

    /// `for (let index = first; index < array.length; index++) body`.
    fn walk(
        &mut self,
        index: &h::Binding,
        first: h::Expr,
        array: &h::Binding,
        body: h::Stmt,
        span: oxc_span::Span,
    ) -> h::Stmt {
        let at = self.read(index, span);
        let length = self.array_length(array, span);
        let within = self.sort_binary(h::BinaryOperator::LessThan, at, length, span);
        let step = self.synthetic(
            h::ExprKind::Update {
                operator: h::UpdateOperator::Increment,
                target: h::Place::Local(index.id),
                prefix: false,
            },
            span,
        );
        self.sort_for(index, first, within, step, body, span)
    }

    fn sort_binary(
        &mut self,
        operator: h::BinaryOperator,
        left: h::Expr,
        right: h::Expr,
        span: oxc_span::Span,
    ) -> h::Expr {
        self.synthetic(
            h::ExprKind::Binary {
                operator,
                left: Box::new(left),
                right: Box::new(right),
            },
            span,
        )
    }

    fn not(&mut self, value: h::Expr, span: oxc_span::Span) -> h::Expr {
        self.synthetic(
            h::ExprKind::Unary {
                operator: h::UnaryOperator::LogicalNot,
                argument: Box::new(value),
            },
            span,
        )
    }

    /// `for (let i = 0; i < to.length; i++) to[i] = from[i]`, for two arrays of one length.
    pub(super) fn copy_back(
        &mut self,
        from: &h::Binding,
        to: &h::Binding,
        span: oxc_span::Span,
    ) -> (h::Binding, h::Stmt) {
        let number = h::ValueType::plain(h::ScalarKind::Number);
        let index = self.binding("__back", number, true);
        let outside = self.stop_past(&index, from, span);
        let at = self.read(&index, span);
        let value = self.element_of(from, at, span);
        let place = self.read(&index, span);
        let store = self.store(to, place, value, span);
        let body = self.sort_block(Vec::new(), vec![outside, store], span);
        let zero = self.literal(h::Literal::Number(0.0), span);
        let walk = self.walk(&index, zero, to, body, span);
        (index, walk)
    }

    /// `binding + by`.
    fn offset(&mut self, binding: &h::Binding, by: f64, span: oxc_span::Span) -> h::Expr {
        let value = self.read(binding, span);
        let by = self.literal(h::Literal::Number(by), span);
        self.sort_binary(h::BinaryOperator::Addition, value, by, span)
    }

    fn element_of(&mut self, array: &h::Binding, index: h::Expr, span: oxc_span::Span) -> h::Expr {
        let array = self.read(array, span);
        self.synthetic(h::ExprKind::boundary_checked_index(array, index), span)
    }

    /// `array[index] = value`.
    fn store(
        &mut self,
        array: &h::Binding,
        index: h::Expr,
        value: h::Expr,
        span: oxc_span::Span,
    ) -> h::Stmt {
        let array = self.read(array, span);
        let assignment = self.synthetic(
            h::ExprKind::Assign {
                operator: h::AssignmentOperator::Assign,
                target: h::Place::Index {
                    array: Box::new(array),
                    index: Box::new(index),
                },
                value: Box::new(value),
            },
            span,
        );
        // Every write moves a whole slot from the receiver or its private
        // scratch copy. An unset flag carries its original meaning.
        self.permutation_stores.insert(assignment.id);
        self.synthetic_statement(h::StmtKind::Eval(assignment), span)
    }

    /// `binding = binding + by` as an expression.
    fn advance(&mut self, binding: &h::Binding, by: h::Expr, span: oxc_span::Span) -> h::Expr {
        let value = self.read(binding, span);
        let sum = self.sort_binary(h::BinaryOperator::Addition, value, by, span);
        self.assign_value(binding, sum, span)
    }

    /// `binding++` or `binding--`.
    fn bump(&mut self, binding: &h::Binding, by: f64, span: oxc_span::Span) -> h::Stmt {
        let update = self.synthetic(
            h::ExprKind::Update {
                operator: if by > 0.0 {
                    h::UpdateOperator::Increment
                } else {
                    h::UpdateOperator::Decrement
                },
                target: h::Place::Local(binding.id),
                prefix: false,
            },
            span,
        );
        self.synthetic_statement(h::StmtKind::Eval(update), span)
    }

    fn when(&mut self, test: h::Expr, yes: h::Stmt, span: oxc_span::Span) -> h::Stmt {
        self.synthetic_statement(
            h::StmtKind::If {
                test,
                yes: Box::new(yes),
                no: None,
            },
            span,
        )
    }

    fn sort_block(
        &mut self,
        bindings: Vec<h::Binding>,
        statements: Vec<h::Stmt>,
        span: oxc_span::Span,
    ) -> h::Stmt {
        self.synthetic_statement(
            h::StmtKind::Block(h::Block {
                bindings,
                statements,
            }),
            span,
        )
    }

    fn while_loop(&mut self, test: h::Expr, body: h::Stmt, span: oxc_span::Span) -> h::Stmt {
        self.synthetic_statement(
            h::StmtKind::While {
                test,
                body: Box::new(body),
            },
            span,
        )
    }

    fn sort_for(
        &mut self,
        binding: &h::Binding,
        first: h::Expr,
        test: h::Expr,
        update: h::Expr,
        body: h::Stmt,
        span: oxc_span::Span,
    ) -> h::Stmt {
        let init = h::Declaration {
            binding: binding.clone(),
            initializer: first,
        };
        self.synthetic_statement(
            h::StmtKind::For {
                init: Some(h::ForInit::Declarations(vec![init])),
                test: Some(test),
                update: Some(update),
                body: Box::new(body),
            },
            span,
        )
    }
}
