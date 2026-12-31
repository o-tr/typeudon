//! A `Set` that changes while an iterator over it is held (`check::set_iterators`), walked live.
//!
//! The set stays the table it always is, so `has`, `delete`, `clear`, `size` and a spread read it
//! as they do any set. Two locals ride along: the log of the elements in the order they were
//! added, and a table from an element to the log position of its latest `add`. An entry of the log
//! is live while the set holds its element and the table names its position, so a deleted element
//! that is added again is a new entry at the end and the old one stays dead.
//! An iterator holds a position in the log. Before each `next()` a loop steps it past the dead
//! entries, and once it has reached the end it is moved past every later position, so a finished
//! walk stays finished. The loop is a statement, hoisted in front of the statement that reads the
//! result like the loops of the array callbacks; the read itself is the one of a snapshot iterator.
//! Why a read that cannot be hoisted is refused: the position would then be read without the loop
//! that skips the dead entries. Why one `next()` of an iterator per statement: the second loop
//! would run before the first read moved the position.
use super::callbacks::{CallbackLoop, hoist_key};
use super::*;
use crate::check::{SourceOffset, SourceSpan};
use oxc_span::Span;

/// A position past every log position, which a finished walk is moved to.
const FINISHED: f64 = 2_147_483_647.0;

/// The locals of a set that changes.
#[derive(Clone)]
pub(super) struct LiveSet {
    set: h::Binding,
    pub(super) log: h::Binding,
    stamp: h::Binding,
    set_kind: h::MapType,
    stamp_kind: h::MapType,
}

impl Builder<'_> {
    fn log_name(set: &str) -> String {
        format!("{set} log")
    }

    fn stamp_name(set: &str) -> String {
        format!("{set} stamp")
    }

    fn binary(
        &mut self,
        operator: h::BinaryOperator,
        left: h::Expr,
        right: h::Expr,
        span: Span,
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

    fn host_call(
        &mut self,
        host: h::HostCall,
        receiver: h::Expr,
        arguments: Vec<h::Expr>,
        span: Span,
    ) -> h::Expr {
        self.synthetic(
            h::ExprKind::Call {
                target: h::CallTarget::Host(host),
                receiver: Some(Box::new(receiver)),
                arguments,
            },
            span,
        )
    }

    pub(super) fn array_length(&mut self, array: &h::Binding, span: Span) -> h::Expr {
        let held = self.read(array, span);
        self.synthetic(
            h::ExprKind::Get {
                target: h::FieldTarget::ArrayLength,
                receiver: Some(Box::new(held)),
            },
            span,
        )
    }

    fn array_item(&mut self, array: &h::Binding, index: &h::Binding, span: Span) -> h::Expr {
        let held = self.read(array, span);
        let at = self.read(index, span);
        self.synthetic(h::ExprKind::boundary_checked_index(held, at), span)
    }

    fn step(&mut self, position: &h::Binding, span: Span) -> h::Stmt {
        let step = self.synthetic(
            h::ExprKind::Update {
                operator: h::UpdateOperator::Increment,
                target: h::Place::Local(position.id),
                prefix: false,
            },
            span,
        );
        self.synthetic_statement(h::StmtKind::Eval(step), span)
    }

    /// The log and the position table of the set that a local of this name holds.
    pub(super) fn live_state_of(&self, set: SourceOffset) -> Result<LiveSet> {
        self.live_states
            .get(&set)
            .cloned()
            .ok_or_else(|| anyhow::anyhow!("a set that changes lacks its log"))
    }

    /// The log and the table of a set that changes, reserved after the set itself.
    pub(super) fn reserve_live_set(
        &mut self,
        declaration: SourceOffset,
        id: &BindingIdentifier<'_>,
        set: &h::Binding,
    ) -> Result<Vec<h::Binding>> {
        let Some(h::PayloadKind::Map(set_kind)) = set.declared.payload else {
            bail!("a set that changes is held as a table");
        };
        let element = set_kind
            .array_element(h::MapProjection::Keys)
            .filter(|element| {
                matches!(
                    element,
                    h::ArrayElementKind::Scalar(
                        h::ScalarKind::Number | h::ScalarKind::String | h::ScalarKind::Boolean
                    )
                )
            })
            .ok_or_else(|| {
                anyhow::anyhow!("a set that changes holds numbers, strings or booleans")
            })?;
        let log = self.binding(
            &Self::log_name(id.name.as_str()),
            h::ValueType::array(element),
            false,
        );
        let stamp_kind = h::MapType {
            value: h::MapValueKind::Scalar(h::ScalarKind::Number),
            null_value: false,
            ..set_kind
        };
        let stamp = self.binding(
            &Self::stamp_name(id.name.as_str()),
            h::ValueType::map(stamp_kind),
            false,
        );
        self.live_states.insert(
            declaration,
            LiveSet {
                set: set.clone(),
                log: log.clone(),
                stamp: stamp.clone(),
                set_kind,
                stamp_kind,
            },
        );
        Ok(vec![log, stamp])
    }

    /// After `const s = new Set(...)` of a set that changes: the log of the elements it starts
    /// with, and the table that names the position of each.
    pub(super) fn live_set_setup(&mut self, v: &VariableDeclarator<'_>) -> Result<Vec<h::Stmt>> {
        if !self
            .checked
            .set_iterators
            .live_sets
            .contains(&SourceOffset(v.span.start))
        {
            return Ok(Vec::new());
        }
        typeudon_hir::ensure_supported!(
            matches!(v.id, BindingPattern::BindingIdentifier(_)),
            "a set that changes is a plain constant"
        );
        let state = self.live_state_of(SourceOffset(v.span.start))?;
        let span = v.span;
        let set = self.read(&state.set, span);
        let keys = self.host_call(
            h::HostCall::MapToArray(state.set_kind, h::MapProjection::Keys),
            set,
            Vec::new(),
            span,
        );
        let mut statements = vec![self.declare(&state.log, keys, span)];
        let table = self.synthetic(
            h::ExprKind::New {
                target: h::NewTarget::Map(state.stamp_kind),
                arguments: Vec::new(),
            },
            span,
        );
        statements.push(self.declare(&state.stamp, table, span));
        // `for (let i = 0; i < log.length; i++) stamp.set(log[i], i)`
        let index = self.binding(
            "setLogIndex",
            h::ValueType::plain(h::ScalarKind::Number),
            true,
        );
        let zero = self.literal(h::Literal::Number(0.0), span);
        let start = self.declare(&index, zero, span);
        let at = self.read(&index, span);
        let end = self.array_length(&state.log, span);
        let test = self.binary(h::BinaryOperator::LessThan, at, end, span);
        let element = self.array_item(&state.log, &index, span);
        let position = self.read(&index, span);
        let table = self.read(&state.stamp, span);
        let record = self.host_call(
            h::HostCall::Map(state.stamp_kind, h::MapMember::Set),
            table,
            vec![element, position],
            span,
        );
        let record = self.synthetic_statement(h::StmtKind::Eval(record), span);
        let advance = self.step(&index, span);
        let body = self.synthetic_statement(
            h::StmtKind::Block(h::Block {
                bindings: Vec::new(),
                statements: vec![record, advance],
            }),
            span,
        );
        let walk = self.synthetic_statement(
            h::StmtKind::While {
                test,
                body: Box::new(body),
            },
            span,
        );
        statements.push(self.synthetic_statement(
            h::StmtKind::Block(h::Block {
                bindings: vec![index],
                statements: vec![start, walk],
            }),
            span,
        ));
        Ok(statements)
    }

    /// The statement `s.add(x);` of a set that changes: the element is added, and an element
    /// that was not in the set is appended to the log with its position recorded.
    pub(super) fn live_set_add(&mut self, e: &Expression<'_>) -> Result<Option<h::StmtKind>> {
        let Expression::CallExpression(call) = e else {
            return Ok(None);
        };
        if !self
            .checked
            .set_iterators
            .live_adds
            .contains_key(&SourceSpan {
                start: call.span.start,
                end: call.span.end,
            })
        {
            return Ok(None);
        }
        let declaration = self.checked.set_iterators.live_adds[&SourceSpan {
            start: call.span.start,
            end: call.span.end,
        }];
        let (Expression::StaticMemberExpression(member), [argument]) =
            (&call.callee, call.arguments.as_slice())
        else {
            typeudon_hir::bail_unsupported!("a set that changes is added to by `s.add(x);`");
        };
        let (Expression::Identifier(_), Some(argument)) =
            (&member.object, argument.as_expression())
        else {
            typeudon_hir::bail_unsupported!("a set that changes is added to by `s.add(x);`");
        };
        let state = self.live_state_of(declaration)?;
        let span = call.span;
        let h::PayloadKind::Array(element) = state
            .log
            .declared
            .payload
            .ok_or_else(|| anyhow::anyhow!("the log of a set is an array"))?
        else {
            bail!("the log of a set is an array");
        };
        let item = self.binding("setItem", element.value_type(), true);
        let value = self.expr(argument)?;
        let mut statements = vec![self.declare(&item, value, span)];
        if matches!(element, h::ArrayElementKind::Scalar(h::ScalarKind::Number)) {
            // `add` stores -0 as +0.
            let read = self.read(&item, span);
            let zero = self.literal(h::Literal::Number(0.0), span);
            let is_zero = self.binary(h::BinaryOperator::StrictEquality, read, zero, span);
            let plain = self.literal(h::Literal::Number(0.0), span);
            let reset = self.assign(&item, plain, span);
            statements.push(self.synthetic_statement(
                h::StmtKind::If {
                    test: is_zero,
                    yes: Box::new(reset),
                    no: None,
                },
                span,
            ));
        }
        let held = self.read(&state.set, span);
        let key = self.read(&item, span);
        let present = self.host_call(
            h::HostCall::Map(state.set_kind, h::MapMember::Has),
            held,
            vec![key],
            span,
        );
        let absent = self.synthetic(
            h::ExprKind::Unary {
                operator: h::UnaryOperator::LogicalNot,
                argument: Box::new(present),
            },
            span,
        );
        let held = self.read(&state.set, span);
        let key = self.read(&item, span);
        let yes = self.synthetic(h::ExprKind::Literal(h::Literal::Boolean(true)), span);
        let insert = self.host_call(
            h::HostCall::Map(state.set_kind, h::MapMember::Set),
            held,
            vec![key, yes],
            span,
        );
        let table = self.read(&state.stamp, span);
        let key = self.read(&item, span);
        let length = self.array_length(&state.log, span);
        let record = self.host_call(
            h::HostCall::Map(state.stamp_kind, h::MapMember::Set),
            table,
            vec![key, length],
            span,
        );
        let log = self.read(&state.log, span);
        let key = self.read(&item, span);
        let append = self.host_call(h::HostCall::ArrayPush, log, vec![key], span);
        let mut added = Vec::new();
        for call in [insert, record, append] {
            added.push(self.synthetic_statement(h::StmtKind::Eval(call), span));
        }
        let added = self.synthetic_statement(
            h::StmtKind::Block(h::Block {
                bindings: Vec::new(),
                statements: added,
            }),
            span,
        );
        statements.push(self.synthetic_statement(
            h::StmtKind::If {
                test: absent,
                yes: Box::new(added),
                no: None,
            },
            span,
        ));
        Ok(Some(h::StmtKind::Block(h::Block {
            bindings: vec![item],
            statements,
        })))
    }

    /// Whether the expression is a `next()` call of an iterator over a set that changes.
    pub(super) fn is_live_next(&self, e: &Expression<'_>) -> bool {
        let Expression::CallExpression(call) = e.get_inner_expression() else {
            return false;
        };
        matches!(&call.callee, Expression::StaticMemberExpression(member)
            if self.checked.set_iterators.live_nexts.contains_key(&SourceOffset(member.property.span.start)))
    }

    /// The loop in front of a `next()` call of an iterator over a set that changes, which steps the
    /// position past the entries that are no longer live and, at the end, past every position.
    /// The call is marked in the table of hoisted results; its read takes the mark off.
    pub(super) fn hoist_live_next(&mut self, e: &Expression<'_>) -> Result<Option<CallbackLoop>> {
        let Expression::CallExpression(call) = e.get_inner_expression() else {
            return Ok(None);
        };
        let Expression::StaticMemberExpression(member) = &call.callee else {
            return Ok(None);
        };
        let Some(&iterator) = self
            .checked
            .set_iterators
            .live_nexts
            .get(&SourceOffset(member.property.span.start))
        else {
            return Ok(None);
        };
        let (log, position) = self.set_iterators[&iterator].clone();
        // A second `next()` of the iterator in the statement would skip before the first one moved.
        if self.hoisted.values().any(|id| *id == position.id) {
            return Ok(None);
        }
        let span = call.span;
        let skip = self.skip_dead_entries(iterator, &log, &position, span)?;
        // `if (position >= log.length) position = FINISHED`
        let at = self.read(&position, span);
        let end = self.array_length(&log, span);
        let past = self.binary(h::BinaryOperator::GreaterEqualThan, at, end, span);
        let finished = self.literal(h::Literal::Number(FINISHED), span);
        let finish = self.assign(&position, finished, span);
        let finish = self.synthetic_statement(
            h::StmtKind::If {
                test: past,
                yes: Box::new(finish),
                no: None,
            },
            span,
        );
        self.hoisted.insert(hoist_key(call), position.id);
        Ok(Some(CallbackLoop {
            bindings: Vec::new(),
            statements: vec![skip, finish],
            result: None,
        }))
    }

    /// A deletion or reinsertion in the body can invalidate the very next log entry.
    pub(super) fn skip_dead_entries(
        &mut self,
        iterator: SourceOffset,
        log: &h::Binding,
        position: &h::Binding,
        span: Span,
    ) -> Result<h::Stmt> {
        let state = self.live_state_of(self.checked.set_iterators.live_iterators[&iterator])?;
        // `while (position < log.length && !(set.has(log[position]) && stamp.get(log[position]) === position)) position++`
        let at = self.read(position, span);
        let end = self.array_length(log, span);
        let inside = self.binary(h::BinaryOperator::LessThan, at, end, span);
        let held = self.read(&state.set, span);
        let key = self.array_item(log, position, span);
        let present = self.host_call(
            h::HostCall::Map(state.set_kind, h::MapMember::Has),
            held,
            vec![key],
            span,
        );
        let table = self.read(&state.stamp, span);
        let key = self.array_item(log, position, span);
        let recorded = self.host_call(
            h::HostCall::Map(state.stamp_kind, h::MapMember::Get),
            table,
            vec![key],
            span,
        );
        let here = self.read(position, span);
        let latest = self.binary(h::BinaryOperator::StrictEquality, recorded, here, span);
        let live = self.synthetic(
            h::ExprKind::Logical {
                operator: h::LogicalOperator::And,
                left: Box::new(present),
                right: Box::new(latest),
            },
            span,
        );
        let dead = self.synthetic(
            h::ExprKind::Unary {
                operator: h::UnaryOperator::LogicalNot,
                argument: Box::new(live),
            },
            span,
        );
        let test = self.synthetic(
            h::ExprKind::Logical {
                operator: h::LogicalOperator::And,
                left: Box::new(inside),
                right: Box::new(dead),
            },
            span,
        );
        let advance = self.step(position, span);
        Ok(self.synthetic_statement(
            h::StmtKind::While {
                test,
                body: Box::new(advance),
            },
            span,
        ))
    }

    /// Takes the mark of the loop off the `next()` an iterator read stands for, which has to be
    /// there: a read whose loop was not hoisted would see dead entries.
    pub(super) fn live_next_read(
        &mut self,
        iterator: SourceOffset,
        e: &Expression<'_>,
    ) -> Result<()> {
        if !self
            .checked
            .set_iterators
            .live_iterators
            .contains_key(&iterator)
        {
            return Ok(());
        }
        let mut call = e.get_inner_expression();
        if let Expression::StaticMemberExpression(member) = call {
            call = member.object.get_inner_expression();
        }
        let Expression::CallExpression(call) = call else {
            typeudon_hir::bail_unsupported!(
                "an iterator of a set that changes is read by `next()`"
            );
        };
        typeudon_hir::ensure_supported!(
            self.hoisted.remove(&hoist_key(call)).is_some(),
            "the `next()` of an iterator over a Set that changes has to come before any call or assignment its statement makes, and an iterator is advanced once per statement"
        );
        Ok(())
    }
}
