//! `break label` and `continue label`, written with the unlabeled jumps the rest of the compiler
//! understands.
//!
//! Why not a labeled jump in the typed IR: every analysis and the code generator take `break` and
//! `continue` to leave the innermost loop, and a jump that leaves several would have to be
//! taught to each of them. A jump out of an inner loop or switch sets a flag and leaves that one
//! construct; the statement after it tests the flag and leaves the next one, until the labeled
//! loop itself is reached, where `break` leaves it and `continue` (after clearing its flag)
//! continues it. A `finally` between the jump and the loop runs as it does for the real jump, and
//! one that completes by a jump of its own, a `return` or a `throw` clears the flags, which the
//! real jump it replaces would not have left.
use super::*;
use oxc_ast::ast::LabeledStatement;

/// The Promises with results of one type that returns inside `try` keep until the statement is left.
#[derive(Clone)]
pub(super) struct ReturnedCell {
    pub(super) ty: h::ValueType,
    /// Whether the returned operand may be `undefined`, leaving no cell to adopt.
    pub(super) absent: bool,
    pub(super) flag: h::Binding,
    pub(super) held: h::Binding,
}

/// The type of a binding that holds a Promise cell.
pub(super) fn cell_type(absent: bool) -> h::ValueType {
    let mut ty = h::ValueType::builtin(h::BuiltinKind::Promise);
    ty.undefined = absent;
    ty
}

pub(super) struct Label {
    name: String,
    exit: h::Binding,
    next: h::Binding,
    /// The loops and switches around the labeled loop's own body.
    depth: usize,
    /// How many jumps to this label were lowered below the labeled loop that need a flag.
    jumps: usize,
}

impl Builder<'_> {
    pub(super) fn labeled(&mut self, v: &LabeledStatement<'_>) -> Result<h::StmtKind> {
        typeudon_hir::ensure_supported!(
            v.body.is_iteration_statement(),
            "a label on a statement other than a loop is not supported"
        );
        let name = v.label.name.as_str();
        self.framed(name, v.span, |this| this.statement(&v.body))
    }

    /// Runs `lower` for a loop that `break name` and `continue name` leave or continue from any
    /// depth inside it, and declares the flags those jumps needed.
    pub(super) fn framed(
        &mut self,
        name: &str,
        span: oxc_span::Span,
        lower: impl FnOnce(&mut Self) -> Result<h::Stmt>,
    ) -> Result<h::StmtKind> {
        // A character no identifier has keeps the flags from shadowing a program's names.
        let boolean = h::ValueType::plain(h::ScalarKind::Boolean);
        let mut exit = self.binding(&format!("break {name}#"), boolean, true);
        exit.label_jump_flag = true;
        let mut next = self.binding(&format!("continue {name}#"), boolean, true);
        next.label_jump_flag = true;
        self.labels.push(Label {
            name: name.to_owned(),
            exit: exit.clone(),
            next: next.clone(),
            depth: self.breakables,
            jumps: 0,
        });
        let lowered = lower(self);
        let label = self.labels.pop().expect("the label pushed above");
        let looped = lowered?;
        if label.jumps == 0 {
            return Ok(looped.kind);
        }
        let mut statements = Vec::new();
        for flag in [&exit, &next] {
            let off = self.synthetic(h::ExprKind::Literal(h::Literal::Boolean(false)), span);
            statements.push(self.declare(flag, off, span));
        }
        statements.push(looped);
        Ok(h::StmtKind::Block(h::Block {
            bindings: vec![exit, next],
            statements,
        }))
    }

    /// `break label` or `continue label`, with the flag set when a loop or switch lies between.
    pub(super) fn labeled_jump(
        &mut self,
        label: &str,
        is_break: bool,
        span: oxc_span::Span,
    ) -> Result<h::StmtKind> {
        let position = self
            .labels
            .iter()
            .rposition(|candidate| candidate.name == label)
            .ok_or_else(|| anyhow::anyhow!("a jump to a label that does not enclose it"))?;
        let jump = if is_break {
            h::StmtKind::Break
        } else {
            h::StmtKind::Continue
        };
        if self.labels[position].depth + 1 == self.breakables {
            return Ok(jump);
        }
        self.labels[position].jumps += 1;
        let flag = if is_break {
            self.labels[position].exit.clone()
        } else {
            self.labels[position].next.clone()
        };
        let on = self.synthetic(h::ExprKind::Literal(h::Literal::Boolean(true)), span);
        let set = self.assign(&flag, on, span);
        // Only the innermost loop or switch is left here; the statement after it carries on.
        let leave = self.synthetic_statement(h::StmtKind::Break, span);
        Ok(h::StmtKind::Block(h::Block {
            bindings: Vec::new(),
            statements: vec![set, leave],
        }))
    }

    pub(super) fn label_jumps(&self) -> Vec<usize> {
        self.labels.iter().map(|label| label.jumps).collect()
    }

    /// Why the flags are set back only after the `finally` and not cleared at each jump that
    /// leaves it: a `throw` leaves it too, from any call, and an exception that a `try` inside the
    /// `finally` catches does not replace the pending jump, so only the end of the `finally` knows
    /// that it completed normally.
    pub(super) fn guarded_finalizer(
        &mut self,
        before: &[usize],
        finalizer: h::Block,
        span: oxc_span::Span,
    ) -> h::Block {
        let pending: Vec<h::Binding> = self
            .labels
            .iter()
            .zip(before)
            .filter(|(label, before)| label.jumps > **before)
            .flat_map(|(label, _)| [label.exit.clone(), label.next.clone()])
            .collect();
        if pending.is_empty() {
            return finalizer;
        }
        let boolean = h::ValueType::plain(h::ScalarKind::Boolean);
        let mut bindings = Vec::new();
        let mut statements = Vec::new();
        let mut restores = Vec::new();
        for flag in pending {
            // A character no identifier has keeps the copies from shadowing a program's names.
            let saved = self.binding(
                &format!("saved {}#{}", flag.id.0, span.start),
                boolean,
                true,
            );
            let read = self.read(&flag, span);
            statements.push(self.declare(&saved, read, span));
            let off = self.literal(h::Literal::Boolean(false), span);
            statements.push(self.assign(&flag, off, span));
            let back = self.read(&saved, span);
            restores.push(self.assign(&flag, back, span));
            bindings.push(saved);
        }
        statements.push(self.synthetic_statement(h::StmtKind::Block(finalizer), span));
        statements.extend(restores);
        h::Block {
            bindings,
            statements,
        }
    }

    /// Runs `lower` for a loop or switch, and follows it with the tests of the flags a jump out of
    /// it may have set.
    pub(super) fn breakable(
        &mut self,
        lower: impl FnOnce(&mut Self) -> Result<h::StmtKind>,
        span: oxc_span::Span,
    ) -> Result<h::StmtKind> {
        let before: Vec<usize> = self.labels.iter().map(|label| label.jumps).collect();
        self.breakables += 1;
        let kind = lower(self);
        self.breakables -= 1;
        let kind = kind?;
        // A label whose loop is this very statement has nothing outside it to carry on.
        let reached: Vec<usize> = (0..before.len())
            .filter(|&index| {
                self.labels[index].jumps > before[index]
                    && self.labels[index].depth < self.breakables
            })
            .collect();
        if reached.is_empty() {
            return Ok(kind);
        }
        let this = self.synthetic_statement(kind, span);
        let mut statements = vec![this];
        for index in reached {
            let (exit, next, directly_inside) = {
                let label = &self.labels[index];
                (
                    label.exit.clone(),
                    label.next.clone(),
                    label.depth + 1 == self.breakables,
                )
            };
            let leave = |this: &mut Self, flag: &h::Binding, clear: bool, jump: h::StmtKind| {
                let test = this.synthetic(h::ExprKind::Local(flag.id), span);
                let mut body = Vec::new();
                if clear {
                    let off =
                        this.synthetic(h::ExprKind::Literal(h::Literal::Boolean(false)), span);
                    body.push(this.assign(flag, off, span));
                }
                body.push(this.synthetic_statement(jump, span));
                let yes = this.synthetic_statement(
                    h::StmtKind::Block(h::Block {
                        bindings: Vec::new(),
                        statements: body,
                    }),
                    span,
                );
                this.synthetic_statement(
                    h::StmtKind::If {
                        test,
                        yes: Box::new(yes),
                        no: None,
                    },
                    span,
                )
            };
            // The labeled loop's own body: leave it or continue it. Any loop or switch between:
            // leave that one too, for the statement after it to carry on.
            let exit_jump = h::StmtKind::Break;
            let next_jump = if directly_inside {
                (true, h::StmtKind::Continue)
            } else {
                (false, h::StmtKind::Break)
            };
            statements.push(leave(self, &exit, false, exit_jump));
            statements.push(leave(self, &next, next_jump.0, next_jump.1));
        }
        Ok(h::StmtKind::Block(h::Block {
            bindings: Vec::new(),
            statements,
        }))
    }
}

impl Builder<'_> {
    /// The two jobs that adopt a returned Promise: it is `await undefined; await undefined;`.
    pub(super) fn adoption_waits(&mut self, span: oxc_span::Span) -> Vec<h::Stmt> {
        (0..2)
            .map(|_| {
                let nothing = self.literal(h::Literal::Undefined, span);
                let wait = self.synthetic(h::ExprKind::Await(Box::new(nothing)), span);
                self.synthetic_statement(h::StmtKind::Eval(wait), span)
            })
            .collect()
    }

    pub(super) fn adoption_flag(&mut self) -> h::Binding {
        if let Some(flag) = &self.adoption {
            return flag.clone();
        }
        // A character no identifier has keeps the flag from shadowing a program's names.
        let flag = self.binding("adopt#", h::ValueType::plain(h::ScalarKind::Boolean), true);
        self.adoption = Some(flag.clone());
        flag
    }

    pub(super) fn returned_cell(&mut self, ty: h::ValueType, absent: bool) -> ReturnedCell {
        // Where the function's own result admits `undefined`, the held cell may too: an unproven
        // element is returned through it, which the types here do not tell.
        let absent = absent
            || match self.body_return {
                h::ReturnKind::Void => true,
                h::ReturnKind::Value(result) => result.undefined,
            };
        if let Some(cell) = self
            .returned
            .iter()
            .find(|cell| cell.ty == ty && cell.absent == absent)
        {
            return cell.clone();
        }
        let index = self.returned.len();
        let boolean = h::ValueType::plain(h::ScalarKind::Boolean);
        let cell = ReturnedCell {
            ty,
            absent,
            flag: self.binding(&format!("returned {index}#"), boolean, true),
            held: self.binding(&format!("returned cell {index}#"), cell_type(absent), true),
        };
        self.returned.push(cell.clone());
        cell
    }

    /// A `catch` around a Promise returned inside its `try` passes the return on: the leaving throw
    /// is not an exception of the program.
    pub(super) fn passing_return(
        &mut self,
        returned: bool,
        catch: h::Block,
        span: oxc_span::Span,
    ) -> h::Block {
        if !returned {
            return catch;
        }
        let mut statements = Vec::new();
        for cell in self.returned.clone() {
            let test = self.read(&cell.flag, span);
            let undefined = self.literal(h::Literal::Undefined, span);
            let leave = self.synthetic_statement(h::StmtKind::Throw(undefined), span);
            statements.push(self.synthetic_statement(
                h::StmtKind::If {
                    test,
                    yes: Box::new(leave),
                    no: None,
                },
                span,
            ));
        }
        statements.push(self.synthetic_statement(h::StmtKind::Block(catch), span));
        h::Block {
            bindings: Vec::new(),
            statements,
        }
    }

    /// A pending return is set aside while a `finally` runs and put back after it completes
    /// normally, as `guarded_adoption` does: the `finally` may replace it, or return another
    /// Promise that it then drops.
    pub(super) fn guarded_return(
        &mut self,
        returned: bool,
        finalizer: h::Block,
        span: oxc_span::Span,
    ) -> h::Block {
        if !returned {
            return finalizer;
        }
        let mut bindings = Vec::new();
        let mut statements = Vec::new();
        let mut restores = Vec::new();
        for cell in self.returned.clone() {
            for flag in [&cell.held, &cell.flag] {
                let saved = self.binding(
                    &format!("saved {}#{}", flag.id.0, span.start),
                    flag.declared,
                    true,
                );
                let read = self.read(flag, span);
                statements.push(self.declare(&saved, read, span));
                let back = self.read(&saved, span);
                restores.push(self.assign(flag, back, span));
                bindings.push(saved);
            }
            let off = self.literal(h::Literal::Boolean(false), span);
            statements.push(self.assign(&cell.flag, off, span));
        }
        statements.push(self.synthetic_statement(h::StmtKind::Block(finalizer), span));
        statements.extend(restores);
        h::Block {
            bindings,
            statements,
        }
    }

    /// The outermost `try` statement that a returned Promise left is followed by its adoption:
    /// `try { statement } catch (error) { if (flag) return <adopted cell>; throw error; }`.
    pub(super) fn with_returned_cell(
        &mut self,
        statement: h::StmtKind,
        span: oxc_span::Span,
    ) -> h::StmtKind {
        // The span of a `try` statement starts no identifier, so no catch binding has this identity.
        let caught = h::CatchId(span.start);
        let mut statements = Vec::new();
        for cell in self.returned.clone() {
            let test = self.read(&cell.flag, span);
            let off = self.literal(h::Literal::Boolean(false), span);
            let mut owed = vec![self.assign(&cell.flag, off, span)];
            owed.extend(self.adopted_cell(&cell.held, cell.ty, span));
            let owed = self.synthetic_statement(
                h::StmtKind::Block(h::Block {
                    bindings: Vec::new(),
                    statements: owed,
                }),
                span,
            );
            statements.push(self.synthetic_statement(
                h::StmtKind::If {
                    test,
                    yes: Box::new(owed),
                    no: None,
                },
                span,
            ));
        }
        let error = self.synthetic(h::ExprKind::Caught(caught), span);
        statements.push(self.synthetic_statement(h::StmtKind::Throw(error), span));
        let inner = self.synthetic_statement(statement, span);
        h::StmtKind::Try {
            body: h::Block {
                bindings: Vec::new(),
                statements: vec![inner],
            },
            catch: Some(h::Block {
                bindings: Vec::new(),
                statements,
            }),
            catch_binding: Some(caught),
            finalizer: None,
        }
    }

    /// Declares the flags at the top of a function that returned a Promise whose adoption is owed
    /// after a `try`.
    pub(super) fn with_adoption_flag(&mut self, body: h::Block, span: oxc_span::Span) -> h::Block {
        let mut bindings = Vec::new();
        let mut statements = Vec::new();
        let flags: Vec<h::Binding> = self
            .adoption
            .take()
            .into_iter()
            .chain(self.returned.iter().map(|cell| cell.flag.clone()))
            .collect();
        for flag in flags {
            let off = self.literal(h::Literal::Boolean(false), span);
            statements.push(self.declare(&flag, off, span));
            bindings.push(flag);
        }
        for cell in std::mem::take(&mut self.returned) {
            // Why a Promise and not `undefined` where the return types one: the backend reads
            // from the values a binding takes whether the adopted cell can be absent, and an
            // initial `undefined`, which is never read, would say so of every return.
            let initial = if cell.absent {
                self.literal(h::Literal::Undefined, span)
            } else {
                self.synthetic(
                    h::ExprKind::Call {
                        target: h::CallTarget::Host(h::HostCall::PromiseResolve(None)),
                        receiver: None,
                        arguments: Vec::new(),
                    },
                    span,
                )
            };
            statements.push(self.declare(&cell.held, initial, span));
            bindings.push(cell.held);
        }
        if bindings.is_empty() {
            return body;
        }
        statements.push(self.synthetic_statement(h::StmtKind::Block(body), span));
        h::Block {
            bindings,
            statements,
        }
    }

    /// The outermost `try` with a `finally` that a flagged return left through is followed by the
    /// waits once every `finally` in it has run, while the flag is still set. A `finally` that
    /// throws or completes by a jump of its own never leaves it set (`guarded_adoption`). Why not
    /// around the whole function body: the exception validator then checks the statements before
    /// the source `try` too, and refuses a native-faulting operation there that has no cleanup to
    /// unwind.
    pub(super) fn with_adoption_waits(
        &mut self,
        statement: h::StmtKind,
        span: oxc_span::Span,
    ) -> h::StmtKind {
        let flag = self
            .adoption
            .clone()
            .expect("a flagged return set the flag");
        let test = self.read(&flag, span);
        let waits = self.adoption_waits(span);
        let waits = self.synthetic_statement(
            h::StmtKind::Block(h::Block {
                bindings: Vec::new(),
                statements: waits,
            }),
            span,
        );
        let owed = self.synthetic_statement(
            h::StmtKind::If {
                test,
                yes: Box::new(waits),
                no: None,
            },
            span,
        );
        let inner = self.synthetic_statement(statement, span);
        h::StmtKind::Try {
            body: h::Block {
                bindings: Vec::new(),
                statements: vec![inner],
            },
            catch: None,
            catch_binding: None,
            finalizer: Some(h::Block {
                bindings: Vec::new(),
                statements: vec![owed],
            }),
        }
    }

    /// The flag of an owed adoption is set aside while the `finally` runs and put back after it
    /// completes normally, for the same reason as the label flags in `guarded_finalizer`.
    pub(super) fn guarded_adoption(
        &mut self,
        adopted: bool,
        finalizer: h::Block,
        span: oxc_span::Span,
    ) -> h::Block {
        let Some(flag) = self.adoption.clone().filter(|_| adopted) else {
            return finalizer;
        };
        let saved = self.binding(
            &format!("saved {}#{}", flag.id.0, span.start),
            h::ValueType::plain(h::ScalarKind::Boolean),
            true,
        );
        let read = self.read(&flag, span);
        let keep = self.declare(&saved, read, span);
        let off = self.literal(h::Literal::Boolean(false), span);
        let clear = self.assign(&flag, off, span);
        let run = self.synthetic_statement(h::StmtKind::Block(finalizer), span);
        let back = self.read(&saved, span);
        let restore = self.assign(&flag, back, span);
        h::Block {
            bindings: vec![saved],
            statements: vec![keep, clear, run, restore],
        }
    }
}
