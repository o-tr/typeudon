//! Field arrays that a method builds in place, and initializers that nothing observes.
//!
//! ```ts
//! class Board {
//!   cells: number[] = [];            // never observed: the constructor assigns before any use
//!   constructor() { this.reset(); }
//!   reset() {
//!     this.cells = [];
//!     for (let i = 0; i < 120; i++) this.cells.push(99);   // 120 elements when the loop ends
//!   }
//! }
//! ```
//!
//! `field_minima` counts the length of every array a field may hold. An empty literal counts zero,
//! so the field of a class that fills its array after the assignment, as the initializer of the
//! field or the first statement of the constructor does, would never have a known length. Two
//! facts lift that.
//!
//! * An assignment of `[]` that is directly followed by a loop counted by literals which only
//!   pushes values with no effect leaves an array of the pushed count: nothing can read or replace
//!   the field in between, because the loop runs no call. A later read sees at least that many
//!   elements for as long as the field never shrinks, which the caller checks per read.
//! * An initializer is overwritten before anything reads it when the constructor reaches an
//!   assignment of the field before it uses `this` in any other way: a constructor statement that
//!   calls a method of `this` is followed into that method, to a bounded depth.
use super::*;
use crate::hir::visit::{self, Visit};
use crate::loop_summary::{counted_bound, entered, unit_number_trip_count};

/// How many calls of methods of `this` the search for the overwriting assignment follows.
const DEPTH: usize = 3;

#[derive(Default)]
pub(super) struct Builds {
    /// The empty literal an assignment stores, by id, with the length its loop gives it.
    pub lengths: HashMap<ExprId, u32>,
    /// The fields whose initializer is overwritten before it can be observed.
    pub dead_initializers: HashSet<(ShapeId, FieldId)>,
}

pub(super) fn find(program: &Program) -> Builds {
    let mut builds = Builds::default();
    let mut scan = Scan {
        lengths: &mut builds.lengths,
    };
    visit::program(&mut scan, program);
    for function in program.functions.values() {
        scan.statements(&function.body.statements);
    }
    for (shape, constructor) in &program.objects.constructors {
        let Some(function) = program.functions.get(constructor) else {
            continue;
        };
        let Some(fields) = &function.object_fields else {
            continue;
        };
        let inert_parameters = function
            .parameters
            .iter()
            .all(|parameter| !matches!(parameter.initialization, ParameterInit::Default(_)));
        let inert_initializers = fields
            .iter()
            .all(|field| field.initializer.as_ref().is_none_or(inert));
        if !inert_parameters || !inert_initializers {
            continue;
        }
        for field in fields {
            if field.initializer.is_some()
                && overwrites_first(program, *constructor, *shape, field.identity, DEPTH)
            {
                builds.dead_initializers.insert((*shape, field.identity));
            }
        }
    }
    builds
}

struct Scan<'a> {
    lengths: &'a mut HashMap<ExprId, u32>,
}
impl Scan<'_> {
    fn statements(&mut self, statements: &[Stmt]) {
        for (at, looped) in statements.iter().enumerate() {
            if let Some((value, length)) = build(&statements[..at], looped) {
                self.lengths.insert(value, length);
            }
        }
    }
}
impl Visit for Scan<'_> {
    fn stmt(&mut self, stmt: &Stmt) {
        match &stmt.kind {
            StmtKind::Block(block) => self.statements(&block.statements),
            StmtKind::Try {
                body,
                catch,
                finalizer,
                ..
            } => {
                for block in std::iter::once(body).chain(catch).chain(finalizer) {
                    self.statements(&block.statements);
                }
            }
            StmtKind::Switch { cases, .. } => {
                for case in cases {
                    self.statements(&case.body);
                }
            }
            _ => {}
        }
        visit::walk_stmt(self, stmt);
    }
}

/// The empty literal that the assignment before the counted loop `looped` stores in a field of
/// `this`, and the number of elements the loop pushes into it. Only the statement that sets the
/// loop's counter may stand between the two.
fn build(preceding: &[Stmt], looped: &Stmt) -> Option<(ExprId, u32)> {
    let looped = entered(preceding, looped)?;
    let assignment = looped.before.last()?;
    let StmtKind::Eval(Expr {
        kind:
            ExprKind::Assign {
                operator: AssignmentOperator::Assign,
                target:
                    Place::Field {
                        target: FieldTarget::Object { shape, field },
                        receiver,
                    },
                value,
            },
        ..
    }) = &assignment.kind
    else {
        return None;
    };
    if !is_this(receiver)
        || !matches!(&value.kind, ExprKind::Array { items, .. } if items.is_empty())
    {
        return None;
    }
    let (counter, limit, inclusive) = counted_bound(looped.test, looped.step)?;
    if counter != looped.counter {
        return None;
    }
    let (ExprKind::Literal(Literal::Number(start)), ExprKind::Literal(Literal::Number(limit))) =
        (&looped.start.kind, &limit.kind)
    else {
        return None;
    };
    let trips = unit_number_trip_count(*start, *limit, inclusive)?;
    if trips > 1_048_576 {
        return None;
    }
    // Why a lone push statement: a body that could leave the loop, skip an iteration or write the
    // counter would change the count.
    let [body] = looped.body else {
        return None;
    };
    let body = match &body.kind {
        StmtKind::Block(block) => match block.statements.as_slice() {
            [only] => only,
            _ => return None,
        },
        _ => body,
    };
    let StmtKind::Eval(Expr {
        kind:
            ExprKind::Call {
                target: CallTarget::Host(HostCall::ArrayPush),
                receiver: Some(array),
                arguments,
            },
        ..
    }) = &body.kind
    else {
        return None;
    };
    let ExprKind::Get {
        target:
            FieldTarget::Object {
                shape: pushed_shape,
                field: pushed_field,
            },
        receiver: pushed_receiver,
    } = &array.kind
    else {
        return None;
    };
    let [pushed] = arguments.as_slice() else {
        return None;
    };
    // Why only a literal or a variable: any other value could call, read the half-built field
    // (a read inside the loop sees fewer elements than the loop leaves) or throw and leave a
    // shorter array behind.
    (pushed_shape == shape
        && pushed_field == field
        && is_this(pushed_receiver)
        && matches!(
            pushed.kind,
            ExprKind::Literal(_) | ExprKind::Local(_) | ExprKind::Module(_)
        ))
    .then_some((value.id, trips as u32))
}

/// Whether the receiver of a field access or a method call is `this`, written or implied (the
/// body of a constructor names its own fields without a receiver).
fn is_this(receiver: &Option<Box<Expr>>) -> bool {
    receiver
        .as_ref()
        .is_none_or(|receiver| matches!(receiver.kind, ExprKind::This))
}

/// Whether the expression reads no field of `this`, calls nothing and writes nothing, so that its
/// evaluation observes nothing the constructor has yet to assign.
fn inert(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Literal(_) | ExprKind::Local(_) | ExprKind::Module(_) => true,
        ExprKind::Unary { argument, .. } => inert(argument),
        ExprKind::Binary { left, right, .. } | ExprKind::Logical { left, right, .. } => {
            inert(left) && inert(right)
        }
        ExprKind::Conditional { test, yes, no } => inert(test) && inert(yes) && inert(no),
        ExprKind::Array { items, .. } => items.iter().all(|item| match item {
            ArrayItem::Element(value) => inert(value),
            ArrayItem::Spread(_) | ArrayItem::Guarded { .. } => false,
        }),
        ExprKind::New {
            target: NewTarget::Array(_),
            arguments,
        } => arguments.iter().all(inert),
        // Why `fill`: over an allocation it writes that allocation only.
        ExprKind::Call {
            target: CallTarget::Host(HostCall::ArrayFill),
            receiver: Some(receiver),
            arguments,
        } => {
            matches!(receiver.kind, ExprKind::New { .. })
                && inert(receiver)
                && arguments.iter().all(inert)
        }
        _ => false,
    }
}

/// Whether running `function` assigns `field` of `this` before anything else observes it. A
/// statement that is a local declaration, an assignment of another field of `this` or a call of a
/// method of `this` with arguments of no effect is passed over, and the call is followed.
fn overwrites_first(
    program: &Program,
    function: FunctionId,
    shape: ShapeId,
    field: FieldId,
    depth: usize,
) -> bool {
    let Some(function) = program.functions.get(&function) else {
        return false;
    };
    // Why no default: it is evaluated before the body and may read the field.
    if function.is_async
        || function
            .parameters
            .iter()
            .any(|parameter| matches!(parameter.initialization, ParameterInit::Default(_)))
    {
        return false;
    }
    for statement in &function.body.statements {
        match &statement.kind {
            StmtKind::Declare(declarations) => {
                if !declarations
                    .iter()
                    .all(|declaration| inert(&declaration.initializer))
                {
                    return false;
                }
            }
            StmtKind::Eval(Expr {
                kind:
                    ExprKind::Assign {
                        operator: AssignmentOperator::Assign,
                        target:
                            Place::Field {
                                target:
                                    FieldTarget::Object {
                                        shape: target_shape,
                                        field: target_field,
                                    },
                                receiver,
                            },
                        value,
                    },
                ..
            }) if is_this(receiver) && *target_shape == shape && inert(value) => {
                if *target_field == field {
                    return true;
                }
            }
            StmtKind::Eval(Expr {
                kind:
                    ExprKind::Call {
                        target:
                            CallTarget::Project {
                                function: callee,
                                kind: CallableKind::InstanceMethod | CallableKind::ObjectMethod,
                                ..
                            },
                        receiver,
                        arguments,
                    },
                ..
            }) if depth > 0 && is_this(receiver) && arguments.iter().all(inert) => {
                return overwrites_first(program, *callee, shape, field, depth - 1);
            }
            _ => return false,
        }
    }
    false
}
