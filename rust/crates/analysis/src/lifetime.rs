//! How long an object built by a declaration can be alive, and which of those lifetimes overlap.
//!
//! The lifetime of an object that only a never-reassigned local names runs from the declaration
//! to the statement that holds the last mention of the local, and nothing outside the local can
//! name it (the caller of this module shows that, with `escape` or a receiver-only scan). The
//! interval is taken in whole statements of the list that holds the declaration: the declaration
//! through the last sibling that mentions the local, so a loop around the last mention keeps the
//! object alive for the loop, and a declaration inside a loop body is out of scope when the next
//! iteration builds another. Code that runs during the interval is every function the calls in it
//! can reach, the constructor included.
//!
//! Two lifetimes overlap when code of one can build the other (the declaring function of the other
//! is reached during the first) or when the other is declared inside the first one's interval in
//! the same function. A lifetime overlaps itself when the declaring function is reached during it.
//! Why not the declaring function as the lifetime: a function that builds one instance, uses it and
//! then builds the next has two sites that never coexist, which a function-wide bound refuses.
//!
//! Why intervals are built on request: the reach set of every call in the program would be a set
//! per call, and only the declarations of a class that already passed the ownership checks matter.
use crate::call_graph;
use crate::hir::{
    flow::{CallKind, Index, Span},
    *,
};
use typeudon_hir::{HashMap, HashSet};

/// One object-building site: its stretch of the declaring function and the code that runs in it.
pub struct Interval {
    pub function: FunctionId,
    /// The statement that builds the object.
    declaration: Span,
    /// From the declaration to the end of the last statement that mentions the local.
    span: Span,
    /// Every function that runs while the object can be alive.
    during: HashSet<FunctionId>,
}

impl Interval {
    pub fn during(&self) -> &HashSet<FunctionId> {
        &self.during
    }

    /// Whether code of this lifetime can build the object of `other`.
    fn builds(&self, other: &Interval) -> bool {
        self.during.contains(&other.function)
            || (self.function == other.function && self.span.encloses(other.declaration))
    }

    /// Whether the two objects can be alive at once.
    pub fn overlaps(&self, other: &Interval) -> bool {
        self.builds(other) || other.builds(self)
    }

    /// Whether another object built by the same site can be alive beside this one.
    pub fn overlaps_itself(&self) -> bool {
        self.during.contains(&self.function)
    }
}

/// Whether no two of the sites, and no site and itself, can have an object alive at once, which is
/// what one set of cells for all of them needs.
pub fn alone(sites: &[Interval]) -> bool {
    sites.iter().enumerate().all(|(position, site)| {
        !site.overlaps_itself()
            && sites[position + 1..]
                .iter()
                .all(|other| !site.overlaps(other))
    })
}

/// Where each declaring or dropping statement sits, found once.
pub struct Lifetimes<'p> {
    index: &'p Index<'p>,
    call_graph: &'p call_graph::Analysis,
    /// Each local declared by a statement of a list, with the function, the list and the position.
    declared: HashMap<BindingId, (FunctionId, &'p [Stmt], usize)>,
    /// Each statement that evaluates a project call and drops the result, with its function.
    dropped: HashMap<StmtId, (FunctionId, &'p Stmt)>,
}

struct Lists<'p> {
    declared: HashMap<BindingId, (FunctionId, &'p [Stmt], usize)>,
    dropped: HashMap<StmtId, (FunctionId, &'p Stmt)>,
}

impl<'p> Lists<'p> {
    /// Records the declarations and dropped calls of a list and of the lists nested in it. A list
    /// inside an expression (a promise reaction) is left out: its function suspends, which the
    /// caller refuses for the lifetime anyway.
    fn list(&mut self, function: FunctionId, statements: &'p [Stmt]) {
        for (position, stmt) in statements.iter().enumerate() {
            match &stmt.kind {
                StmtKind::Declare(declarations) => {
                    for declaration in declarations {
                        self.declared
                            .insert(declaration.binding.id, (function, statements, position));
                    }
                }
                StmtKind::Eval(Expr {
                    kind:
                        ExprKind::Call {
                            target: CallTarget::Project { .. },
                            ..
                        },
                    ..
                }) => {
                    self.dropped.insert(stmt.id, (function, stmt));
                }
                StmtKind::Block(block) => self.list(function, &block.statements),
                StmtKind::If { yes, no, .. } => {
                    self.list(function, std::slice::from_ref(&**yes));
                    if let Some(no) = no {
                        self.list(function, std::slice::from_ref(&**no));
                    }
                }
                StmtKind::While { body, .. }
                | StmtKind::DoWhile { body, .. }
                | StmtKind::For { body, .. }
                | StmtKind::ForOf { body, .. } => {
                    self.list(function, std::slice::from_ref(&**body))
                }
                StmtKind::Switch { cases, .. } => {
                    // Why one list per case: a `const` of one case is in scope in the later cases, but
                    // the checker rejects a use there (TS2454), so no mention follows the case body.
                    for case in cases {
                        self.list(function, &case.body);
                    }
                }
                StmtKind::Try {
                    body,
                    catch,
                    finalizer,
                    ..
                } => {
                    self.list(function, &body.statements);
                    for block in catch.iter().chain(finalizer) {
                        self.list(function, &block.statements);
                    }
                }
                StmtKind::Eval(_)
                | StmtKind::Empty
                | StmtKind::Break
                | StmtKind::Continue
                | StmtKind::Return(_)
                | StmtKind::Throw(_) => {}
            }
        }
    }
}

impl<'p> Lifetimes<'p> {
    pub fn new(
        program: &'p Program,
        index: &'p Index<'p>,
        call_graph: &'p call_graph::Analysis,
    ) -> Self {
        let mut lists = Lists {
            declared: HashMap::default(),
            dropped: HashMap::default(),
        };
        for function in program.functions.values() {
            lists.list(function.id, &function.body.statements);
        }
        Self {
            index,
            call_graph,
            declared: lists.declared,
            dropped: lists.dropped,
        }
    }

    /// The lifetime of the object a never-reassigned local is declared with, held also by the
    /// never-reassigned `aliases`: it lasts until the last statement that mentions any of them.
    /// An alias is declared inside the statement list of the local it copies, so its mentions
    /// end within the statements measured here.
    pub fn declared_through(&self, binding: BindingId, aliases: &[BindingId]) -> Option<Interval> {
        let (function, statements, position) = *self.declared.get(&binding)?;
        if self.index.written_after_declaration(binding) {
            return None;
        }
        let declaration = self.index.stmt_span(statements[position].id);
        let last = statements[position..]
            .iter()
            .rposition(|stmt| {
                let span = self.index.stmt_span(stmt.id);
                self.index.mentioned_in(binding, span)
                    || aliases
                        .iter()
                        .any(|alias| self.index.mentioned_in(*alias, span))
            })
            .unwrap_or(0);
        let span = self
            .index
            .stmts_span(&statements[position..=position + last]);
        Some(self.interval(function, declaration, span))
    }

    /// The lifetime of the object a project call builds and the statement drops.
    pub fn dropped(&self, stmt: StmtId) -> Option<Interval> {
        let (function, stmt) = *self.dropped.get(&stmt)?;
        let span = self.index.stmt_span(stmt.id);
        Some(self.interval(function, span, span))
    }

    fn interval(&self, function: FunctionId, declaration: Span, span: Span) -> Interval {
        let mut roots: Vec<FunctionId> = self.index.callees_in(span).collect();
        // `new` of a constructor is a call too, which the span index keeps apart.
        roots.extend(
            self.index
                .calls(function)
                .iter()
                .filter(|call| {
                    call.kind == CallKind::New && span.encloses(self.index.expr_span(call.expr))
                })
                .map(|call| call.callee),
        );
        Interval {
            function,
            declaration,
            span,
            during: self.call_graph.reachable_from(roots),
        }
    }
}
