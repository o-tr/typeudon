//! Whether a local is still named after a call.
//!
//! The question "can the caller reach this object again" splits in two: which names the object has
//! (`escape`), and whether the one name a call takes it from is used afterwards (this module). A
//! mention counts as afterwards when it follows the call on a compatible execution path, or when
//! the call sits in a loop that the local's declaration is outside of, since the next iteration can
//! pass the same value again, even through the opposite arm. A promise handler that captures the
//! local runs at a time the call does not order, so a captured local is never dead. Of a binding no statement of the function declares (a
//! parameter, a module binding, a caller's local), who else uses it is not known, so it is not dead.
//! Only an owned parameter on every entrance can be treated like a declared local.
//! A local of another function is dead too once that function has no frame left that could run
//! again (`dead_in_returned_frames`).
//!
//! Mentions inside the call itself (another argument naming the same local) are not afterwards;
//! whether that second use matters is the caller's question about the arguments.
use crate::hir::{
    actions::{assigned_local, plain_local_replacement},
    call_graph::CallScopes,
    flow::{self, EntryAction, EntryBody, observations_after_replacement},
    visit::{self, Visit},
    *,
};

/// `function` declares `binding` and none of its code can name it once `call` has started, except
/// through the call's own arguments.
/// `received` are the parameters that every entrance hands over, which count as declared here.
pub(crate) fn dead_after_call(
    function: &Function,
    call: ExprId,
    binding: BindingId,
    received: &HashSet<BindingId>,
) -> bool {
    let walk = Walk::of(function, call, binding);
    let Some((start, end)) = walk.span else {
        return false;
    };
    if walk.captured || (!walk.own && !received.contains(&binding)) {
        return false;
    }
    // An operand evaluated before the call can still be used after it: `a[0] = f(a)`.
    !walk
        .mentions
        .iter()
        .any(|&mention| walk.after_or_enclosing(mention, start, end))
        && !walk.can_repeat_old_mention(start, end)
}

/// Whether `binding` is a local of `function` alone, declared by it or among its `received`
/// parameters, that no promise handler captures.
pub(crate) fn frame_local(
    function: &Function,
    binding: BindingId,
    received: &HashSet<BindingId>,
) -> bool {
    // A walk for a call that no expression is, which finds the names alone.
    let walk = Walk::of(function, ExprId(u32::MAX), binding);
    !walk.captured && (walk.own || received.contains(&binding))
}

/// The actual supplied value of an unchanged required parameter of this body.
/// A defaulted or rebound formal is not its caller's operand.
pub(crate) fn unchanged_parameter_input(
    index: &flow::Index<'_>,
    function: FunctionId,
    value: &Expr,
) -> Option<usize> {
    let binding = value.direct_local()?;
    let body = index.program().functions.get(&function)?;
    body.parameters.iter().position(|p| {
        p.binding == binding
            && matches!(p.initialization, ParameterInit::Required)
            && index.mentions(binding).writes.is_empty()
    })
}

/// A historical name of the transferred tree may remain a binding in
/// the caller, but only if every path to this transfer and every relevant
/// observation reaches a whole-binding replacement by a proved disjoint
/// value. The common entry-value walk owns joins, evaluation order and
/// abrupt paths; the same last-use walk supplies the actual observations.
pub(crate) fn dead_after_disjoint_replacement(
    index: &flow::Index<'_>,
    function: &Function,
    call: ExprId,
    binding: BindingId,
    disjoint: impl Fn(&Expr) -> bool,
) -> bool {
    let walk = Walk::of_body(function, call, binding);
    let Some(replacements) = &walk.replacements else {
        return false;
    };
    let Some((start, end)) = walk.span else {
        return false;
    };
    let Some(unit) = index.function_unit(function.id) else {
        return false;
    };
    let mentions = index.mentions(binding);
    if !walk.own
        || walk.captured
        || function.is_async
        || mentions.reads.iter().any(|read| {
            read.unit != unit
                || !replacements
                    .reads
                    .iter()
                    .any(|&(_, expr)| expr == read.expr)
        })
        || mentions.writes.iter().any(|write| {
            write.unit != unit
                || match write.site {
                    flow::Site::Expr(expr) => !replacements.writes.contains(&expr),
                    flow::Site::Stmt(stmt) => replacements.declaration != Some(stmt),
                    flow::Site::Binding(_) => true,
                }
        })
        || mentions
            .writes
            .iter()
            .filter(|write| matches!(write.kind, flow::WriteKind::Initialiser))
            .count()
            != 1
        || mentions.writes.iter().any(|write| {
            !matches!(
                write.kind,
                flow::WriteKind::Initialiser | flow::WriteKind::Assign(AssignmentOperator::Assign)
            )
        })
        || walk
            .loops
            .iter()
            .any(|&(from, to)| (from..to).contains(&walk.declared) || from <= start && end <= to)
    {
        return false;
    }
    let observations: HashSet<_> = replacements
        .reads
        .iter()
        .filter_map(|&(position, expr)| {
            walk.after_or_enclosing(position, start, end)
                .then_some(expr)
        })
        .collect();
    observations_after_replacement(EntryBody::Statements(&function.body.statements), &|expr| {
        if expr.id == call || observations.contains(&expr.id) {
            EntryAction::Observe
        } else if assigned_local(expr) == Some(binding) {
            match plain_local_replacement(expr, binding) {
                Some(value) if disjoint(value) => EntryAction::Replace(value),
                _ => EntryAction::Reject,
            }
        } else {
            EntryAction::Ignore
        }
    })
}

/// Whether `binding` is a local only of functions that have returned whenever a call of `caller`
/// runs: every function that names it declares it, so no closure holds it, none is `async`, no
/// promise handler captures it, and none of them can reach `caller` through its calls.
pub fn dead_in_returned_frames(
    program: &Program,
    scopes: &CallScopes,
    caller: FunctionId,
    binding: BindingId,
) -> bool {
    let mut declared = false;
    program.functions.iter().all(|(&id, function)| {
        // A walk for a call that no expression is, which finds the names alone.
        let walk = Walk::of(function, ExprId(u32::MAX), binding);
        if walk.mentions.is_empty() && !walk.own {
            return true;
        }
        declared = true;
        walk.own
            && !walk.captured
            && !function.is_async
            && id != caller
            && scopes
                .closed_call(id)
                .is_some_and(|reached| !reached.contains(&caller))
    }) && declared
}

#[derive(Default)]
struct ReplacementMentions {
    reads: Vec<(usize, ExprId)>,
    writes: HashSet<ExprId>,
    declaration: Option<StmtId>,
}

struct Walk {
    binding: BindingId,
    call: ExprId,
    position: usize,
    mentions: Vec<usize>,
    /// Only the additional replacement query needs exact body-local sites.
    replacements: Option<ReplacementMentions>,
    /// The positions the call starts and ends at.
    span: Option<(usize, usize)>,
    loops: Vec<(usize, usize)>,
    /// The opposite arms of actual choices enclosing the call. They cannot execute on the same
    /// trip through the choice; the repeated-loop check still sees all their mentions.
    opposite: Vec<(usize, usize)>,
    /// Where the declaration ends; 0 for one of a `for` head.
    declared: usize,
    /// Whether a statement of the function declares the binding.
    own: bool,
    captured: bool,
    /// Where each statement being walked started.
    statements: Vec<usize>,
    /// Where the statement that holds the call started.
    enclosing: usize,
}
impl Walk {
    fn new(call: ExprId, binding: BindingId) -> Self {
        Self {
            binding,
            call,
            position: 0,
            mentions: Vec::new(),
            replacements: None,
            span: None,
            loops: Vec::new(),
            opposite: Vec::new(),
            declared: 0,
            own: false,
            captured: false,
            statements: Vec::new(),
            enclosing: 0,
        }
    }
    fn of(function: &Function, call: ExprId, binding: BindingId) -> Self {
        let mut walk = Self::new(call, binding);
        visit::function(&mut walk, function);
        walk
    }
    fn of_body(function: &Function, call: ExprId, binding: BindingId) -> Self {
        let mut walk = Self::new(call, binding);
        walk.replacements = Some(ReplacementMentions::default());
        for stmt in &function.body.statements {
            walk.stmt(stmt);
        }
        walk
    }
    fn mention(&mut self) {
        self.mentions.push(self.position);
        self.position += 1;
    }
    fn after_or_enclosing(&self, mention: usize, start: usize, end: usize) -> bool {
        (mention >= end || (self.enclosing..start).contains(&mention))
            && !self
                .opposite
                .iter()
                .any(|&(from, to)| (from..to).contains(&mention))
    }
    fn can_repeat_old_mention(&self, start: usize, end: usize) -> bool {
        self.loops.iter().any(|(from, to)| {
            *from <= start
                && end <= *to
                && self.declared < *from
                && self
                    .mentions
                    .iter()
                    .any(|mention| (*from..*to).contains(mention))
        })
    }
    /// Visit both alternatives in the existing traversal order, retaining only the intervals that
    /// are opposite the asked call. The test runs before this pair and is not an alternative.
    fn alternatives(&mut self, yes: impl FnOnce(&mut Self), no: impl FnOnce(&mut Self)) {
        let before = self.span.is_some();
        let yes_start = self.position;
        yes(self);
        let yes_end = self.position;
        let in_yes = !before && self.span.is_some();
        no(self);
        if in_yes {
            if yes_end < self.position {
                self.opposite.push((yes_end, self.position));
            }
        } else if !before && self.span.is_some() && yes_start < yes_end {
            self.opposite.push((yes_start, yes_end));
        }
    }

    fn looped(&mut self, stmt: &Stmt) {
        let from = self.position;
        visit::walk_stmt(self, stmt);
        self.loops.push((from, self.position));
    }
}
impl Walk {
    fn statement(&mut self, stmt: &Stmt) {
        match &stmt.kind {
            StmtKind::If { test, yes, no } => {
                self.expr(test);
                self.alternatives(
                    |walk| walk.stmt(yes),
                    |walk| {
                        if let Some(no) = no {
                            walk.stmt(no);
                        }
                    },
                );
            }
            StmtKind::While { .. } | StmtKind::DoWhile { .. } => self.looped(stmt),
            // The cases run after every test, whatever order they are written in.
            StmtKind::Switch { .. } => self.looped(stmt),
            StmtKind::For { init, .. } => {
                if let Some(ForInit::Declarations(declarations)) = init
                    && declarations
                        .iter()
                        .any(|declaration| declaration.binding.id == self.binding)
                {
                    // Each iteration's copy is the same object: the test and the update name
                    // it again after the body.
                    self.declared = 0;
                    self.own = true;
                }
                self.looped(stmt);
            }
            StmtKind::ForOf { binding, .. } => {
                if binding.id == self.binding {
                    self.declared = self.position;
                    self.own = true;
                }
                self.looped(stmt);
            }
            StmtKind::Declare(declarations) => {
                visit::walk_stmt(self, stmt);
                if declarations
                    .iter()
                    .any(|declaration| declaration.binding.id == self.binding)
                {
                    self.declared = self.position;
                    self.own = true;
                    if let Some(replacements) = &mut self.replacements {
                        replacements.declaration = Some(stmt.id);
                    }
                }
            }
            _ => visit::walk_stmt(self, stmt),
        }
    }
}
impl Visit for Walk {
    fn stmt(&mut self, stmt: &Stmt) {
        // A statement is a position of its own, so a declaration and a loop that follows it
        // never share one.
        self.position += 1;
        self.statements.push(self.position);
        self.statement(stmt);
        self.statements.pop();
    }

    fn expr(&mut self, expr: &Expr) {
        if let Some(replacements) = &mut self.replacements
            && assigned_local(expr) == Some(self.binding)
        {
            replacements.writes.insert(expr.id);
        }
        match &expr.kind {
            ExprKind::Local(id) if *id == self.binding => {
                if let Some(replacements) = &mut self.replacements {
                    replacements.reads.push((self.position, expr.id));
                }
                self.mention();
            }
            ExprKind::Conditional { test, yes, no } => {
                self.expr(test);
                self.alternatives(|walk| walk.expr(yes), |walk| walk.expr(no));
            }
            ExprKind::PromiseThen {
                fulfilled,
                rejected,
                ..
            } => {
                self.captured |= [fulfilled, rejected]
                    .into_iter()
                    .flatten()
                    .any(|handler| handler.captures.contains(&self.binding));
                visit::walk_expr(self, expr);
            }
            _ if expr.id == self.call => {
                let start = self.position;
                self.enclosing = self.statements.last().copied().unwrap_or(0);
                visit::walk_expr(self, expr);
                self.span = Some((start, self.position));
            }
            _ => visit::walk_expr(self, expr),
        }
    }

    fn place(&mut self, place: &Place) {
        if matches!(place, Place::Local(id) if *id == self.binding) {
            self.mention();
        }
        visit::walk_place(self, place);
    }
}
