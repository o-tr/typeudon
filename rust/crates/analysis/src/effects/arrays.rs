//! Array effects before private-receiver filtering. A local pop can invalidate a bound
//! inside its function even when the caller-visible write footprint omits it.
use super::{Action, action, named_change};
use crate::hir::{
    flow,
    visit::{self, Visit},
    *,
};
use crate::host_effects::{Length, Reach, ResultKind, host_effect};
use typeudon_hir::{HashMap, HashSet};

#[derive(Clone, Copy)]
pub(crate) enum ArrayEffect {
    None,
    Unstable,
    Enter(FunctionId),
    Receiver(ExprId),
    // An insertion moves positions, so the scope fails the length query, but
    // no allocation loses length and an indexed store keeps its bound.
    Insert,
    // The engine cannot resize a program allocation, but a bound across this
    // operation (including during a store) is not certified.
    Unknown,
    // Opaque transport may also hide arrays inside objects.
    LocalOwner,
    External,
}

impl ArrayEffect {
    pub(crate) fn of(expr: &Expr) -> Self {
        match action(expr) {
            Action::Enter(id, _) => Self::Enter(id),
            Action::NativeRead(_) => Self::Unstable,
            Action::Write(Place::Field { target, receiver }) => match target {
                FieldTarget::ArrayLength => receiver
                    .as_ref()
                    .map_or(Self::External, |r| Self::Receiver(r.id)),
                FieldTarget::Native(_) => Self::Unknown,
                FieldTarget::Builtin(BuiltinMember::ErrorField(..)) => Self::None,
                FieldTarget::Builtin(_) => Self::External,
                FieldTarget::MapSize(_)
                | FieldTarget::Behavior(_)
                | FieldTarget::Object { .. }
                | FieldTarget::ObjectPresence { .. }
                | FieldTarget::StringLength => Self::None,
            },
            Action::Host(host) => {
                let effect = host_effect(host);
                match effect.reach {
                    // Keep the call as a barrier inside each scope. An opaque
                    // descriptor never gives its holder a resizable array.
                    Reach::Program if effect.transport_only => Self::Unknown,
                    Reach::Program if effect.local_owner_reference => Self::LocalOwner,
                    Reach::Program => Self::External,
                    Reach::Engine => Self::Unknown,
                    Reach::Query => Self::Unstable,
                    Reach::Contained => {
                        let array = named_change(expr).map(|change| change.array);
                        // A list changes its native backing, not a program array.
                        if !effect.native_container {
                            match effect.length {
                                Length::RemovesOne | Length::Shrinks | Length::Changes => {
                                    return array.map_or(Self::External, |r| Self::Receiver(r.id));
                                }
                                Length::Inserts => {
                                    return array.map_or(Self::External, |_| Self::Insert);
                                }
                                Length::Same | Length::Appends => {}
                            }
                        }
                        // A receiver result such as reverse rewrites elements without shortening.
                        if effect.result == ResultKind::Receiver {
                            array.map_or(Self::External, |_| Self::Unstable)
                        } else {
                            Self::None
                        }
                    }
                }
            }
            // Ready fields may run implicit initializers.
            Action::Construct(NewTarget::Native(_) | NewTarget::Ready(_)) => Self::Unknown,
            Action::Construct(_)
            | Action::Nothing
            | Action::Wait
            | Action::Register
            | Action::ReplaceCaught(_)
            | Action::Write(Place::Local(_) | Place::Module(_) | Place::Index { .. }) => Self::None,
        }
    }

    pub(crate) fn direct(self) -> Impact {
        match self {
            Self::None | Self::Enter(_) => Impact::Stable,
            Self::Unstable => Impact::Unstable,
            Self::Insert
            | Self::Receiver(_)
            | Self::Unknown
            | Self::LocalOwner
            | Self::External => Impact::MayShrink,
        }
    }
}

/// An upper bound on the total number of ordinary array elements removed by
/// one evaluation. Counting every possible removal, even on disjoint arrays,
/// is conservative for the captured receiver and needs no new alias walk.
pub(crate) struct RemovalLimits<'p> {
    program: &'p Program,
    functions: HashMap<FunctionId, Option<u32>>,
    indirect: std::cell::OnceCell<HashSet<FunctionId>>,
}

impl<'p> RemovalLimits<'p> {
    pub(crate) fn new(program: &'p Program) -> Self {
        Self {
            program,
            functions: HashMap::default(),
            indirect: std::cell::OnceCell::new(),
        }
    }

    pub(crate) fn expression(&mut self, expr: &Expr) -> Option<u32> {
        let mut walk = RemovalWalk {
            limits: self,
            count: Some(0),
        };
        walk.expr(expr);
        walk.count
    }

    fn function(&mut self, id: FunctionId) -> Option<u32> {
        if self
            .indirect
            .get_or_init(|| typeudon_hir::call_graph::indirect_view_functions(self.program))
            .contains(&id)
        {
            return None;
        }
        if let Some(bound) = self.functions.get(&id) {
            return *bound;
        }
        // A cycle may run the same removal more than once. No finite bound is
        // inferred from its syntactic call count.
        self.functions.insert(id, None);
        let program = self.program;
        let function = program.functions.get(&id)?;
        let mut walk = RemovalWalk {
            limits: self,
            count: Some(0),
        };
        visit::function(&mut walk, function);
        let bound = walk.count;
        self.functions.insert(id, bound);
        bound
    }
}

struct RemovalWalk<'a, 'p> {
    limits: &'a mut RemovalLimits<'p>,
    count: Option<u32>,
}

impl Visit for RemovalWalk<'_, '_> {
    fn stmt(&mut self, statement: &Stmt) {
        if self.count.is_none() {
            return;
        }
        let repeats = match &statement.kind {
            StmtKind::While { .. }
            | StmtKind::DoWhile { .. }
            | StmtKind::For { .. }
            | StmtKind::ForOf { .. } => true,
            StmtKind::Block(_)
            | StmtKind::Declare(_)
            | StmtKind::Eval(_)
            | StmtKind::Empty
            | StmtKind::If { .. }
            | StmtKind::Switch { .. }
            | StmtKind::Break
            | StmtKind::Continue
            | StmtKind::Return(_)
            | StmtKind::Try { .. }
            | StmtKind::Throw(_) => false,
        };
        if repeats {
            let before = self.count.replace(0);
            visit::walk_stmt(self, statement);
            // A loop without a removal can run any number of times.
            self.count = if self.count == Some(0) { before } else { None };
        } else {
            visit::walk_stmt(self, statement);
        }
    }

    fn expr(&mut self, expr: &Expr) {
        let Some(count) = self.count else { return };
        let removed = match action(expr) {
            Action::Wait | Action::Register => None,
            Action::Host(host) if host_effect(host).runs_project_code => None,
            _ => match ArrayEffect::of(expr) {
                ArrayEffect::Enter(id) => self.limits.function(id),
                ArrayEffect::Receiver(_) => match action(expr) {
                    Action::Host(host) if host_effect(host).length == Length::RemovesOne => Some(1),
                    _ => None,
                },
                ArrayEffect::Unknown | ArrayEffect::LocalOwner | ArrayEffect::External => None,
                ArrayEffect::None | ArrayEffect::Unstable | ArrayEffect::Insert => Some(0),
            },
        };
        self.count = removed.and_then(|removed| count.checked_add(removed));
        if self.count.is_some() {
            visit::walk_expr(self, expr);
        }
    }
}

/// A native read breaks stability but not a length bound. The converse never holds.
#[derive(Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Impact {
    #[default]
    Stable,
    Unstable,
    MayShrink,
}

#[derive(Clone, Default)]
pub(crate) struct ArrayEffects(HashMap<FunctionId, Impact>);

impl ArrayEffects {
    pub(crate) fn solve(
        index: &flow::Index<'_>,
        mut direct: impl FnMut(&Function) -> Impact,
    ) -> Self {
        let functions = &index.program().functions;
        let mut components = vec![Impact::Stable; functions.len()];
        // Every member of a cycle reaches all its peers. Join their direct effects
        // and outgoing edges before any caller outside the component sees it.
        for id in index.callee_first() {
            let mut impact = direct(&functions[&id]);
            for &callee in index.callees(id) {
                impact = impact.max(components[index.component(callee)]);
            }
            let group = &mut components[index.component(id)];
            *group = (*group).max(impact);
        }
        Self(
            functions
                .keys()
                .map(|&id| (id, components[index.component(id)]))
                .collect(),
        )
    }

    pub(crate) fn stable(&self, id: FunctionId) -> bool {
        self.0.get(&id) == Some(&Impact::Stable)
    }

    pub(crate) fn shrink_free(&self, id: FunctionId) -> bool {
        self.0
            .get(&id)
            .is_some_and(|&impact| impact != Impact::MayShrink)
    }

    pub(crate) fn statement_shrink_free(&self, statement: &Stmt) -> bool {
        struct Check<'a> {
            effects: &'a ArrayEffects,
            safe: bool,
        }
        impl Visit for Check<'_> {
            fn expr(&mut self, expr: &Expr) {
                self.safe &= match ArrayEffect::of(expr) {
                    ArrayEffect::Enter(id) => self.effects.shrink_free(id),
                    effect => effect.direct() != Impact::MayShrink,
                };
                if self.safe {
                    visit::walk_expr(self, expr);
                }
            }
        }
        let mut check = Check {
            effects: self,
            safe: true,
        };
        check.stmt(statement);
        check.safe
    }
}
