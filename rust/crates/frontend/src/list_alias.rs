//! Which lists a `UdonList` callback may resize. Why not the source text of the callback: a call the
//! lowering writes (an accessor, a conversion) and a list reached through a field or a parameter
//! are visible only in the lowered program. Which lists a value may be is the escape analysis's
//! question; this module only says which operations of a loop (and of the functions it reaches)
//! change a list's length.
use crate::hir as h;
use crate::hir::visit::{self, Visit};
use anyhow::Result;
use typeudon_analysis::effects::{
    Action, action, may_raise_event, resizes_list, runs_no_project_code,
};
use typeudon_analysis::escape::{self, Escape};
use typeudon_hir::{HashMap, HashSet};

/// What a statement and the functions it may call do to the list `list` walks.
struct Effects<'a> {
    program: &'a h::Program,
    escape: &'a Escape,
    list: h::BindingId,
    function: h::FunctionId,
    /// A resized receiver that may be the walked list.
    resizes_it: bool,
    /// Something here may raise an event.
    reentered: bool,
    /// Something this module does not see into runs (a helper the backend writes, another event):
    /// it may resize any list.
    unknown: bool,
    callees: Vec<h::FunctionId>,
}

impl Effects<'_> {
    fn call(&mut self, function: h::FunctionId) {
        if self.program.functions.contains_key(&function) {
            self.callees.push(function);
        } else {
            self.unknown = true;
        }
    }
}

impl Effects<'_> {
    /// The engine can raise an event of this program from inside one of its calls, as
    /// `SetActive(false)` runs `OnDisable` before it returns. Why every event but the set-up
    /// ones: no catalog says which one a call raises.
    fn reenter(&mut self) {
        self.reentered = true;
    }

    fn events(&self) -> impl Iterator<Item = h::FunctionId> + '_ {
        self.program
            .entries
            .iter()
            .filter(
                |entry| !matches!(entry.label, h::EntryLabel::Event(event) if event.runs_once()),
            )
            .map(|entry| entry.method)
    }

    /// Adds what the functions reachable from the pending calls do.
    fn follow(&mut self, seen: &mut HashSet<h::FunctionId>) {
        while let Some(callee) = self.callees.pop() {
            if !seen.insert(callee) {
                continue;
            }
            self.function = callee;
            visit::function(self, &self.program.functions[&callee]);
        }
    }

    fn host(&mut self, expr: &h::Expr, call: &h::HostCall) {
        if resizes_list(call) {
            if let h::ExprKind::Call {
                receiver: Some(receiver),
                ..
            } = &expr.kind
            {
                self.resizes_it |=
                    self.escape
                        .may_alias_binding(self.list, self.function, receiver);
            }
        } else if !runs_no_project_code(call) {
            match call {
                h::HostCall::Native(member) => {
                    if may_raise_event(*member) {
                        self.reenter();
                    }
                }
                // The loop these scaffold is one the program wrote, whose body is walked itself.
                h::HostCall::MapToArray(..) | h::HostCall::MapLoop(..) => {}
                _ => self.unknown = true,
            }
        }
    }
}

impl Visit for Effects<'_> {
    fn expr(&mut self, expr: &h::Expr) {
        match action(expr) {
            Action::Wait | Action::Register => self.unknown = true,
            Action::Enter(function, _) => self.call(function),
            Action::Host(call) => self.host(expr, call),
            Action::Write(h::Place::Field {
                target: h::FieldTarget::Native(h::NativeMember::External(_)),
                ..
            }) => self.reenter(),
            Action::Construct(h::NewTarget::Native(h::NativeConstructor::External(member)))
                if may_raise_event(h::NativeMember::External(member)) =>
            {
                self.reenter()
            }
            // The engine runs no code of the program to read a member.
            Action::NativeRead(_)
            | Action::Write(_)
            | Action::Construct(_)
            | Action::ReplaceCaught(_)
            | Action::Nothing => {}
        }
        visit::walk_expr(self, expr);
    }
}

/// The functions whose parameters hold what code outside the program passes: a view helper may be
/// called with arguments the call graph does not show.
fn view_functions(program: &h::Program) -> HashSet<h::FunctionId> {
    let mut functions = HashSet::default();
    for view in program.objects.views.values() {
        for member in view.members.values() {
            match member {
                h::ViewMember::Field { get, set, .. } => {
                    functions.insert(*get);
                    functions.extend(*set);
                }
                h::ViewMember::Method {
                    function, present, ..
                } => {
                    functions.insert(*function);
                    functions.extend(*present);
                }
            }
        }
        for targets in view.implementations.values() {
            for target in targets.values() {
                match target {
                    h::ViewTarget::Field(_)
                    | h::ViewTarget::FieldCall(_)
                    | h::ViewTarget::Absent => {}
                    h::ViewTarget::Method(function)
                    | h::ViewTarget::Getter(function)
                    | h::ViewTarget::Setter(function) => {
                        functions.insert(*function);
                    }
                    h::ViewTarget::Accessors { getter, setter } => {
                        functions.extend([*getter, *setter]);
                    }
                }
            }
        }
    }
    functions
}

struct Check<'a> {
    program: &'a h::Program,
    escape: &'a Escape,
    function: h::FunctionId,
    loops: &'a HashMap<h::StmtId, h::BindingId>,
    refused: bool,
}

impl Check<'_> {
    /// Whether `body`, run in `function`, or a function it calls, may resize a list that `list`
    /// may be.
    fn resizes(&self, function: h::FunctionId, list: h::BindingId, body: &h::Stmt) -> bool {
        let mut effects = Effects {
            program: self.program,
            escape: self.escape,
            list,
            function,
            resizes_it: false,
            reentered: false,
            unknown: false,
            callees: Vec::new(),
        };
        effects.stmt(body);
        let mut seen: HashSet<h::FunctionId> = HashSet::default();
        effects.follow(&mut seen);
        if effects.reentered {
            // Why `unknown` is kept: an event suspends or starts a Promise for a later turn,
            // and what it runs inside this one is read here.
            let unknown = effects.unknown;
            let events: Vec<_> = effects.events().collect();
            effects.callees.extend(events);
            effects.follow(&mut seen);
            effects.unknown = unknown;
        }
        effects.resizes_it || (effects.unknown && self.escape.binding_names_anything(list))
    }
}

impl Visit for Check<'_> {
    fn stmt(&mut self, stmt: &h::Stmt) {
        if let Some(list) = self.loops.get(&stmt.id) {
            self.refused |= self.resizes(self.function, *list, stmt);
        }
        visit::walk_stmt(self, stmt);
    }
}

/// Refuses a `UdonList` callback loop whose body may resize the list it walks. `loops` names, for
/// each loop the callback lowering wrote, the binding that holds the walked list.
pub(crate) fn refuse_resizing_callbacks(
    program: &h::Program,
    loops: &[(h::StmtId, h::BindingId)],
) -> Result<()> {
    if loops.is_empty() {
        return Ok(());
    }
    let reachable: HashSet<h::FunctionId> = program.functions.keys().copied().collect();
    let shapes: HashSet<h::ShapeId> = program.objects.shapes.keys().copied().collect();
    let external = view_functions(program);
    let escape = Escape::analyze(
        program,
        &escape::Config {
            reachable: &reachable,
            shapes: &shapes,
            external: &external,
            unknown_inputs: None,
            handed: &HashSet::default(),
            aliasing: true,
            array_members: escape::ArrayMembers::Share,
            private_statics: false,
        },
    );
    let loops: HashMap<h::StmtId, h::BindingId> = loops.iter().copied().collect();
    let mut check = Check {
        program,
        escape: &escape,
        function: h::FunctionId(0),
        loops: &loops,
        refused: false,
    };
    for function in program.functions.values() {
        check.function = function.id;
        visit::function(&mut check, function);
    }
    typeudon_hir::ensure_supported!(
        !check.refused,
        "a UdonList callback must not change the length of the list it walks"
    );
    Ok(())
}
