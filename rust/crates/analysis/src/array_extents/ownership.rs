use super::*;

pub(super) struct Owned {
    pub function: FunctionId,
    pub initializer: ExprId,
    pub baseline: u32,
    pub reads: Vec<ExprId>,
    pub returns: Vec<ExprId>,
    pub factory: bool,
}

pub(super) fn collect(
    program: &Program,
    factories: &HashMap<FunctionId, u32>,
    present: &HashSet<ExprId>,
    list_reads: &mut HashMap<ExprId, u32>,
) -> HashMap<BindingId, Owned> {
    let mut owned = HashMap::default();
    for function in program.functions.values() {
        let mut baselines = HashMap::default();
        let mut lists = HashMap::default();
        for statement in &function.body.statements {
            let StmtKind::Declare(declarations) = &statement.kind else {
                continue;
            };
            for declaration in declarations {
                if declaration.binding.mutable {
                    continue;
                }
                let array = matches!(
                    declaration.binding.declared.payload,
                    Some(PayloadKind::Array(_))
                );
                let baseline =
                    if array && crate::private_arrays::list_initializer(&declaration.initializer) {
                        // Ownership is independent of which positions start present.
                        0
                    } else {
                        match &declaration.initializer.kind {
                            ExprKind::New { target, arguments } => {
                                if let Some(size) = list_length(target, arguments) {
                                    lists.insert(declaration.binding.id, size);
                                }
                                continue;
                            }
                            ExprKind::Call {
                                target: CallTarget::Project { function, .. },
                                ..
                            } if array => {
                                let Some(prefix) = factories.get(function) else {
                                    continue;
                                };
                                *prefix
                            }
                            _ => continue,
                        }
                    };
                baselines.insert(
                    declaration.binding.id,
                    (baseline, declaration.initializer.id),
                );
            }
        }
        if baselines.is_empty() && lists.is_empty() {
            continue;
        }
        // One traversal serves every candidate: each candidate's state only changes on events
        // that name it, and those arrive in the same order as in a traversal of its own.
        let mut uses = Uses {
            states: baselines
                .keys()
                .chain(lists.keys())
                .map(|binding| (*binding, State::default()))
                .collect(),
            returns: 0,
            present,
        };
        for statement in &function.body.statements {
            uses.stmt(statement);
        }
        let terminal =
            function
                .body
                .statements
                .last()
                .and_then(|statement| match &statement.kind {
                    StmtKind::Return(Some(value)) => match value.kind {
                        ExprKind::Local(id) => Some(id),
                        _ => None,
                    },
                    _ => None,
                });
        for (binding, state) in uses.states {
            if state.invalid {
                continue;
            }
            if let Some(&size) = lists.get(&binding) {
                if state.returns.is_empty() && !state.shrinks {
                    list_reads.extend(state.reads.into_iter().map(|id| (id, size)));
                }
                continue;
            }
            let other_return = uses.returns > state.returns.len();
            owned.insert(
                binding,
                Owned {
                    function: function.id,
                    initializer: baselines[&binding].1,
                    baseline: if state.shrinks {
                        0
                    } else {
                        baselines[&binding].0
                    },
                    reads: state.reads,
                    returns: state.returns,
                    factory: terminal == Some(binding) && !other_return && !state.shrinks,
                },
            );
        }
    }
    owned
}

#[derive(Default)]
struct State {
    active: bool,
    invalid: bool,
    shrinks: bool,
    reads: Vec<ExprId>,
    returns: Vec<ExprId>,
}
struct Uses<'a> {
    present: &'a HashSet<ExprId>,
    states: HashMap<BindingId, State>,
    /// Every return statement, of any candidate or none.
    returns: usize,
}
impl Uses<'_> {
    fn own(&self, expr: &Expr) -> Option<BindingId> {
        match expr.kind {
            ExprKind::Local(binding) if self.states.contains_key(&binding) => Some(binding),
            _ => None,
        }
    }
    fn read(&mut self, binding: BindingId, expr: &Expr) {
        let state = self.states.get_mut(&binding).unwrap();
        state.invalid |= !state.active;
        state.reads.push(expr.id);
    }
}
impl Visit for Uses<'_> {
    fn stmt(&mut self, statement: &Stmt) {
        match &statement.kind {
            StmtKind::Declare(declarations) => {
                for declaration in declarations {
                    self.expr(&declaration.initializer);
                    if let Some(state) = self.states.get_mut(&declaration.binding.id) {
                        state.invalid |= state.active;
                        state.active = true;
                    }
                }
            }
            StmtKind::Return(Some(value)) if self.own(value).is_some() => {
                let binding = self.own(value).unwrap();
                self.returns += 1;
                self.read(binding, value);
                self.states
                    .get_mut(&binding)
                    .unwrap()
                    .returns
                    .push(value.id);
            }
            StmtKind::Return(_) => {
                self.returns += 1;
                visit::walk_stmt(self, statement);
            }
            _ => visit::walk_stmt(self, statement),
        }
    }
    fn expr(&mut self, expression: &Expr) {
        match &expression.kind {
            ExprKind::Call {
                target: CallTarget::Host(host @ HostCall::List(_)),
                receiver: Some(list),
                arguments,
            } if self.own(list).is_some()
                && crate::fault_contracts::isolated_list_result(*host, arguments.len())
                    .is_some() =>
            {
                self.read(self.own(list).unwrap(), list);
                for argument in arguments {
                    self.expr(argument);
                }
            }
            ExprKind::Call {
                target: CallTarget::Host(HostCall::ArrayShift | HostCall::ArrayPop),
                receiver: Some(array),
                arguments,
            } if self.own(array).is_some() && arguments.is_empty() => {
                let binding = self.own(array).unwrap();
                self.read(binding, array);
                self.states.get_mut(&binding).unwrap().shrinks = true;
            }
            ExprKind::Index(typeudon_hir::IndexRead { array, index, .. })
                if self.own(array).is_some() =>
            {
                self.read(self.own(array).unwrap(), array);
                self.expr(index);
            }
            ExprKind::Get {
                target: FieldTarget::ArrayLength,
                receiver: Some(array),
            } if self.own(array).is_some() => self.read(self.own(array).unwrap(), array),
            ExprKind::Assign {
                operator: AssignmentOperator::Assign,
                target: Place::Index { array, index },
                value,
            } if self.own(array).is_some() && self.present.contains(&value.id) => {
                self.read(self.own(array).unwrap(), array);
                self.expr(index);
                self.expr(value);
            }
            ExprKind::Local(binding) => {
                if let Some(state) = self.states.get_mut(binding) {
                    state.invalid = true;
                }
            }
            _ => visit::walk_expr(self, expression),
        }
    }
    fn place(&mut self, place: &Place) {
        if let Place::Local(binding) = place
            && let Some(state) = self.states.get_mut(binding)
        {
            state.invalid = true;
        }
        visit::walk_place(self, place);
    }
}
