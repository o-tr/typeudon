use super::*;

struct Build<'a> {
    graph: Graph,
    owner: Option<FunctionId>,
    parent: Option<ExprId>,
    control: Option<Node>,
    constructors: &'a HashMap<ShapeId, FunctionId>,
    printer: Option<FunctionId>,
}
impl Build<'_> {
    fn local(&self, binding: BindingId) -> Node {
        Node::Local(self.owner, binding)
    }
    fn bind(&mut self, declarations: &[Declaration]) {
        for declaration in declarations {
            self.graph.edge(
                Node::Expr(declaration.initializer.id),
                self.local(declaration.binding.id),
            );
        }
    }
    fn constrain(&mut self, test: &Expr) {
        let control = Node::ControlExpr(test.id);
        self.graph.edge(Node::Expr(test.id), control);
        if let Some(previous) = self.control {
            self.graph.edge(previous, control);
        }
        if let Some(owner) = self.owner {
            self.graph.edge(control, Node::Result(owner));
        }
        self.control = Some(control);
    }
    fn merge_controls(&mut self, control: Node, branches: &[Option<Node>]) {
        for branch in branches.iter().flatten() {
            self.graph.edge(*branch, control);
        }
        self.control = Some(control);
    }
    fn call(&mut self, expr: &Expr, callee: FunctionId, arguments: &[Expr]) {
        self.graph.edge(Node::Result(callee), Node::Expr(expr.id));
        if let Some(control) = self.control {
            self.graph.edge(control, Node::Input(callee));
        }
        if let Some(owner) = self.owner {
            self.graph.edge(Node::Result(callee), Node::Result(owner));
        }
        for argument in arguments {
            self.graph
                .edge(Node::Expr(argument.id), Node::Input(callee));
        }
    }
    fn assigned(&mut self, expression: &Expr, place: &Place) {
        let target = match place {
            Place::Local(binding) => Some(self.local(*binding)),
            Place::Module(binding) => Some(Node::Module(*binding)),
            Place::Field {
                receiver: Some(receiver),
                ..
            } => match receiver.kind {
                ExprKind::Local(binding) => Some(self.local(binding)),
                ExprKind::Module(binding) => Some(Node::Module(binding)),
                _ => None,
            },
            Place::Index { array, .. } => match array.kind {
                ExprKind::Local(binding) => Some(self.local(binding)),
                ExprKind::Module(binding) => Some(Node::Module(binding)),
                _ => None,
            },
            _ => None,
        };
        if let Some(target) = target {
            self.graph.edge(target, Node::Expr(expression.id));
            self.graph.edge(Node::Expr(expression.id), target);
        }
    }
    fn branches(&mut self, test: &Expr, yes: &Stmt, no: Option<&Stmt>, id: StmtId) {
        self.expr(test);
        self.constrain(test);
        let incoming = self.control;
        self.stmt(yes);
        let yes = self.control;
        self.control = incoming;
        if let Some(no) = no {
            self.stmt(no);
        }
        self.merge_controls(Node::ControlStmt(id), &[yes, self.control]);
    }
}
impl Visit for Build<'_> {
    fn expr(&mut self, expr: &Expr) {
        if let Some(parent) = self.parent {
            self.graph.edge(Node::Expr(expr.id), Node::Expr(parent));
        }
        match &expr.kind {
            ExprKind::Local(binding) => self.graph.edge(self.local(*binding), Node::Expr(expr.id)),
            ExprKind::Module(binding) => {
                self.graph.edge(Node::Module(*binding), Node::Expr(expr.id))
            }
            ExprKind::Assign { target, .. } | ExprKind::Update { target, .. } => {
                self.assigned(expr, target)
            }
            _ => {}
        }
        if let Some((_, index)) = expr.index_operands() {
            self.graph.positions.push(Node::Expr(index.id));
        }
        let parent = self.parent.replace(expr.id);
        match &expr.kind {
            ExprKind::Logical { left, right, .. } => {
                self.expr(left);
                self.constrain(left);
                self.expr(right);
            }
            ExprKind::Conditional { test, yes, no } => {
                self.expr(test);
                self.constrain(test);
                let incoming = self.control;
                self.expr(yes);
                let yes = self.control;
                self.control = incoming;
                self.expr(no);
                // The expression's own value already depends on all branches.
                self.merge_controls(Node::ControlExpr(expr.id), &[yes, self.control]);
            }
            ExprKind::Array { items, .. } => {
                for item in items {
                    match item {
                        ArrayItem::Element(value) | ArrayItem::Spread(value) => self.expr(value),
                        ArrayItem::Guarded { test, value, .. } => {
                            self.expr(test);
                            self.constrain(test);
                            let skipped = self.control;
                            self.expr(value);
                            self.merge_controls(
                                Node::ControlGuarded(test.id),
                                &[skipped, self.control],
                            );
                        }
                    }
                }
            }
            ExprKind::Assign {
                target,
                operator,
                value,
            } if operator.to_logical_operator().is_some() => {
                self.place(target);
                let control = Node::ControlExpr(expr.id);
                if let Some(previous) = self.control {
                    self.graph.edge(previous, control);
                }
                if let Place::Local(binding) = target {
                    self.graph.edge(self.local(*binding), control);
                }
                if let Place::Module(binding) = target {
                    self.graph.edge(Node::Module(*binding), control);
                }
                self.control = Some(control);
                self.expr(value);
            }
            _ => visit::walk_expr(self, expr),
        }
        match &expr.kind {
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                arguments,
                ..
            }
            | ExprKind::New {
                target: NewTarget::Constructor { function, .. },
                arguments,
            } => self.call(expr, *function, arguments),
            ExprKind::NumberText { value, .. } => {
                if let Some(printer) = self.printer {
                    self.call(expr, printer, std::slice::from_ref(value));
                }
            }
            ExprKind::New {
                target: NewTarget::Ready(shape),
                arguments,
            } => {
                if let Some(function) = self.constructors.get(shape) {
                    self.call(expr, *function, arguments);
                }
            }
            ExprKind::Call {
                target: CallTarget::Host(_),
                receiver,
                arguments,
            } => {
                for operand in receiver.iter().map(|v| v.as_ref()).chain(arguments) {
                    if let ExprKind::Local(binding) = operand.kind {
                        self.graph.edge(Node::Expr(expr.id), self.local(binding));
                    }
                }
            }
            _ => {}
        }
        self.parent = parent;
    }
    fn place(&mut self, place: &Place) {
        if let Some((_, index)) = place.index_operands() {
            self.graph.positions.push(Node::Expr(index.id));
        }
        visit::walk_place(self, place);
    }
    fn stmt(&mut self, statement: &Stmt) {
        if let Some(test) = statement.loop_test() {
            self.graph.positions.push(Node::Expr(test.id));
        }
        match &statement.kind {
            StmtKind::Declare(declarations) => self.bind(declarations),
            StmtKind::Return(Some(value)) => {
                if let Some(owner) = self.owner {
                    self.graph.edge(Node::Expr(value.id), Node::Result(owner));
                }
            }
            _ => {}
        }
        match &statement.kind {
            StmtKind::If { test, yes, no } => self.branches(test, yes, no.as_deref(), statement.id),
            StmtKind::While { test, body } => {
                self.expr(test);
                self.constrain(test);
                self.stmt(body);
            }
            StmtKind::DoWhile { test, body } => {
                // The test controls all iterations after the first.
                self.constrain(test);
                self.stmt(body);
                self.expr(test);
            }
            StmtKind::For {
                init,
                test,
                update,
                body,
            } => {
                if let Some(init) = init {
                    match init {
                        ForInit::Declarations(declarations) => {
                            self.bind(declarations);
                            for declaration in declarations {
                                self.expr(&declaration.initializer);
                            }
                        }
                        ForInit::Expression(expression) => self.expr(expression),
                    }
                }
                if let Some(test) = test {
                    self.expr(test);
                    self.constrain(test);
                }
                self.stmt(body);
                if let Some(update) = update {
                    self.expr(update);
                }
            }
            StmtKind::ForOf {
                binding,
                iterable,
                body,
            } => {
                self.expr(iterable);
                self.graph
                    .edge(Node::Expr(iterable.id), self.local(binding.id));
                self.constrain(iterable);
                self.stmt(body);
            }
            StmtKind::Switch {
                discriminant,
                cases,
            } => {
                self.expr(discriminant);
                self.constrain(discriminant);
                for case in cases {
                    if let Some(test) = &case.test {
                        self.expr(test);
                        self.constrain(test);
                    }
                }
                let incoming = self.control;
                let mut controls = vec![incoming];
                for case in cases {
                    self.control = incoming;
                    for statement in &case.body {
                        self.stmt(statement);
                    }
                    controls.push(self.control);
                }
                self.merge_controls(Node::ControlStmt(statement.id), &controls);
            }
            _ => visit::walk_stmt(self, statement),
        }
    }
}

pub(super) fn graph(program: &Program) -> Graph {
    let mut build = Build {
        graph: Graph::default(),
        owner: None,
        parent: None,
        control: None,
        constructors: &program.objects.constructors,
        printer: program.number_text,
    };
    for declaration in &program.modules {
        build.graph.edge(
            Node::Expr(declaration.initializer.id),
            Node::Module(declaration.binding.id),
        );
        build.expr(&declaration.initializer);
    }
    for field in &program.fields {
        if let FieldInitializer::Runtime(expression) = &field.initializer {
            build.expr(expression);
        }
    }
    for object in &program.objects.persistent {
        if let Some(expression) = &object.initializer {
            build.expr(expression);
        }
    }
    for function in program.functions.values() {
        build.owner = Some(function.id);
        build.control = None;
        build
            .graph
            .edge(Node::Input(function.id), Node::Result(function.id));
        if let Some(fields) = &function.object_fields {
            for field in fields {
                if let Some(expression) = &field.initializer {
                    build.expr(expression);
                }
            }
        }
        for parameter in &function.parameters {
            build
                .graph
                .edge(Node::Input(function.id), build.local(parameter.binding));
            if let ParameterInit::Default(expression) = &parameter.initialization {
                build
                    .graph
                    .edge(Node::Expr(expression.id), build.local(parameter.binding));
                let previous = build.control;
                let control = Node::Default(expression.id);
                build.graph.edge(Node::Input(function.id), control);
                if let Some(previous) = previous {
                    build.graph.edge(previous, control);
                }
                build.control = Some(control);
                build.expr(expression);
                build.control = previous;
            }
        }
        for statement in &function.body.statements {
            build.stmt(statement);
        }
    }
    build.graph
}
