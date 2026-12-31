//! Backward demand for exact return facts. Numeric computation with no proof
//! consumer still executes normally; only its recursive abstract query is absent.
use crate::hir::{
    visit::{self, Visit},
    *,
};
use typeudon_hir::write::Change;
use typeudon_hir::{HashMap, HashSet};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Node {
    Expr(ExprId),
    Binding(BindingId),
    Return(FunctionId),
}

#[derive(Default)]
struct Bindings(HashMap<BindingId, ValueType>);
impl Bindings {
    fn block(&mut self, block: &Block) {
        self.0
            .extend(block.bindings.iter().map(|b| (b.id, b.declared)));
    }
}
impl Visit for Bindings {
    fn stmt(&mut self, statement: &Stmt) {
        match &statement.kind {
            StmtKind::Declare(declarations)
            | StmtKind::For {
                init: Some(ForInit::Declarations(declarations)),
                ..
            } => self.0.extend(
                declarations
                    .iter()
                    .map(|d| (d.binding.id, d.binding.declared)),
            ),
            StmtKind::Block(block) => self.block(block),
            StmtKind::ForOf { binding, .. } => {
                self.0.insert(binding.id, binding.declared);
            }
            StmtKind::Try {
                body,
                catch,
                finalizer,
                ..
            } => {
                for block in std::iter::once(body).chain(catch).chain(finalizer) {
                    self.block(block);
                }
            }
            _ => {}
        }
        visit::walk_stmt(self, statement);
    }
}

struct Graph<'p> {
    program: &'p Program,
    ranges: &'p super::super::integer_ranges::Analysis,
    bindings: Bindings,
    number: HashSet<ExprId>,
    edges: HashMap<Node, Vec<Node>>,
    roots: HashSet<Node>,
    function: Option<FunctionId>,
}
/// The operators that make a Number of two Numbers and keep its range open.
fn arithmetic(operator: BinaryOperator) -> bool {
    matches!(
        operator,
        BinaryOperator::Addition
            | BinaryOperator::Subtraction
            | BinaryOperator::Multiplication
            | BinaryOperator::Division
            | BinaryOperator::Remainder
    )
}

impl Graph<'_> {
    fn number_binding(&self, binding: BindingId) -> bool {
        self.bindings.0.get(&binding) == Some(&ValueType::plain(ScalarKind::Number))
    }
    fn edge(&mut self, from: Node, to: Node) {
        self.edges.entry(from).or_default().push(to);
    }
    fn operand(&mut self, parent: ExprId, child: &Expr) {
        self.edge(Node::Expr(parent), Node::Expr(child.id));
    }
    fn demand(&mut self, expression: &Expr) {
        self.roots.insert(Node::Expr(expression.id));
    }
    fn define(&mut self, binding: &Binding, value: &Expr) {
        self.edge(Node::Binding(binding.id), Node::Expr(value.id));
        if !self.number_binding(binding.id) {
            self.demand(value);
        }
    }
    fn numeric(&self, expression: &Expr) -> bool {
        let number = |e: &Expr| self.number.contains(&e.id);
        match &expression.kind {
            ExprKind::Literal(Literal::Number(_)) => true,
            ExprKind::Local(binding) | ExprKind::Module(binding) => self.number_binding(*binding),
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                ..
            } => {
                self.program.functions[function].return_kind
                    == ReturnKind::Value(ValueType::plain(ScalarKind::Number))
            }
            ExprKind::Unary {
                operator: UnaryOperator::UnaryPlus | UnaryOperator::UnaryNegation,
                argument,
            } => number(argument),
            ExprKind::Binary {
                operator,
                left,
                right,
            } => arithmetic(*operator) && number(left) && number(right),
            ExprKind::Logical { left, right, .. } => number(left) && number(right),
            ExprKind::Conditional { yes, no, .. } => number(yes) && number(no),
            ExprKind::Assign {
                target: Place::Local(binding) | Place::Module(binding),
                ..
            } => {
                self.number_binding(*binding)
                    && expression.write().is_some_and(|write| match write.change {
                        Change::Replace(value) => number(value),
                        Change::Combine(operator, operand) => {
                            arithmetic(operator)
                                && write.stored.or(operand.value()).is_some_and(number)
                        }
                        Change::Logical(..) => false,
                    })
            }
            ExprKind::Update {
                target: Place::Local(binding) | Place::Module(binding),
                ..
            } => self.number_binding(*binding),
            _ => false,
        }
    }
    fn target(&mut self, expression: ExprId, target: &Place) {
        match target {
            Place::Local(binding) | Place::Module(binding) => {
                self.edge(Node::Expr(expression), Node::Binding(*binding));
                self.edge(Node::Binding(*binding), Node::Expr(expression));
            }
            Place::Field { receiver, .. } => {
                if let Some(receiver) = receiver {
                    self.operand(expression, receiver);
                }
                self.roots.insert(Node::Expr(expression));
            }
            Place::Index { array, index } => {
                self.operand(expression, array);
                self.operand(expression, index);
                self.roots.insert(Node::Expr(expression));
            }
        }
    }
}
impl Visit for Graph<'_> {
    fn expr(&mut self, expression: &Expr) {
        visit::walk_expr(self, expression);
        if self.numeric(expression) {
            self.number.insert(expression.id);
        } else {
            self.demand(expression);
        }
        let id = expression.id;
        match &expression.kind {
            ExprKind::Local(binding) | ExprKind::Module(binding) => {
                self.edge(Node::Expr(id), Node::Binding(*binding))
            }
            ExprKind::SetCaughtScalar { value, .. } => self.demand(value),
            ExprKind::Await(argument)
            | ExprKind::PromiseThen {
                promise: argument, ..
            }
            | ExprKind::Unary { argument, .. }
            | ExprKind::ViewUpcast {
                value: argument, ..
            }
            | ExprKind::ViewDowncast {
                value: argument, ..
            }
            | ExprKind::MixedNarrow {
                value: argument, ..
            }
            | ExprKind::NumberText {
                value: argument, ..
            }
            | ExprKind::ViewIs {
                value: argument, ..
            } => self.operand(id, argument),
            ExprKind::Binary { left, right, .. } => {
                if self.ranges.comparison(expression).is_none() {
                    self.operand(id, left);
                    self.operand(id, right);
                }
            }
            ExprKind::Logical { left, right, .. } => {
                self.demand(left);
                self.operand(id, left);
                self.operand(id, right);
            }
            ExprKind::Conditional { test, yes, no } => {
                self.demand(test);
                self.operand(id, test);
                self.operand(id, yes);
                self.operand(id, no);
            }
            ExprKind::Assign { target, value, .. } => {
                self.target(id, target);
                self.operand(id, value);
            }
            ExprKind::Update { target, .. } => self.target(id, target),
            ExprKind::Call {
                target,
                receiver,
                arguments,
            } => {
                if let Some(receiver) = receiver {
                    self.demand(receiver);
                    self.operand(id, receiver);
                }
                for (index, argument) in arguments.iter().enumerate() {
                    let numeric = self.number.contains(&argument.id);
                    let certified = match target {
                        CallTarget::Host(HostCall::DebugLog(_) | HostCall::ConsoleLog(_)) => {
                            numeric
                        }
                        CallTarget::Host(HostCall::BigInt(representation)) => {
                            numeric && self.ranges.bigint_input(argument.id, *representation)
                        }
                        _ => false,
                    };
                    if certified {
                        continue;
                    }
                    if let CallTarget::Project { function, .. } = target
                        && let Some(parameter) =
                            self.program.functions[function].parameters.get(index)
                        && numeric
                        && parameter.ty == ValueType::plain(ScalarKind::Number)
                    {
                        self.edge(Node::Binding(parameter.binding), Node::Expr(argument.id));
                        continue;
                    }
                    self.demand(argument);
                    self.operand(id, argument);
                }
                if let CallTarget::Project { function, .. } = target {
                    self.edge(Node::Expr(id), Node::Return(*function));
                }
            }
            ExprKind::New { arguments, .. } => {
                for argument in arguments {
                    self.demand(argument);
                    self.operand(id, argument);
                }
            }
            ExprKind::Get { receiver, .. } => {
                if let Some(receiver) = receiver {
                    self.operand(id, receiver);
                }
            }
            ExprKind::Index(typeudon_hir::IndexRead { array, index, .. }) => {
                self.operand(id, array);
                self.operand(id, index);
            }
            ExprKind::Record { fields, .. } => {
                for field in fields {
                    self.operand(id, field.value());
                }
            }
            ExprKind::Array { items, .. } => {
                for item in items {
                    match item {
                        ArrayItem::Element(value) | ArrayItem::Spread(value) => {
                            self.operand(id, value);
                        }
                        ArrayItem::Guarded { test, value, .. } => {
                            self.demand(test);
                            self.operand(id, test);
                            self.operand(id, value);
                        }
                    }
                }
            }
            ExprKind::Template { expressions, .. } => {
                for value in expressions {
                    self.operand(id, value);
                }
            }
            ExprKind::Literal(_)
            | ExprKind::This
            | ExprKind::Caught(_)
            | ExprKind::CaughtIsError(_) => {}
        }
    }
    fn stmt(&mut self, statement: &Stmt) {
        visit::walk_stmt(self, statement);
        match &statement.kind {
            StmtKind::Declare(declarations)
            | StmtKind::For {
                init: Some(ForInit::Declarations(declarations)),
                ..
            } => {
                for declaration in declarations {
                    self.define(&declaration.binding, &declaration.initializer);
                }
            }
            StmtKind::Return(Some(value)) => {
                let function = self.function.expect("return owner");
                self.edge(Node::Return(function), Node::Expr(value.id));
                if self.program.functions[&function].return_kind
                    != ReturnKind::Value(ValueType::plain(ScalarKind::Number))
                {
                    self.demand(value);
                }
            }
            StmtKind::If { test, .. }
            | StmtKind::While { test, .. }
            | StmtKind::DoWhile { test, .. } => self.demand(test),
            StmtKind::For {
                test: Some(test), ..
            } => self.demand(test),
            StmtKind::Switch {
                discriminant,
                cases,
            } => {
                self.demand(discriminant);
                for case in cases {
                    if let Some(test) = &case.test {
                        self.demand(test);
                    }
                }
            }
            StmtKind::ForOf { iterable, .. } => self.demand(iterable),
            StmtKind::Throw(value) => self.demand(value),
            _ => {}
        }
        // A for loop can have both declarations and a condition.
        if let StmtKind::For {
            test: Some(test), ..
        } = &statement.kind
        {
            self.demand(test);
        }
    }
}

pub(super) struct Analysis {
    required: HashSet<ExprId>,
}
impl Analysis {
    pub(super) fn requires(&self, expression: ExprId) -> bool {
        self.required.contains(&expression)
    }
}

pub(super) fn analyze(
    program: &Program,
    ranges: &super::super::integer_ranges::Analysis,
) -> Analysis {
    let mut bindings = Bindings::default();
    bindings.0.extend(
        program
            .modules
            .iter()
            .map(|d| (d.binding.id, d.binding.declared)),
    );
    for function in program.functions.values() {
        bindings
            .0
            .extend(function.parameters.iter().map(|p| (p.binding, p.ty)));
        bindings.block(&function.body);
        for statement in &function.body.statements {
            bindings.stmt(statement);
        }
    }
    let mut graph = Graph {
        program,
        ranges,
        bindings,
        number: HashSet::default(),
        edges: HashMap::default(),
        roots: HashSet::default(),
        function: None,
    };
    for declaration in &program.modules {
        graph.expr(&declaration.initializer);
        graph.define(&declaration.binding, &declaration.initializer);
    }
    for field in &program.fields {
        if let FieldInitializer::Runtime(initializer) = &field.initializer {
            graph.expr(initializer);
            graph.demand(initializer);
        }
    }
    for field in &program.objects.persistent {
        if let Some(initializer) = &field.initializer {
            graph.expr(initializer);
            graph.demand(initializer);
        }
    }
    for field in program.objects.shapes.values().flatten() {
        let initializer = match field {
            ReadyField::Object(field) => field.initializer.as_ref(),
            _ => None,
        };
        if let Some(initializer) = initializer {
            graph.expr(initializer);
            graph.demand(initializer);
        }
    }
    for function in program.functions.values() {
        graph.function = Some(function.id);
        for field in function.object_fields.iter().flatten() {
            if let Some(initializer) = &field.initializer {
                graph.expr(initializer);
                graph.demand(initializer);
            }
        }
        for parameter in &function.parameters {
            if let ParameterInit::Default(value) = &parameter.initialization {
                graph.expr(value);
                graph.demand(value);
                graph.edge(Node::Binding(parameter.binding), Node::Expr(value.id));
            }
        }
        for statement in &function.body.statements {
            graph.stmt(statement);
        }
    }
    let mut reached = graph.roots;
    let mut pending: Vec<_> = reached.iter().copied().collect();
    while let Some(node) = pending.pop() {
        for dependency in graph.edges.get(&node).into_iter().flatten() {
            if reached.insert(*dependency) {
                pending.push(*dependency);
            }
        }
    }
    Analysis {
        required: reached
            .into_iter()
            .filter_map(|node| match node {
                Node::Expr(id) => Some(id),
                _ => None,
            })
            .collect(),
    }
}
