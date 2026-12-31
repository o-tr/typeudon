mod field_builds;
mod fields;
mod return_demand;
mod scalars;
/// How many distinct argument contexts one function is analysed under, and how many finite values
/// one fact may enumerate. Past the first, further calls are analysed with unknown arguments; past
/// the second, the fact is dropped. Both give a weaker result, never an unsound one, and both
/// values are a judgement about size, not a measurement.
const MAX_CALL_CONTEXTS: usize = 64;
const MAX_FINITE_NUMBERS: usize = 64;
/// The longest string a concatenation is folded into. Every expression keeps its own copy of the
/// fact, so `s = s + s` written n times would otherwise make the compiler hold 2^n bytes for a
/// source of n lines. Past it the fact is only known to be ASCII, or nothing: a weaker result,
/// never an unsound one.
const MAX_FOLDED_STRING_BYTES: usize = 1 << 16;

use crate::hir::*;
pub use fields::{
    FieldFacts, PreparedFieldProof, analyze_fields, array_field_minima,
    array_field_minima_with_index, constant_number, integer_field_ranges,
};
use std::sync::Arc;
use typeudon_hir::constant::{self, Constant};
use typeudon_hir::{HashMap, HashSet};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Fact {
    Unknown,
    Number(u64),
    Int32(i32),
    Boolean(bool),
    String(String),
    AsciiString,
    Null,
    Undefined,
}
impl Fact {
    pub fn is_ascii(&self) -> bool {
        match self {
            Self::String(value) => value.is_ascii(),
            Self::AsciiString => true,
            _ => false,
        }
    }
    fn join(&self, other: &Self) -> Self {
        if self == other {
            self.clone()
        } else if self.is_ascii() && other.is_ascii() {
            Self::AsciiString
        } else {
            Self::Unknown
        }
    }

    fn number(n: f64) -> Self {
        Self::Number(n.to_bits())
    }
    fn truth(&self) -> Option<bool> {
        use constant::TruthValue as T;
        Some(
            match self {
                Self::Number(n) => T::Number(f64::from_bits(*n)),
                Self::Int32(n) => T::Integer(i128::from(*n)),
                Self::Boolean(b) => T::Boolean(*b),
                Self::String(s) => T::TextLength(s.len()),
                Self::Null | Self::Undefined => T::Absent,
                Self::Unknown | Self::AsciiString => return None,
            }
            .truthy(),
        )
    }
    /// The constant the fact proves, for [`constant`]'s operators.
    fn constant(&self) -> Option<Constant> {
        match self {
            Self::Number(n) => Some(Constant::Number(f64::from_bits(*n))),
            Self::Boolean(value) => Some(Constant::Boolean(*value)),
            Self::String(value) => Some(Constant::string(value)),
            _ => None,
        }
    }
    fn from_constant(constant: Constant) -> Self {
        match constant {
            Constant::Number(n) => Self::number(n),
            Constant::Boolean(value) => Self::Boolean(value),
            Constant::String(units) => {
                String::from_utf16(&units).map_or(Self::Unknown, Self::String)
            }
            Constant::Undefined => Self::Undefined,
            Constant::Null => Self::Null,
            Constant::BigInt(_) => Self::Unknown,
        }
    }
    fn unary(operator: UnaryOperator, value: &Self) -> Self {
        match operator {
            UnaryOperator::Void => Self::Undefined,
            UnaryOperator::LogicalNot => value
                .truth()
                .map_or(Self::Unknown, |truth| Self::Boolean(!truth)),
            _ => value
                .constant()
                .and_then(|value| constant::unary(operator, &value))
                .map_or(Self::Unknown, Self::from_constant),
        }
    }
    fn text(&self) -> Option<String> {
        match self {
            Self::Number(_) | Self::Boolean(_) => self.constant()?.coerced_text(),
            Self::String(s) => Some(s.clone()),
            _ => None,
        }
    }
}
#[derive(Clone, Default)]
pub struct Analysis {
    pub facts: HashMap<ExprId, Fact>,
    pub finite_numbers: HashMap<ExprId, Vec<u64>>,
    pub unreachable_exprs: HashSet<ExprId>,
    pub unreachable_stmts: HashSet<StmtId>,
    pub result: Option<Fact>,
    pub calls: Vec<CallContext>,
}
#[derive(Clone, Debug, PartialEq)]
pub struct CallContext {
    pub site: ExprId,
    pub function: FunctionId,
    pub arguments: Vec<Fact>,
}
#[derive(Default)]
pub struct ProgramAnalysis {
    pub functions: HashMap<FunctionId, Analysis>,
    pub calls: Vec<CallContext>,
}
pub fn analyze_program_with_engine(engine: &mut Engine<'_>) -> ProgramAnalysis {
    let program = engine.program;
    let mut output = ProgramAnalysis::default();
    let mut seen: HashMap<FunctionId, Vec<Vec<Fact>>> = HashMap::default();
    let mut pending: Vec<_> = program.entry_ids().map(|entry| (entry, vec![])).collect();
    // Bootstrap expressions are real callers, even if no method later invokes
    // their constructors. Seed their argument contracts before unused roots.
    let mut bootstrap = Interpreter {
        program,
        engine,
        stack: vec![],
        analysis: Analysis::default(),
    };
    let mut state = State {
        scopes: vec![HashMap::default()],
        returns: None,
        live: true,
    };
    let mut sites = Vec::new();
    for declaration in &program.modules {
        bootstrap.expression(&declaration.initializer, &mut state);
        collect_expr_calls(&declaration.initializer, &mut sites);
    }
    for field in &program.fields {
        if let FieldInitializer::Runtime(initializer) = &field.initializer {
            bootstrap.expression(initializer, &mut state);
            collect_expr_calls(initializer, &mut sites);
        }
    }
    for field in &program.objects.persistent {
        if let Some(initializer) = &field.initializer {
            bootstrap.expression(initializer, &mut state);
            collect_expr_calls(initializer, &mut sites);
        }
    }
    bootstrap.analysis.merge_static_calls(sites);
    for call in bootstrap.analysis.calls {
        pending.push((call.function, call.arguments.clone()));
        output.calls.push(call);
    }
    // Why a context of unknown arguments for each function the backend calls without a call
    // expression: the call sites above are not all of its callers, and a proof made from them
    // alone would hold for a caller the program never writes (`value === 0` dead in the Number
    // printer because the one written call passes `2`).
    for function in crate::call_graph::unconstrained_functions(program) {
        if let Some(body) = program.functions.get(&function) {
            pending.push((function, vec![Fact::Unknown; body.parameters.len()]));
        }
    }
    // `seen` only grows, so one sorted pass with a cursor visits each unseen root in id order.
    let mut roots: Vec<_> = program.functions.keys().copied().collect();
    roots.sort_unstable();
    let mut roots = roots.into_iter();
    loop {
        while let Some((function, mut arguments)) = pending.pop() {
            let contexts = seen.entry(function).or_default();
            if contexts.len() >= MAX_CALL_CONTEXTS {
                crate::budget::hit(crate::budget::Budget::CallContexts);
                arguments = vec![Fact::Unknown; program.functions[&function].parameters.len()];
            }
            if contexts.contains(&arguments) {
                continue;
            }
            contexts.push(arguments.clone());
            let mut analysis = (*engine.analyze(function, &arguments)).clone();
            let definition = &program.functions[&function];
            let mut sites = Vec::new();
            if let Some(fields) = &definition.object_fields {
                for field in fields {
                    if let Some(initializer) = &field.initializer {
                        collect_expr_calls(initializer, &mut sites);
                    }
                }
            }
            for parameter in &definition.parameters {
                if let ParameterInit::Default(e) = &parameter.initialization {
                    collect_expr_calls(e, &mut sites);
                }
            }
            for statement in &definition.body.statements {
                collect_stmt_calls(statement, &mut sites);
            }
            analysis.merge_static_calls(sites);
            for call in &analysis.calls {
                output.calls.push(call.clone());
                pending.push((call.function, call.arguments.clone()));
            }
            if let Some(existing) = output.functions.get_mut(&function) {
                existing.merge_context(&analysis);
            } else {
                output.functions.insert(function, analysis);
            }
        }
        let next = roots.find(|id| !seen.contains_key(id));
        let Some(function) = next else {
            break;
        };
        pending.push((
            function,
            vec![Fact::Unknown; program.functions[&function].parameters.len()],
        ));
    }
    output
}
impl Analysis {
    fn merge_static_calls(&mut self, sites: Vec<CallContext>) {
        let mut reachable = sites
            .into_iter()
            .filter(|site| !self.unreachable_exprs.contains(&site.site))
            .peekable();
        if reachable.peek().is_none() {
            return;
        }
        // Index membership only: one observed site may carry several ordered contexts.
        let mut known: HashSet<ExprId> = self.calls.iter().map(|call| call.site).collect();
        for site in reachable {
            if known.insert(site.site) {
                self.calls.push(site);
            }
        }
    }

    /// Missing live facts must invalidate a certificate, never select one caller.
    pub fn merge_context(&mut self, other: &Self) {
        let ids: HashSet<_> = self
            .facts
            .keys()
            .chain(other.facts.keys())
            .copied()
            .collect();
        for id in ids {
            if other.unreachable_exprs.contains(&id) {
                continue;
            }
            if self.unreachable_exprs.contains(&id) {
                if let Some(fact) = other.facts.get(&id) {
                    self.facts.insert(id, fact.clone());
                }
                if let Some(numbers) = other.finite_numbers.get(&id) {
                    self.finite_numbers.insert(id, numbers.clone());
                }
                continue;
            }
            let left = self.facts.get(&id);
            let right = other.facts.get(&id);
            if left != right {
                let joined = left
                    .unwrap_or(&Fact::Unknown)
                    .join(right.unwrap_or(&Fact::Unknown));
                self.facts.insert(id, joined);
            }
            match (
                self.finite_numbers.get_mut(&id),
                other.finite_numbers.get(&id),
            ) {
                (Some(left), Some(right)) => {
                    for bits in right {
                        if !left.contains(bits) {
                            left.push(*bits);
                        }
                    }
                    if left.len() > MAX_FINITE_NUMBERS {
                        crate::budget::hit(crate::budget::Budget::FiniteNumbers);
                        self.finite_numbers.remove(&id);
                    }
                }
                _ => {
                    self.finite_numbers.remove(&id);
                }
            }
        }
        self.unreachable_exprs
            .retain(|id| other.unreachable_exprs.contains(id));
        self.unreachable_stmts
            .retain(|id| other.unreachable_stmts.contains(id));
        if self.result != other.result {
            self.result = Some(
                self.result
                    .as_ref()
                    .unwrap_or(&Fact::Unknown)
                    .join(other.result.as_ref().unwrap_or(&Fact::Unknown)),
            );
        }
    }
}
#[derive(Clone)]
struct State {
    scopes: Vec<HashMap<BindingId, Fact>>,
    returns: Option<Fact>,
    live: bool,
}
impl State {
    fn record_return(&mut self, value: Fact) {
        self.merge_returns(Some(&value));
    }

    fn merge_returns(&mut self, incoming: Option<&Fact>) {
        // Branches share earlier returns; retaining their histories duplicates
        // that prefix at every join. Fact::join is associative and idempotent.
        if let Some(incoming) = incoming {
            self.returns = Some(
                self.returns
                    .as_ref()
                    .map_or_else(|| incoming.clone(), |previous| previous.join(incoming)),
            );
        }
    }
}
#[derive(PartialEq, Eq, Hash)]
struct Query {
    function: FunctionId,
    arguments: Vec<Fact>,
    // Whether an active ancestor of this component can cut the analysis. Which ancestors
    // are active only changes how much a cut loses, so keying on the subset would make a
    // component of S members cost 2^S queries while an independent root still stays exact.
    cut: bool,
}

pub struct Engine<'p> {
    program: &'p Program,
    graph: Arc<super::call_graph::Analysis>,
    completed: HashMap<Query, Arc<Analysis>>,
    /// Distinct argument vectors analysed so far for each function.
    contexts: HashMap<FunctionId, usize>,
    module_literals: HashMap<BindingId, Fact>,
    return_demand: return_demand::Analysis,
    integer_ranges: Arc<super::integer_ranges::Analysis>,
}
impl<'p> Engine<'p> {
    /// Uses the immutable syntax index for this exact HIR generation.
    pub fn with_index(
        index: &flow::Index<'p>,
        integer_ranges: Arc<super::integer_ranges::Analysis>,
    ) -> Self {
        Self::with_graph(index.program(), index.project_call_graph(), integer_ranges)
    }
    fn with_graph(
        program: &'p Program,
        graph: Arc<super::call_graph::Analysis>,
        integer_ranges: Arc<super::integer_ranges::Analysis>,
    ) -> Self {
        Self {
            program,
            graph,
            completed: HashMap::default(),
            contexts: HashMap::default(),
            module_literals: scalars::module_literals(program),
            return_demand: return_demand::analyze(program, &integer_ranges),
            integer_ranges,
        }
    }
    pub fn analyze(&mut self, function: FunctionId, arguments: &[Fact]) -> Arc<Analysis> {
        self.invoke(function, arguments, vec![])
    }
    fn invoke(
        &mut self,
        function: FunctionId,
        arguments: &[Fact],
        stack: Vec<FunctionId>,
    ) -> Arc<Analysis> {
        if stack.contains(&function) {
            return Arc::new(Analysis::default());
        }
        // A cycle cut depends on whether a member is already active. Acyclic
        // ancestors cannot change the result and must not multiply its contexts.
        let cut = stack.iter().any(|id| self.graph.saves(function, *id));
        let mut query = Query {
            function,
            arguments: arguments.to_vec(),
            cut,
        };
        if let Some(analysis) = self.completed.get(&query) {
            return Arc::clone(analysis);
        }
        // Past the cap, analyse the callee once for unknown arguments: a nested call chain whose
        // every level fans out over distinct values would otherwise cost one analysis per vector.
        let contexts = self.contexts.entry(function).or_default();
        if *contexts >= MAX_CALL_CONTEXTS {
            crate::budget::hit(crate::budget::Budget::CallContexts);
            query.arguments = vec![Fact::Unknown; arguments.len()];
            if let Some(analysis) = self.completed.get(&query) {
                return Arc::clone(analysis);
            }
        }
        *self.contexts.entry(function).or_default() += 1;
        let arguments = &query.arguments.clone();
        let analysis = Arc::new(
            Interpreter {
                program: self.program,
                engine: self,
                stack,
                analysis: Analysis::default(),
            }
            .invoke(function, arguments),
        );
        self.completed.insert(query, Arc::clone(&analysis));
        analysis
    }
}
struct Interpreter<'p, 'e> {
    program: &'p Program,
    engine: &'e mut Engine<'p>,
    stack: Vec<FunctionId>,
    analysis: Analysis,
}
/// This interpreter does not transfer facts through a selected switch body.
/// The only receipt it needs from the common order is whether a body has
/// an entrance. Comparisons still use the interpreter's existing facts.
struct ProofCases<'w, 'p, 'e, 'c> {
    walk: &'w mut Interpreter<'p, 'e>,
    cases: &'c [SwitchCase],
    value: Fact,
    facts: &'w mut State,
    /// None means comparisons cannot select an exact label; Some(None)
    /// means all labels seen so far miss.
    selected: Option<Option<usize>>,
}
impl super::completion_flow::SwitchWalk for ProofCases<'_, '_, '_, '_> {
    type State = ();

    fn cases(&self) -> &[SwitchCase] {
        self.cases
    }

    fn test(&mut self, case: usize, state: Option<()>) -> Option<()> {
        if self.selected == Some(None)
            && let Some(test) = &self.cases[case].test
        {
            let fact = self.walk.expression(test, self.facts);
            self.selected =
                match binary_fact(BinaryOperator::StrictEquality, self.value.clone(), fact) {
                    Fact::Boolean(true) => Some(Some(case)),
                    Fact::Boolean(false) => Some(None),
                    _ => None,
                };
        }
        state
    }

    fn select(&mut self, matched: &mut [Option<()>], missed: &mut Option<()>) {
        if let Some(selected) = self.selected {
            for (case, entry) in matched.iter_mut().enumerate() {
                if Some(case) != selected {
                    *entry = None;
                }
            }
            if selected.is_some() {
                *missed = None;
            }
        }
    }

    fn body(&mut self, case: usize, state: Option<()>) -> Option<()> {
        let body = &self.cases[case].body;
        if state.is_none() {
            for statement in body {
                self.walk.mark_stmt(statement);
            }
            None
        } else if super::completion_flow::falls_through(body) {
            state
        } else {
            None
        }
    }

    fn join(&self, left: Option<()>, right: Option<()>) -> Option<()> {
        left.or(right)
    }
}
impl Interpreter<'_, '_> {
    fn invoke(&mut self, identity: FunctionId, arguments: &[Fact]) -> Analysis {
        if self.stack.contains(&identity) {
            return Analysis::default();
        }
        let Some(method) = self.program.functions.get(&identity) else {
            return Analysis::default();
        };
        self.stack.push(identity);
        let mut state = State {
            scopes: vec![HashMap::default()],
            returns: None,
            live: true,
        };
        // Base field initializers precede parameter bindings/default evaluation.
        // Their calls must contribute even when no constructor body uses them.
        if let Some(fields) = &method.object_fields {
            for field in fields {
                if let Some(initializer) = &field.initializer {
                    self.expression(initializer, &mut state);
                }
            }
        }
        for parameter in &method.parameters {
            state.scopes[0].insert(parameter.binding, Fact::Unknown);
        }
        for (index, parameter) in method.parameters.iter().enumerate() {
            let mut value = arguments.get(index).cloned().unwrap_or(Fact::Undefined);
            if value == Fact::Undefined {
                value = match &parameter.initialization {
                    ParameterInit::Default(expression) => self.expression(expression, &mut state),
                    ParameterInit::Required => Fact::Unknown,
                    ParameterInit::Optional => Fact::Undefined,
                };
            } else if let ParameterInit::Default(expression) = &parameter.initialization {
                if value == Fact::Unknown {
                    let mut defaulted = state.clone();
                    self.expression(expression, &mut defaulted);
                    state = Self::join(state, defaulted);
                } else {
                    self.mark_expr(expression);
                }
            }
            state.scopes[0].insert(parameter.binding, value);
        }
        self.block(&method.body, &mut state);
        if state.live {
            state.record_return(Fact::Undefined);
        }
        let result = state.returns.unwrap_or(Fact::Unknown);
        self.analysis.result = Some(result);
        self.stack.pop();
        std::mem::take(&mut self.analysis)
    }
    fn block(&mut self, block: &Block, state: &mut State) {
        state.scopes.push(
            block
                .bindings
                .iter()
                .map(|b| (b.id, Fact::Unknown))
                .collect(),
        );
        for statement in &block.statements {
            if state.live {
                self.statement(statement, state);
            } else {
                self.mark_stmt(statement);
            }
        }
        state.scopes.pop();
    }
    fn statement(&mut self, statement: &Stmt, state: &mut State) {
        match &statement.kind {
            StmtKind::Block(block) => self.block(block, state),
            StmtKind::Declare(declarations) => {
                for binding in declarations {
                    let value = self.expression(&binding.initializer, state);
                    Self::write(state, binding.binding.id, value);
                }
            }
            StmtKind::Eval(expression) => {
                self.expression(expression, state);
            }
            StmtKind::Return(expression) => {
                let value = expression
                    .as_ref()
                    .map(|e| self.expression(e, state))
                    .unwrap_or(Fact::Undefined);
                state.record_return(value);
                state.live = false;
            }
            StmtKind::If { test, yes, no } => match self.expression(test, state).truth() {
                Some(true) => {
                    if let Some(no) = no {
                        self.mark_stmt(no);
                    }
                    self.statement(yes, state);
                }
                Some(false) => {
                    self.mark_stmt(yes);
                    if let Some(no) = no {
                        self.statement(no, state);
                    }
                }
                None => {
                    let mut a = state.clone();
                    let mut b = state.clone();
                    self.statement(yes, &mut a);
                    if let Some(no) = no {
                        self.statement(no, &mut b);
                    }
                    *state = Self::join(a, b);
                }
            },
            StmtKind::Switch {
                discriminant,
                cases,
            } => {
                let value = self.expression(discriminant, state);
                // Literal case labels have no effects. Unknown comparisons keep
                // every body; selected bodies remain a value/effect barrier.
                let literal_labels = cases.iter().all(|case| {
                    case.test
                        .as_ref()
                        .is_none_or(|test| matches!(test.kind, ExprKind::Literal(_)))
                });
                let mut walk = ProofCases {
                    walk: self,
                    cases,
                    value,
                    facts: state,
                    selected: literal_labels.then_some(None),
                };
                super::completion_flow::switch_paths(&mut walk, Some(()));
                Self::invalidate(state);
                state.record_return(Fact::Unknown);
            }
            StmtKind::Try { .. } => {
                // A throw may transfer after any mutation prefix. Neither the
                // entry state nor the completed try state describes catch or
                // finally, which can also override a pending return. Calls in
                // every block are retained by collect_stmt_calls.
                Self::invalidate(state);
                state.record_return(Fact::Unknown);
            }
            StmtKind::Throw(value) => {
                self.expression(value, state);
                state.live = false;
            }
            StmtKind::Empty => {}
            StmtKind::ForOf { iterable, .. } => {
                self.expression(iterable, state);
                Self::invalidate(state);
                state.record_return(Fact::Unknown);
            }
            _ => {
                Self::invalidate(state);
                state.record_return(Fact::Unknown);
            }
        }
    }
    fn invalidate(state: &mut State) {
        for scope in &mut state.scopes {
            for value in scope.values_mut() {
                *value = Fact::Unknown;
            }
        }
    }
    fn join(mut a: State, b: State) -> State {
        a.merge_returns(b.returns.as_ref());
        let returns = a.returns.clone();
        if !a.live && b.live {
            return State { returns, ..b };
        }
        if a.live && b.live {
            for (left, right) in a.scopes.iter_mut().zip(&b.scopes) {
                for (name, value) in left {
                    *value = value.join(right.get(name).unwrap_or(&Fact::Unknown));
                }
            }
        }
        a.returns = returns;
        a.live |= b.live;
        a
    }
    fn read(state: &State, name: BindingId) -> Fact {
        state
            .scopes
            .iter()
            .rev()
            .find_map(|scope| scope.get(&name))
            .cloned()
            .unwrap_or(Fact::Unknown)
    }
    fn write(state: &mut State, name: BindingId, value: Fact) {
        if let Some(scope) = state
            .scopes
            .iter_mut()
            .rev()
            .find(|scope| scope.contains_key(&name))
        {
            scope.insert(name, value);
        }
    }
    fn call_fact(
        &mut self,
        expression: &Expr,
        target: &CallTarget,
        receiver: &Option<Box<Expr>>,
        arguments: &[Expr],
        state: &mut State,
    ) -> Fact {
        let receiver_fact = receiver
            .as_ref()
            .filter(|receiver| !matches!(receiver.kind, ExprKind::This))
            .map(|receiver| self.expression(receiver, state))
            .unwrap_or(Fact::Unknown);
        let args: Vec<_> = arguments
            .iter()
            .map(|e| self.expression(e, state))
            .collect();
        match target {
            CallTarget::Project { function, .. } => {
                self.analysis.calls.push(CallContext {
                    site: expression.id,
                    function: *function,
                    arguments: args.clone(),
                });
                // Arguments and the call edge are retained even when no
                // proof consumer needs the exact numeric return value.
                // The worklist still checks the body and its obligations.
                if self
                    .program
                    .functions
                    .get(function)
                    .is_some_and(|callee| callee.return_kind == ReturnKind::Void)
                    || !self.engine.return_demand.requires(expression.id)
                {
                    Fact::Unknown
                } else {
                    self.engine
                        .invoke(*function, &args, self.stack.clone())
                        .result
                        .clone()
                        .unwrap_or(Fact::Unknown)
                }
            }
            // Why no value of a built-in here: `typeudon_hir::constant` owns compile-time values,
            // and a second rule in this pass would have to agree with the emitted code.
            // Text taken from ASCII text, or built only from it, is ASCII.
            CallTarget::Host(HostCall::StringSearch(
                StringSearch::CharAt
                | StringSearch::Substring
                | StringSearch::Substr
                | StringSearch::Repeat,
            )) if receiver_fact.is_ascii() => Fact::AsciiString,
            CallTarget::Host(HostCall::StringSearch(StringSearch::Concat))
                if receiver_fact.is_ascii() && args.iter().all(Fact::is_ascii) =>
            {
                Fact::AsciiString
            }
            CallTarget::Host(HostCall::StringTransform(_) | HostCall::StringSlice)
                if receiver_fact.is_ascii() =>
            {
                Fact::AsciiString
            }
            _ => Fact::Unknown,
        }
    }
    fn logical_fact(
        &mut self,
        operator: &LogicalOperator,
        left: &Expr,
        right: &Expr,
        state: &mut State,
    ) -> Fact {
        let left = self.expression(left, state);
        let take_right = match operator {
            LogicalOperator::And => left.truth(),
            LogicalOperator::Or => left.truth().map(|v| !v),
            LogicalOperator::Coalesce => match left {
                Fact::Null | Fact::Undefined => Some(true),
                Fact::Unknown => None,
                _ => Some(false),
            },
        };
        match take_right {
            Some(true) => self.expression(right, state),
            Some(false) => {
                self.mark_expr(right);
                left
            }
            None => {
                let mut evaluated = state.clone();
                let right = self.expression(right, &mut evaluated);
                *state = Self::join(state.clone(), evaluated);
                left.join(&right)
            }
        }
    }
    fn template_fact(
        &mut self,
        quasis: &[typeudon_hir::literals::StringLiteral],
        expressions: &[Expr],
        state: &mut State,
    ) -> Fact {
        let mut text = String::new();
        let mut known = true;
        for (index, quasi) in quasis.iter().enumerate() {
            if known {
                if let Some(quasi) = quasi.as_str() {
                    text.push_str(quasi);
                } else {
                    // This analysis keeps UTF-8 facts only; do not drop operand effects.
                    known = false;
                }
            }
            // Every substitution is evaluated even once the text is dropped: it may assign or
            // call, and the state must still see that.
            if let Some(expr) = expressions.get(index) {
                match self.expression(expr, state).text() {
                    Some(s) if known => text.push_str(&s),
                    _ => known = false,
                }
            }
            if text.len() > MAX_FOLDED_STRING_BYTES {
                known = false;
            }
        }
        if known {
            Fact::String(text)
        } else {
            Fact::Unknown
        }
    }
    fn expression(&mut self, expression: &Expr, state: &mut State) -> Fact {
        let value = match &expression.kind {
            ExprKind::ViewUpcast { value, .. }
            | ExprKind::ViewDowncast { value, .. }
            | ExprKind::MixedNarrow { value, .. }
            | ExprKind::ViewIs { value, .. } => {
                self.expression(value, state);
                Fact::Unknown
            }
            // The text of a Number is made of digits, signs, `.`, `e`, `NaN` and `Infinity`.
            ExprKind::NumberText { value, .. } => {
                self.expression(value, state);
                Fact::AsciiString
            }

            ExprKind::Literal(literal) => match literal {
                Literal::Number(n) => Fact::number(*n),
                Literal::Boolean(b) => Fact::Boolean(*b),
                Literal::String(s) => Fact::String(s.clone()),
                Literal::Null => Fact::Null,
                Literal::Undefined => Fact::Undefined,
                Literal::Int32(n) => Fact::Int32(*n),
                Literal::Byte(_)
                | Literal::UInt64(_)
                | Literal::UInt32(_)
                | Literal::Int64(_)
                | Literal::LoneSurrogateString(_)
                | Literal::BigInt(_)
                | Literal::Unset(_) => {
                    Self::invalidate(state);
                    Fact::Unknown
                }
            },
            ExprKind::Local(binding) => Self::read(state, *binding),
            ExprKind::Module(binding) => self
                .engine
                .module_literals
                .get(binding)
                .cloned()
                .unwrap_or(Fact::Unknown),
            ExprKind::This | ExprKind::Caught(_) | ExprKind::CaughtIsError(_) => Fact::Unknown,
            ExprKind::SetCaughtScalar { value, .. } => {
                self.expression(value, state);
                Fact::Unknown
            }
            ExprKind::Binary {
                operator,
                left,
                right,
            } => {
                let left_fact = self.expression(left, state);
                let right_fact = self.expression(right, state);
                let text = |fact: &Fact| matches!(fact, Fact::String(_) | Fact::AsciiString);
                // The checked NumberText operand is not a proof that the sum
                // is text. It is conditional on the presence of the other value.
                if *operator == BinaryOperator::Addition
                    && ((left.implicit_addition_number().is_some() && !text(&right_fact))
                        || (right.implicit_addition_number().is_some() && !text(&left_fact)))
                {
                    Fact::Unknown
                } else {
                    self.engine
                        .integer_ranges
                        .comparison(expression)
                        .map(Fact::Boolean)
                        .unwrap_or_else(|| binary_fact(*operator, left_fact, right_fact))
                }
            }
            ExprKind::Unary { operator, argument } => {
                let value = self.expression(argument, state);
                Fact::unary(*operator, &value)
            }
            ExprKind::Template {
                quasis,
                expressions,
            } => self.template_fact(quasis, expressions, state),
            ExprKind::Assign {
                operator,
                target: Place::Local(binding),
                value,
            } => {
                if operator.to_logical_operator().is_some() {
                    Self::invalidate(state);
                    return Fact::Unknown;
                }
                let old = Self::read(state, *binding);
                let rhs = self.expression(value, state);
                let result = if *operator == AssignmentOperator::Assign {
                    rhs
                } else if let Some(op) = operator.to_binary_operator() {
                    binary_fact(op, old, rhs)
                } else {
                    Fact::Unknown
                };
                Self::write(state, *binding, result.clone());
                result
            }
            ExprKind::Assign {
                operator: AssignmentOperator::Assign,
                target: Place::Field { receiver, .. },
                value,
            } => {
                // Plain authenticated field stores cannot capture primitive
                // caller bindings. Receiver/RHS expressions still apply their
                // own ordered local effects; no heap-content fact is retained.
                if let Some(receiver) = receiver {
                    self.expression(receiver, state);
                }
                self.expression(value, state)
            }
            ExprKind::Record { fields, .. } => {
                for field in fields {
                    self.expression(field.value(), state);
                }
                Self::invalidate(state);
                Fact::Unknown
            }
            ExprKind::Get { receiver, .. } => {
                if let Some(receiver) = receiver {
                    self.expression(receiver, state);
                }
                // Getter bodies are project calls in HIR. This operation itself
                // only loads a field and supplies no heap-content certificate.
                Fact::Unknown
            }
            ExprKind::Index(typeudon_hir::IndexRead { array, index, .. }) => {
                // Native array reads do not capture primitive caller bindings.
                // Evaluate both operands for their calls/effects, without proving
                // the indexed value's presence or contents from its TS type.
                self.expression(array, state);
                self.expression(index, state);
                Fact::Unknown
            }
            ExprKind::Array { items, .. } => {
                for item in items {
                    match item {
                        ArrayItem::Element(value) | ArrayItem::Spread(value) => {
                            self.expression(value, state);
                        }
                        ArrayItem::Guarded {
                            test, when, value, ..
                        } => match self.expression(test, state).truth() {
                            Some(taken) if taken == *when => {
                                self.expression(value, state);
                            }
                            Some(_) => {
                                self.mark_expr(value);
                            }
                            None => {
                                let mut run = state.clone();
                                self.expression(value, &mut run);
                                *state = Self::join(state.clone(), run);
                            }
                        },
                    }
                }
                Fact::Unknown
            }
            ExprKind::Update { target, .. } => {
                // The reference is evaluated before GetValue/PutValue. Retain
                // facts and outgoing call contexts from receiver/index effects,
                // while the mutation remains a conservative value barrier.
                match target {
                    Place::Index { array, index } => {
                        self.expression(array, state);
                        self.expression(index, state);
                    }
                    Place::Field {
                        receiver: Some(receiver),
                        ..
                    } => {
                        self.expression(receiver, state);
                    }
                    _ => {}
                }
                Self::invalidate(state);
                Fact::Unknown
            }
            ExprKind::Logical {
                operator,
                left,
                right,
            } => self.logical_fact(operator, left, right, state),
            ExprKind::Conditional { test, yes, no } => match self.expression(test, state).truth() {
                Some(true) => {
                    self.mark_expr(no);
                    self.expression(yes, state)
                }
                Some(false) => {
                    self.mark_expr(yes);
                    self.expression(no, state)
                }
                None => {
                    let mut a = state.clone();
                    let mut b = state.clone();
                    let av = self.expression(yes, &mut a);
                    let bv = self.expression(no, &mut b);
                    *state = Self::join(a, b);
                    av.join(&bv)
                }
            },
            ExprKind::New {
                target: NewTarget::Constructor { function, .. },
                arguments,
            } => {
                let args = arguments
                    .iter()
                    .map(|e| self.expression(e, state))
                    .collect();
                self.analysis.calls.push(CallContext {
                    site: expression.id,
                    function: *function,
                    arguments: args,
                });
                // Like project calls, constructors cannot capture caller bindings.
                // Keep their primitive local facts, but certify no object contents.
                Fact::Unknown
            }
            ExprKind::Call {
                target,
                receiver,
                arguments,
            } => self.call_fact(expression, target, receiver, arguments, state),
            _ => {
                Self::invalidate(state);
                Fact::Unknown
            }
        };
        if let Fact::Number(bits) = &value {
            self.analysis
                .finite_numbers
                .insert(expression.id, vec![*bits]);
        }
        self.analysis.facts.insert(expression.id, value.clone());
        value
    }
    fn mark_expr(&mut self, expression: &Expr) {
        self.analysis.unreachable_exprs.insert(expression.id);
        match &expression.kind {
            ExprKind::Await(argument) | ExprKind::Unary { argument, .. } => {
                self.mark_expr(argument)
            }
            ExprKind::PromiseThen {
                promise,
                fulfilled,
                rejected,
            } => {
                self.mark_expr(promise);
                for handler in [fulfilled, rejected].into_iter().flatten() {
                    match &handler.body {
                        PromiseHandlerBody::Expression(value) => self.mark_expr(value),
                        PromiseHandlerBody::Block(block) => {
                            for stmt in &block.statements {
                                self.mark_stmt(stmt);
                            }
                        }
                    }
                }
            }
            ExprKind::ViewUpcast { value, .. }
            | ExprKind::ViewDowncast { value, .. }
            | ExprKind::MixedNarrow { value, .. }
            | ExprKind::NumberText { value, .. }
            | ExprKind::ViewIs { value, .. } => self.mark_expr(value),
            ExprKind::Binary { left, right, .. } | ExprKind::Logical { left, right, .. } => {
                self.mark_expr(left);
                self.mark_expr(right);
            }
            ExprKind::Conditional { test, yes, no } => {
                self.mark_expr(test);
                self.mark_expr(yes);
                self.mark_expr(no);
            }
            ExprKind::SetCaughtScalar { value, .. } => self.mark_expr(value),
            ExprKind::Assign { target, value, .. } => {
                self.mark_place(target);
                self.mark_expr(value);
            }
            ExprKind::Update { target, .. } => self.mark_place(target),
            ExprKind::Call {
                receiver,
                arguments,
                ..
            } => {
                if let Some(r) = receiver {
                    self.mark_expr(r);
                }
                for a in arguments {
                    self.mark_expr(a);
                }
            }
            ExprKind::New { arguments, .. } => {
                for a in arguments {
                    self.mark_expr(a);
                }
            }
            ExprKind::Record { fields, .. } => {
                for field in fields {
                    self.mark_expr(field.value());
                }
            }
            ExprKind::Get { receiver, .. } => {
                if let Some(r) = receiver {
                    self.mark_expr(r);
                }
            }
            ExprKind::Index(typeudon_hir::IndexRead { array, index, .. }) => {
                self.mark_expr(array);
                self.mark_expr(index);
            }
            ExprKind::Array { items, .. } => {
                for item in items {
                    match item {
                        ArrayItem::Element(e) | ArrayItem::Spread(e) => self.mark_expr(e),
                        ArrayItem::Guarded { test, value, .. } => {
                            self.mark_expr(test);
                            self.mark_expr(value);
                        }
                    }
                }
            }
            ExprKind::Template { expressions, .. } => {
                for e in expressions {
                    self.mark_expr(e);
                }
            }
            ExprKind::Literal(_)
            | ExprKind::Local(_)
            | ExprKind::Module(_)
            | ExprKind::This
            | ExprKind::Caught(_)
            | ExprKind::CaughtIsError(_) => {}
        }
    }
    fn mark_place(&mut self, place: &Place) {
        match place {
            Place::Local(_) | Place::Module(_) => {}
            Place::Field { receiver, .. } => {
                if let Some(r) = receiver {
                    self.mark_expr(r);
                }
            }
            Place::Index { array, index } => {
                self.mark_expr(array);
                self.mark_expr(index);
            }
        }
    }
    fn mark_stmt(&mut self, statement: &Stmt) {
        self.analysis.unreachable_stmts.insert(statement.id);
        match &statement.kind {
            StmtKind::Block(block) => {
                for s in &block.statements {
                    self.mark_stmt(s);
                }
            }
            StmtKind::Declare(ds) => {
                for d in ds {
                    self.mark_expr(&d.initializer);
                }
            }
            StmtKind::Try {
                body,
                catch,
                finalizer,
                ..
            } => {
                for statement in std::iter::once(body)
                    .chain(catch.iter())
                    .chain(finalizer.iter())
                    .flat_map(|block| &block.statements)
                {
                    self.mark_stmt(statement);
                }
            }
            StmtKind::Throw(value) => self.mark_expr(value),
            StmtKind::Eval(e) => self.mark_expr(e),
            StmtKind::If { test, yes, no } => {
                self.mark_expr(test);
                self.mark_stmt(yes);
                if let Some(no) = no {
                    self.mark_stmt(no);
                }
            }
            StmtKind::While { test, body } | StmtKind::DoWhile { test, body } => {
                self.mark_expr(test);
                self.mark_stmt(body);
            }
            StmtKind::For {
                init,
                test,
                update,
                body,
            } => {
                if let Some(init) = init {
                    match init {
                        ForInit::Declarations(ds) => {
                            for d in ds {
                                self.mark_expr(&d.initializer);
                            }
                        }
                        ForInit::Expression(e) => self.mark_expr(e),
                    }
                }
                if let Some(e) = test {
                    self.mark_expr(e);
                }
                if let Some(e) = update {
                    self.mark_expr(e);
                }
                self.mark_stmt(body);
            }
            StmtKind::ForOf { iterable, body, .. } => {
                self.mark_expr(iterable);
                self.mark_stmt(body);
            }
            StmtKind::Switch {
                discriminant,
                cases,
            } => {
                self.mark_expr(discriminant);
                for case in cases {
                    if let Some(e) = &case.test {
                        self.mark_expr(e);
                    }
                    for s in &case.body {
                        self.mark_stmt(s);
                    }
                }
            }
            StmtKind::Return(value) => {
                if let Some(e) = value {
                    self.mark_expr(e);
                }
            }
            StmtKind::Empty | StmtKind::Break | StmtKind::Continue => {}
        }
    }
}

fn collect_expr_calls(expression: &Expr, calls: &mut Vec<CallContext>) {
    if let ExprKind::Call {
        target: CallTarget::Project { function, .. },
        arguments,
        ..
    } = &expression.kind
    {
        calls.push(CallContext {
            site: expression.id,
            function: *function,
            arguments: vec![Fact::Unknown; arguments.len()],
        });
    }
    if let ExprKind::New {
        target: NewTarget::Constructor { function, .. },
        arguments,
    } = &expression.kind
    {
        calls.push(CallContext {
            site: expression.id,
            function: *function,
            arguments: vec![Fact::Unknown; arguments.len()],
        });
    }
    match &expression.kind {
        ExprKind::Await(argument) | ExprKind::Unary { argument, .. } => {
            collect_expr_calls(argument, calls)
        }
        ExprKind::PromiseThen {
            promise,
            fulfilled,
            rejected,
        } => {
            collect_expr_calls(promise, calls);
            for handler in [fulfilled, rejected].into_iter().flatten() {
                match &handler.body {
                    PromiseHandlerBody::Expression(value) => collect_expr_calls(value, calls),
                    PromiseHandlerBody::Block(block) => {
                        for stmt in &block.statements {
                            collect_stmt_calls(stmt, calls);
                        }
                    }
                }
            }
        }
        ExprKind::ViewUpcast { value, .. }
        | ExprKind::ViewDowncast { value, .. }
        | ExprKind::MixedNarrow { value, .. }
        | ExprKind::NumberText { value, .. }
        | ExprKind::ViewIs { value, .. } => collect_expr_calls(value, calls),
        ExprKind::Binary { left, right, .. } | ExprKind::Logical { left, right, .. } => {
            collect_expr_calls(left, calls);
            collect_expr_calls(right, calls);
        }
        ExprKind::Conditional { test, yes, no } => {
            collect_expr_calls(test, calls);
            collect_expr_calls(yes, calls);
            collect_expr_calls(no, calls);
        }
        ExprKind::SetCaughtScalar { value, .. } => collect_expr_calls(value, calls),
        ExprKind::Assign { target, value, .. } => {
            collect_place_calls(target, calls);
            collect_expr_calls(value, calls);
        }
        ExprKind::Update { target, .. } => collect_place_calls(target, calls),
        ExprKind::Call {
            receiver,
            arguments,
            ..
        } => {
            if let Some(r) = receiver {
                collect_expr_calls(r, calls);
            }
            for a in arguments {
                collect_expr_calls(a, calls);
            }
        }
        ExprKind::New { arguments, .. } => {
            for a in arguments {
                collect_expr_calls(a, calls);
            }
        }
        ExprKind::Record { fields, .. } => {
            for field in fields {
                collect_expr_calls(field.value(), calls);
            }
        }
        ExprKind::Get { receiver, .. } => {
            if let Some(r) = receiver {
                collect_expr_calls(r, calls);
            }
        }
        ExprKind::Index(typeudon_hir::IndexRead { array, index, .. }) => {
            collect_expr_calls(array, calls);
            collect_expr_calls(index, calls);
        }
        ExprKind::Array { items, .. } => {
            for item in items {
                match item {
                    ArrayItem::Element(e) | ArrayItem::Spread(e) => collect_expr_calls(e, calls),
                    ArrayItem::Guarded { test, value, .. } => {
                        collect_expr_calls(test, calls);
                        collect_expr_calls(value, calls);
                    }
                }
            }
        }
        ExprKind::Template { expressions, .. } => {
            for e in expressions {
                collect_expr_calls(e, calls);
            }
        }
        ExprKind::Literal(_)
        | ExprKind::Local(_)
        | ExprKind::Module(_)
        | ExprKind::This
        | ExprKind::Caught(_)
        | ExprKind::CaughtIsError(_) => {}
    }
}
fn collect_place_calls(place: &Place, calls: &mut Vec<CallContext>) {
    match place {
        Place::Local(_) | Place::Module(_) => {}
        Place::Field { receiver, .. } => {
            if let Some(r) = receiver {
                collect_expr_calls(r, calls);
            }
        }
        Place::Index { array, index } => {
            collect_expr_calls(array, calls);
            collect_expr_calls(index, calls);
        }
    }
}
fn collect_stmt_calls(statement: &Stmt, calls: &mut Vec<CallContext>) {
    match &statement.kind {
        StmtKind::Block(block) => {
            for s in &block.statements {
                collect_stmt_calls(s, calls);
            }
        }
        StmtKind::Declare(ds) => {
            for d in ds {
                collect_expr_calls(&d.initializer, calls);
            }
        }
        StmtKind::Try {
            body,
            catch,
            finalizer,
            ..
        } => {
            for statement in std::iter::once(body)
                .chain(catch.iter())
                .chain(finalizer.iter())
                .flat_map(|block| &block.statements)
            {
                collect_stmt_calls(statement, calls);
            }
        }
        StmtKind::Throw(value) => collect_expr_calls(value, calls),
        StmtKind::Eval(e) => collect_expr_calls(e, calls),
        StmtKind::If { test, yes, no } => {
            collect_expr_calls(test, calls);
            collect_stmt_calls(yes, calls);
            if let Some(no) = no {
                collect_stmt_calls(no, calls);
            }
        }
        StmtKind::While { test, body } | StmtKind::DoWhile { test, body } => {
            collect_expr_calls(test, calls);
            collect_stmt_calls(body, calls);
        }
        StmtKind::For {
            init,
            test,
            update,
            body,
        } => {
            if let Some(init) = init {
                match init {
                    ForInit::Declarations(ds) => {
                        for d in ds {
                            collect_expr_calls(&d.initializer, calls);
                        }
                    }
                    ForInit::Expression(e) => collect_expr_calls(e, calls),
                }
            }
            if let Some(e) = test {
                collect_expr_calls(e, calls);
            }
            if let Some(e) = update {
                collect_expr_calls(e, calls);
            }
            collect_stmt_calls(body, calls);
        }
        StmtKind::ForOf { iterable, body, .. } => {
            collect_expr_calls(iterable, calls);
            collect_stmt_calls(body, calls);
        }
        StmtKind::Switch {
            discriminant,
            cases,
        } => {
            collect_expr_calls(discriminant, calls);
            for case in cases {
                if let Some(e) = &case.test {
                    collect_expr_calls(e, calls);
                }
                for s in &case.body {
                    collect_stmt_calls(s, calls);
                }
            }
        }
        StmtKind::Return(value) => {
            if let Some(e) = value {
                collect_expr_calls(e, calls);
            }
        }
        StmtKind::Empty | StmtKind::Break | StmtKind::Continue => {}
    }
}

fn binary_fact(operator: BinaryOperator, left: Fact, right: Fact) -> Fact {
    use BinaryOperator as Op;
    if operator == Op::Addition
        && (matches!(left, Fact::String(_) | Fact::AsciiString)
            || matches!(right, Fact::String(_) | Fact::AsciiString))
    {
        return match (left.text(), right.text()) {
            (Some(a), Some(b)) if a.len() + b.len() <= MAX_FOLDED_STRING_BYTES => {
                Fact::String(a + &b)
            }
            _ if left.is_ascii() && right.is_ascii() => Fact::AsciiString,
            _ => Fact::Unknown,
        };
    }
    // Why only operands of one type: a mixed pair has no user here, and `Null` also stands for
    // host references whose conversions are not JavaScript's.
    match (&left, &right) {
        (Fact::Number(_), Fact::Number(_))
        | (Fact::String(_), Fact::String(_))
        | (Fact::Boolean(_), Fact::Boolean(_)) => left
            .constant()
            .zip(right.constant())
            .and_then(|(left, right)| constant::binary(operator, &left, &right))
            .map_or(Fact::Unknown, Fact::from_constant),
        _ => Fact::Unknown,
    }
}
