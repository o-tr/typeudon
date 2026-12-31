//! Which generator bodies the class of a held iterator can run one step at a time.
//!
//! Why a module of the check and not of the pass that writes the class: the checker gives the
//! iterators of these generators a type and a view, so both have to decide alike.
use crate::completions::ExitKind;
use crate::lexical_identity::outside_local;
use crate::rewrite_preconditions::Receiver;
use oxc_ast::ast::*;
use oxc_ast_visit::{Visit, walk};
use oxc_semantic::{Scoping, SymbolId};
use oxc_span::Span;
use std::collections::{HashMap, HashSet};

/// The generators of the module, functions and methods of its classes, whose body the class can run,
/// by the start of their name.
pub fn generators(source: &str) -> HashSet<u32> {
    crate::shared_parse::with(source, |syntax| {
        let mut found = HashSet::new();
        let Some(syntax) = syntax else {
            return found;
        };
        let semantic = oxc_semantic::SemanticBuilder::new().build(&syntax.program);
        let scoping = semantic.semantic.scoping();
        let extended = Extended::of(&syntax.program, scoping);
        for statement in &syntax.program.body {
            if let Some(class) = crate::top_level::declared_class(statement) {
                methods(class, scoping, &extended, &mut found);
                continue;
            }
            let Some(function) = crate::top_level::declared_function(statement) else {
                continue;
            };
            if let Some(id) = &function.id
                && runs_in_steps(function, false, scoping)
            {
                found.insert(id.span.start);
            }
        }
        found
    })
}

/// The classes of a module that another class of it extends.
pub struct Extended<'s> {
    scoping: &'s Scoping,
    classes: HashSet<SymbolId>,
    /// A class has a base that does not name a class: any class may be the one extended.
    unknown: bool,
}

impl<'s> Extended<'s> {
    pub fn of(program: &Program<'_>, scoping: &'s Scoping) -> Self {
        let mut extended = Self {
            scoping,
            classes: HashSet::new(),
            unknown: false,
        };
        extended.visit_program(program);
        extended
    }

    /// Whether a method of the class may be overridden.
    pub fn contains(&self, class: SymbolId) -> bool {
        self.unknown || self.classes.contains(&class)
    }
}

impl<'a> Visit<'a> for Extended<'_> {
    fn visit_class(&mut self, class: &Class<'a>) {
        if let Some(heritage) = &class.heritage {
            let base = match &heritage.expression {
                Expression::Identifier(base) => base.reference_id.get(),
                _ => None,
            };
            if let Some(base) = base {
                // A name that the module does not declare is a class of the default library.
                if let Some(symbol) = self.scoping.get_reference(base).symbol_id() {
                    let flags = self.scoping.symbol_flags(symbol);
                    if flags.is_class() || flags.is_import() {
                        self.classes.insert(symbol);
                    } else {
                        self.unknown = true;
                    }
                }
            } else {
                self.unknown = true;
            }
        }
        walk::walk_class(self, class);
    }
}

/// Adds the generator methods of `class` whose body the class of an iterator can run.
fn methods(
    class: &Class<'_>,
    scoping: &Scoping,
    extended: &Extended<'_>,
    found: &mut HashSet<u32>,
) {
    // Why no type parameters: a class of an iterator is written once, and each instance of a generic
    // class has types of its own.
    if class.type_parameters.is_some() {
        return;
    }
    // Why not where a class extends it: a method that overrides this one may be the one called.
    let symbol = class.id.as_ref().and_then(|id| id.symbol_id.get());
    let overridable = symbol.is_none_or(|symbol| extended.contains(symbol));
    for element in &class.body.body {
        if let ClassElement::MethodDefinition(method) = element
            && method.kind == MethodDefinitionKind::Method
            && (method.r#static || !overridable)
            && !method.computed
            && method.decorators.is_empty()
            && let PropertyKey::StaticIdentifier(name) = &method.key
            && runs_in_steps(&method.value, !method.r#static, scoping)
        {
            found.insert(name.span.start);
        }
    }
}

/// Synchronous loops over a variable or call that bind one name, by the end of the operand,
/// with whether the loop may be left before the iterator is done: by a jump, or, inside a `try`, by
/// an exception that the function catches.
///
/// Why not an exception that nothing in the function catches: it ends the only code that reaches the
/// iterator.
pub fn loops(source: &str) -> HashMap<u32, bool> {
    #[derive(Default)]
    struct Loops {
        tries: u32,
        found: HashMap<u32, bool>,
    }
    impl<'a> Visit<'a> for Loops {
        fn visit_try_statement(&mut self, statement: &TryStatement<'a>) {
            self.tries += 1;
            walk::walk_try_statement(self, statement);
            self.tries -= 1;
        }
        fn visit_for_of_statement(&mut self, looped: &ForOfStatement<'a>) {
            if !looped.r#await && one_name(looped) {
                let end = match &looped.right {
                    Expression::Identifier(iterator) => Some(iterator.span.end),
                    Expression::CallExpression(call) => Some(call.span.end),
                    _ => None,
                };
                if let Some(end) = end {
                    let left = self.tries > 0 || leaves_early(&looped.body);
                    self.found.insert(end, left);
                }
            }
            walk::walk_for_of_statement(self, looped);
        }
    }
    crate::shared_parse::with(source, |syntax| {
        let mut loops = Loops::default();
        if let Some(syntax) = syntax {
            loops.visit_program(&syntax.program);
        }
        loops.found
    })
}

/// Whether `looped` declares one variable, and that by a name.
fn one_name(looped: &ForOfStatement<'_>) -> bool {
    matches!(&looped.left, ForStatementLeft::VariableDeclaration(left)
        if matches!(left.kind, VariableDeclarationKind::Const | VariableDeclarationKind::Let)
            && matches!(left.declarations.as_slice(), [one]
                if one.init.is_none() && matches!(one.id, BindingPattern::BindingIdentifier(_))))
}

/// Whether control can leave the loop from `body` other than by an exception. A `continue`
/// without a label goes on with the loop.
fn leaves_early(body: &Statement<'_>) -> bool {
    crate::completions::of_statement(body)
        .exits
        .iter()
        .any(|exit| exit.kind != ExitKind::Continue || exit.label.is_some())
}

/// Whether the body of `function`, an instance method where `instance` is set, is one the class can
/// run.
fn runs_in_steps(function: &Function<'_>, instance: bool, scoping: &Scoping) -> bool {
    let Some(body) = &function.body else {
        return false;
    };
    if !function.generator || function.r#async {
        return false;
    }
    // A generic method template is not held on the class; module templates are
    // copied once per checked call before the held pass.
    if function.type_parameters.is_some() && instance {
        return false;
    }
    // Why only names: the constructor of the class stores each parameter in the field of its
    // name. No rest parameter, which a constructor does not take.
    let params = &function.params;
    if params.rest.is_some()
        || !params
            .items
            .iter()
            .all(|parameter| matches!(parameter.pattern, BindingPattern::BindingIdentifier(_)))
    {
        return false;
    }
    // Why not `this` or `arguments` in a default: it runs in the constructor, where they are those
    // of the iterator.
    let mut own = Own(false);
    for parameter in &params.items {
        if let Some(initializer) = &parameter.initializer {
            own.visit_expression(initializer);
        }
    }
    if own.0 {
        return false;
    }
    let lifted = lifted_functions(body, scoping);
    let mut steps = Steps {
        cut: true,
        instance,
        scoping,
        lifted: &lifted,
    };
    steps.visit_function_body(body);
    steps.cut
}

/// Whether a `yield` is in `visit`'s part of the tree.
pub fn holds_yield(statement: &Statement<'_>) -> bool {
    let mut yields = Yields(false);
    yields.visit_statement(statement);
    yields.0
}

struct Yields(bool);

impl<'a> Visit<'a> for Yields {
    fn visit_yield_expression(&mut self, _: &YieldExpression<'a>) {
        self.0 = true;
    }
    fn visit_function(&mut self, _: &Function<'a>, _: oxc_semantic::ScopeFlags) {}
}

/// Whether `this`, `super` or `arguments` of the function around is read.
struct Own(bool);

impl<'a> Visit<'a> for Own {
    fn visit_this_expression(&mut self, _: &ThisExpression) {
        self.0 = true;
    }
    fn visit_super(&mut self, _: &Super) {
        self.0 = true;
    }
    fn visit_identifier_reference(&mut self, id: &IdentifierReference<'a>) {
        self.0 |= names_arguments(id);
    }
    fn visit_function(&mut self, _: &Function<'a>, _: oxc_semantic::ScopeFlags) {}
}

/// Whether an identifier is the function's own `arguments`, which a step or a lifted function
/// would not have.
fn names_arguments(id: &IdentifierReference) -> bool {
    id.name == "arguments"
}

struct Steps<'s> {
    cut: bool,
    /// Whether `this` is the instance that the iterator was made of.
    instance: bool,
    scoping: &'s Scoping,
    lifted: &'s HashSet<SymbolId>,
}

/// The functions a body declares itself that read nothing of it but one another, so all of them
/// can move to the module together (`tsnormalize::local_functions`).
fn lifted_functions(body: &FunctionBody<'_>, scoping: &Scoping) -> HashSet<SymbolId> {
    let mut declared = LocalFunctions {
        scoping,
        found: Vec::new(),
    };
    declared.visit_function_body(body);
    let mut lifted: HashSet<SymbolId> = declared.found.iter().map(|(symbol, _)| *symbol).collect();
    // Why shrink from all of them: functions that call each other hold only together.
    loop {
        let before = lifted.len();
        for (symbol, reads) in &declared.found {
            if !reads.hold(&lifted) {
                lifted.remove(symbol);
            }
        }
        if lifted.len() == before {
            return lifted;
        }
    }
}

struct LocalFunctions<'s> {
    scoping: &'s Scoping,
    found: Vec<(SymbolId, SelfContained<'s>)>,
}

impl<'a> Visit<'a> for LocalFunctions<'_> {
    fn visit_function(&mut self, function: &Function<'a>, flags: oxc_semantic::ScopeFlags) {
        if let Some(id) = &function.id
            && let Some(symbol) = id.symbol_id.get()
            && !function.generator
        {
            let mut reads = SelfContained::new(self.scoping, function.span);
            walk::walk_function(&mut reads, function, flags);
            self.found.push((symbol, reads));
        }
    }
    fn visit_arrow_function_expression(&mut self, _: &ArrowFunctionExpression<'a>) {}
    fn visit_variable_declaration(&mut self, declaration: &VariableDeclaration<'a>) {
        for declarator in &declaration.declarations {
            if declaration.kind == VariableDeclarationKind::Const
                && let BindingPattern::BindingIdentifier(id) = &declarator.id
                && let Some(symbol) = id.symbol_id.get()
            {
                match &declarator.init {
                    Some(Expression::ArrowFunctionExpression(arrow)) => {
                        let mut reads = SelfContained::new(self.scoping, arrow.span);
                        walk::walk_arrow_function_expression(&mut reads, arrow);
                        self.found.push((symbol, reads));
                        continue;
                    }
                    Some(Expression::FunctionExpression(function)) if !function.generator => {
                        let mut reads = SelfContained::new(self.scoping, function.span);
                        let flags = oxc_semantic::ScopeFlags::Function;
                        walk::walk_function(&mut reads, function, flags);
                        self.found.push((symbol, reads));
                        continue;
                    }
                    _ => {}
                }
            }
            self.visit_variable_declarator(declarator);
        }
    }
}

/// What a function reads of the functions around it.
struct SelfContained<'s> {
    scoping: &'s Scoping,
    inside: Span,
    /// The common receiver/home precondition for a moved callable.
    receiver: Receiver,
    /// Whether the new own-receiver proof is actually needed.
    reads_own_receiver: bool,
    /// A nested home is not part of that proof. Receiverless callables retain
    /// their existing self-contained lifting path.
    nested_home: bool,
    outside: Vec<SymbolId>,
}

impl<'s> SelfContained<'s> {
    fn new(scoping: &'s Scoping, inside: Span) -> Self {
        Self {
            scoping,
            inside,
            receiver: Receiver::default(),
            reads_own_receiver: false,
            nested_home: false,
            outside: Vec::new(),
        }
    }
    /// Whether lifting it with the functions in `lifted` leaves no step anything to keep.
    fn hold(&self, lifted: &HashSet<SymbolId>) -> bool {
        !self.receiver.found
            && !(self.reads_own_receiver && self.nested_home)
            && self.outside.iter().all(|symbol| lifted.contains(symbol))
    }
}

impl<'a> Visit<'a> for SelfContained<'_> {
    fn visit_this_expression(&mut self, expression: &ThisExpression) {
        self.reads_own_receiver |= self.receiver.allow_this;
        self.receiver.visit_this_expression(expression);
    }
    fn visit_super(&mut self, expression: &Super) {
        self.receiver.visit_super(expression);
    }
    fn visit_new_target(&mut self, expression: &NewTarget) {
        self.receiver.visit_new_target(expression);
    }
    fn visit_function(&mut self, function: &Function<'a>, flags: oxc_semantic::ScopeFlags) {
        // The ordinary method's own receiver is proved only for this callable,
        // never for an unproved nested callable/home.
        self.nested_home = true;
        walk::walk_function(self, function, flags);
    }
    fn visit_arrow_function_expression(&mut self, arrow: &ArrowFunctionExpression<'a>) {
        self.nested_home = true;
        walk::walk_arrow_function_expression(self, arrow);
    }
    fn visit_class(&mut self, class: &Class<'a>) {
        self.nested_home = true;
        walk::walk_class(self, class);
    }
    fn visit_identifier_reference(&mut self, id: &IdentifierReference<'a>) {
        self.receiver.visit_identifier_reference(id);
        let symbol = id
            .reference_id
            .get()
            .and_then(|reference| self.scoping.get_reference(reference).symbol_id());
        if let Some(symbol) = symbol
            && outside_local(self.scoping, symbol, self.inside)
        {
            self.outside.push(symbol);
        }
    }
}

/// A proved actual callable home, and whether its previously unavailable
/// dynamic receiver is material to this proof.
pub struct RecordCallableHome<'p, 'a> {
    pub function: &'p Function<'a>,
    pub reads_own_receiver: bool,
}

/// The actual ordinary record method/accessor has its own dynamic receiver
/// both when a generator body is copied and when it is cut into held steps.
/// This is a lexical precondition only; the checked record callable and its
/// storage/call owners still decide whether that method can be lowered.
pub fn record_callable_home<'a, 'p>(
    property: &'p ObjectProperty<'a>,
    scoping: &Scoping,
    lifted: &HashSet<SymbolId>,
) -> Option<RecordCallableHome<'p, 'a>> {
    if !(property.method || matches!(property.kind, PropertyKind::Get | PropertyKind::Set)) {
        return None;
    }
    let Expression::FunctionExpression(function) = &property.value else {
        return None;
    };
    let mut reads = SelfContained::new(scoping, function.span);
    reads.receiver.allow_this = true;
    walk::walk_function(&mut reads, function, oxc_semantic::ScopeFlags::Function);
    (reads.hold(lifted) && !function.generator && (!reads.reads_own_receiver || !function.r#async))
        .then_some(RecordCallableHome {
            function: function.as_ref(),
            reads_own_receiver: reads.reads_own_receiver,
        })
}

impl Steps<'_> {
    /// `yield e`, whose value the next call of `next(value)` gives.
    fn yielded(&mut self, expression: &Expression<'_>) {
        match expression.without_parentheses() {
            Expression::YieldExpression(yielded) if !yielded.delegate => {
                if let Some(argument) = &yielded.argument {
                    self.visit_expression(argument);
                }
            }
            _ => self.cut = false,
        }
    }
    /// Whether the statements of `handler` that read what it caught stand before its first
    /// `yield`. A caught value can be read in its clause alone, which the call that goes on after
    /// the `yield` does not run.
    fn catches(&self, handler: &CatchClause<'_>) -> bool {
        struct Reads<'s> {
            scoping: &'s Scoping,
            caught: Option<SymbolId>,
            found: bool,
        }
        impl<'a> Visit<'a> for Reads<'_> {
            fn visit_identifier_reference(&mut self, id: &IdentifierReference<'a>) {
                let reference = id.reference_id.get();
                let symbol = reference.and_then(|id| self.scoping.get_reference(id).symbol_id());
                self.found |= symbol.is_some() && symbol == self.caught;
            }
        }
        let caught = match &handler.param {
            None => None,
            Some(CatchParameter {
                pattern: BindingPattern::BindingIdentifier(id),
                ..
            }) => id.symbol_id.get(),
            Some(_) => return false,
        };
        let mut reads = Reads {
            scoping: self.scoping,
            caught,
            found: false,
        };
        let statements = handler.body.body.iter();
        for statement in statements.skip_while(|statement| !holds_yield(statement)) {
            reads.visit_statement(statement);
        }
        !reads.found
    }
}

impl<'a> Visit<'a> for Steps<'_> {
    fn visit_statement(&mut self, statement: &Statement<'a>) {
        if !holds_yield(statement) {
            walk::walk_statement(self, statement);
            return;
        }
        match statement {
            Statement::ExpressionStatement(expression) => match &expression.expression {
                // The target is a variable, which nothing writes while the iterator is suspended.
                Expression::AssignmentExpression(assignment)
                    if assignment.operator == AssignmentOperator::Assign =>
                {
                    self.cut &= matches!(
                        assignment.left,
                        AssignmentTarget::AssignmentTargetIdentifier(_)
                    );
                    walk::walk_assignment_target(self, &assignment.left);
                    self.yielded(&assignment.right);
                }
                // The loop that yields what the operand yields (`tsnormalize/generator_delegate.rs`).
                other => match other.without_parentheses() {
                    Expression::YieldExpression(yielded) if yielded.delegate => {
                        if let Some(operand) = &yielded.argument {
                            self.visit_expression(operand);
                        }
                    }
                    _ => self.yielded(other),
                },
            },
            // Why one variable: the value of each `yield` is a statement of its own after it
            // (`generator_received`).
            Statement::VariableDeclaration(declaration) => {
                match declaration.declarations.as_slice() {
                    [
                        VariableDeclarator {
                            id: BindingPattern::BindingIdentifier(_),
                            init: Some(init),
                            ..
                        },
                    ] if declaration.kind != VariableDeclarationKind::Var => self.yielded(init),
                    _ => self.cut = false,
                }
            }
            Statement::BlockStatement(_)
            | Statement::IfStatement(_)
            | Statement::WhileStatement(_)
            | Statement::DoWhileStatement(_)
            | Statement::ForStatement(_)
            | Statement::LabeledStatement(_) => walk::walk_statement(self, statement),
            // Whether it loops over an array or an iterator is the checker's to say.
            Statement::ForOfStatement(looped) => {
                self.cut &= !looped.r#await && one_name(looped);
                walk::walk_statement(self, statement);
            }
            // Why no declaration in a case: it belongs to the whole `switch`, where another case
            // may read it before it runs, which throws.
            Statement::SwitchStatement(choice) => {
                self.cut &= !choice
                    .cases
                    .iter()
                    .flat_map(|case| &case.consequent)
                    .any(|statement| matches!(statement, Statement::VariableDeclaration(_)));
                walk::walk_statement(self, statement);
            }
            Statement::TryStatement(guarded) => {
                let finally = guarded.finalizer.iter().flat_map(|block| &block.body);
                self.cut &= !finally.into_iter().any(holds_yield);
                if let Some(handler) = &guarded.handler {
                    self.cut &= self.catches(handler);
                }
                walk::walk_statement(self, statement);
            }
            _ => self.cut = false,
        }
    }
    fn visit_yield_expression(&mut self, _: &YieldExpression<'a>) {
        self.cut = false;
    }
    fn visit_variable_declaration(&mut self, declaration: &VariableDeclaration<'a>) {
        self.cut &= matches!(
            declaration.kind,
            VariableDeclarationKind::Let | VariableDeclarationKind::Const
        );
        walk::walk_variable_declaration(self, declaration);
    }
    // An ordinary method/accessor retains its own dynamic record receiver
    // when the record is moved into a step. The key still executes in the
    // enclosing frame. The callable must independently keep no step binding;
    // arbitrary function-valued properties and nested callable homes do not
    // receive this own-receiver proof.
    fn visit_object_property(&mut self, property: &ObjectProperty<'a>) {
        if record_callable_home(property, self.scoping, self.lifted).is_some() {
            self.visit_property_key(&property.key);
        } else {
            walk::walk_object_property(self, property);
        }
    }
    // Why no function that reads a variable: it would keep the variables of the step it is made
    // in, and the step after the next `yield` has variables of its own.
    fn visit_function(&mut self, function: &Function<'a>, flags: oxc_semantic::ScopeFlags) {
        let mut reads = SelfContained::new(self.scoping, function.span);
        walk::walk_function(&mut reads, function, flags);
        self.cut &= reads.hold(self.lifted) && !function.generator;
    }
    fn visit_arrow_function_expression(&mut self, arrow: &ArrowFunctionExpression<'a>) {
        let mut reads = SelfContained::new(self.scoping, arrow.span);
        walk::walk_arrow_function_expression(&mut reads, arrow);
        self.cut &= reads.hold(self.lifted);
    }
    fn visit_class(&mut self, _: &Class<'a>) {
        self.cut = false;
    }
    fn visit_this_expression(&mut self, _: &ThisExpression) {
        self.cut &= self.instance;
    }
    fn visit_super(&mut self, _: &Super) {
        self.cut = false;
    }
    fn visit_identifier_reference(&mut self, id: &IdentifierReference<'a>) {
        self.cut &= !names_arguments(id);
    }
}
