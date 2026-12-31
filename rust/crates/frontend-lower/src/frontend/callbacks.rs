//! Array methods that take a callback (`forEach`, `some`, `every`, `filter`) become indexed loops
//! with the callback inlined, so no function value exists. A method whose result is used has its
//! loop placed in front of the statement that uses the result.
use super::element_read::{ElementProof, ElementSource, Presence};
use super::*;
use crate::check::{ArrayCallback, ArrayCallbackMethod, UnionKeyUse};
use oxc_ast_visit::{Visit, walk};
use typeudon_frontend_regexp::regexp_lower::ReplaceCallbackParam;
use typeudon_frontend_registration::site::{InstanceSpan, Site};
use typeudon_frontend_registration::source_action::{
    self, SourceAction, runs_primitive_conversion,
};
use typeudon_frontend_support::syntax_effects::{is_primitive_literal, reads_only};
use typeudon_semantics::property_name::property_name;

mod join;
mod list;
mod sort;
/// The binding or property read at `span`.
struct FindSpanned<'e, 'a> {
    span: oxc_span::Span,
    found: Option<&'e Expression<'a>>,
}

impl<'e, 'a> FindSpanned<'e, 'a> {
    fn find(&mut self, expression: &'e Expression<'a>) {
        if oxc_span::GetSpan::span(expression) == self.span {
            self.found = Some(expression);
            return;
        }
        match expression {
            Expression::CallExpression(call) => {
                self.find(&call.callee);
                for argument in &call.arguments {
                    if let Some(argument) = argument.as_expression() {
                        self.find(argument);
                    }
                }
            }
            Expression::StaticMemberExpression(member) => self.find(&member.object),
            _ => {}
        }
    }
}

/// Whether `expr` is the binding itself or a conditional or logical expression one of whose
/// branches is, or an assignment of one of those.
fn yields_binding(expr: &h::Expr, id: h::BindingId) -> bool {
    match &expr.kind {
        h::ExprKind::Local(local) => *local == id,
        h::ExprKind::Conditional { yes, no, .. } => {
            yields_binding(yes, id) || yields_binding(no, id)
        }
        h::ExprKind::Logical { left, right, .. } => {
            yields_binding(left, id) || yields_binding(right, id)
        }
        // A simple or logical assignment is worth the value it stores.
        h::ExprKind::Assign {
            operator, value, ..
        } => {
            (*operator == h::AssignmentOperator::Assign || operator.to_logical_operator().is_some())
                && yields_binding(value, id)
        }
        h::ExprKind::Await(_)
        | h::ExprKind::PromiseThen { .. }
        | h::ExprKind::Caught(_)
        | h::ExprKind::CaughtIsError(_)
        | h::ExprKind::SetCaughtScalar { .. }
        | h::ExprKind::ViewUpcast { .. }
        | h::ExprKind::ViewDowncast { .. }
        | h::ExprKind::ViewIs { .. }
        | h::ExprKind::MixedNarrow { .. }
        | h::ExprKind::NumberText { .. }
        | h::ExprKind::Literal(_)
        | h::ExprKind::Module(_)
        | h::ExprKind::This
        | h::ExprKind::Unary { .. }
        | h::ExprKind::Binary { .. }
        | h::ExprKind::Update { .. }
        | h::ExprKind::Call { .. }
        | h::ExprKind::New { .. }
        | h::ExprKind::Get { .. }
        | h::ExprKind::Index(_)
        | h::ExprKind::Record { .. }
        | h::ExprKind::Array { .. }
        | h::ExprKind::Template { .. } => false,
    }
}

/// Whether a callback runs code that could change the length of the array it walks: a call, a
/// `new`, a tagged template, a conversion to text that calls a `toString` or an assignment through
/// a member. Without any of them the array
/// keeps its length for the whole walk, which lets the loop be bounded by the array itself. A read
/// of an accessor may call even when it still has property syntax (a checked view getter).
struct MayChangeLength<'b, 'c> {
    builder: &'b Builder<'c>,
    checked: &'c check::CheckedSource,
    generated: &'c crate::tsnormalize::Bindings,
    changes: bool,
}
impl MayChangeLength<'_, '_> {
    /// Takes in what `action` does; whether its operands are still to be walked.
    fn takes<'a>(&mut self, action: SourceAction<'_, 'a>) -> bool {
        match action {
            SourceAction::Nothing | SourceAction::Select => true,
            SourceAction::Read(member) => {
                self.changes |=
                    crate::tsnormalize::reads_getter(member, self.checked, self.generated);
                true
            }
            SourceAction::Convert(operands) => {
                self.changes |= operands
                    .iter()
                    .any(|operand| runs_primitive_conversion(self.checked, operand));
                true
            }
            SourceAction::Call(call) => {
                // A String host operation that the catalog says keeps to its receiver cannot
                // resize the walked array.
                if !call.optional
                    && !call.arguments.iter().any(Argument::is_spread)
                    && let Expression::StaticMemberExpression(member) = &call.callee
                    && !member.optional
                    && let Some(host) =
                        super::calls::checked_string_member_host(self.checked, member)
                    && self.builder.member_host(member).as_ref() == Some(&host)
                    && {
                        use typeudon_externs::host_effects::{Length, Reach, host_effect};
                        let effect = host_effect(&host);
                        effect.length == Length::Same
                            && effect.reach == Reach::Contained
                            && !effect.runs_project_code
                            && !effect.writes_elements
                            && !effect.retains
                    }
                {
                    self.visit_expression(&call.callee);
                    for argument in &call.arguments {
                        self.changes |= argument
                            .as_expression()
                            .is_some_and(|value| runs_primitive_conversion(self.checked, value));
                        self.visit_argument(argument);
                    }
                } else {
                    self.changes = true;
                }
                false
            }
            // Why not a write to a plain name: it replaces what the name holds and mutates no
            // array, so the array the walk holds keeps its length. Any other write may not.
            SourceAction::WriteName(converted) => {
                self.changes |=
                    converted.is_some_and(|value| runs_primitive_conversion(self.checked, value));
                true
            }
            // A nested function is refused when it is lowered.
            SourceAction::Construct
            | SourceAction::Write
            | SourceAction::WritePattern
            | SourceAction::Suspend
            | SourceAction::Arrow
            | SourceAction::Function => {
                self.changes = true;
                false
            }
        }
    }
}
impl<'a> Visit<'a> for MayChangeLength<'_, '_> {
    fn visit_expression(&mut self, expression: &Expression<'a>) {
        if self.takes(source_action::action(expression)) {
            walk::walk_expression(self, expression);
        }
    }
    fn visit_chain_element(&mut self, element: &ChainElement<'a>) {
        if self.takes(source_action::chain_action(element)) {
            walk::walk_chain_element(self, element);
        }
    }
    fn visit_binding_pattern(&mut self, pattern: &BindingPattern<'a>) {
        if self.takes(source_action::pattern_action(pattern)) {
            walk::walk_binding_pattern(self, pattern);
        }
    }
    fn visit_for_statement_left(&mut self, left: &ForStatementLeft<'a>) {
        if left
            .as_assignment_target()
            .is_none_or(|target| self.takes(source_action::loop_target_action(target)))
        {
            walk::walk_for_statement_left(self, left);
        }
    }
}

/// Whether code has an effect other than calling an array callback method that leaves its
/// receiver alone: a call, `new`, a
/// tagged template, an assignment, an update or a `delete`. The callbacks themselves are walked,
/// since their bodies run when the loop does.
struct Effects<'c> {
    checked: &'c check::CheckedSource,
    generated: &'c crate::tsnormalize::Bindings,
    found: bool,
    /// The `next()` calls of iterators over a Set that changes, which are not an effect when set:
    /// the hoisted loop of such a call reads state that no other hoisted loop writes.
    live_nexts: Option<&'c HashMap<SourceOffset, SourceOffset>>,
}
impl<'c> Effects<'c> {
    fn new(checked: &'c check::CheckedSource, generated: &'c crate::tsnormalize::Bindings) -> Self {
        Self {
            checked,
            generated,
            found: false,
            live_nexts: None,
        }
    }
}
impl Effects<'_> {
    /// Takes in what `action` does; whether its operands are still to be walked.
    fn takes<'a>(&mut self, action: SourceAction<'_, 'a>) -> bool {
        match action {
            SourceAction::Nothing | SourceAction::Select | SourceAction::Arrow => true,
            SourceAction::Read(member) => {
                self.found |=
                    crate::tsnormalize::reads_getter(member, self.checked, self.generated);
                true
            }
            SourceAction::Convert(operands) => {
                self.found |= operands
                    .iter()
                    .any(|operand| runs_primitive_conversion(self.checked, operand));
                true
            }
            SourceAction::Call(call) => {
                // `sort` reorders its receiver, which the condition may read.
                match &call.callee {
                    Expression::StaticMemberExpression(member)
                        if self
                            .checked
                            .host_calls
                            .array_callback_calls
                            .get(&Site::of_oxc(member))
                            .is_some_and(|fact| fact.method != ArrayCallbackMethod::Sort) => {}
                    Expression::StaticMemberExpression(member)
                        if self.live_nexts.is_some_and(|nexts| {
                            nexts.contains_key(&SourceOffset(member.property.span.start))
                        }) => {}
                    _ => self.found = true,
                }
                true
            }
            SourceAction::Construct
            | SourceAction::WriteName(_)
            | SourceAction::Write
            | SourceAction::WritePattern
            | SourceAction::Suspend => {
                self.found = true;
                true
            }
            SourceAction::Function => {
                self.found = true;
                false
            }
        }
    }
}
impl<'a> Visit<'a> for Effects<'_> {
    fn visit_expression(&mut self, expression: &Expression<'a>) {
        if self.takes(source_action::action(expression)) {
            walk::walk_expression(self, expression);
        }
    }
    fn visit_chain_element(&mut self, element: &ChainElement<'a>) {
        if self.takes(source_action::chain_action(element)) {
            walk::walk_chain_element(self, element);
        }
    }
    fn visit_binding_pattern(&mut self, pattern: &BindingPattern<'a>) {
        if self.takes(source_action::pattern_action(pattern)) {
            walk::walk_binding_pattern(self, pattern);
        }
    }
    fn visit_for_statement_left(&mut self, left: &ForStatementLeft<'a>) {
        if left
            .as_assignment_target()
            .is_none_or(|target| self.takes(source_action::loop_target_action(target)))
        {
            walk::walk_for_statement_left(self, left);
        }
    }
}

/// The names of the parameters of a callback of an array method that passes `reduce`'s
/// accumulator first for `reduce`, and an element that may be `undefined` when `require_dense`.
fn callback_parameter_names(
    arrow: &ArrowFunctionExpression<'_>,
    method: ArrayCallbackMethod,
    require_dense: bool,
) -> Result<Vec<String>> {
    let reduce = matches!(
        method,
        ArrayCallbackMethod::Reduce | ArrayCallbackMethod::ReduceRight
    );
    // `find` and `findIndex` also visit holes, which any array may have, as `undefined`.
    let visits_holes = matches!(
        method,
        ArrayCallbackMethod::Find | ArrayCallbackMethod::FindIndex
    );
    let parameters = &arrow.params;
    typeudon_hir::ensure_supported!(
        arrow.type_parameters.is_none()
            && parameters.rest.is_none()
            && parameters.items.len() <= 3 + usize::from(reduce),
        "an array callback takes the plain parameters of its method"
    );
    let mut names = Vec::new();
    for (position, parameter) in parameters.items.iter().enumerate() {
        let BindingPattern::BindingIdentifier(name) = &parameter.pattern else {
            typeudon_hir::bail_unsupported!("array callback parameters must be plain names");
        };
        // The method always passes a present value for the index, the array and, where no
        // hole is visited, an element that cannot be `undefined`: a default there never runs.
        let element = position == usize::from(reduce);
        let always_passed =
            position > usize::from(reduce) || (element && !require_dense && !visits_holes);
        // A default of the element of `find` and `findIndex` is applied by the loop.
        let applied = element && visits_holes && !parameter.optional;
        typeudon_hir::ensure_supported!(
            (parameter.initializer.is_none() && !parameter.optional) || always_passed || applied,
            "an array callback parameter the method may leave `undefined` cannot have a \
             default"
        );
        names.push(name.name.to_string());
    }
    Ok(names)
}

/// Whether the callback body reads a member of the parameter `symbol` (a method or `length`).
fn receiver_use(
    body: &ArrowFunctionBody<'_>,
    scoping: &oxc_semantic::Scoping,
    symbol: oxc_semantic::SymbolId,
) -> bool {
    struct Found<'s>(&'s oxc_semantic::Scoping, oxc_semantic::SymbolId, bool);
    impl<'a> Visit<'a> for Found<'_> {
        fn visit_static_member_expression(&mut self, member: &StaticMemberExpression<'a>) {
            if let Expression::Identifier(object) = &member.object
                && object
                    .reference_id
                    .get()
                    .and_then(|reference| self.0.get_reference(reference).symbol_id())
                    == Some(self.1)
            {
                self.2 = true;
            }
            walk::walk_static_member_expression(self, member);
        }
    }
    let mut found = Found(scoping, symbol, false);
    match body {
        ArrowFunctionBody::FunctionBody(block) => found.visit_function_body(block),
        expression => {
            if let Some(expression) = expression.as_expression() {
                found.visit_expression(expression);
            }
        }
    }
    found.2
}

/// The checked operations with a dedicated statement form, which owns both
/// their receiver's prelude and the callback loop. Other callback operations
/// use the ordinary value prelude even when nobody reads the result.
fn statement_callback(method: ArrayCallbackMethod) -> bool {
    matches!(
        method,
        ArrayCallbackMethod::ForEach | ArrayCallbackMethod::Sort
    )
}

/// The loop of one callback call: bindings and statements to place before the use, and the
/// binding that holds the result of a method that has one.
pub(super) struct CallbackLoop {
    pub bindings: Vec<h::Binding>,
    pub statements: Vec<h::Stmt>,
    pub result: Option<h::Binding>,
}

/// What a callback call is checked to be before any code is written for it.
struct CallbackShape<'e, 'a> {
    descending: bool,
    reduce: bool,
    initial: Option<&'e Argument<'a>>,
    this_argument: Option<&'e Argument<'a>>,
    seedless: bool,
    arrow: &'e ArrowFunctionExpression<'a>,
    names: Vec<String>,
    bounded_by_array: bool,
    changes: bool,
    visits_undefined: bool,
    unverified_element: bool,
    narrowed_on_word: bool,
}

/// What the statement run for each position of a callback loop is made of.
struct StepParts<'r> {
    body: h::Stmt,
    present: h::Expr,
    guarded: Option<(h::Stmt, Vec<h::Binding>)>,
    live_guard: bool,
    result: &'r Option<h::Binding>,
    array: &'r h::Binding,
    position: &'r h::Binding,
    visits_undefined: bool,
    changes: bool,
    typed_receiver: bool,
}

/// The facts the per-element statement of a callback loop depends on.
#[derive(Clone, Copy)]
struct StepFlags {
    typed_receiver: bool,
    visits_undefined: bool,
    unverified_element: bool,
    early_returns: bool,
    arrow_span: oxc_span::Span,
}

/// What a walk of one statement has evaluated so far that a loop moved in front of the statement
/// would have to stay clear of: `effectful` is code that runs where it is written (a call, an
/// assignment), `reads` is a value that the loop could change.
#[derive(Clone, Copy, Default)]
struct Order {
    effectful: bool,
    reads: bool,
    /// A local that `reads` leaves out was read: only a write that stands in this function,
    /// outside any nested one, can still change it.
    locals: bool,
}

fn is_comparison(expression: &Expression<'_>) -> bool {
    match expression.get_inner_expression() {
        Expression::BinaryExpression(binary) => {
            binary.operator.is_equality() || binary.operator.is_compare()
        }
        Expression::SequenceExpression(sequence) => {
            sequence.expressions.last().is_some_and(is_comparison)
        }
        _ => false,
    }
}

/// Whether `expression` itself, not a function inside it, writes a plain name. Its receiver and
/// arguments are lowered with its loop, so such a write would move in front of an earlier read.
fn writes_a_name(expression: &Expression<'_>) -> bool {
    struct Writes(bool);
    impl<'a> Visit<'a> for Writes {
        fn visit_expression(&mut self, expression: &Expression<'a>) {
            match source_action::action(expression) {
                SourceAction::WriteName(_) | SourceAction::WritePattern => self.0 = true,
                // A function body runs where it is called, which is an effect there.
                SourceAction::Arrow => return,
                SourceAction::Function => {
                    self.0 |= matches!(expression, Expression::ClassExpression(_));
                    return;
                }
                SourceAction::Nothing
                | SourceAction::Select
                | SourceAction::Read(_)
                | SourceAction::Convert(_)
                | SourceAction::Call(_)
                | SourceAction::Construct
                | SourceAction::Write
                | SourceAction::Suspend => {}
            }
            walk::walk_expression(self, expression);
        }
    }
    let mut writes = Writes(false);
    writes.visit_expression(expression);
    writes.0
}

/// A callback call found in a statement, with the parts the lowering needs.
struct Found<'e, 'a> {
    call: &'e CallExpression<'a>,
    member: &'e StaticMemberExpression<'a>,
    fact: ArrayCallback,
}

/// The key of a call in the map of hoisted results. Why not the start of the call: in
/// `xs.filter(f).join(",")` both calls start at `xs`, and the result of the inner one would be
/// taken for the outer one's value. The property name of a method call is unique to it.
pub(super) fn hoist_key(call: &CallExpression<'_>) -> u32 {
    match &call.callee {
        Expression::StaticMemberExpression(member) => member.property.span.start,
        _ => call.span.start,
    }
}

/// The key of the join loop that stands for the text of an array operand in the map of hoisted
/// results. The high bit keeps it apart from the keys of calls, which are source offsets.
pub(super) fn text_key(operand: &Expression<'_>) -> u32 {
    operand.span().end | 0x8000_0000
}

struct RegexpReplaceCaptures<'a> {
    param_names: &'a [(String, ReplaceCallbackParam)],
    subject: &'a h::Binding,
    found: &'a h::Binding,
    cursor: &'a h::Binding,
    start: &'a h::Binding,
    end: &'a h::Binding,
    span: oxc_span::Span,
}

impl Builder<'_> {
    pub(super) fn next_expression_id(&mut self) -> h::ExprId {
        let id = h::ExprId(self.next_expr);
        self.next_expr += 1;
        id
    }

    pub(super) fn synthetic(&mut self, kind: h::ExprKind, span: oxc_span::Span) -> h::Expr {
        let id = self.next_expression_id();
        h::Expr {
            id,
            origin: Self::origin(span),
            kind,
        }
    }
    pub(super) fn next_statement_id(&mut self) -> h::StmtId {
        let id = h::StmtId(self.next_stmt);
        self.next_stmt += 1;
        id
    }

    pub(super) fn synthetic_statement(
        &mut self,
        kind: h::StmtKind,
        span: oxc_span::Span,
    ) -> h::Stmt {
        let id = self.next_statement_id();
        h::Stmt {
            id,
            origin: Self::origin(span),
            kind,
        }
    }
    pub(super) fn declare(
        &mut self,
        binding: &h::Binding,
        value: h::Expr,
        span: oxc_span::Span,
    ) -> h::Stmt {
        self.synthetic_statement(
            h::StmtKind::Declare(vec![h::Declaration {
                binding: binding.clone(),
                initializer: value,
            }]),
            span,
        )
    }
    pub(super) fn read(&mut self, binding: &h::Binding, span: oxc_span::Span) -> h::Expr {
        self.synthetic(h::ExprKind::Local(binding.id), span)
    }
    pub(super) fn literal(&mut self, literal: h::Literal, span: oxc_span::Span) -> h::Expr {
        self.synthetic(h::ExprKind::Literal(literal), span)
    }
    /// `binding = value` as an expression.
    pub(super) fn assign_value(
        &mut self,
        binding: &h::Binding,
        value: h::Expr,
        span: oxc_span::Span,
    ) -> h::Expr {
        self.synthetic(
            h::ExprKind::Assign {
                operator: h::AssignmentOperator::Assign,
                target: h::Place::Local(binding.id),
                value: Box::new(value),
            },
            span,
        )
    }

    pub(super) fn assign(
        &mut self,
        binding: &h::Binding,
        value: h::Expr,
        span: oxc_span::Span,
    ) -> h::Stmt {
        let assignment = self.assign_value(binding, value, span);
        self.synthetic_statement(h::StmtKind::Eval(assignment), span)
    }

    fn found<'e, 'a>(&self, expression: &'e Expression<'a>) -> Option<Found<'e, 'a>> {
        let Expression::CallExpression(call) = expression.without_parentheses() else {
            return None;
        };
        let Expression::StaticMemberExpression(member) = &call.callee else {
            return None;
        };
        let &fact = self
            .checked
            .host_calls
            .array_callback_calls
            .get(&Site::of_oxc(member))?;
        Some(Found { call, member, fact })
    }

    /// `array.forEach(callback)` as a statement: its loop, when it is a call this lowering admits.
    pub(super) fn array_for_each(
        &mut self,
        expression: &Expression<'_>,
    ) -> Result<Option<h::StmtKind>> {
        let Some(found) = self.found(expression) else {
            return Ok(None);
        };
        if !statement_callback(found.fact.method) {
            return Ok(None);
        }
        // `xs.map(f).forEach(g)`: the loops of the receiver run first, in this statement's block.
        let earlier = self.hoist_expression(&found.member.object)?;
        let lowered = if found.fact.method == ArrayCallbackMethod::Sort {
            let sorted = self.array_sort(&found)?;
            CallbackLoop {
                bindings: sorted.bindings,
                statements: sorted.statements,
                result: None,
            }
        } else {
            self.callback_loop(&found)?
        };
        let Some(mut block) = earlier else {
            return Ok(Some(h::StmtKind::Block(h::Block {
                bindings: lowered.bindings,
                statements: lowered.statements,
            })));
        };
        block.bindings.extend(lowered.bindings);
        block.statements.extend(lowered.statements);
        Ok(Some(h::StmtKind::Block(h::Block {
            bindings: block.bindings,
            statements: block.statements,
        })))
    }

    /// The loop for the `some`, `every` or `filter` call that `statement` evaluates first, and
    /// the substitution of its result: the statement is lowered afterwards and reads the result
    /// binding where the call was. Only a call that is evaluated before anything else in the
    /// statement can move in front of it without changing the order of effects.
    pub(super) fn hoist_callback(
        &mut self,
        statement: &Statement<'_>,
    ) -> Result<Option<CallbackLoop>> {
        let candidate = match statement {
            Statement::VariableDeclaration(declaration) => {
                match declaration.declarations.as_slice() {
                    [only] => only.init.as_ref(),
                    _ => None,
                }
            }
            Statement::ReturnStatement(statement) => statement.argument.as_ref(),
            Statement::IfStatement(statement) => Some(&statement.test),
            // The iterated expression is evaluated once, before the first iteration.
            Statement::ForOfStatement(statement) => Some(&statement.right),
            Statement::ExpressionStatement(statement) => {
                match statement.expression.without_parentheses() {
                    expression
                        if self.is_promise_executor(expression)
                            || matches!(expression, Expression::AwaitExpression(awaited)
                        if self.is_promise_executor(&awaited.argument)) =>
                    {
                        Some(&statement.expression)
                    }
                    Expression::CallExpression(call)
                        if matches!(&call.callee,
                    Expression::StaticMemberExpression(member)
                    if self.checked.host_calls.then_cells.contains_key(&Site::of_oxc(member))) =>
                    {
                        Some(&statement.expression)
                    }
                    expression if self.is_live_next(expression) => Some(&statement.expression),
                    _ if self.is_regexp_replace_callback(&statement.expression) => {
                        Some(&statement.expression)
                    }
                    // Discarding a result does not discard its evaluation: the shared
                    // walk chooses whether the root has a statement owner or a value prelude.
                    _ => return self.hoist_expression_from(&statement.expression, true),
                }
            }
            _ => None,
        };
        match candidate {
            Some(expression) => self.hoist_expression(expression),
            None => Ok(None),
        }
    }

    /// The loops of the callback calls that `expression` evaluates, in front of the statement:
    /// `xs.filter(f).map(g).join(",")` along its receivers, innermost first, and the calls in
    /// later operands, arguments and assignment values (`this.xs = this.xs.filter(f)`,
    /// `total(xs.map(g))`, `"x" + xs.join(",")`). Each loop reads the result binding of the one
    /// before it. A call between two loops is lowered where it is written, after the loop it reads
    /// and before the next, which is the order ECMAScript evaluates them in.
    pub(super) fn hoist_expression(
        &mut self,
        expression: &Expression<'_>,
    ) -> Result<Option<CallbackLoop>> {
        self.hoist_expression_from(expression, false)
    }

    /// `hoist_expression` for an expression whose value is discarded (a statement): `skip_root`
    /// leaves a root call to its statement form, if it has one. Checked result-producing
    /// array callbacks still use the normal ordered prelude and result substitution.
    pub(super) fn hoist_expression_from(
        &mut self,
        expression: &Expression<'_>,
        skip_root: bool,
    ) -> Result<Option<CallbackLoop>> {
        let mut combined = None;
        self.hoist_walk(expression, &mut Order::default(), &mut combined, skip_root)?;
        Ok(combined)
    }

    /// The loops of the callback calls in the condition of a `while` or `for`, which has to run
    /// them on every test. The condition is lowered by `tested_body`, after them.
    pub(super) fn hoist_loop_test(
        &mut self,
        test: &Expression<'_>,
    ) -> Result<Option<(CallbackLoop, h::Expr)>> {
        let Some(lowered) = self.hoist_expression(test)? else {
            return Ok(None);
        };
        let test = self.expr(test)?;
        Ok(Some((lowered, test)))
    }

    /// The body of a loop whose condition needed loops of its own: they run at the top of every
    /// iteration, then the condition ends the loop. Why `while (true)`: `continue` and the end of
    /// the body both return to the top, where the condition is evaluated afresh.
    pub(super) fn tested_body(
        &mut self,
        (lowered, test): (CallbackLoop, h::Expr),
        body: h::Stmt,
        span: oxc_span::Span,
    ) -> (h::Expr, h::Stmt) {
        let negated = self.synthetic(
            h::ExprKind::Unary {
                operator: h::UnaryOperator::LogicalNot,
                argument: Box::new(test),
            },
            span,
        );
        let leave = self.synthetic_statement(h::StmtKind::Break, span);
        let check = self.synthetic_statement(
            h::StmtKind::If {
                test: negated,
                yes: Box::new(leave),
                no: None,
            },
            span,
        );
        let mut statements = lowered.statements;
        statements.push(check);
        statements.push(body);
        let block = self.synthetic_statement(
            h::StmtKind::Block(h::Block {
                bindings: lowered.bindings,
                statements,
            }),
            span,
        );
        let always = self.literal(h::Literal::Boolean(true), span);
        (always, block)
    }

    fn is_regexp_replace_callback(&self, expression: &Expression<'_>) -> bool {
        self.regexp_replace_operands(expression).is_some()
    }

    /// The receiver and replacement of a checked literal-regexp callback call.
    fn regexp_replace_operands<'e, 'a>(
        &self,
        expression: &'e Expression<'a>,
    ) -> Option<(&'e Expression<'a>, &'e Expression<'a>)> {
        let Expression::CallExpression(call) = expression.without_parentheses() else {
            return None;
        };
        if call.optional || call.type_arguments.is_some() {
            return None;
        }
        let Expression::StaticMemberExpression(member) = &call.callee else {
            return None;
        };
        if member.optional {
            return None;
        }
        let site = Site::of_oxc_call(call);
        if !self.checked.regexp_string_replaces.contains(&site)
            && !self.checked.regexp_string_replace_alls.contains(&site)
        {
            return None;
        }
        let [pattern, replacement] = call.arguments.as_slice() else {
            return None;
        };
        let replacement = replacement.as_expression()?;
        (pattern.as_expression().is_some()
            && self.constant_pattern(&site).is_some()
            && matches!(
                replacement,
                Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_)
            ))
        .then_some((&member.object, replacement))
    }

    fn hoisted_expression_has_effects(&self, node: &Expression<'_>) -> bool {
        let mut effects = Effects::new(self.checked, self.generated);
        if let Some((subject, replacement)) = self.regexp_replace_operands(node) {
            // The checked operation walks a fresh literal regexp. Its receiver and callback,
            // unlike the matcher itself, may run code that changes an earlier read.
            effects.visit_expression(subject);
            match replacement {
                Expression::ArrowFunctionExpression(arrow) => {
                    effects.visit_arrow_function_expression(arrow);
                }
                Expression::FunctionExpression(function) => {
                    walk::walk_function(&mut effects, function, oxc_semantic::ScopeFlags::Function);
                }
                _ => return true,
            }
        } else if let Some(list) = self.collection_source(node) {
            // The collection the loop fills is new, so only evaluating its list can change anything.
            effects.visit_expression(list);
        } else {
            effects.visit_expression(node);
        }
        effects.found
    }

    fn hoist_step(
        &mut self,
        node: &Expression<'_>,
        st: &mut Order,
        before: Order,
        combined: &mut Option<CallbackLoop>,
    ) -> Result<bool> {
        // A loop moves in front of what the statement evaluates before the call. That is the
        // same order when nothing before it has an effect, and when what it reads cannot be
        // changed by the loop. Why `before` and not `st`: the receiver and the arguments of the
        // call are lowered with its loop, so what they evaluate does not come before it.
        if before.effectful || before.locals && writes_a_name(node) {
            return Ok(false);
        }
        // The loop of a live iterator changes the position of that iterator and nothing else, which
        // nothing evaluated before it reads.
        if before.reads && !self.is_live_next(node) && self.hoisted_expression_has_effects(node) {
            return Ok(false);
        }
        let Some(lowered) = self.hoist_one(node)? else {
            return Ok(false);
        };
        Self::append_loop(combined, lowered);
        *st = Order {
            reads: true,
            ..before
        };
        Ok(true)
    }

    /// The loop that builds the array a consumer takes for the keys or entries iterator
    /// `source`, under the same conditions as `hoist_step`. Why `receiver`: the loop runs no
    /// code of the program but what names the array.
    fn hoist_iterator(
        &mut self,
        source: &Expression<'_>,
        st: &mut Order,
        before: Order,
        combined: &mut Option<CallbackLoop>,
    ) -> Result<()> {
        if let Some(declaration) = self.held_iterator_consumer(source) {
            if before.effectful || before.locals && writes_a_name(source) {
                return Ok(());
            }
            let lowered = self.hoist_held_iterator_positions(declaration, source.span())?;
            Self::append_loop(combined, lowered);
            *st = Order {
                reads: true,
                ..before
            };
            return Ok(());
        }
        let Some(receiver) = self.array_iterator_receiver(source) else {
            return Ok(());
        };
        if before.effectful || before.locals && writes_a_name(source) {
            return Ok(());
        }
        let mut effects = Effects::new(self.checked, self.generated);
        effects.visit_expression(receiver);
        if before.reads && effects.found {
            return Ok(());
        }
        if let Some(lowered) = self.hoist_array_positions(source)? {
            Self::append_loop(combined, lowered);
            *st = Order {
                reads: true,
                ..before
            };
        }
        Ok(())
    }

    fn append_loop(combined: &mut Option<CallbackLoop>, lowered: CallbackLoop) {
        match combined {
            None => *combined = Some(lowered),
            Some(earlier) => {
                earlier.bindings.extend(lowered.bindings);
                earlier.statements.extend(lowered.statements);
                if lowered.result.is_some() {
                    earlier.result = lowered.result;
                }
            }
        }
    }

    /// Walks `expression` in the order ECMAScript evaluates it and hoists each call it can.
    /// `st` records what has been evaluated by the time the node is reached, so a call after
    /// something with an effect keeps the diagnostic instead of moving in front of that effect.
    fn hoist_walk(
        &mut self,
        expression: &Expression<'_>,
        st: &mut Order,
        combined: &mut Option<CallbackLoop>,
        skip_root: bool,
    ) -> Result<()> {
        let before = *st;
        let after_effects = std::mem::take(&mut self.text_after_effects);
        self.hoist_walk_children(expression, st, combined, skip_root)?;
        // An array of numbers that a template or `+` converts to text: its `join()` loop, after
        // the loops of what the operand itself evaluates.
        if let Some(&fact) = self.checked.host_calls.array_text_at(expression.span())
            && !before.effectful
            && !after_effects
            && !(before.locals && writes_a_name(expression))
        {
            if before.reads {
                let mut effects = Effects::new(self.checked, self.generated);
                effects.visit_expression(expression);
                if effects.found {
                    return Ok(());
                }
            }
            let lowered = self.text_loop(expression, fact)?;
            let result = lowered
                .result
                .as_ref()
                .ok_or_else(|| anyhow::anyhow!("a text loop has a result"))?;
            self.hoisted.insert(text_key(expression), result.id);
            Self::append_loop(combined, lowered);
            *st = Order {
                reads: true,
                ..before
            };
        }
        Ok(())
    }

    /// Walk a call's receiver, its checked callback prelude and remaining
    /// arguments under the same order state as the surrounding expression.
    fn hoist_walk_call(
        &mut self,
        at: &Expression<'_>,
        call: &CallExpression<'_>,
        st: &mut Order,
        combined: &mut Option<CallbackLoop>,
        skip_root: bool,
    ) -> Result<()> {
        let before = *st;
        if call.optional {
            st.effectful = true;
            return Ok(());
        }
        let found = self.found(at);
        let callback = found.is_some();
        // The root of a discarded statement still evaluates its checked
        // callback. Only actual statement-owned operations bypass this
        // prelude; join is not a callback and retains its existing path.
        let skip_root = skip_root
            && !found.is_some_and(|found| {
                found.fact.method != ArrayCallbackMethod::Join
                    && !statement_callback(found.fact.method)
            });
        match &call.callee {
            Expression::StaticMemberExpression(member) if !member.optional => {
                // The receiver of a call lowered by a statement form of its own is
                // hoisted by that form.
                if !(skip_root && callback) {
                    self.hoist_walk(&member.object, st, combined, false)?;
                }
            }
            Expression::Identifier(_) => {}
            _ => {
                if !skip_root {
                    self.hoist_step(at, st, before, combined)?;
                }
                st.effectful = true;
                return Ok(());
            }
        }
        if !skip_root && self.hoist_step(at, st, before, combined)? {
            return Ok(());
        }
        if !callback {
            let copies = self
                .checked
                .host_calls
                .array_from_calls
                .contains(&Site::of_oxc_call(call));
            for argument in &call.arguments {
                let before = *st;
                match argument {
                    Argument::SpreadElement(spread) => {
                        self.hoist_walk(&spread.argument, st, combined, false)?;
                        self.hoist_iterator(&spread.argument, st, before, combined)?;
                        st.effectful = true;
                    }
                    _ => {
                        let argument = argument.to_expression();
                        self.hoist_walk(argument, st, combined, false)?;
                        if copies {
                            self.hoist_iterator(argument, st, before, combined)?;
                        }
                    }
                }
            }
        }
        st.effectful = true;
        Ok(())
    }

    fn hoist_walk_children(
        &mut self,
        expression: &Expression<'_>,
        st: &mut Order,
        combined: &mut Option<CallbackLoop>,
        skip_root: bool,
    ) -> Result<()> {
        let at = expression.without_parentheses();
        let before = *st;
        match at {
            Expression::TSAsExpression(inner) => {
                return self.hoist_walk(&inner.expression, st, combined, skip_root);
            }
            Expression::TSNonNullExpression(inner) => {
                return self.hoist_walk(&inner.expression, st, combined, skip_root);
            }
            Expression::TSSatisfiesExpression(inner) => {
                return self.hoist_walk(&inner.expression, st, combined, skip_root);
            }
            Expression::TSTypeAssertion(inner) => {
                return self.hoist_walk(&inner.expression, st, combined, skip_root);
            }
            Expression::TSInstantiationExpression(inner) => {
                return self.hoist_walk(&inner.expression, st, combined, skip_root);
            }
            Expression::CallExpression(call) => {
                self.hoist_walk_call(at, call, st, combined, skip_root)?;
            }
            Expression::StaticMemberExpression(member) => {
                if member.optional {
                    st.effectful = true;
                    return Ok(());
                }
                self.hoist_walk(&member.object, st, combined, false)?;
                if crate::tsnormalize::reads_getter(member, self.checked, self.generated) {
                    st.effectful = true;
                } else if !self.hoist_step(at, st, before, combined)? {
                    st.reads = true;
                }
            }
            Expression::ComputedMemberExpression(member) => {
                if member.optional {
                    st.effectful = true;
                    return Ok(());
                }
                if self.needs_held_key(member, UnionKeyUse::Read) {
                    self.hoist_held_key(at, member, UnionKeyUse::Read, st, combined)?;
                    return Ok(());
                }
                self.hoist_walk(&member.object, st, combined, false)?;
                if !self.hoist_step(at, st, before, combined)? {
                    self.hoist_walk(&member.expression, st, combined, false)?;
                    st.reads = true;
                }
            }
            Expression::ObjectExpression(object) => {
                // Ordinary record initializers evaluate their values left to right. Reuse the
                // same read/effect ordering as other expressions; do not move callbacks across
                // evaluation of computed keys, prototype setters, or spread properties.
                for item in &object.properties {
                    match item {
                        ObjectPropertyKind::ObjectProperty(property)
                            if property.kind == PropertyKind::Init
                                && !property.computed
                                && !property.method
                                && property_name(&property.key)
                                    .is_some_and(|name| name != "__proto__") =>
                        {
                            self.hoist_walk(&property.value, st, combined, false)?;
                        }
                        _ => st.effectful = true,
                    }
                }
            }
            Expression::ArrayExpression(list) => {
                // The literal itself may be the entries of a Map that a loop builds. Otherwise its
                // items and spread lists are evaluated left to right, and a spread copies its list
                // at that point, so a later loop that changes anything stays behind it.
                if !self.hoist_step(at, st, before, combined)? {
                    for item in &list.elements {
                        match item {
                            ArrayExpressionElement::SpreadElement(spread) => {
                                let before = *st;
                                self.hoist_walk(&spread.argument, st, combined, false)?;
                                self.hoist_iterator(&spread.argument, st, before, combined)?;
                                st.reads = true;
                            }
                            ArrayExpressionElement::Elision(_) => {}
                            _ => {
                                if let Some(item) = item.as_expression() {
                                    self.hoist_walk(item, st, combined, false)?;
                                }
                            }
                        }
                    }
                }
            }
            Expression::BinaryExpression(binary) => {
                // `a + b` converts `a` after `b` is evaluated, so an effect of `b` shows in the
                // text of an array `a`.
                let mut effects = Effects::new(self.checked, self.generated);
                effects.visit_expression(&binary.right);
                self.text_after_effects = effects.found;
                self.hoist_walk(&binary.left, st, combined, false)?;
                self.text_after_effects = false;
                self.hoist_walk(&binary.right, st, combined, false)?;
                st.effectful |= runs_primitive_conversion(self.checked, &binary.left)
                    || runs_primitive_conversion(self.checked, &binary.right);
                // `in` reads what the object holds, which a loop can change even when its name is
                // never assigned again.
                st.reads |= binary.operator == oxc_syntax::operator::BinaryOperator::In;
                // A conversion reads what an object holds, as `in` does.
                if !binary.operator.is_equality() {
                    st.reads |= self.may_hold_contents(&binary.left)
                        || self.may_hold_contents(&binary.right);
                }
            }
            Expression::UnaryExpression(unary) => {
                if unary.operator == oxc_syntax::operator::UnaryOperator::Delete {
                    st.effectful = true;
                } else {
                    self.hoist_walk(&unary.argument, st, combined, false)?;
                    st.reads |=
                        unary.operator.is_arithmetic() && self.may_hold_contents(&unary.argument);
                }
            }
            Expression::TemplateLiteral(template) => {
                for part in &template.expressions {
                    self.hoist_walk(part, st, combined, false)?;
                    st.effectful |= runs_primitive_conversion(self.checked, part);
                    st.reads |= self.may_hold_contents(part);
                }
            }
            Expression::LogicalExpression(_) | Expression::ConditionalExpression(_) => {
                let (first, coalesce) = match at {
                    Expression::LogicalExpression(logical) => (
                        &logical.left,
                        logical.operator == oxc_syntax::operator::LogicalOperator::Coalesce,
                    ),
                    Expression::ConditionalExpression(conditional) => (&conditional.test, false),
                    _ => unreachable!("matched above"),
                };
                self.hoist_walk(first, st, combined, false)?;
                if !before.effectful
                    && !coalesce
                    && !(before.locals && writes_a_name(at))
                    && let Some(guarded) = self.hoist_guarded(at, before, skip_root)?
                {
                    Self::append_loop(combined, guarded);
                }
                let mut effects = Effects::new(self.checked, self.generated);
                effects.visit_expression(at);
                st.effectful |= effects.found;
                st.reads = true;
            }
            Expression::AwaitExpression(awaited) => {
                self.hoist_walk(&awaited.argument, st, combined, false)?;
                if !self.hoist_step(at, st, before, combined)? {
                    st.effectful = true;
                }
            }
            Expression::NewExpression(new) => {
                if let Some(list) = self.collection_source(at) {
                    let before = *st;
                    self.hoist_walk(list, st, combined, false)?;
                    self.hoist_iterator(list, st, before, combined)?;
                }
                if !self.hoist_step(at, st, before, combined)? {
                    for argument in &new.arguments {
                        match argument.as_expression() {
                            Some(argument) => self.hoist_walk(argument, st, combined, false)?,
                            None => st.effectful = true,
                        }
                    }
                    st.effectful = true;
                }
            }
            // A write to a record by a key of a union of literals holds a receiver or key that
            // runs code, as a read does. A plain assignment discarded as the statement root is
            // lowered by `union_key_write`, which holds the same operands itself.
            Expression::AssignmentExpression(assignment)
                if (assignment.operator != oxc_syntax::operator::AssignmentOperator::Assign
                    || !skip_root)
                    && let AssignmentTarget::ComputedMemberExpression(target) =
                        &assignment.left
                    && self.needs_held_key(target, UnionKeyUse::PresentOnly) =>
            {
                self.hoist_held_key(at, target, UnionKeyUse::PresentOnly, st, combined)?;
                self.hoist_walk(&assignment.right, st, combined, false)?;
                st.effectful = true;
            }
            Expression::UpdateExpression(update)
                if let SimpleAssignmentTarget::ComputedMemberExpression(target) =
                    &update.argument
                    && self.needs_held_key(target, UnionKeyUse::PresentOnly) =>
            {
                self.hoist_held_key(at, target, UnionKeyUse::PresentOnly, st, combined)?;
                st.effectful = true;
            }
            Expression::AssignmentExpression(assignment) => {
                use oxc_syntax::operator::AssignmentOperator as Op;
                if assignment.operator.is_logical() {
                    st.effectful = true;
                    return Ok(());
                }
                match &assignment.left {
                    AssignmentTarget::AssignmentTargetIdentifier(_) => {}
                    AssignmentTarget::StaticMemberExpression(target) => {
                        self.hoist_walk(&target.object, st, combined, false)?;
                    }
                    AssignmentTarget::ComputedMemberExpression(target) => {
                        self.hoist_walk(&target.object, st, combined, false)?;
                        self.hoist_walk(&target.expression, st, combined, false)?;
                    }
                    _ => {
                        st.effectful = true;
                        return Ok(());
                    }
                }
                if assignment.operator != Op::Assign {
                    match &assignment.left {
                        AssignmentTarget::AssignmentTargetIdentifier(target) => {
                            self.read_name(target, st);
                        }
                        _ => st.reads = true,
                    }
                    // A getter is project code that runs before the right side.
                    if let AssignmentTarget::StaticMemberExpression(target) = &assignment.left
                        && crate::tsnormalize::reads_getter(target, self.checked, self.generated)
                    {
                        st.effectful = true;
                    }
                }
                self.hoist_walk(&assignment.right, st, combined, false)?;
                st.effectful = true;
            }
            Expression::Identifier(name) => self.read_name(name, st),
            // Making a function runs none of it.
            Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_) => {}
            // Arrays and objects are walked above, so what is left here reads nothing a loop
            // changes.
            _ if reads_only(at) => {}
            _ => {
                if !self.hoist_step(at, st, before, combined)? {
                    st.effectful = true;
                }
            }
        }
        Ok(())
    }

    /// `find` and `findIndex` pass a hole to the callback as `undefined`, so for a callback
    /// that reads a member of an object element Node throws at a hole. The compiler cannot
    /// raise that: it needs the element proved present, which the range proofs give a read
    /// bounded by the array's own `.length` (a snapshot of it is not recognised). When the
    /// callback cannot change the length the two bounds are the same, so the loop uses the
    /// array's and the element is declared present, or the program is refused.
    /// Also returns whether the callback may change the length of the array.
    fn bounded_by_array(
        &self,
        arrow: &ArrowFunctionExpression<'_>,
        method: ArrayCallbackMethod,
        element_type: h::ValueType,
    ) -> (bool, bool) {
        let string_element = element_type.payload
            == Some(h::PayloadKind::Scalar(h::ScalarKind::String))
            && !element_type.nullable();
        let first = match arrow.params.items.first().map(|p| &p.pattern) {
            Some(BindingPattern::BindingIdentifier(name)) => name.symbol_id.get(),
            _ => None,
        };
        let mut calls = MayChangeLength {
            builder: self,
            checked: self.checked,
            generated: self.generated,
            changes: false,
        };
        // A default runs inside the walk like the body.
        for parameter in &arrow.params.items {
            if let Some(default) = &parameter.initializer {
                calls.visit_expression(default);
            }
        }
        match &arrow.body {
            ArrowFunctionBody::FunctionBody(block) => calls.visit_function_body(block),
            expression => {
                if let Some(expression) = expression.as_expression() {
                    calls.visit_expression(expression);
                }
            }
        }
        let bounded = matches!(
            method,
            ArrayCallbackMethod::Find | ArrayCallbackMethod::FindIndex
        ) && !calls.changes
            // An optional binding must retain the flag even within the live bounds.
            && !element_type.undefined
            && (!matches!(element_type.payload, Some(h::PayloadKind::Scalar(_)))
                // A string element is declared present when the callback calls a method of it,
                // which Node would throw on at a hole; elsewhere an absent string is handled.
                || first.is_some_and(|element| {
                    string_element && receiver_use(&arrow.body, &self.normalized.scoping, element)
                }));
        (bounded, calls.changes)
    }

    /// The binding of the parameter the method passes at `position`, in `scope` under the name
    /// the callback gives it. One it does not name keeps a binding the body cannot read.
    fn parameter_binding(
        &mut self,
        names: &[String],
        position: usize,
        declared: h::ValueType,
        scope: &mut HashMap<String, h::Binding>,
    ) -> h::Binding {
        let name = names.get(position);
        let binding = self.binding(name.map_or("__unnamed", String::as_str), declared, true);
        if let Some(name) = name {
            scope.insert(name.clone(), binding.clone());
        }
        binding
    }

    /// Evaluates the receiver and the key of `record[key]` in front of the statement.
    fn hoist_held_key(
        &mut self,
        at: &Expression<'_>,
        member: &ComputedMemberExpression<'_>,
        usage: UnionKeyUse,
        st: &mut Order,
        combined: &mut Option<CallbackLoop>,
    ) -> Result<()> {
        let before = *st;
        self.hoist_walk(&member.object, st, combined, false)?;
        self.hoist_walk(&member.expression, st, combined, false)?;
        // Why nothing before it: the key may call anything, so what the statement evaluated or
        // read earlier would then see its effects out of order.
        if !before.effectful
            && !before.reads
            && !(before.locals && writes_a_name(at))
            && !self.in_guarded_branch
        {
            let held = self.hold_record_key(member, usage)?;
            Self::append_loop(combined, held);
        }
        *st = Order {
            reads: true,
            ..before
        };
        Ok(())
    }

    /// The body of a `reduce` without an initial value: the first present element becomes the
    /// accumulator without calling the callback, every later one runs the callback.
    fn seed_reduce(
        &mut self,
        later: h::Stmt,
        seeded: &h::Binding,
        result: &h::Binding,
        item: &h::Binding,
        span: oxc_span::Span,
    ) -> h::Stmt {
        let first = self.binding("__first", item.declared, false);
        let fetched = self.read(item, span);
        let take = self.declare(&first, fetched, span);
        let value = self.read(&first, span);
        let store = self.assign(result, value, span);
        let yes = self.literal(h::Literal::Boolean(true), span);
        let mark = self.assign(seeded, yes, span);
        let seed = self.synthetic_statement(
            h::StmtKind::Block(h::Block {
                bindings: vec![first],
                statements: vec![take, store, mark],
            }),
            span,
        );
        let test = self.read(seeded, span);
        self.synthetic_statement(
            h::StmtKind::If {
                test,
                yes: Box::new(later),
                no: Some(Box::new(seed)),
            },
            span,
        )
    }

    /// The value a result binding holds before its loop has run: only a type with an obvious empty
    /// value has one, any other result keeps the diagnostic.
    pub(super) fn empty_value(
        &mut self,
        ty: h::ValueType,
        span: oxc_span::Span,
    ) -> Result<h::Expr> {
        let kind = match ty.payload {
            // A result that may be `undefined` starts as `undefined`, which is also what a branch
            // that does not run leaves nobody to read.
            _ if ty.undefined && ty.payload.is_some() => {
                h::ExprKind::Literal(h::Literal::Undefined)
            }
            // A result that may be `null` but never `undefined` starts as `null`: the loop sets it
            // before anything reads it (a seedless `reduce` seeds it from the first element).
            _ if ty.null && !ty.undefined && ty.payload.is_some() => {
                h::ExprKind::Literal(h::Literal::Null)
            }
            _ if ty.nullable() => {
                typeudon_hir::bail_unsupported!(
                    "a callback method under a condition has a result that may be absent"
                )
            }
            Some(h::PayloadKind::Scalar(h::ScalarKind::Number)) => {
                h::ExprKind::Literal(h::Literal::Number(0.0))
            }
            Some(h::PayloadKind::Scalar(h::ScalarKind::Boolean)) => {
                h::ExprKind::Literal(h::Literal::Boolean(false))
            }
            Some(h::PayloadKind::Scalar(h::ScalarKind::String)) => {
                h::ExprKind::Literal(h::Literal::String(String::new()))
            }
            Some(h::PayloadKind::Array(element)) => h::ExprKind::Array {
                element,
                items: Vec::new(),
            },
            _ => typeudon_hir::bail_unsupported!(
                "a callback method under a condition has a result of this type"
            ),
        };
        Ok(self.synthetic(kind, span))
    }

    /// The loops of the callback calls in a branch that `expression` evaluates only sometimes:
    /// the right operand of `&&` and `||`, and the two arms of `?:`. Each loop runs under the
    /// condition that decides the branch, which is evaluated once more where the expression is
    /// lowered; that is not observable when the condition and the branch have no effects.
    /// Otherwise the condition is held in a temporary that both read, which needs that nothing
    /// was read before the expression: the loop could change what that was. Why not
    /// evaluate the loop unconditionally: the branch may exist only because the condition holds
    /// (`xs.length > 0 && xs.some(f)`), and the callback could fault or take long otherwise.
    fn hoist_guarded(
        &mut self,
        expression: &Expression<'_>,
        before: Order,
        discarded: bool,
    ) -> Result<Option<CallbackLoop>> {
        let branches: Vec<(&Expression<'_>, bool, &Expression<'_>)> = match expression {
            Expression::LogicalExpression(logical)
                if logical.operator != oxc_syntax::operator::LogicalOperator::Coalesce =>
            {
                vec![(
                    &logical.left,
                    logical.operator == oxc_syntax::operator::LogicalOperator::Or,
                    &logical.right,
                )]
            }
            Expression::ConditionalExpression(conditional) => vec![
                (&conditional.test, false, &conditional.consequent),
                (&conditional.test, true, &conditional.alternate),
            ],
            _ => return Ok(None),
        };
        let mut combined: Option<CallbackLoop> = None;
        // Every branch hangs on the one condition of the expression.
        let Some(&(condition, _, _)) = branches.first() else {
            return Ok(None);
        };
        let has_effects = |lowering: &Self, node: &Expression<'_>| {
            let mut effects = Effects {
                live_nexts: Some(&lowering.checked.set_iterators.live_nexts),
                ..Effects::new(lowering.checked, lowering.generated)
            };
            effects.visit_expression(node);
            effects.found
        };
        let mut effects = Effects::new(self.checked, self.generated);
        effects.visit_expression(condition);
        // A temporary is evaluated in front of everything the statement read before, so it
        // serves only when nothing was read.
        let held_type = self
            .checked
            .locals
            .condition_types
            .get(&Site::of_oxc_expr(condition))
            .copied()
            // A comparison is a boolean by its operator, which covers one the normalization
            // wrote, such as the test of `?.`, that has no checked type of its own.
            .or_else(|| {
                is_comparison(condition).then(|| h::ValueType::plain(h::ScalarKind::Boolean))
            })
            .filter(|_| !before.reads);
        if held_type.is_none() && effects.found {
            return Ok(None);
        }
        let mut loops = Vec::new();
        let mut hold = effects.found;
        for (condition, negate, branch) in branches {
            // Without a temporary only a branch with no effects can run ahead of the condition
            // being evaluated again; another keeps its diagnostic.
            let effectful = has_effects(self, branch);
            if held_type.is_none() && effectful {
                continue;
            }
            // Why not held here: the locals would live in the block that runs under the guard, and
            // the read is lowered outside it.
            let outer = std::mem::replace(&mut self.in_guarded_branch, true);
            // An arm of a discarded conditional is lowered as a statement, which prepares the
            // loops of its own `forEach` or `sort`, receiver included.
            let inner = branch.get_inner_expression();
            let statement_form = discarded
                && matches!(expression, Expression::ConditionalExpression(_))
                && (matches!(inner, Expression::ConditionalExpression(_))
                    || self
                        .found(inner)
                        .is_some_and(|found| statement_callback(found.fact.method)));
            let hoisted = self.hoist_expression_from(branch, statement_form);
            self.in_guarded_branch = outer;
            let Some(inner) = hoisted? else {
                continue;
            };
            // Why only a branch that got a loop: holding the condition loses what it narrows
            // where the whole expression is lowered.
            hold |= effectful;
            loops.push((condition, negate, inner));
        }
        let held = held_type
            .filter(|_| hold)
            .map(|declared| self.binding("__condition", declared, true));
        for (condition, negate, inner) in loops {
            let span = condition.span();
            // Why the condition again and not the temporary: what it narrows stays proven for
            // the reads of the loop. Only where it has no effects and no loop of an earlier arm
            // has run since it was first evaluated.
            let mut test = match &held {
                Some(binding) if effects.found || combined.is_some() => self.read(binding, span),
                _ => {
                    // Lowering the condition reads the results prepared for it; they are still
                    // needed where the whole expression is lowered.
                    let saved = (self.hoisted.clone(), self.held_operands.clone());
                    let value = self.expr(condition)?;
                    (self.hoisted, self.held_operands) = saved;
                    value
                }
            };
            if negate {
                test = self.synthetic(
                    h::ExprKind::Unary {
                        operator: h::UnaryOperator::LogicalNot,
                        argument: Box::new(test),
                    },
                    span,
                );
            }
            // A result is read after the `if`, while its declaration must stay in the block of the
            // loop: the loop assigns an outer binding that starts as the empty value of its type.
            let mut statements = inner.statements;
            let mut outer = Vec::new();
            let mut declarations = Vec::new();
            // The results and the conditions held inside the branch are read after the `if`.
            let inside = |id: &h::BindingId| inner.bindings.iter().find(|held| held.id == *id);
            let results: Vec<(u32, h::Binding)> = self
                .hoisted
                .iter()
                .filter_map(|(&key, id)| Some((key, inside(id)?.clone())))
                .collect();
            let conditions: Vec<((u32, u32), h::Binding)> = self
                .held_operands
                .iter()
                .filter_map(|(&key, id)| Some((key, inside(id)?.clone())))
                .collect();
            for (key, held) in results {
                let visible =
                    self.carry_out(&held, span, &mut declarations, &mut statements, &mut outer)?;
                self.hoisted.insert(key, visible);
            }
            for (key, held) in conditions {
                let visible =
                    self.carry_out(&held, span, &mut declarations, &mut statements, &mut outer)?;
                self.held_operands.insert(key, visible);
            }
            let body = self.synthetic_statement(
                h::StmtKind::Block(h::Block {
                    bindings: inner.bindings,
                    statements,
                }),
                span,
            );
            let guarded = self.synthetic_statement(
                h::StmtKind::If {
                    test,
                    yes: Box::new(body),
                    no: None,
                },
                span,
            );
            declarations.push(guarded);
            let lowered = CallbackLoop {
                bindings: outer,
                statements: declarations,
                result: None,
            };
            Self::append_loop(&mut combined, lowered);
        }
        if let Some(binding) = held
            && let Some(hoisted) = &mut combined
        {
            // The whole expression reads the temporary, not the condition again.
            let span = condition.span();
            let value = self.expr(condition)?;
            let declaration = self.declare(&binding, value, span);
            hoisted.statements.insert(0, declaration);
            hoisted.bindings.push(binding.clone());
            self.held_operands
                .insert((span.start, span.end), binding.id);
        }
        Ok(combined)
    }

    /// A binding declared outside a guarded block that takes the value `held` has at its end.
    fn carry_out(
        &mut self,
        held: &h::Binding,
        span: oxc_span::Span,
        declarations: &mut Vec<h::Stmt>,
        statements: &mut Vec<h::Stmt>,
        outer: &mut Vec<h::Binding>,
    ) -> Result<h::BindingId> {
        let empty = self.empty_value(held.declared, span)?;
        let visible = self.binding("__guarded", held.declared, true);
        declarations.push(self.declare(&visible, empty, span));
        let value = self.read(held, span);
        statements.push(self.assign(&visible, value, span));
        let id = visible.id;
        outer.push(visible);
        Ok(id)
    }

    fn regexp_slice(
        &mut self,
        text: &h::Binding,
        start: h::Expr,
        end: h::Expr,
        span: oxc_span::Span,
    ) -> h::Expr {
        let receiver = self.read(text, span);
        self.synthetic(
            h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::StringSlice),
                receiver: Some(Box::new(receiver)),
                arguments: vec![start, end],
            },
            span,
        )
    }

    fn regexp_found_index(
        &mut self,
        found: &h::Binding,
        cursor: &h::Binding,
        index: usize,
        span: oxc_span::Span,
    ) -> h::Expr {
        let array = self.read(found, span);
        let cursor = self.read(cursor, span);
        let offset = self.literal(h::Literal::Number(index as f64), span);
        let index = self.synthetic(
            h::ExprKind::Binary {
                operator: h::BinaryOperator::Addition,
                left: Box::new(cursor),
                right: Box::new(offset),
            },
            span,
        );
        let read = self.synthetic(h::ExprKind::boundary_checked_index(array, index), span);
        // The matcher returns one slot pair per capture for every match, so these positions are
        // present while the cursor is inside the found array.
        self.asserted_reads.insert(read.id);
        read
    }

    fn regexp_callback_block(
        &mut self,
        callback: &Expression<'_>,
        scope: HashMap<String, h::Binding>,
    ) -> Result<(h::Block, Option<h::Expr>)> {
        self.scopes.push(scope);
        let text = callback_body::CallbackResult::Value(h::ValueType::plain(h::ScalarKind::String));
        let lowered = match callback {
            Expression::ArrowFunctionExpression(arrow) => self.callback_body(arrow, text),
            Expression::FunctionExpression(function) => function
                .body
                .as_ref()
                .ok_or_else(|| anyhow::anyhow!("a replacement function has a body"))
                .and_then(|body| self.callback_statements(&body.statements, text, body.span)),
            _ => Err(anyhow::anyhow!("a replacement callback is a function")),
        };
        self.scopes.pop();
        lowered
    }

    fn regexp_replace_require_start(
        &mut self,
        start: &h::Binding,
        iteration_statements: &mut Vec<h::Stmt>,
        span: oxc_span::Span,
    ) {
        let start_read = self.read(start, span);
        let zero = self.literal(h::Literal::Number(0.0), span);
        let test = self.synthetic(
            h::ExprKind::Binary {
                operator: h::BinaryOperator::StrictInequality,
                left: Box::new(start_read),
                right: Box::new(zero),
            },
            span,
        );
        let leave = self.synthetic_statement(h::StmtKind::Break, span);
        iteration_statements.push(self.synthetic_statement(
            h::StmtKind::If {
                test,
                yes: Box::new(leave),
                no: None,
            },
            span,
        ));
    }

    fn regexp_replace_param_bindings(
        &mut self,
        captures: &RegexpReplaceCaptures<'_>,
        iteration_bindings: &mut Vec<h::Binding>,
        iteration_statements: &mut Vec<h::Stmt>,
    ) -> HashMap<String, h::Binding> {
        let number = h::ValueType::plain(h::ScalarKind::Number);
        let string = h::ValueType::plain(h::ScalarKind::String);
        let optional_string = h::ValueType {
            undefined: true,
            ..string
        };
        let RegexpReplaceCaptures {
            param_names,
            subject,
            found,
            cursor,
            start,
            end,
            span,
        } = captures;
        let span = *span;
        let mut scope: HashMap<String, h::Binding> = HashMap::default();
        for (position, (name, kind)) in param_names.iter().enumerate() {
            let ty = match kind {
                ReplaceCallbackParam::Match | ReplaceCallbackParam::Whole => string,
                ReplaceCallbackParam::Group { optional } => {
                    if *optional {
                        optional_string
                    } else {
                        string
                    }
                }
                ReplaceCallbackParam::Offset => number,
            };
            let binding = self.binding(name, ty, true);
            let value = match kind {
                ReplaceCallbackParam::Match => {
                    let s = self.read(start, span);
                    let e = self.read(end, span);
                    self.regexp_slice(subject, s, e, span)
                }
                ReplaceCallbackParam::Group { optional } => {
                    let slot = 2 * position;
                    let s = self.regexp_found_index(found, cursor, slot, span);
                    let e = self.regexp_found_index(found, cursor, slot + 1, span);
                    let slice = self.regexp_slice(subject, s, e, span);
                    if *optional {
                        let s = self.regexp_found_index(found, cursor, slot, span);
                        let zero = self.literal(h::Literal::Number(0.0), span);
                        let test = self.synthetic(
                            h::ExprKind::Binary {
                                operator: h::BinaryOperator::LessThan,
                                left: Box::new(s),
                                right: Box::new(zero),
                            },
                            span,
                        );
                        let nothing = self.literal(h::Literal::Undefined, span);
                        self.synthetic(
                            h::ExprKind::Conditional {
                                test: Box::new(test),
                                yes: Box::new(nothing),
                                no: Box::new(slice),
                            },
                            span,
                        )
                    } else {
                        slice
                    }
                }
                ReplaceCallbackParam::Offset => self.regexp_found_index(found, cursor, 0, span),
                ReplaceCallbackParam::Whole => self.read(subject, span),
            };
            iteration_statements.push(self.declare(&binding, value, span));
            iteration_bindings.push(binding.clone());
            scope.insert(name.clone(), binding);
        }
        scope
    }

    /// Inlines a `replace` or `replaceAll` callback as a loop over the matches of a literal
    /// pattern. The matcher helper returns the capture positions of one match from a chosen
    /// start, and the callback body is lowered inside the loop with pattern-typed parameters.
    fn regexp_replace_callback(
        &mut self,
        expression: &Expression<'_>,
    ) -> Result<Option<(u32, CallbackLoop)>> {
        let Expression::CallExpression(call) = expression.without_parentheses() else {
            return Ok(None);
        };
        if call.optional || call.type_arguments.is_some() {
            return Ok(None);
        }
        let Expression::StaticMemberExpression(member) = &call.callee else {
            return Ok(None);
        };
        if member.optional {
            return Ok(None);
        }
        let site = Site::of_oxc_call(call);
        let replace = self.checked.regexp_string_replaces.contains(&site);
        let replace_all = self.checked.regexp_string_replace_alls.contains(&site);
        if !replace && !replace_all {
            return Ok(None);
        }
        let [pattern, replacement] = call.arguments.as_slice() else {
            return Ok(None);
        };
        let Some(pattern) = pattern.as_expression() else {
            return Ok(None);
        };
        let Some(constant) = self.constant_pattern(&site) else {
            return Ok(None);
        };
        let held = (!constant.initialized).then_some(pattern);
        let pattern_span = pattern.span();
        let Some(replacement) = replacement.as_expression() else {
            return Ok(None);
        };
        let Some((compiled, _)) =
            typeudon_frontend_regexp::regexp_lower::compile_constant(&constant, true, true, true)
        else {
            return Ok(None);
        };
        if replace_all && !compiled.global {
            return Ok(None);
        }
        let Some(param_names) =
            typeudon_frontend_regexp::regexp_lower::direct_replace_callback_params_with_aliases(
                call,
                &compiled,
                &self.checked.primitive_aliases,
                &self.checked.regexp_callback_parameters,
            )
        else {
            return Ok(None);
        };
        let span = call.span;
        let number = h::ValueType::plain(h::ScalarKind::Number);
        let string = h::ValueType::plain(h::ScalarKind::String);
        let subject = self.binding("__regexp_subject", string, false);
        let program = self.binding(
            "__regexp_program",
            h::ValueType::array(h::ArrayElementKind::Scalar(h::ScalarKind::Number)),
            false,
        );
        let result_binding = self.binding("__regexp_result", string, true);
        let next = self.binding("__regexp_next", number, true);
        let cursor = self.binding("__regexp_cursor", number, true);
        let found = self.binding(
            "__regexp_found",
            h::ValueType::array(h::ArrayElementKind::Scalar(h::ScalarKind::Number)),
            false,
        );
        let receiver = self.expr(&member.object)?;
        let program_value = match held {
            Some(held) => {
                let kind = self.after_read(held, |builder| {
                    Ok(builder
                        .regexp_program_array(&compiled.program, pattern_span)
                        .kind)
                })?;
                self.synthetic(kind, pattern_span)
            }
            None => self.regexp_program_array(&compiled.program, pattern_span),
        };
        let mut bindings = vec![
            subject.clone(),
            program.clone(),
            result_binding.clone(),
            next.clone(),
            cursor.clone(),
            found.clone(),
        ];
        let result_init = self.literal(h::Literal::String(String::new()), span);
        let next_init = self.literal(h::Literal::Number(0.0), span);
        let cursor_init = self.literal(h::Literal::Number(0.0), span);
        let function = self
            .regexp_find_all
            .ok_or_else(|| anyhow::anyhow!("regexp callback matcher helper is missing"))?;
        let slots = 2 * (compiled.groups + 1);
        let all = compiled.global || replace_all;
        let mut statements = vec![
            self.declare(&subject, receiver, span),
            self.declare(&program, program_value, pattern_span),
            self.declare(&result_binding, result_init, span),
            self.declare(&next, next_init, span),
            self.declare(&cursor, cursor_init, span),
        ];
        let call_arguments = vec![
            self.read(&program, span),
            self.read(&subject, span),
            self.literal(h::Literal::Number(slots as f64), span),
            self.literal(h::Literal::Boolean(all), span),
            self.literal(h::Literal::Boolean(!compiled.memo_blocked), span),
            self.literal(h::Literal::Boolean(compiled.backtracks), span),
        ];
        let search = self.synthetic(
            h::ExprKind::Call {
                target: h::CallTarget::Project {
                    function,
                    kind: h::CallableKind::FreeFunction,
                    shape: None,
                },
                receiver: None,
                arguments: call_arguments,
            },
            span,
        );
        statements.push(self.declare(&found, search, span));
        let start = self.binding("__regexp_start", number, false);
        let end = self.binding("__regexp_end", number, false);
        let mut iteration_bindings = vec![start.clone(), end.clone()];
        let mut iteration_statements = Vec::new();
        let start_value = self.regexp_found_index(&found, &cursor, 0, span);
        iteration_statements.push(self.declare(&start, start_value, span));
        let end_value = self.regexp_found_index(&found, &cursor, 1, span);
        iteration_statements.push(self.declare(&end, end_value, span));
        if compiled.sticky {
            self.regexp_replace_require_start(&start, &mut iteration_statements, span);
        }
        let scope = self.regexp_replace_param_bindings(
            &RegexpReplaceCaptures {
                param_names: &param_names,
                subject: &subject,
                found: &found,
                cursor: &cursor,
                start: &start,
                end: &end,
                span,
            },
            &mut iteration_bindings,
            &mut iteration_statements,
        );
        let (callback_block, callback_value) = self.regexp_callback_block(replacement, scope)?;
        let callback_value = callback_value
            .ok_or_else(|| anyhow::anyhow!("a replacement callback returns a value"))?;
        iteration_bindings.extend(callback_block.bindings);
        iteration_statements.extend(callback_block.statements);
        let next_read = self.read(&next, span);
        let start_read = self.read(&start, span);
        let before = self.regexp_slice(&subject, next_read, start_read, span);
        let result_read = self.read(&result_binding, span);
        let with_before = self.synthetic(
            h::ExprKind::Binary {
                operator: h::BinaryOperator::Addition,
                left: Box::new(result_read),
                right: Box::new(before),
            },
            span,
        );
        let replaced = self.synthetic(
            h::ExprKind::Binary {
                operator: h::BinaryOperator::Addition,
                left: Box::new(with_before),
                right: Box::new(callback_value),
            },
            span,
        );
        iteration_statements.push(self.assign(&result_binding, replaced, span));
        let end_read = self.read(&end, span);
        iteration_statements.push(self.assign(&next, end_read, span));
        let cursor_read = self.read(&cursor, span);
        let width = self.literal(h::Literal::Number(slots as f64), span);
        let advanced = self.synthetic(
            h::ExprKind::Binary {
                operator: h::BinaryOperator::Addition,
                left: Box::new(cursor_read),
                right: Box::new(width),
            },
            span,
        );
        iteration_statements.push(self.assign(&cursor, advanced, span));
        let loop_body = self.synthetic_statement(
            h::StmtKind::Block(h::Block {
                bindings: iteration_bindings,
                statements: iteration_statements,
            }),
            span,
        );
        let test = self.below_live_length(&cursor, &found, span);
        statements.push(self.synthetic_statement(
            h::StmtKind::While {
                test,
                body: Box::new(loop_body),
            },
            span,
        ));
        let next_read = self.read(&next, span);
        let subject_read = self.read(&subject, span);
        let length = self.synthetic(
            h::ExprKind::Get {
                target: h::FieldTarget::StringLength,
                receiver: Some(Box::new(subject_read)),
            },
            span,
        );
        let tail = self.regexp_slice(&subject, next_read, length, span);
        let result_read = self.read(&result_binding, span);
        let joined = self.synthetic(
            h::ExprKind::Binary {
                operator: h::BinaryOperator::Addition,
                left: Box::new(result_read),
                right: Box::new(tail),
            },
            span,
        );
        statements.push(self.assign(&result_binding, joined, span));
        Ok(Some((
            hoist_key(call),
            CallbackLoop {
                bindings: std::mem::take(&mut bindings),
                statements,
                result: Some(result_binding),
            },
        )))
    }

    /// The loop for the `some`, `every` or `filter` call that `expression` is, when it is one.
    fn hoist_one(&mut self, expression: &Expression<'_>) -> Result<Option<CallbackLoop>> {
        if let Some((key, lowered)) = self.regexp_replace_callback(expression)? {
            let result = lowered
                .result
                .as_ref()
                .ok_or_else(|| anyhow::anyhow!("a replacement callback has a result"))?;
            self.hoisted.insert(key, result.id);
            return Ok(Some(lowered));
        }
        if let Some(lowered) = self.hoist_live_next(expression)? {
            return Ok(Some(lowered));
        }
        if let Some(lowered) = self.hoist_promise_executor(expression)? {
            return Ok(Some(lowered));
        }
        if let Some(lowered) = self.hoist_array_from_length(expression)? {
            return Ok(Some(lowered));
        }
        if let Some(lowered) = self.hoist_map_entries(expression)? {
            return Ok(Some(lowered));
        }
        if let Some(lowered) = self.hoist_collection(expression)? {
            return Ok(Some(lowered));
        }
        let Some(found) = self.found(expression) else {
            return Ok(None);
        };
        if found.fact.method == ArrayCallbackMethod::Sort {
            // `sort` returns its receiver, so the value of the call is the array the loop sorted,
            // bound once before it.
            let sorted = self.array_sort(&found)?;
            let array = sorted.bindings[0].clone();
            self.hoisted.insert(hoist_key(found.call), array.id);
            return Ok(Some(CallbackLoop {
                bindings: sorted.bindings,
                statements: sorted.statements,
                result: Some(array),
            }));
        }
        if found.fact.method == ArrayCallbackMethod::ForEach
            || (found.fact.method == ArrayCallbackMethod::Join
                && found.fact.element.payload != h::ValueType::plain(h::ScalarKind::Number).payload)
        {
            return Ok(None);
        }
        let lowered = self.callback_loop(&found)?;
        let result = lowered
            .result
            .as_ref()
            .ok_or_else(|| anyhow::anyhow!("a value-returning callback method has a result"))?;
        self.hoisted.insert(hoist_key(found.call), result.id);
        Ok(Some(lowered))
    }

    /// A name that no callback loop can change: a global of the host (`Debug`), a module
    /// constant, or a local that no nested function writes.
    fn read_name(&self, name: &IdentifierReference<'_>, st: &mut Order) {
        if !self.unchanging_name(name) {
            st.reads = true;
        } else if self.lookup(name.name.as_str()).is_ok() {
            st.locals = true;
        }
    }

    /// Whether converting `operand` may read something that a loop can change: it is not known to
    /// be a primitive. A string array in a template is one such.
    fn may_hold_contents(&self, operand: &Expression<'_>) -> bool {
        let primitive = |binding: &h::Binding| {
            matches!(
                binding.declared.payload,
                None | Some(h::PayloadKind::Scalar(_) | h::PayloadKind::Mixed(_))
            )
        };
        match operand.get_inner_expression() {
            value if is_primitive_literal(value) => false,
            Expression::Identifier(name) => match self.lookup(name.name.as_str()) {
                Ok(binding) => !primitive(&binding),
                // A global of the host has no binding here and nothing to change.
                Err(_) => self
                    .checked
                    .references
                    .module_references
                    .get(&Site::of_oxc_ident(name))
                    .is_some_and(|id| {
                        self.modules
                            .get(id)
                            .is_none_or(|binding| !primitive(binding))
                    }),
            },
            _ => true,
        }
    }

    fn unchanging_name(&self, name: &IdentifierReference<'_>) -> bool {
        if self.lookup(name.name.as_str()).is_ok() {
            return self.written_only_where_declared(name);
        }
        // A global of the host has no declaration here and is never assigned.
        self.declared_constant(name).unwrap_or(true)
    }

    /// Whether the local or module binding that `name` reads cannot be assigned. `None` for a
    /// name that has no binding here.
    pub(super) fn declared_constant(&self, name: &IdentifierReference<'_>) -> Option<bool> {
        if let Ok(binding) = self.lookup(name.name.as_str()) {
            return Some(!binding.mutable);
        }
        self.checked
            .references
            .module_references
            .get(&Site::of_oxc_ident(name))
            .map(|id| self.modules.get(id).is_some_and(|binding| !binding.mutable))
    }

    /// Whether every write of a local stands in the function that declares it. Why that is
    /// enough: a callback loop runs only its callback and what that calls, and code in another
    /// function reaches this variable only through a write that stands in a nested one.
    fn written_only_where_declared(&self, name: &IdentifierReference<'_>) -> bool {
        let scoping = &self.normalized.scoping;
        let Some(symbol) = name
            .reference_id
            .get()
            .and_then(|reference| scoping.get_reference(reference).symbol_id())
        else {
            return false;
        };
        let function_of = |scope| {
            scoping
                .scope_ancestors(scope)
                .find(|&ancestor| scoping.scope_flags(ancestor).is_function())
        };
        let declared = function_of(scoping.symbol_scope_id(symbol));
        scoping
            .get_resolved_references(symbol)
            .filter(|reference| reference.is_write())
            .all(|reference| function_of(reference.scope_id()) == declared)
    }

    #[allow(clippy::too_many_arguments)]
    fn callback_step(
        &mut self,
        found: &Found<'_, '_>,
        value: Option<h::Expr>,
        block: h::Block,
        result: &Option<h::Binding>,
        item: &h::Binding,
        position: &h::Binding,
        element: &h::Binding,
        flags: StepFlags,
        span: oxc_span::Span,
    ) -> Result<h::Stmt> {
        let Found {
            call: _,
            member: _,
            fact,
        } = *found;
        let method = fact.method;
        let StepFlags {
            typed_receiver,
            visits_undefined,
            unverified_element,
            early_returns,
            arrow_span,
        } = flags;
        Ok(match (method, value) {
            (ArrayCallbackMethod::ForEach, value) => {
                // An expression body is evaluated for its effects only.
                let mut block = block;
                if let Some(value) = value {
                    block
                        .statements
                        .push(self.synthetic_statement(h::StmtKind::Eval(value), span));
                }
                self.synthetic_statement(h::StmtKind::Block(block), arrow_span)
            }
            (_, Some(value)) => {
                let result = result
                    .as_ref()
                    .ok_or_else(|| anyhow::anyhow!("a value-returning method has a result"))?;
                let mut block = block;
                let decision = match method {
                    ArrayCallbackMethod::Some => {
                        let found = self.literal(h::Literal::Boolean(true), span);
                        let set = self.assign(result, found, span);
                        let stop = self.synthetic_statement(h::StmtKind::Break, span);
                        let both = self.synthetic_statement(
                            h::StmtKind::Block(h::Block {
                                bindings: Vec::new(),
                                statements: vec![set, stop],
                            }),
                            span,
                        );
                        self.synthetic_statement(
                            h::StmtKind::If {
                                test: value,
                                yes: Box::new(both),
                                no: None,
                            },
                            span,
                        )
                    }
                    ArrayCallbackMethod::Every => {
                        let failed = self.literal(h::Literal::Boolean(false), span);
                        let set = self.assign(result, failed, span);
                        let stop = self.synthetic_statement(h::StmtKind::Break, span);
                        let both = self.synthetic_statement(
                            h::StmtKind::Block(h::Block {
                                bindings: Vec::new(),
                                statements: vec![set, stop],
                            }),
                            span,
                        );
                        let negated = self.synthetic(
                            h::ExprKind::Unary {
                                operator: h::UnaryOperator::LogicalNot,
                                argument: Box::new(value),
                            },
                            span,
                        );
                        self.synthetic_statement(
                            h::StmtKind::If {
                                test: negated,
                                yes: Box::new(both),
                                no: None,
                            },
                            span,
                        )
                    }
                    ArrayCallbackMethod::FindIndex | ArrayCallbackMethod::Find => {
                        let first = if method == ArrayCallbackMethod::Find {
                            self.read(item, span)
                        } else {
                            self.read(position, span)
                        };
                        let set = self.assign(result, first, span);
                        let stop = self.synthetic_statement(h::StmtKind::Break, span);
                        let both = self.synthetic_statement(
                            h::StmtKind::Block(h::Block {
                                bindings: Vec::new(),
                                statements: vec![set, stop],
                            }),
                            span,
                        );
                        self.synthetic_statement(
                            h::StmtKind::If {
                                test: value,
                                yes: Box::new(both),
                                no: None,
                            },
                            span,
                        )
                    }
                    ArrayCallbackMethod::Reduce | ArrayCallbackMethod::ReduceRight => {
                        self.assign(result, value, span)
                    }
                    ArrayCallbackMethod::Map if typed_receiver => {
                        let target = self.read(result, span);
                        let at = self.read(position, span);
                        let store = self.synthetic(
                            h::ExprKind::Assign {
                                operator: h::AssignmentOperator::Assign,
                                target: h::Place::Index {
                                    array: Box::new(target),
                                    index: Box::new(at),
                                },
                                value: Box::new(value),
                            },
                            span,
                        );
                        self.synthetic_statement(h::StmtKind::Eval(store), span)
                    }
                    ArrayCallbackMethod::FlatMap => {
                        // The returned array may have holes: capture it once, ask what a
                        // hole-skipping callback asks of its receiver, and read its actual
                        // optional elements. The checker authenticated the exact
                        // callback/result layout, including closed object-return storage;
                        // the representation cannot distinguish a hole from stored undefined.
                        let h::ValueType {
                            payload: Some(h::PayloadKind::Array(kind)),
                            ..
                        } = result.declared
                        else {
                            bail!("a flatMap result has an array type");
                        };
                        let source = self.binding("__flat_source", result.declared, false);
                        let capture = self.declare(&source, value, span);
                        let requirement = if fact.result_excludes_undefined {
                            h::HostCall::ArrayRequireNoUndefinedStoredHere
                        } else {
                            h::HostCall::ArrayRequireNoStoredUndefined
                        };
                        let required = self.require_of_array(requirement, &source, span);
                        let inner = h::Binding {
                            generated: true,
                            ..self.binding(
                                "__flat_item",
                                h::ValueType {
                                    undefined: true,
                                    ..kind.value_type()
                                },
                                false,
                            )
                        };
                        let target = self.read(result, span);
                        let element = self.read(&inner, span);
                        let push = self.synthetic(
                            h::ExprKind::Call {
                                target: h::CallTarget::Host(h::HostCall::ArrayPush),
                                receiver: Some(Box::new(target)),
                                arguments: vec![element],
                            },
                            span,
                        );
                        let push = self.synthetic_statement(h::StmtKind::Eval(push), span);
                        let seen = self.read(&inner, span);
                        let undefined = self.literal(h::Literal::Undefined, span);
                        let test = self.synthetic(
                            h::ExprKind::Binary {
                                operator: h::BinaryOperator::StrictInequality,
                                left: Box::new(seen),
                                right: Box::new(undefined),
                            },
                            span,
                        );
                        let keep = self.synthetic_statement(
                            h::StmtKind::If {
                                test,
                                yes: Box::new(push),
                                no: None,
                            },
                            span,
                        );
                        let iterable = self.read(&source, span);
                        let walked = self.synthetic_statement(
                            h::StmtKind::ForOf {
                                binding: h::ForOfBinding::new(inner),
                                iterable,
                                body: Box::new(keep),
                            },
                            span,
                        );
                        self.synthetic_statement(
                            h::StmtKind::Block(h::Block {
                                bindings: vec![source],
                                statements: vec![capture, required, walked],
                            }),
                            span,
                        )
                    }
                    ArrayCallbackMethod::Map => {
                        // Why absent although the checker's type says otherwise: a narrowing
                        // written as a call (an assertion function) or a cast is the author's
                        // word, not TypeScript's proof, so the returned parameter may still be
                        // the stored `undefined` of the source.
                        // A callback that returns early hands over the value through a local,
                        // which may hold the parameter as well.
                        if (visits_undefined || fact.element.undefined)
                            && unverified_element
                            && (early_returns || yields_binding(&value, element.id))
                        {
                            self.absent_exprs.insert(value.id);
                        }
                        let target = self.read(result, span);
                        let push = self.synthetic(
                            h::ExprKind::Call {
                                target: h::CallTarget::Host(h::HostCall::ArrayPush),
                                receiver: Some(Box::new(target)),
                                arguments: vec![value],
                            },
                            span,
                        );
                        self.synthetic_statement(h::StmtKind::Eval(push), span)
                    }
                    _ => {
                        let mut kept = self.read(item, span);
                        // A result whose element cannot be `null` or `undefined` (the overload of
                        // a type predicate) takes the element as `item ?? empty`: the test above
                        // is the predicate, which is what makes the element present, so the empty
                        // value is never taken; it only gives the push the element's own type.
                        if let h::ValueType {
                            payload: Some(h::PayloadKind::Array(result_kind)),
                            ..
                        } = result.declared
                        {
                            // A verified predicate may instead retain exactly one
                            // payloadless value. The item and predicate were already
                            // evaluated, and no wider value can reach this branch.
                            if result_kind.value_type() == h::ValueType::NULL {
                                kept = self.literal(h::Literal::Null, span);
                            } else if !result_kind.null_holes()
                                && !result_kind.null_payload()
                                && (fact.element.null
                                    || (visits_undefined && !fact.result_admits_undefined))
                            {
                                let empty = self.empty_value(result_kind.value_type(), span)?;
                                kept = self.synthetic(
                                    h::ExprKind::Logical {
                                        operator: h::LogicalOperator::Coalesce,
                                        left: Box::new(kept),
                                        right: Box::new(empty),
                                    },
                                    span,
                                );
                            }
                        }
                        let target = self.read(result, span);
                        let push = self.synthetic(
                            h::ExprKind::Call {
                                target: h::CallTarget::Host(h::HostCall::ArrayPush),
                                receiver: Some(Box::new(target)),
                                arguments: vec![kept],
                            },
                            span,
                        );
                        let push = self.synthetic_statement(h::StmtKind::Eval(push), span);
                        self.synthetic_statement(
                            h::StmtKind::If {
                                test: value,
                                yes: Box::new(push),
                                no: None,
                            },
                            span,
                        )
                    }
                };
                block.statements.push(decision);
                self.synthetic_statement(h::StmtKind::Block(block), arrow_span)
            }
            (_, None) => bail!("a value-returning callback produces a value"),
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn declare_callback_result(
        &mut self,
        found: &Found<'_, '_>,
        accumulator_binding: Option<h::Binding>,
        length: &h::Binding,
        narrowed_on_word: bool,
        statements: &mut Vec<h::Stmt>,
    ) -> Result<Option<h::Binding>> {
        let Found {
            call,
            member: _,
            fact,
        } = *found;
        let method = fact.method;
        let span = call.span;
        let number = h::ValueType::plain(h::ScalarKind::Number);
        Ok(match method {
            ArrayCallbackMethod::ForEach => None,
            ArrayCallbackMethod::Sort => bail!("sort is lowered by its own loop"),
            ArrayCallbackMethod::Join => bail!("join is lowered by its own loop"),
            ArrayCallbackMethod::Reduce | ArrayCallbackMethod::ReduceRight => accumulator_binding,
            ArrayCallbackMethod::Some | ArrayCallbackMethod::Every => {
                let initial = method == ArrayCallbackMethod::Every;
                let result = self.binding(
                    "__result",
                    h::ValueType::plain(h::ScalarKind::Boolean),
                    true,
                );
                let value = self.literal(h::Literal::Boolean(initial), span);
                statements.push(self.declare(&result, value, span));
                Some(result)
            }
            ArrayCallbackMethod::FindIndex => {
                let result = self.binding("__result", number, true);
                let value = self.literal(h::Literal::Number(-1.0), span);
                statements.push(self.declare(&result, value, span));
                Some(result)
            }
            ArrayCallbackMethod::Find => {
                // The element, or `undefined` when no element satisfies the callback.
                let mut found = fact.element;
                found.undefined = true;
                let result = self.binding("__result", found, true);
                let value = self.literal(h::Literal::Undefined, span);
                statements.push(self.declare(&result, value, span));
                Some(result)
            }
            ArrayCallbackMethod::FlatMap => {
                let ty = fact
                    .result
                    .ok_or_else(|| anyhow::anyhow!("flatMap has a checked result type"))?;
                let h::ValueType {
                    payload: Some(h::PayloadKind::Array(kind)),
                    ..
                } = ty
                else {
                    bail!("a flatMap result has an array type");
                };
                let result = h::Binding {
                    generated: true,
                    ..self.binding("__result", ty, true)
                };
                let empty = self.synthetic(
                    h::ExprKind::Array {
                        element: kind,
                        items: Vec::new(),
                    },
                    span,
                );
                statements.push(self.declare(&result, empty, span));
                Some(result)
            }
            ArrayCallbackMethod::Map => {
                let ty = fact
                    .result
                    .ok_or_else(|| anyhow::anyhow!("map has a checked result type"))?;
                if let Some(h::PayloadKind::TypedArray(kind)) = ty.payload {
                    // A typed array has no holes and keeps its length, so the result is allocated
                    // at the receiver's length and each position is stored.
                    let result = h::Binding {
                        generated: true,
                        ..self.binding("__result", ty, true)
                    };
                    let size = self.read(length, span);
                    let empty = self.synthetic(
                        h::ExprKind::New {
                            target: h::NewTarget::TypedArray(kind),
                            arguments: vec![size],
                        },
                        span,
                    );
                    statements.push(self.declare(&result, empty, span));
                    Some(result)
                } else {
                    let h::ValueType {
                        payload: Some(h::PayloadKind::Array(kind)),
                        ..
                    } = ty
                    else {
                        bail!("a map result has an array type");
                    };
                    // Why marked generated: the analyses take a collector that a lowering made as written by
                    // the loop alone, which the source cannot reach.
                    let result = h::Binding {
                        generated: true,
                        ..self.binding("__result", ty, true)
                    };
                    let empty = self.synthetic(
                        h::ExprKind::Array {
                            element: kind,
                            items: Vec::new(),
                        },
                        span,
                    );
                    statements.push(self.declare(&result, empty, span));
                    Some(result)
                }
            }
            ArrayCallbackMethod::Filter => {
                // The result is the array of the chosen overload, which differs from the
                // receiver's when a type predicate narrows the element.
                let narrows = fact.result.is_some_and(|result| result != fact.array);
                // Why not the predicate of a function the callback hands the element to, or one
                // an assertion over the element gives the body: it is a written predicate all the
                // same, reached through an unannotated arrow (`xs.filter(isT)` is rewritten into
                // one), and the result would be typed by a claim nothing checks. Why not every
                // call in the body: one that does not narrow the element (a log before
                // `return x !== null`) leaves the predicate TypeScript infers and checks.
                typeudon_hir::ensure_supported!(
                    !(narrowed_on_word && narrows),
                    "a `filter` callback that narrows the element through a call of a type predicate function or an assertion cannot be verified: TypeScript does not check a written predicate, so `filter` may keep an element of a type the narrowed array cannot hold; test the element in the callback itself (`x => x !== null`), or keep the element type of the array and narrow each element where it is used"
                );
                let returned = fact.result.unwrap_or(fact.array);
                let result = self.binding("__result", returned, true);
                let h::ValueType {
                    payload: Some(h::PayloadKind::Array(kind)),
                    ..
                } = returned
                else {
                    bail!("a filter result has an array type");
                };
                let empty = self.synthetic(
                    h::ExprKind::Array {
                        element: kind,
                        items: Vec::new(),
                    },
                    span,
                );
                statements.push(self.declare(&result, empty, span));
                Some(result)
            }
        })
    }

    fn callback_shape<'e, 'a>(&self, found: &Found<'e, 'a>) -> Result<CallbackShape<'e, 'a>> {
        let Found { call, member, fact } = *found;
        let method = fact.method;
        typeudon_hir::ensure_supported!(
            !call.optional && !member.optional,
            "an array method takes its callback directly"
        );
        let descending = method == ArrayCallbackMethod::ReduceRight;
        let reduce = descending || method == ArrayCallbackMethod::Reduce;
        let (argument, initial, this_argument) = match call.arguments.as_slice() {
            [argument] => (argument, None, None),
            [argument, initial] if reduce => (argument, Some(initial), None),
            [argument, this_argument] => (argument, None, Some(this_argument)),
            _ => typeudon_hir::bail_unsupported!(
                "an array method takes a callback, and a `this` value or an initial value"
            ),
        };
        let seedless = reduce && initial.is_none();
        let Some(Expression::ArrowFunctionExpression(arrow)) = argument.as_expression() else {
            typeudon_hir::bail_unsupported!(
                "an array method takes an arrow function written in place, or a function \
                 expression that is not async or a generator, has no `this` parameter and \
                 uses none of `this`, `super`, a class or its own name, and reads `arguments` only as \
                 its `length` or at a literal index whose originally supplied value is proved available"
            );
        };
        typeudon_hir::ensure_supported!(
            !arrow.r#async
                || matches!(
                    method,
                    ArrayCallbackMethod::Map
                        | ArrayCallbackMethod::ForEach
                        | ArrayCallbackMethod::Reduce
                        | ArrayCallbackMethod::ReduceRight
                ),
            "an async array callback is supported only by `map`, `forEach`, `reduce` and `reduceRight`: the other methods would test or combine the Promise itself"
        );
        let names =
            callback_parameter_names(arrow, method, fact.require_dense || fact.element.undefined)?;
        let (bounded_by_array, changes) = self.bounded_by_array(arrow, method, fact.element);
        // Why not bounded with a default: it answers for a hole, where Node would not throw.
        let bounded_by_array = bounded_by_array
            && !(matches!(fact.element.payload, Some(h::PayloadKind::Scalar(_)))
                && arrow.params.items.iter().any(|p| p.initializer.is_some()));
        // Why the stable form where the callback calls something: the walk visits each position of
        // the array as it was, so a slot whose flag is unset is a stored `undefined` the callback
        // receives, unless the array shrinks under the walk, which only an array nothing in the
        // program shortens rules out. `map` stores each result into an array that holds a stored
        // `undefined` as well. Why not `filter` or a `reduce` without a seed: a `filter` pushes the
        // element itself, which a written (unchecked) predicate may leave `undefined` in an array
        // typed without it, and a seedless accumulator would have to be that `undefined`.
        let visits_undefined = fact.require_dense
            && matches!(
                method,
                ArrayCallbackMethod::ForEach
                    | ArrayCallbackMethod::Some
                    | ArrayCallbackMethod::Every
                    | ArrayCallbackMethod::Find
                    | ArrayCallbackMethod::FindIndex
                    | ArrayCallbackMethod::Map
                    | ArrayCallbackMethod::FlatMap
                    | ArrayCallbackMethod::Reduce
                    | ArrayCallbackMethod::ReduceRight
            );
        // Why a `filter` walks a stored `undefined` only for a callback TypeScript verifies: it
        // pushes the element itself, so its result holds a stored `undefined` exactly when the
        // predicate keeps one. The call is typed by the predicate, which is the one inferred from
        // the body when the callback is an unannotated arrow that does not narrow the element on
        // the program's word and whose test no call feeds; a written `x is T`, a call of a
        // function that declares one, an assertion or a returned value of a declared type can
        // claim a type the elements do not have. Why not every call in the body: a named
        // guard is rewritten into a wrapper that calls it, a guard without a written predicate is
        // checked like a test written in place, and a call in a statement gives the test nothing.
        // A `filter` that needs
        // `item ?? empty` for its narrowed result also needs `empty_value`, which `bigint` and the
        // branded integers lack, so those keep the earlier walk.
        // Why from the checker: whether a cast or a predicate narrows this parameter depends on
        // which binding a name refers to and on the signature a call resolves to, neither of
        // which the syntax tells.
        let first_parameter = match arrow.params.items.first().map(|p| &p.pattern) {
            Some(BindingPattern::BindingIdentifier(name)) => InstanceSpan::from_oxc(name.span),
            _ => None,
        };
        let narrowed_on_word =
            first_parameter.is_some_and(|span| self.checked.narrowed_parameters.contains(&span));
        let unverified_element = method == ArrayCallbackMethod::Map && narrowed_on_word;
        // A written predicate is the inferred one (`type_predicates::refuse_unproven`), so only
        // another annotation leaves the test without the narrowing the result relies on.
        let verified_filter = method == ArrayCallbackMethod::Filter
            && arrow.return_type.as_ref().is_none_or(|annotation| {
                matches!(annotation.type_annotation, TSType::TSTypePredicate(_))
            })
            && !narrowed_on_word;
        let visits_undefined = visits_undefined
            || (fact.require_dense
                && !seedless
                && verified_filter
                // Why not an element that may be `null`: a predicate can drop the `null` and keep
                // the stored `undefined`, which no single push of the item states in the result.
                && !fact.element.null
                && (fact.result_admits_undefined
                    || matches!(
                        fact.element.payload,
                        Some(
                            h::PayloadKind::Scalar(
                                h::ScalarKind::Number
                                    | h::ScalarKind::Boolean
                                    | h::ScalarKind::String
                            ) | h::PayloadKind::Array(_)
                        )
                    )));
        // An async arrow becomes a function of its own, which takes its `await`.
        typeudon_hir::ensure_supported!(
            arrow.r#async || !callback_body::uses_own_frame(arrow),
            "an array callback cannot await, yield or read arguments"
        );
        Ok(CallbackShape {
            descending,
            reduce,
            initial,
            this_argument,
            seedless,
            arrow,
            names,
            bounded_by_array,
            changes,
            visits_undefined,
            unverified_element,
            narrowed_on_word,
        })
    }

    /// For an arrow written in place of a held function value: the value, read once where
    /// ECMAScript evaluates the argument, which the call in the arrow's body then reads.
    fn hold_callback_value(
        &mut self,
        arrow: &ArrowFunctionExpression<'_>,
    ) -> Result<Option<(h::Stmt, h::Binding)>> {
        let at = crate::check::SourceSpan {
            start: arrow.span.start,
            end: arrow.span.end,
        };
        let tags = &self.checked.function_tags;
        if !tags.held_callbacks.contains(&at) {
            return Ok(None);
        }
        // The value is held as the number of its tag, or as an object of its signature's view.
        let ty = match tags.callback_values.get(&at) {
            Some(&(index, true)) => h::ValueType::view(tags.closures[index].view),
            _ => h::ValueType::plain(h::ScalarKind::Number),
        };
        let mut find = FindSpanned {
            span: arrow.span,
            found: None,
        };
        if let Some(expression) = arrow.body.as_expression() {
            find.find(expression);
        }
        let value = find
            .found
            .ok_or_else(|| anyhow::anyhow!("a held callback calls the value it holds"))?;
        let value = self.expr(value)?;
        let held = self.binding("__held", ty, false);
        let declaration = self.declare(&held, value, arrow.span);
        self.held_operands
            .insert((arrow.span.start, arrow.span.end), held.id);
        Ok(Some((declaration, held)))
    }

    #[allow(clippy::type_complexity)]
    fn reduce_setup(
        &mut self,
        found: &Found<'_, '_>,
        initial: Option<&Argument<'_>>,
        seedless: bool,
        span: oxc_span::Span,
    ) -> Result<(Option<(h::Stmt, h::Binding)>, Option<(h::Stmt, h::Binding)>)> {
        let Found {
            call: _,
            member: _,
            fact,
        } = *found;
        let method = fact.method;
        // The initial value is an argument, so it is evaluated before the method reads the length.
        let accumulator = match (method, initial) {
            (ArrayCallbackMethod::Reduce | ArrayCallbackMethod::ReduceRight, Some(initial)) => {
                let kind = fact
                    .result
                    .ok_or_else(|| anyhow::anyhow!("reduce has a checked result type"))?;
                let binding = self.binding("__result", kind, true);
                let value = initial.as_expression().ok_or_else(|| {
                    typeudon_hir::Unsupported::reject("reduce takes an initial value".to_string())
                })?;
                let value = self.expr(value)?;
                Some((self.declare(&binding, value, span), binding))
            }
            // Without an initial value the first present element is the accumulator, which the
            // loop assigns; until then it holds the empty value of its type.
            (ArrayCallbackMethod::Reduce | ArrayCallbackMethod::ReduceRight, None) => {
                let kind = fact
                    .result
                    .ok_or_else(|| anyhow::anyhow!("reduce has a checked result type"))?;
                let binding = self.binding("__result", kind, true);
                // Why `undefined` only here and not in `empty_value`: this accumulator is assigned
                // from the first element before any read, a stored `undefined` included. Any other
                // result that may be absent keeps its diagnostic under a condition.
                let value = if kind.undefined && kind.payload.is_some() {
                    self.literal(h::Literal::Undefined, span)
                } else if method == ArrayCallbackMethod::Reduce
                    && !kind.nullable()
                    && let (
                        Some(payload @ h::PayloadKind::Object(shape)),
                        Some(h::PayloadKind::Array(h::ArrayElementKind::Object(element))),
                    ) = (kind.payload, fact.array.payload)
                    && shape == element
                {
                    // This is an internal slot, not a synthesized record. The first
                    // present element stores its actual reference before setting
                    // `seeded`; the callback cannot read the slot until then, and
                    // the result cannot escape past the post-loop TypeError otherwise.
                    self.literal(h::Literal::Unset(payload), span)
                } else {
                    self.empty_value(kind, span)?
                };
                Some((self.declare(&binding, value, span), binding))
            }
            _ => None,
        };
        let seeded = if seedless {
            let flag = self.binding(
                "__seeded",
                h::ValueType::plain(h::ScalarKind::Boolean),
                true,
            );
            let no = self.literal(h::Literal::Boolean(false), span);
            Some((self.declare(&flag, no, span), flag))
        } else {
            None
        };
        Ok((accumulator, seeded))
    }

    #[allow(clippy::too_many_arguments)]
    fn loop_header(
        &mut self,
        array: &h::Binding,
        length: &h::Binding,
        position: &h::Binding,
        descending: bool,
        bounded_by_array: bool,
        span: oxc_span::Span,
    ) -> (h::Declaration, h::Expr, h::Expr) {
        // Going down starts at the last position the length had and ends below 0.
        let first = if descending {
            let last = self.read(length, span);
            let one = self.literal(h::Literal::Number(1.0), span);
            self.synthetic(
                h::ExprKind::Binary {
                    operator: h::BinaryOperator::Subtraction,
                    left: Box::new(last),
                    right: Box::new(one),
                },
                span,
            )
        } else {
            self.literal(h::Literal::Number(0.0), span)
        };
        let start = h::Declaration {
            binding: position.clone(),
            initializer: first,
        };
        let left = self.read(position, span);
        let right = if descending {
            self.literal(h::Literal::Number(0.0), span)
        } else if bounded_by_array {
            self.array_length(array, span)
        } else {
            self.read(length, span)
        };
        let test = self.synthetic(
            h::ExprKind::Binary {
                operator: if descending {
                    h::BinaryOperator::GreaterEqualThan
                } else {
                    h::BinaryOperator::LessThan
                },
                left: Box::new(left),
                right: Box::new(right),
            },
            span,
        );
        let update = self.synthetic(
            h::ExprKind::Update {
                operator: if descending {
                    h::UpdateOperator::Decrement
                } else {
                    h::UpdateOperator::Increment
                },
                target: h::Place::Local(position.id),
                prefix: false,
            },
            span,
        );
        (start, test, update)
    }

    #[allow(clippy::too_many_arguments)]
    fn place_step(
        &mut self,
        found: &Found<'_, '_>,
        parts: StepParts,
        inner: &mut Vec<h::Stmt>,
        span: oxc_span::Span,
    ) -> Result<()> {
        let Found {
            call: _,
            member: _,
            fact,
        } = *found;
        let method = fact.method;
        let StepParts {
            body,
            present,
            guarded,
            live_guard,
            result,
            array,
            position,
            visits_undefined,
            changes,
            typed_receiver,
        } = parts;
        // `find` and `findIndex` call the callback for a hole too, with `undefined`.
        if typed_receiver
            || matches!(
                method,
                ArrayCallbackMethod::FindIndex | ArrayCallbackMethod::Find
            )
        {
            inner.push(body);
        } else {
            // A position without an element is skipped, and `map` leaves a hole for it. Why not
            // for an array walked by its live length whose callback cannot change it: the branch
            // is unreachable there, and a hole appended in it would make every result look holey
            // to the growth analysis, which would then refuse each later walk over the result.
            let map_hole = matches!((method, &result), (ArrayCallbackMethod::Map, Some(_)));
            let hole = if map_hole && !(visits_undefined && !changes) {
                Some(self.push_hole(result.as_ref(), array, span))
            } else {
                None
            };
            let presence = if matches!(fact.array.payload, Some(h::PayloadKind::Array(kind)) if kind.stores_undefined())
            {
                let receiver = self.read(array, span);
                let index = self.read(position, span);
                self.synthetic(
                    h::ExprKind::Call {
                        target: h::CallTarget::Host(h::HostCall::ArrayIndexOccupied),
                        receiver: Some(Box::new(receiver)),
                        arguments: vec![index],
                    },
                    span,
                )
            } else if visits_undefined {
                // Why the live length and not the flag: in an array with no hole a position is
                // present exactly while it is below the length, and an unset flag there is a
                // stored `undefined` the callback must receive.
                self.below_live_length(position, array, span)
            } else if guarded.is_some() {
                self.below_live_length(position, array, span)
            } else {
                present.clone()
            };
            let body = match guarded {
                Some((load, bindings)) if live_guard => {
                    let inner_hole = if map_hole {
                        Some(self.push_hole(result.as_ref(), array, span))
                    } else {
                        None
                    };
                    let checked = self.synthetic_statement(
                        h::StmtKind::If {
                            test: present,
                            yes: Box::new(body),
                            no: inner_hole,
                        },
                        span,
                    );
                    self.synthetic_statement(
                        h::StmtKind::Block(h::Block {
                            bindings,
                            statements: vec![load, checked],
                        }),
                        span,
                    )
                }
                Some((load, bindings)) => self.synthetic_statement(
                    h::StmtKind::Block(h::Block {
                        bindings,
                        statements: vec![load, body],
                    }),
                    span,
                ),
                None => body,
            };
            inner.push(self.synthetic_statement(
                h::StmtKind::If {
                    test: presence,
                    yes: Box::new(body),
                    no: hole,
                },
                span,
            ));
        }
        Ok(())
    }

    fn reduce_empty_check(&mut self, seeded: &h::Binding, span: oxc_span::Span) -> h::Stmt {
        let flag = self.read(seeded, span);
        let missing = self.synthetic(
            h::ExprKind::Unary {
                operator: h::UnaryOperator::LogicalNot,
                argument: Box::new(flag),
            },
            span,
        );
        let message = self.literal(
            h::Literal::String("Reduce of empty array with no initial value".to_owned()),
            span,
        );
        let error = self.synthetic(
            h::ExprKind::New {
                target: h::NewTarget::Builtin(h::BuiltinKind::Error, h::ErrorName::TypeError),
                arguments: vec![message],
            },
            span,
        );
        let throw = self.synthetic_statement(h::StmtKind::Throw(error), span);
        self.synthetic_statement(
            h::StmtKind::If {
                test: missing,
                yes: Box::new(throw),
                no: None,
            },
            span,
        )
    }

    /// The callback body, with its parameters in scope. A value-returning callback ends in the
    /// value it returns.
    fn callback_value(
        &mut self,
        found: &Found<'_, '_>,
        arrow: &ArrowFunctionExpression<'_>,
        parameters: &[h::Binding],
        scope: HashMap<String, h::Binding>,
    ) -> Result<(h::Block, Option<h::Expr>)> {
        let Found { fact, .. } = *found;
        if arrow.r#async {
            let call = self.async_element_call(arrow, parameters)?;
            let block = h::Block {
                bindings: Vec::new(),
                statements: Vec::new(),
            };
            return Ok((block, Some(call)));
        }
        let result_kind = match fact.method {
            ArrayCallbackMethod::ForEach => callback_body::CallbackResult::Discard,
            ArrayCallbackMethod::Map => {
                let element = match fact.result.and_then(|ty| ty.payload) {
                    Some(h::PayloadKind::Array(kind)) => kind.value_type(),
                    _ => h::ValueType::plain(h::ScalarKind::Number),
                };
                callback_body::CallbackResult::Value(self.callback_element_type(arrow, element))
            }
            ArrayCallbackMethod::FlatMap
            | ArrayCallbackMethod::Reduce
            | ArrayCallbackMethod::ReduceRight => callback_body::CallbackResult::Value(
                fact.result
                    .ok_or_else(|| anyhow::anyhow!("the method has a checked result type"))?,
            ),
            _ => callback_body::CallbackResult::Test,
        };
        self.scopes.push(scope);
        let lowered = self.callback_body(arrow, result_kind);
        self.scopes.pop();
        lowered
    }

    /// What a callback loop over the array of `fact` requires of it.
    fn callback_requirement(
        &self,
        fact: &ArrayCallback,
        arrow: &ArrowFunctionExpression<'_>,
        visits_undefined: bool,
    ) -> Presence {
        // A default of the parameter is what a missing element reads as.
        let reads_element = arrow
            .params
            .items
            .first()
            .is_some_and(|parameter| parameter.initializer.is_none());
        // `find` and `findIndex` call the callback for a hole too, and a typed array has none.
        if matches!(fact.array.payload, Some(h::PayloadKind::Array(kind)) if kind.stores_undefined())
        {
            return Presence::BoundaryChecked;
        }
        let skips_holes = !visits_undefined
            && !matches!(fact.array.payload, Some(h::PayloadKind::TypedArray(_)))
            && !matches!(
                fact.method,
                ArrayCallbackMethod::FindIndex | ArrayCallbackMethod::Find
            );
        match (fact.require_dense, visits_undefined) {
            (true, true) => Presence::NeedsProof(ElementProof::HoleFree),
            (true, false) => Presence::NeedsProof(ElementProof::Dense),
            (false, _) if skips_holes && fact.excludes_undefined => {
                Presence::NeedsProof(ElementProof::NoUndefinedStoredHere)
            }
            (false, _) if skips_holes => Presence::NeedsProof(ElementProof::NoStoredUndefined),
            // The optional parameter receives the actual indexed value, including a hole.
            (false, _)
                if reads_element
                    && !fact.element.undefined
                    && matches!(fact.array.payload, Some(h::PayloadKind::Array(_))) =>
            {
                Presence::NeedsProof(ElementProof::NeverLacking)
            }
            _ => Presence::BoundaryChecked,
        }
    }

    fn callback_ignores_element(
        &self,
        fact: &ArrayCallback,
        arrow: &ArrowFunctionExpression<'_>,
    ) -> bool {
        // A checked project array has no project getter serving its indexed keys
        // (the checker also relies on that fact in code_free). FindIndex observes
        // the index, not the element; an unused simple binding without a default
        // therefore needs neither the element read nor the presence obligation.
        // Use the normalized program's semantic binding, not its spelling: a
        // shadowed name is not a read of the callback parameter.
        fact.method == ArrayCallbackMethod::FindIndex
            && matches!(fact.array.payload, Some(h::PayloadKind::Array(_)))
            && arrow.params.items.first().is_none_or(|parameter| {
                parameter.initializer.is_none()
                    && matches!(&parameter.pattern,
                    BindingPattern::BindingIdentifier(name)
                        if name.symbol_id.get().is_some_and(|symbol| {
                            self.normalized.scoping.get_resolved_reference_ids(symbol).is_empty()
                        }))
            })
    }

    fn callback_loop(&mut self, found: &Found<'_, '_>) -> Result<CallbackLoop> {
        let Found { call, member, fact } = *found;
        let method = fact.method;
        let span = call.span;
        if method == ArrayCallbackMethod::Join {
            return self.join_loop(found);
        }
        if matches!(fact.array.payload, Some(h::PayloadKind::List(_))) {
            return self.list_loop(found);
        }
        let CallbackShape {
            descending,
            reduce,
            initial,
            this_argument,
            seedless,
            arrow,
            names,
            bounded_by_array,
            changes,
            visits_undefined,
            unverified_element,
            narrowed_on_word,
        } = self.callback_shape(found)?;
        let number = h::ValueType::plain(h::ScalarKind::Number);
        let array = self.binding("__array", fact.array, false);
        let length = self.binding("__length", number, false);
        let position = self.binding("__position", number, true);
        // The receiver is evaluated once, before the callback runs, as in ECMAScript.
        let receiver = self.expr(&member.object)?;
        let capture = self.declare(&array, receiver, span);
        let held = self.hold_callback_value(arrow)?;
        // `thisArg` is evaluated after the receiver and before the loop, and an arrow function
        // ignores the value, so it is only evaluated. `this` and a literal are not: they have no
        // effect, and a behaviour's `this` has no value representation to evaluate.
        let this_value = match this_argument {
            Some(argument) => {
                let value = argument.as_expression().ok_or_else(|| {
                    typeudon_hir::Unsupported::reject(
                        "an array method takes a `this` value".to_string(),
                    )
                })?;
                if matches!(value.without_parentheses(), Expression::ThisExpression(_))
                    || value.is_literal()
                {
                    None
                } else {
                    let value = self.expr(value)?;
                    Some(self.synthetic_statement(h::StmtKind::Eval(value), span))
                }
            }
            None => None,
        };
        let (accumulator, seeded) = self.reduce_setup(found, initial, seedless, span)?;
        let size = self.array_length(&array, span);
        let snapshot = self.declare(&length, size, span);
        let mut bindings = vec![array.clone(), length.clone(), position.clone()];
        let mut statements = vec![capture];
        let ignores_element = self.callback_ignores_element(&fact, arrow);
        let requirement = if ignores_element {
            Presence::BoundaryChecked
        } else {
            self.callback_requirement(&fact, arrow, visits_undefined)
        };
        let source = ElementSource::capture(self, &array, requirement, &mut statements, span);
        if let Some((declaration, binding)) = held {
            statements.push(declaration);
            bindings.push(binding);
        }
        statements.extend(this_value);
        let mut accumulator_binding = None;
        if let Some((declaration, binding)) = accumulator {
            statements.push(declaration);
            accumulator_binding = Some(binding);
        }
        let seeded = seeded.map(|(declaration, flag)| {
            statements.push(declaration);
            bindings.push(flag.clone());
            flag
        });
        statements.push(snapshot);
        let result = self.declare_callback_result(
            found,
            accumulator_binding,
            &length,
            narrowed_on_word,
            &mut statements,
        )?;
        if let Some(result) = &result {
            bindings.push(result.clone());
        }

        let (start, test, update) = self.loop_header(
            &array,
            &length,
            &position,
            descending,
            bounded_by_array,
            span,
        );

        // The element is read by position, so a hole or a slot past a shrunk end reads as
        // `undefined`; the element type excludes `undefined`, which makes that the skipped case.
        // The callback gets copies: it may assign its parameters, and `filter` keeps the element
        // as it was read.
        let mut maybe_absent = fact.element;
        let typed_receiver = matches!(fact.array.payload, Some(h::PayloadKind::TypedArray(_)));
        // A required element must fit the callback parameter at the indexed load.
        // Giving its temporary an optional type loses even a proved presence before
        // the parameter copy. The layout requirement still checks holes and stored
        // undefined, and the index read must independently prove the live bound.
        let distinct_occupancy = matches!(fact.array.payload, Some(h::PayloadKind::Array(kind)) if kind.stores_undefined());
        maybe_absent.undefined = distinct_occupancy
            || !typed_receiver
                && requirement != Presence::NeedsProof(ElementProof::NeverLacking)
                && (!bounded_by_array || visits_undefined);
        // Why counted as a declared-absent local when a `filter` keeps `undefined`: the growth
        // analysis skips generated items because a result only receives a present one, but here
        // the pushed element may be a stored `undefined`, which makes the result array hold one.
        let item = h::Binding {
            generated: !((visits_undefined || fact.element.undefined)
                && fact.result_admits_undefined),
            ..self.binding("__item", maybe_absent, false)
        };
        let fetched = source.at_position(self, &position, span);
        let load = self.declare(&item, fetched, span);
        // Why the read waits for a test against the live length: the range proofs recognise an
        // element read under `position < array.length` and do not relate the cached `length` to
        // the array, so a read placed before the test never proves present and its value has no
        // range. Only a number element gains from it, and a `map` result keeps its hole for the
        // position past a shrunk end.
        let number_element = matches!(fact.element.payload, Some(h::PayloadKind::Scalar(_)))
            && !fact.element.nullable();
        let live_guard = !visits_undefined && !bounded_by_array && number_element;
        let guarded_load = (visits_undefined || live_guard || distinct_occupancy)
            && !typed_receiver
            && !matches!(
                method,
                ArrayCallbackMethod::FindIndex | ArrayCallbackMethod::Find
            );
        let mut inner_bindings = Vec::new();
        let mut inner = Vec::new();
        let mut guarded = None;
        if !ignores_element {
            inner_bindings.push(item.clone());
            if guarded_load {
                guarded = Some((load, std::mem::take(&mut inner_bindings)));
            } else {
                inner.push(load);
            }
        }
        let mut scope = HashMap::default();
        let mut parameters = Vec::new();
        let mut copies = Vec::new();
        // `reduce` passes the accumulator first.
        if let (true, Some(result)) = (reduce, &result) {
            let accumulator = self.parameter_binding(&names, 0, result.declared, &mut scope);
            let current = self.read(result, span);
            copies.push(self.declare(&accumulator, current, span));
            parameters.push(accumulator);
        }
        let at = usize::from(reduce);
        let element = if ignores_element {
            self.binding("__unused_element", fact.element, false)
        } else {
            self.parameter_binding(&names, at, fact.element, &mut scope)
        };
        let default = arrow
            .params
            .items
            .get(at)
            .and_then(|parameter| parameter.initializer.as_deref())
            .filter(|_| {
                matches!(
                    method,
                    ArrayCallbackMethod::Find | ArrayCallbackMethod::FindIndex
                )
            });
        if !ignores_element {
            parameters.push(element.clone());
            let copy = match default {
                Some(default) => self.element_or_default(&item, default, span)?,
                None => self.read(&item, span),
            };
            copies.push(self.declare(&element, copy, span));
        }
        if let Some(name) = names.get(at + 1) {
            let index = self.binding(name, number, true);
            let current = self.read(&position, span);
            copies.push(self.declare(&index, current, span));
            parameters.push(index.clone());
            scope.insert(name.clone(), index);
        }
        // The third parameter is the receiver itself, not a copy: the callback sees the array
        // the method was called on, so its writes through the parameter reach that array.
        if let Some(name) = names.get(at + 2) {
            let receiver = self.binding(name, fact.array, true);
            let current = self.read(&array, span);
            copies.push(self.declare(&receiver, current, span));
            parameters.push(receiver.clone());
            scope.insert(name.clone(), receiver);
        }

        let (mut block, value) = self.callback_value(found, arrow, &parameters, scope)?;
        block.bindings.splice(0..0, parameters);
        block.statements.splice(0..0, copies);
        let present = {
            let value = self.read(&item, span);
            let undefined = self.literal(h::Literal::Undefined, span);
            self.synthetic(
                h::ExprKind::Binary {
                    operator: h::BinaryOperator::StrictInequality,
                    left: Box::new(value),
                    right: Box::new(undefined),
                },
                span,
            )
        };
        let flags = StepFlags {
            typed_receiver,
            visits_undefined,
            unverified_element,
            early_returns: !callback_body::returns_at_end(
                arrow,
                method != ArrayCallbackMethod::ForEach,
            ),
            arrow_span: arrow.span,
        };
        let body = self.callback_step(
            found, value, block, &result, &item, &position, &element, flags, span,
        )?;
        let body = match &seeded {
            Some(seeded) => {
                let result = result
                    .as_ref()
                    .ok_or_else(|| anyhow::anyhow!("reduce has a result"))?;
                self.seed_reduce(body, seeded, result, &item, span)
            }
            None => body,
        };
        self.place_step(
            found,
            StepParts {
                body,
                present,
                guarded,
                live_guard,
                result: &result,
                array: &array,
                position: &position,
                visits_undefined,
                changes,
                typed_receiver,
            },
            &mut inner,
            span,
        )?;
        let iteration = self.synthetic_statement(
            h::StmtKind::Block(h::Block {
                bindings: inner_bindings,
                statements: inner,
            }),
            span,
        );
        statements.push(self.synthetic_statement(
            h::StmtKind::For {
                init: Some(h::ForInit::Declarations(vec![start])),
                test: Some(test),
                update: Some(update),
                body: Box::new(iteration),
            },
            span,
        ));
        if let Some(seeded) = &seeded {
            statements.push(self.reduce_empty_check(seeded, span));
        }
        Ok(CallbackLoop {
            bindings,
            statements,
            result,
        })
    }
}

impl Builder<'_> {
    /// The element, or the value of the parameter's default where the element is `undefined`.
    /// The default is evaluated only there.
    fn element_or_default(
        &mut self,
        item: &h::Binding,
        default: &Expression<'_>,
        span: oxc_span::Span,
    ) -> Result<h::Expr> {
        let tested = self.read(item, span);
        let undefined = self.literal(h::Literal::Undefined, span);
        let test = self.synthetic(
            h::ExprKind::Binary {
                operator: h::BinaryOperator::StrictInequality,
                left: Box::new(tested),
                right: Box::new(undefined),
            },
            span,
        );
        let consequent = self.read(item, span);
        let alternate = self.expr(default)?;
        Ok(self.synthetic(
            h::ExprKind::Conditional {
                test: Box::new(test),
                yes: Box::new(consequent),
                no: Box::new(alternate),
            },
            span,
        ))
    }

    /// `position < array.length`, read when evaluated.
    pub(super) fn below_live_length(
        &mut self,
        position: &h::Binding,
        array: &h::Binding,
        span: oxc_span::Span,
    ) -> h::Expr {
        let at = self.read(position, span);
        let size = self.array_length(array, span);
        self.synthetic(
            h::ExprKind::Binary {
                operator: h::BinaryOperator::LessThan,
                left: Box::new(at),
                right: Box::new(size),
            },
            span,
        )
    }

    /// The statement that leaves a hole in the `map` result for a position the source lacks.
    fn push_hole(
        &mut self,
        result: Option<&h::Binding>,
        array: &h::Binding,
        span: oxc_span::Span,
    ) -> Box<h::Stmt> {
        let result = result.expect("a map has a result");
        let target = self.read(result, span);
        let source = self.read(array, span);
        let append = self.synthetic(
            h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::ArrayPushHole),
                receiver: Some(Box::new(target)),
                arguments: vec![source],
            },
            span,
        );
        Box::new(self.synthetic_statement(h::StmtKind::Eval(append), span))
    }
}

impl Builder<'_> {
    /// `Array.from({ length: n }, (_, i) => value)`: the loop that pushes the callback's value for
    /// each index below `n`, placed in front of the statement that uses the array. The count is
    /// checked by the same rule as `new Array(n)` (a proven integer in the Int32 range), because
    /// Node throws a `RangeError` for a length it cannot build.
    fn hoist_array_from_length(
        &mut self,
        expression: &Expression<'_>,
    ) -> Result<Option<CallbackLoop>> {
        let Expression::CallExpression(call) = expression.without_parentheses() else {
            return Ok(None);
        };
        // The fact is keyed by the member name, because `Array.from(...).map(...)` shares the start
        // of its call with the outer call.
        let Expression::StaticMemberExpression(callee) = &call.callee else {
            return Ok(None);
        };
        let Some(&array_type) = self
            .checked
            .host_calls
            .array_from_length_calls
            .get(&Site::of_oxc(callee))
        else {
            return Ok(None);
        };
        let span = call.span;
        typeudon_hir::ensure_supported!(
            !call.optional && call.type_arguments.is_none(),
            "Array.from takes its arguments directly"
        );
        let [object, callback] = call.arguments.as_slice() else {
            typeudon_hir::bail_unsupported!("Array.from takes an array-like and a callback");
        };
        let (
            Some(Expression::ObjectExpression(object)),
            Some(Expression::ArrowFunctionExpression(arrow)),
        ) = (
            object.as_expression().map(Expression::without_parentheses),
            callback.as_expression(),
        )
        else {
            typeudon_hir::bail_unsupported!(
                "Array.from takes an object with a length and an arrow function written in place"
            );
        };
        let [ObjectPropertyKind::ObjectProperty(property)] = object.properties.as_slice() else {
            typeudon_hir::bail_unsupported!("the array-like of Array.from has a length only");
        };
        typeudon_hir::ensure_supported!(
            property.kind == PropertyKind::Init
                && !property.computed
                && !property.method
                && !property.shorthand
                && matches!(&property.key, PropertyKey::StaticIdentifier(key) if key.name == "length"),
            "the array-like of Array.from has a plain length property"
        );
        let parameters = &arrow.params;
        typeudon_hir::ensure_supported!(
            !arrow.r#async
                && arrow.type_parameters.is_none()
                && parameters.rest.is_none()
                && parameters.items.len() <= 2,
            "an Array.from callback takes up to two plain parameters"
        );
        let mut names = Vec::new();
        for (at, parameter) in parameters.items.iter().enumerate() {
            let BindingPattern::BindingIdentifier(name) = &parameter.pattern else {
                typeudon_hir::bail_unsupported!(
                    "Array.from callback parameters must be plain names"
                );
            };
            // The index is always passed; the element of an array-like is `undefined`.
            typeudon_hir::ensure_supported!(
                (parameter.initializer.is_none() && !parameter.optional) || at > 0,
                "Array.from callback parameters must be plain names"
            );
            names.push(name.name.to_string());
        }
        typeudon_hir::ensure_supported!(
            !callback_body::uses_own_frame(arrow),
            "an Array.from callback cannot await, yield or read arguments"
        );
        let h::ValueType {
            payload: Some(h::PayloadKind::Array(kind)),
            ..
        } = array_type
        else {
            bail!("an Array.from result has an array type");
        };

        let number = h::ValueType::plain(h::ScalarKind::Number);
        let position = self.binding("__position", number, true);
        let result = self.binding("__result", array_type, true);
        let length = &property.value;
        let literal = match length.get_inner_expression() {
            Expression::NumericLiteral(number) => Some(number.value),
            _ => None,
        };
        let is_count =
            matches!(&literal, Some(n) if n.is_finite() && *n >= 0.0 && n.fract() == 0.0);
        let count = self.binding("__count", number, !is_count);
        let length = self.expr(length)?;
        let mut statements = vec![self.declare(&count, length, span)];
        // ToLength of the property: `NaN` and a negative value give 0 (the test is false for
        // `NaN`) and a fraction is cut, so only a count beyond 2 ** 32 - 1 is a `RangeError`. A
        // literal that is already a count needs none, and keeps the proofs a plain count has.
        if !is_count {
            let tested = self.read(&count, span);
            let zero = self.literal(h::Literal::Number(0.0), span);
            let positive = self.synthetic(
                h::ExprKind::Binary {
                    operator: h::BinaryOperator::GreaterThan,
                    left: Box::new(tested),
                    right: Box::new(zero),
                },
                span,
            );
            let read = self.read(&count, span);
            let cut = self.synthetic(
                h::ExprKind::Call {
                    target: h::CallTarget::Host(h::HostCall::Math(h::MathIntrinsic::Trunc)),
                    receiver: None,
                    arguments: vec![read],
                },
                span,
            );
            let none = self.literal(h::Literal::Number(0.0), span);
            let length = self.synthetic(
                h::ExprKind::Conditional {
                    test: Box::new(positive),
                    yes: Box::new(cut),
                    no: Box::new(none),
                },
                span,
            );
            statements.push(self.assign(&count, length, span));
        }
        // The count meets the rule for an array length (a proven Int32 integer), as Node throws a
        // `RangeError` for a length it cannot build. Only the check is emitted: the array grows by
        // `push`, which gives it no holes.
        let checked_count = self.read(&count, span);
        let check = self.synthetic(
            h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::ArrayLengthCheck),
                receiver: None,
                arguments: vec![checked_count],
            },
            span,
        );
        statements.push(self.synthetic_statement(h::StmtKind::Eval(check), span));
        let empty = self.synthetic(
            h::ExprKind::Array {
                element: kind,
                items: Vec::new(),
            },
            span,
        );
        statements.push(self.declare(&result, empty, span));

        let zero = self.literal(h::Literal::Number(0.0), span);
        let start = h::Declaration {
            binding: position.clone(),
            initializer: zero,
        };
        let left = self.read(&position, span);
        let right = self.read(&count, span);
        let test = self.synthetic(
            h::ExprKind::Binary {
                operator: h::BinaryOperator::LessThan,
                left: Box::new(left),
                right: Box::new(right),
            },
            span,
        );
        let update = self.synthetic(
            h::ExprKind::Update {
                operator: h::UpdateOperator::Increment,
                target: h::Place::Local(position.id),
                prefix: false,
            },
            span,
        );

        // The first parameter is the array-like's element, which is `undefined` here.
        let mut scope = HashMap::default();
        let mut parameters_bindings = Vec::new();
        let mut copies = Vec::new();
        if let Some(name) = names.first() {
            let element = self.binding(name, h::ValueType::UNDEFINED, true);
            let nothing = self.literal(h::Literal::Undefined, span);
            copies.push(self.declare(&element, nothing, span));
            parameters_bindings.push(element.clone());
            scope.insert(name.clone(), element);
        }
        if let Some(name) = names.get(1) {
            let index = self.binding(name, number, true);
            let current = self.read(&position, span);
            copies.push(self.declare(&index, current, span));
            parameters_bindings.push(index.clone());
            scope.insert(name.clone(), index);
        }
        self.scopes.push(scope);
        let element = self.callback_element_type(arrow, kind.value_type());
        let lowered = self.callback_body(arrow, callback_body::CallbackResult::Value(element));
        self.scopes.pop();
        let (mut block, value) = lowered?;
        block.bindings.splice(0..0, parameters_bindings);
        block.statements.splice(0..0, copies);
        let value =
            value.ok_or_else(|| anyhow::anyhow!("a value-returning callback produces a value"))?;
        let target = self.read(&result, span);
        let push = self.synthetic(
            h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::ArrayPush),
                receiver: Some(Box::new(target)),
                arguments: vec![value],
            },
            span,
        );
        block
            .statements
            .push(self.synthetic_statement(h::StmtKind::Eval(push), span));
        let body = self.synthetic_statement(h::StmtKind::Block(block), arrow.span);
        statements.push(self.synthetic_statement(
            h::StmtKind::For {
                init: Some(h::ForInit::Declarations(vec![start])),
                test: Some(test),
                update: Some(update),
                body: Box::new(body),
            },
            span,
        ));
        self.hoisted.insert(hoist_key(call), result.id);
        Ok(Some(CallbackLoop {
            bindings: vec![count, position, result.clone()],
            statements,
            result: Some(result),
        }))
    }
}

impl Builder<'_> {
    /// `for (const k in o) body` over an object: an indexed loop over the keys it holds.
    pub(super) fn for_in_object_loop(
        &mut self,
        statement: &ForInStatement<'_>,
    ) -> Result<h::StmtKind> {
        let span = statement.span;
        let asked = self.checked.object_facts.for_in_listings
            [&typeudon_frontend_registration::site::Site::of_oxc_for_in(statement)]
            .clone();
        let object = self.expr(&statement.right)?;
        let listing = self.key_query(object, asked, calls::KeyQuery::ForIn, span)?;
        let listing = self.synthetic(listing, span);
        self.scopes.push(HashMap::default());
        let ForStatementLeft::VariableDeclaration(declaration) = &statement.left else {
            self.scopes.pop();
            anyhow::bail!("for-in requires declaration")
        };
        let lowered = (|| -> Result<h::StmtKind> {
            anyhow::ensure!(
                declaration.declarations.len() == 1 && declaration.declarations[0].init.is_none(),
                "for-in requires one binding"
            );
            let key = self.reserve(declaration)?.remove(0);
            let number = h::ValueType::plain(h::ScalarKind::Number);
            let element = h::ArrayElementKind::Scalar(h::ScalarKind::String);
            let names = self.binding("__keys", h::ValueType::array(element), false);
            let position = self.binding("__position", number, true);
            let capture = self.declare(&names, listing, span);
            let zero = self.literal(h::Literal::Number(0.0), span);
            let start = h::Declaration {
                binding: position.clone(),
                initializer: zero,
            };
            let test = self.below_live_length(&position, &names, span);
            let update = self.synthetic(
                h::ExprKind::Update {
                    operator: h::UpdateOperator::Increment,
                    target: h::Place::Local(position.id),
                    prefix: false,
                },
                span,
            );
            let source = self.read(&names, span);
            let at = self.read(&position, span);
            let fetched = self.synthetic(h::ExprKind::boundary_checked_index(source, at), span);
            let copy = self.declare(&key, fetched, span);
            let body = self.statement(&statement.body)?;
            let iteration = self.synthetic_statement(
                h::StmtKind::Block(h::Block {
                    bindings: vec![key],
                    statements: vec![copy, body],
                }),
                span,
            );
            let looped = self.synthetic_statement(
                h::StmtKind::For {
                    init: Some(h::ForInit::Declarations(vec![start])),
                    test: Some(test),
                    update: Some(update),
                    body: Box::new(iteration),
                },
                span,
            );
            Ok(h::StmtKind::Block(h::Block {
                bindings: vec![names, position],
                statements: vec![capture, looped],
            }))
        })();
        self.scopes.pop();
        lowered
    }
}
