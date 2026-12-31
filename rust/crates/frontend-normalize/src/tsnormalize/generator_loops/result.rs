//! `yield*` whose value is used, expanded where it stands: after the type check, the delegate's
//! body is written in place by the loop expansion with each `return e;` stored in a local that
//! the statement then reads.
//!
//! Why the same expansion as a loop: `for (const x of g(args)) { yield x; }` forwards what the
//! delegate yields in the order it yields it, but a `for...of` drops the value the delegate
//! returns. The expansion writes the delegate's body in the consumer, so a `return e;` of it
//! stores `e` and leaves the expansion, and the value of the `yield*` is the local once the
//! expansion has ended. A body that ends without a `return` leaves the local `undefined`, as
//! `yield*` does. A `return` inside a `try` still runs its `finally` first, and a `return` of the
//! `finally` stores later, which is the value `yield*` produces in ECMAScript.
//!
//! Why the local starts from a value of its own type: a local that started from `undefined` would
//! be read as optional by what follows the expansion, even though every path that completes the
//! delegate has stored a value. A result that admits `undefined` or `null` starts from it, and one
//! that does not needs a literal of its type, which a boolean, a number and a string have; the
//! present mixed result can use a literal of one of its checked member kinds, because the
//! checked result and the unchanged completion guard require every normal completion to store
//! the returned value before the read. A checked array slot may start from a fresh empty
//! array of its own element kind under that same proof; all other unsupported carriers stay written.
//!
//! Why the expansion decides: the statement is rewritten only when the loop over the call is
//! expanded, so a delegate that the expansion refuses leaves the statement as written and keeps
//! the lowering's diagnostic.
//!
//! What is left as written: a delegation in an async generator, one whose guard or
//! preceding evaluations cannot be saved without changing the order, a delegate
//! whose `return` a `finally` can discard, and everything the loop
//! expansion refuses. The statements that may hold one are a declaration of one name, an
//! expression statement, an assignment to a name, `return`, and the test of an `if`.
use super::*;
use crate::tsnormalize::evaluation_order::branch_test;
use crate::tsnormalize::neutral_literal::UnobservedSlotInitial;
use crate::tsnormalize::operand_order::{
    CompletedOperands, HeldOperand, checked_call_receipt, checked_plain_record_member_receipt,
};
use oxc_allocator::{Address, GetAddress, GetAllocator};
use oxc_syntax::operator::LogicalOperator;
use typeudon_frontend_registration::completions;
use typeudon_frontend_support::syntax_effects::is_constant;
use typeudon_frontend_support::syntax_effects::is_primitive_literal;
use typeudon_hir::ValueType;

struct Plan {
    start: u32,
    /// Collected inside out. Each guard controls every step after it.
    steps: std::vec::Vec<Step>,
}

struct Step {
    address: Address,
    save: Option<ValueType>,
    initial: Option<UnobservedSlotInitial>,
    guard: Option<LogicalOperator>,
    resume_capture: bool,
}

/// Only declarations escape the arm. Its effects stay under the same
/// saved tests as the delegation and the eventual reads.
struct Arm<'a> {
    test: Expression<'a>,
    stores: oxc_allocator::Vec<'a, Statement<'a>>,
}

/// What the evaluation of an expression has done, in evaluation order, up to a delegation.
enum Scan {
    /// Evaluated without an effect another code could observe or change.
    Pure,
    /// Evaluated with such an effect, or reading what could change.
    Impure,
    Found(Plan),
    /// A suspension with unproved control or operand order, or one this pass does not read.
    Blocked,
}

#[derive(Clone, Copy)]
enum Capture {
    Original,
    Resume,
    Disabled,
}

struct Scanner<'s, 'a> {
    scoping: &'s Scoping,
    generators: &'s HashMap<Key, Generator<'a>>,
    named: &'s Named,
    /// The class the scanned statement is directly inside of, when it has a name.
    class: Option<SymbolId>,
    checked: &'s CheckedSource,
    /// The constants initialized by a literal of a primitive type.
    primitives: &'s HashSet<SymbolId>,
    completed: &'s CompletedOperands,
    bindings: &'s Bindings,
    hold_prefix: bool,
}

/// The constants initialized by a boolean, numeric or string literal.
pub(super) fn primitive_constants(program: &Program<'_>) -> HashSet<SymbolId> {
    struct Constants(HashSet<SymbolId>);
    impl<'a> Visit<'a> for Constants {
        fn visit_variable_declaration(&mut self, declaration: &VariableDeclaration<'a>) {
            if declaration.kind == VariableDeclarationKind::Const {
                for declarator in &declaration.declarations {
                    if let BindingPattern::BindingIdentifier(id) = &declarator.id
                        && let Some(init) = &declarator.init
                        && let Some(symbol) = id.symbol_id.get()
                        && matches!(
                            init.without_parentheses(),
                            Expression::BooleanLiteral(_)
                                | Expression::NumericLiteral(_)
                                | Expression::StringLiteral(_)
                        )
                    {
                        self.0.insert(symbol);
                    }
                }
            }
            walk::walk_variable_declaration(self, declaration);
        }
    }
    let mut constants = Constants(HashSet::default());
    constants.visit_program(program);
    constants.0
}

/// Whether every `return` of the body is the completion of the generator once it has run. A
/// `return` that a `finally` can discard (by `break`, `continue`, `return` or `throw`, or by an
/// exception that a `try` of the generator itself catches, including one thrown by closing a
/// `for...of` iterator the `return` leaves) would leave its value in the local while `yield*`
/// produces `undefined`, so such a body is left as written.
fn returns_are_final(body: &FunctionBody<'_>) -> bool {
    #[derive(Default)]
    struct Scan {
        /// Enclosing `try` statements with a `finally`, and those whose `finally` can leave
        /// abruptly, and enclosing `try` blocks that a `catch` guards.
        finalizing: usize,
        abrupt: usize,
        guarded: usize,
        /// Enclosing `for...of` bodies: a `return` closes the iterator, which may throw.
        closing: usize,
        sound: bool,
    }
    impl<'a> Visit<'a> for Scan {
        fn visit_try_statement(&mut self, statement: &TryStatement<'a>) {
            let finalizer = statement.finalizer.as_ref();
            let abrupt = finalizer.is_some_and(|finalizer| {
                let found = completions::of_statements(&finalizer.body);
                found.jumps_out() || found.throws
            });
            let has_finalizer = usize::from(finalizer.is_some());
            self.finalizing += has_finalizer;
            self.abrupt += usize::from(abrupt);
            self.guarded += usize::from(statement.handler.is_some());
            self.visit_block_statement(&statement.block);
            self.guarded -= usize::from(statement.handler.is_some());
            if let Some(handler) = &statement.handler {
                self.visit_catch_clause(handler);
            }
            self.finalizing -= has_finalizer;
            self.abrupt -= usize::from(abrupt);
            if let Some(finalizer) = finalizer {
                self.visit_block_statement(finalizer);
            }
        }
        fn visit_for_of_statement(&mut self, statement: &ForOfStatement<'a>) {
            self.closing += 1;
            walk::walk_for_of_statement(self, statement);
            self.closing -= 1;
        }
        fn visit_return_statement(&mut self, _: &ReturnStatement<'a>) {
            if self.abrupt > 0 || ((self.finalizing > 0 || self.closing > 0) && self.guarded > 0) {
                self.sound = false;
            }
        }
        fn visit_function(&mut self, _: &Function<'a>, _: oxc_semantic::ScopeFlags) {}
        fn visit_arrow_function_expression(&mut self, _: &ArrowFunctionExpression<'a>) {}
        fn visit_class(&mut self, _: &Class<'a>) {}
    }
    let mut scan = Scan {
        sound: true,
        ..Scan::default()
    };
    scan.visit_function_body(body);
    scan.sound
}

/// Whether the expression holds a `yield` anywhere outside nested functions.
fn has_yield(expression: &Expression<'_>) -> bool {
    struct Yields(bool);
    impl<'a> Visit<'a> for Yields {
        fn visit_yield_expression(&mut self, _: &YieldExpression<'a>) {
            self.0 = true;
        }
        fn visit_function(&mut self, _: &Function<'a>, _: oxc_semantic::ScopeFlags) {}
        fn visit_arrow_function_expression(&mut self, _: &ArrowFunctionExpression<'a>) {}
        fn visit_class(&mut self, _: &Class<'a>) {}
    }
    let mut yields = Yields(false);
    yields.visit_expression(expression);
    yields.0
}

fn is_global_undefined(id: &IdentifierReference<'_>, scoping: &Scoping) -> bool {
    id.name == "undefined"
        && id
            .reference_id
            .get()
            .is_some_and(|reference| scoping.get_reference(reference).symbol_id().is_none())
}

impl Scanner<'_, '_> {
    /// Where a checked delegation with a usable completion starts.
    fn delegation(&self, expression: &Expression<'_>) -> Option<u32> {
        let Expression::YieldExpression(yielded) = expression.without_parentheses() else {
            return None;
        };
        if !yielded.delegate {
            return None;
        }
        let Expression::CallExpression(call) = yielded.argument.as_ref()?.without_parentheses()
        else {
            return None;
        };
        if call.optional || call.type_arguments.is_some() {
            return None;
        }
        let direct = Call::of(call, self.scoping)?;
        let key = called(self.checked, &direct, self.class, self.named)?;
        let generator = self.generators.get(&key)?;
        match (&key, direct.holder) {
            (Key::Function(symbol), Holder::Binding(binding)) if *symbol == binding => {}
            (Key::Method(class, _, false), Holder::This)
                if instance_receiver(self.checked, self.scoping, direct.name, self.class)
                    == Some(*class) =>
            {
                // The held call and the selected loop body must agree. The
                // receiver alone cannot identify an override or a copied body.
                let site = InstanceSpan::from_oxc(call.span)?;
                if self.checked.held_iterators.method_calls.get(&site)? != &generator.name {
                    return None;
                }
            }
            _ => return None,
        }
        if !generator
            .function
            .body
            .as_ref()
            .is_some_and(|body| returns_are_final(body))
        {
            return None;
        }
        let at = InstancePosition::from_oxc(yielded.span.start);
        let calls = &self.checked.project_calls;
        (calls.generator_delegates.contains_key(&at) && calls.generator_results.contains_key(&at))
            .then_some(yielded.span.start)
    }

    /// Scans the unconditional operands in evaluation order.
    fn scan_in_order<'e, 'a: 'e>(
        &self,
        children: impl IntoIterator<Item = &'e Expression<'a>>,
    ) -> Scan {
        self.operands(children, false)
    }

    fn operands<'e, 'a: 'e>(
        &self,
        children: impl IntoIterator<Item = &'e Expression<'a>>,
        coerces: bool,
    ) -> Scan {
        let mut prefix = std::vec::Vec::new();
        let mut pure = true;
        for child in children {
            if self.completed.contains(child) {
                continue;
            }
            match self.scan(child) {
                Scan::Found(mut plan) => {
                    if self.hold_prefix {
                        for operand in prefix.into_iter().rev() {
                            let Some(saved) = HeldOperand::checked(operand, self.checked) else {
                                return Scan::Blocked;
                            };
                            plan.steps.push(Step {
                                address: saved.address,
                                save: Some(saved.ty),
                                initial: None,
                                guard: None,
                                resume_capture: self.completed.prefix_capture(operand, &saved),
                            });
                        }
                    } else if !pure {
                        return Scan::Blocked;
                    }
                    return Scan::Found(plan);
                }
                Scan::Blocked => return Scan::Blocked,
                Scan::Pure
                    if self.completed.permits_unsaved(child)
                        && (!coerces || self.primitive(child)) => {}
                _ => pure = false,
            }
            if self.hold_prefix && !is_constant(child) {
                prefix.push(child);
            }
        }
        if pure { Scan::Pure } else { Scan::Impure }
    }

    /// Keep the source operator in place, so the other arm and the
    /// continuation still run exactly where the source evaluates them.
    fn guarded(&self, test: &Expression<'_>, arm: &Expression<'_>, when: LogicalOperator) -> Scan {
        if has_yield(test) {
            return match self.scan(test) {
                found @ Scan::Found(..) => found,
                _ => Scan::Blocked,
            };
        }
        let saved = self.completed.contains_guard(test);
        if !saved && !self.hold_prefix {
            return Scan::Blocked;
        }
        let Scan::Found(mut plan) = self.scan(arm) else {
            return Scan::Blocked;
        };
        // Every new conditional slot needs an unobservable initial value.
        // Stop at the next guard: its own arm was checked on the way out.
        for step in plan.steps.iter_mut().rev() {
            if let Some(ty) = step.save {
                let Some(initial) = UnobservedSlotInitial::for_type(ty) else {
                    return Scan::Blocked;
                };
                step.initial = Some(initial);
            }
            if step.guard.is_some() {
                break;
            }
        }
        let (save, resume_capture) = if saved {
            (None, false)
        } else {
            let Some(held) = HeldOperand::checked_guard(test, self.checked) else {
                return Scan::Blocked;
            };
            (Some(held.ty), self.completed.guard_capture(test, &held))
        };
        plan.steps.push(Step {
            address: test.address(),
            save,
            initial: None,
            guard: Some(when),
            resume_capture,
        });
        Scan::Found(plan)
    }

    fn scan(&self, expression: &Expression<'_>) -> Scan {
        match expression {
            Expression::YieldExpression(yielded) => {
                if yielded.delegate {
                    if let Some(start) = self.delegation(expression) {
                        return Scan::Found(Plan {
                            start,
                            steps: std::vec::Vec::new(),
                        });
                    }
                    return Scan::Blocked;
                }
                // The operand of a `yield` is evaluated before the `yield` itself suspends.
                match yielded
                    .argument
                    .as_ref()
                    .map(|argument| self.scan(argument))
                {
                    Some(found @ Scan::Found(..)) => found,
                    _ => Scan::Blocked,
                }
            }
            Expression::BooleanLiteral(_)
            | Expression::NullLiteral(_)
            | Expression::NumericLiteral(_)
            | Expression::StringLiteral(_)
            | Expression::BigIntLiteral(_)
            | Expression::ThisExpression(_) => Scan::Pure,
            Expression::Identifier(id) => {
                let Some(reference) = id.reference_id.get() else {
                    return Scan::Impure;
                };
                match self.scoping.get_reference(reference).symbol_id() {
                    Some(symbol) => {
                        // A constant, an imported name or a class cannot be rebound by the delegate.
                        let flags = self.scoping.symbol_flags(symbol);
                        if flags.is_const_variable() || flags.is_import() || flags.is_class() {
                            Scan::Pure
                        } else {
                            Scan::Impure
                        }
                    }
                    None => {
                        if is_global_undefined(id, self.scoping) {
                            Scan::Pure
                        } else {
                            Scan::Impure
                        }
                    }
                }
            }
            Expression::ParenthesizedExpression(inner) => self.scan(&inner.expression),
            Expression::TSAsExpression(inner) => self.scan(&inner.expression),
            Expression::TSSatisfiesExpression(inner) => self.scan(&inner.expression),
            Expression::TSNonNullExpression(inner) => self.scan(&inner.expression),
            Expression::UnaryExpression(unary) if unary.operator != UnaryOperator::Delete => {
                self.coerced([&unary.argument])
            }
            Expression::BinaryExpression(binary) => self.coerced([&binary.left, &binary.right]),
            Expression::LogicalExpression(logical) => {
                if has_yield(&logical.right) {
                    return self.guarded(&logical.left, &logical.right, logical.operator);
                }
                self.scan_in_order([&logical.left, &logical.right])
            }
            Expression::ConditionalExpression(conditional) => {
                if has_yield(&conditional.consequent) {
                    return self.guarded(
                        &conditional.test,
                        &conditional.consequent,
                        LogicalOperator::And,
                    );
                }
                if has_yield(&conditional.alternate) {
                    return self.guarded(
                        &conditional.test,
                        &conditional.alternate,
                        LogicalOperator::Or,
                    );
                }
                self.scan_in_order([
                    &conditional.test,
                    &conditional.consequent,
                    &conditional.alternate,
                ])
            }
            Expression::CallExpression(call) => {
                if call.optional || call.arguments.iter().any(Argument::is_spread) {
                    return if has_yield(expression) {
                        Scan::Blocked
                    } else {
                        Scan::Impure
                    };
                }
                let checked_call =
                    checked_call_receipt(call, self.checked, self.scoping, self.bindings);
                let callee = match &call.callee {
                    // A static member of a name nothing can rebind reads no state.
                    Expression::StaticMemberExpression(member)
                        if !member.optional && self.is_import(&member.object) =>
                    {
                        Scan::Pure
                    }
                    // A checked direct call or fixed member call whose checked
                    // present primitive operand can be held. Its receiver and
                    // arguments were checked at the original call site.
                    Expression::Identifier(_) if checked_call => Scan::Pure,
                    Expression::StaticMemberExpression(member)
                        if !member.optional && checked_call =>
                    {
                        Scan::Pure
                    }
                    other => self.scan(other),
                };
                match callee {
                    Scan::Found(..) | Scan::Blocked => return Scan::Blocked,
                    Scan::Impure => {
                        return if call
                            .arguments
                            .iter()
                            .any(|argument| argument.as_expression().is_some_and(has_yield))
                        {
                            Scan::Blocked
                        } else {
                            Scan::Impure
                        };
                    }
                    Scan::Pure => {}
                }
                match self.scan_in_order(call.arguments.iter().filter_map(Argument::as_expression))
                {
                    found @ Scan::Found(..) => found,
                    Scan::Blocked => Scan::Blocked,
                    _ => Scan::Impure,
                }
            }
            Expression::TemplateLiteral(template) => self.coerced(template.expressions.iter()),
            Expression::ArrayExpression(array) => {
                if array.elements.iter().any(|element| {
                    matches!(
                        element,
                        ArrayExpressionElement::SpreadElement(_)
                            | ArrayExpressionElement::Elision(_)
                    )
                }) {
                    return if has_yield(expression) {
                        Scan::Blocked
                    } else {
                        Scan::Impure
                    };
                }
                self.scan_in_order(
                    array
                        .elements
                        .iter()
                        .filter_map(ArrayExpressionElement::as_expression),
                )
            }
            _ => {
                if let typeudon_frontend_registration::source_action::SourceAction::Read(member) =
                    typeudon_frontend_registration::source_action::action(expression)
                    && !member.optional
                {
                    // The receiver is evaluated before the member read, which remains at its
                    // original point including any getter effect.
                    return match self.scan(&member.object) {
                        found @ Scan::Found(..) => found,
                        Scan::Blocked => Scan::Blocked,
                        _ => Scan::Impure,
                    };
                }
                if has_yield(expression) {
                    Scan::Blocked
                } else {
                    Scan::Impure
                }
            }
        }
    }

    /// Whether the operand is a primitive whose conversion runs no code: a literal, a constant
    /// initialized by one, or an operator over those.
    fn primitive(&self, expression: &Expression<'_>) -> bool {
        if is_primitive_literal(expression) {
            return true;
        }
        match expression {
            Expression::Identifier(id) => id
                .reference_id
                .get()
                .and_then(|reference| self.scoping.get_reference(reference).symbol_id())
                .is_some_and(|symbol| self.primitives.contains(&symbol)),
            Expression::ParenthesizedExpression(inner) => self.primitive(&inner.expression),
            Expression::UnaryExpression(unary) => {
                unary.operator != UnaryOperator::Delete && self.primitive(&unary.argument)
            }
            Expression::BinaryExpression(binary) => {
                !matches!(
                    binary.operator,
                    BinaryOperator::In | BinaryOperator::Instanceof
                ) && self.primitive(&binary.left)
                    && self.primitive(&binary.right)
            }
            _ => false,
        }
    }

    /// The scan of operands that an operator converts: a converted operand that is not a primitive
    /// may run `valueOf` or `toString`, which is an effect that comes before the delegation.
    fn coerced<'e, 'a: 'e>(&self, operands: impl IntoIterator<Item = &'e Expression<'a>>) -> Scan {
        self.operands(operands, true)
    }

    /// Whether the expression names an import, whose members the delegate cannot change.
    fn is_import(&self, expression: &Expression<'_>) -> bool {
        let Expression::Identifier(id) = expression else {
            return false;
        };
        id.reference_id
            .get()
            .and_then(|reference| self.scoping.get_reference(reference).symbol_id())
            .is_some_and(|symbol| self.scoping.symbol_flags(symbol).is_import())
    }

    /// Try the existing no-temporary proof first. When saving a prefix,
    /// save every nonconstant on the path, even a possibly throwing
    /// computation that precedes a nested effect.
    fn in_statement(mut self, statement: &Statement<'_>, capture: Capture) -> Option<Plan> {
        let root = match statement {
            Statement::VariableDeclaration(declaration)
                if declaration.kind != VariableDeclarationKind::Var =>
            {
                let [declarator] = declaration.declarations.as_slice() else {
                    return None;
                };
                declarator.init.as_ref()?
            }
            Statement::ReturnStatement(statement) => statement.argument.as_ref()?,
            Statement::ExpressionStatement(statement) => match &statement.expression {
                Expression::AssignmentExpression(assignment)
                    if assignment.operator == AssignmentOperator::Assign
                        && matches!(
                            assignment.left,
                            AssignmentTarget::AssignmentTargetIdentifier(_)
                        ) =>
                {
                    &assignment.right
                }
                // A `yield*` statement of its own has no value to read.
                expression if matches!(expression.without_parentheses(), Expression::YieldExpression(yielded) if yielded.delegate) =>
                {
                    return None;
                }
                expression => expression,
            },
            Statement::IfStatement(statement) => &statement.test,
            _ => return None,
        };
        if let Scan::Found(plan) = self.scan(root) {
            return Some(plan);
        }
        if matches!(capture, Capture::Disabled) || !has_yield(root) {
            return None;
        }
        self.hold_prefix = true;
        let Scan::Found(plan) = self.scan(root) else {
            return None;
        };
        // A proven whole operand may contain completed reads. Otherwise
        // only an untouched conditional store has a safe initial slot.
        if matches!(capture, Capture::Resume)
            && plan.steps.iter().any(|step| {
                step.save.is_some()
                    && !step.resume_capture
                    && (step.initial.is_none() || !self.completed.unchanged(step.address))
            })
        {
            return None;
        }
        Some(plan)
    }
}

/// The call a `yield*` that starts at `start` delegates to, copied.
fn delegated_call<'a>(
    statement: &Statement<'a>,
    start: u32,
    allocator: &'a Allocator,
) -> Option<Expression<'a>> {
    struct Find<'a, 'x> {
        start: u32,
        allocator: &'a Allocator,
        found: &'x mut Option<Expression<'a>>,
    }
    impl<'a> Visit<'a> for Find<'a, '_> {
        fn visit_yield_expression(&mut self, yielded: &YieldExpression<'a>) {
            if yielded.delegate && yielded.span.start == self.start {
                *self.found = yielded
                    .argument
                    .as_ref()
                    .map(|argument| argument.clone_in_with_semantic_ids(self.allocator));
            } else {
                walk::walk_yield_expression(self, yielded);
            }
        }
    }
    let mut found = None;
    Find {
        start,
        allocator,
        found: &mut found,
    }
    .visit_statement(statement);
    found
}

/// Replaces the `yield*` that starts at `start` by the read of the local. Why parentheses around
/// the name: they are transparent to the lowering, and take the span of the `yield*`, which keys what
/// the checker knew of the operand.
struct Replace<'x, 'a> {
    start: u32,
    name: &'a str,
    steps: std::vec::Vec<Step>,
    prefix: std::vec::Vec<Statement<'a>>,
    arms: std::vec::Vec<Arm<'a>>,
    checked: &'x mut CheckedSource,
    scoping: &'x Scoping,
    bindings: &'x Bindings,
    done: bool,
    completed: &'x mut CompletedOperands,
    ty: ValueType,
    source_projection: Option<crate::check::type_projection::PrintableType>,
    builder: &'x AstBuilder<'a>,
}

impl<'a> VisitMut<'a> for Replace<'_, 'a> {
    fn visit_expression(&mut self, expression: &mut Expression<'a>) {
        if self
            .steps
            .last()
            .is_none_or(|step| step.address != expression.address())
        {
            let checkpoint = self.completed.checkpoint();
            self.replace_yield(expression);
            let changed = checkpoint != self.completed.checkpoint();
            if changed
                && matches!(expression, Expression::StaticMemberExpression(_))
                && let Some(chain) = checked_plain_record_member_receipt(
                    expression,
                    self.completed,
                    self.checked,
                    self.bindings,
                )
            {
                self.completed
                    .record_plain_record_member(expression, checkpoint, &chain);
            }
            self.completed.finish_rewrite(expression, checkpoint);
            if changed
                && let Expression::CallExpression(call) = expression
                && checked_call_receipt(call, self.checked, self.scoping, self.bindings)
            {
                self.completed.record_call(expression);
            }
            return;
        }
        let step = self.steps.pop().expect("matched operand");
        if let Some(ty) = step.save {
            let b = self.builder;
            let at = self.checked.view_facts.next_synthetic;
            self.checked.view_facts.next_synthetic += 1;
            let name = b
                .allocator()
                .alloc_str(&format!("{}_p{}", self.name, self.prefix.len()));
            let read = Expression::new_parenthesized_expression(
                expression.span(),
                Expression::new_identifier(SPAN, name, b),
                b,
            );
            let value = std::mem::replace(expression, read);
            let checkpoint = self.completed.checkpoint();
            self.completed.record(expression, &ty);
            self.completed.finish_rewrite(expression, checkpoint);
            self.checked.locals.local_types.insert(
                typeudon_frontend_registration::site::Site::synthetic(at, at + 1),
                ty,
            );
            let (kind, initial) = if let Some(arm) = self.arms.last_mut() {
                let initial = step
                    .initial
                    .expect("planned conditional slot")
                    .expression(b, self.checked, None)
                    .expect("a saved conditional operand has a primitive checked carrier");
                arm.stores.push(Statement::new_expression_statement(
                    SPAN,
                    Expression::new_assignment_expression(
                        SPAN,
                        AssignmentOperator::Assign,
                        AssignmentTarget::new_assignment_target_identifier(SPAN, name, b),
                        value,
                        b,
                    ),
                    b,
                ));
                (VariableDeclarationKind::Let, initial)
            } else {
                (VariableDeclarationKind::Const, value)
            };
            self.prefix.push(local(b, at, name, kind, initial, None));
        }
        if let Some(when) = step.guard {
            // A held test or a previously completed operand is now a
            // private read. Never duplicate the original test expression.
            let b = self.builder;
            let read = match expression.without_parentheses() {
                Expression::Identifier(id) => Expression::new_identifier(SPAN, id.name, b),
                Expression::UnaryExpression(unary)
                    if unary.operator == UnaryOperator::LogicalNot =>
                {
                    let Expression::Identifier(id) = unary.argument.without_parentheses() else {
                        unreachable!("saved guard is a private read");
                    };
                    Expression::new_unary_expression(
                        expression.span(),
                        UnaryOperator::LogicalNot,
                        Expression::new_identifier(SPAN, id.name, b),
                        b,
                    )
                }
                _ => unreachable!("saved guard is a private read"),
            };
            self.arms.push(Arm {
                test: branch_test(when, read, b),
                stores: oxc_allocator::Vec::new_in(b),
            });
        }
    }
}

impl<'a> Replace<'_, 'a> {
    fn replace_yield(&mut self, expression: &mut Expression<'a>) {
        if !self.done
            && let Expression::YieldExpression(yielded) = expression
            && yielded.delegate
            && yielded.span.start == self.start
        {
            let b = self.builder;
            *expression = Expression::new_parenthesized_expression(
                yielded.span,
                Expression::new_identifier(SPAN, self.name, b),
                b,
            );
            self.completed
                .record_delegated(expression, &self.ty, self.source_projection.as_ref());
            self.done = true;
            return;
        }
        walk_mut::walk_expression(self, expression);
    }
}

impl<'a> Expand<'_, 'a, '_> {
    /// The statements that replace `statement` when it holds a `yield*` whose value is read: the
    /// declaration of the local, the expansion of the delegate, and the statement reading it.
    pub(super) fn delegation_result(
        &mut self,
        statement: &mut Statement<'a>,
    ) -> Option<std::vec::Vec<Statement<'a>>> {
        if self.asynchronous || self.checked.project_calls.generator_results.is_empty() {
            return None;
        }
        // Once scopes have been rebuilt, changed subtrees are no longer
        // identifiable by arena address. Never restart capture then.
        let mut capture = if self
            .checked
            .project_calls
            .delegation_loops
            .contains(&text_offset(statement.span().start))
        {
            Capture::Disabled
        } else {
            Capture::Original
        };
        let mut completed = CompletedOperands::default();
        let mut written = std::vec::Vec::new();
        // Before scopes are rebuilt, the exact result reads are still known.
        // Bound rescans by the same budget as separate expansion rounds.
        for _ in 0..MAX_DEPTH {
            let Some(pair) = self.next_delegation(statement, &mut completed, capture) else {
                break;
            };
            written.extend(pair);
            if matches!(capture, Capture::Original) {
                capture = Capture::Resume;
            }
        }
        (!written.is_empty()).then_some(written)
    }

    fn next_delegation(
        &mut self,
        statement: &mut Statement<'a>,
        completed: &mut CompletedOperands,
        capture: Capture,
    ) -> Option<std::vec::Vec<Statement<'a>>> {
        let Plan { start, steps } = Scanner {
            hold_prefix: false,
            completed,
            scoping: self.scoping,
            generators: self.generators,
            named: &self.named,
            class: self.class,
            checked: self.checked,
            bindings: self.bindings,
            primitives: &self.primitives,
        }
        .in_statement(statement, capture)?;
        let at = InstancePosition::from_oxc(start);
        let element = self
            .checked
            .project_calls
            .generator_delegates
            .get(&at)?
            .element;
        let receipt = self.checked.project_calls.generator_results.get(&at)?;
        let result = receipt.carrier;
        let source_projection = receipt.source.clone();
        let annotation = if !result.is_primitive()
            && (result.nullable()
                || matches!(result.payload, Some(crate::hir::PayloadKind::Object(_))))
        {
            Some(crate::tsnormalize::synthesized_functions::exact_annotation(
                receipt.source.as_ref()?,
                result,
                &self.builder,
            )?)
        } else if result.is_primitive()
            && (result.nullable()
                || matches!(result.payload, Some(crate::hir::PayloadKind::Mixed(_))))
        {
            crate::tsnormalize::synthesized_functions::annotation(
                &crate::check::ParameterSignature {
                    ty: result,
                    stable_reference: false,
                    never: false,
                },
                &self.builder,
                None,
            )
        } else {
            None
        };
        let initial = UnobservedSlotInitial::for_completion(result, source_projection.as_ref())?;
        let call = delegated_call(statement, start, self.allocator)?;
        let number = *self.number;
        let (loop_name, result_name) = (
            self.allocator.alloc_str(&format!("{PREFIX}{number}_d")),
            self.allocator.alloc_str(&format!("{PREFIX}{number}_r")),
        );
        let b = &self.builder;
        let loop_at = self.checked.view_facts.next_synthetic;
        let result_at = loop_at + 1;
        // Reserved now: the expansion takes offsets of its own. The types are recorded once it has succeeded, so a refusal leaves no local behind.
        self.checked.view_facts.next_synthetic += 2;
        let loop_variable = VariableDeclarator::new(
            SPAN,
            BindingPattern::new_binding_identifier(Span::new(loop_at, loop_at + 1), loop_name, b),
            None::<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>>,
            None,
            false,
            b,
        );
        let left = ForStatementLeft::new_variable_declaration(
            SPAN,
            VariableDeclarationKind::Const,
            oxc_allocator::Vec::from_array_in([loop_variable], b),
            false,
            b,
        );
        let forward = Statement::new_expression_statement(
            SPAN,
            Expression::new_yield_expression(
                SPAN,
                false,
                Some(Expression::new_identifier(SPAN, loop_name, b)),
                b,
            ),
            b,
        );
        let body = Statement::new_block_statement(
            SPAN,
            oxc_allocator::Vec::from_array_in([forward], b),
            b,
        );
        let delegate =
            Statement::new_for_of_statement(statement.span(), false, left, call, body, b);
        let Statement::ForOfStatement(delegate) = &delegate else {
            return None;
        };
        // The loop stands where the statement does.
        delegate.scope_id.set(self.scopes.last().copied().flatten());
        self.checked.project_calls.delegation_loops.insert(
            typeudon_frontend_registration::site::text_offset(statement.span().start),
        );
        self.result = Some(result_name);
        let expansion = self.expand(delegate, &[]);
        self.result = None;
        let expansion = expansion?;
        self.checked.locals.local_types.insert(
            typeudon_frontend_registration::site::Site::synthetic(loop_at, loop_at + 1),
            element,
        );
        self.checked.locals.local_types.insert(
            typeudon_frontend_registration::site::Site::synthetic(result_at, result_at + 1),
            result,
        );
        let b = &self.builder;
        // Only the successful existing completion/body proof can materialize
        // the checked unobserved slot's initial value.
        let initial = initial.expression(b, self.checked, source_projection.as_ref())?;
        let declaration = local(
            b,
            result_at,
            result_name,
            VariableDeclarationKind::Let,
            initial,
            annotation,
        );
        let mut replace = Replace {
            steps,
            prefix: std::vec::Vec::new(),
            arms: std::vec::Vec::new(),
            checked: self.checked,
            scoping: self.scoping,
            bindings: self.bindings,
            start,
            name: result_name,
            done: false,
            completed,
            ty: result,
            source_projection,
            builder: &self.builder,
        };
        replace.visit_statement(statement);
        assert!(replace.steps.is_empty() && replace.done);
        let mut expansion = expansion;
        for mut arm in replace.arms.into_iter().rev() {
            if !arm.stores.is_empty() {
                arm.stores.push(expansion);
                expansion = Statement::new_block_statement(SPAN, arm.stores, b);
            }
            expansion = Statement::new_if_statement(SPAN, arm.test, expansion, None, b);
        }
        replace.prefix.extend([declaration, expansion]);
        Some(replace.prefix)
    }
}

fn local<'a>(
    b: &AstBuilder<'a>,
    at: u32,
    name: &'a str,
    kind: VariableDeclarationKind,
    initial: Expression<'a>,
    type_annotation: Option<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>>,
) -> Statement<'a> {
    let declarator = VariableDeclarator::new(
        SPAN,
        BindingPattern::new_binding_identifier(Span::new(at, at + 1), name, b),
        type_annotation,
        Some(initial),
        false,
        b,
    );
    Statement::new_variable_declaration(
        SPAN,
        kind,
        oxc_allocator::Vec::from_array_in([declarator], b),
        false,
        b,
    )
}
