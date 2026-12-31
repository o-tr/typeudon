//! Whether a statement needs its earlier operands read into constants because a callback in it
//! writes or calls. The loop of such a callback moves in front of the statement, so whatever the
//! statement reads before the call is read before the loop (`evaluation_order`).
//!
//! Why only then: a statement without such a read keeps its form, and gains no constant.
use super::operand_order::{only_reads, reads_getter};
use super::*;
use crate::check::ArrayCallbackMethod;
use oxc_ast_visit::{Visit, walk};
use oxc_span::GetSpan;
use oxc_syntax::operator::{BinaryOperator, LogicalOperator};
use typeudon_frontend_registration::site::Site;
use typeudon_frontend_registration::source_action::{self, SourceAction};

/// A checked operand whose actual iteration loop is lowered in front of the
/// statement. This is an authored consumer occurrence, not another recognizer
/// for iterator names or syntax; the existing receipt names the shared cursor.
pub(super) fn loop_operand(expression: &Expression<'_>, checked: &CheckedSource) -> bool {
    let span = expression.span();
    checked
        .set_iterators
        .consumers
        .contains_key(&crate::check::SourceSpan {
            start: span.start,
            end: span.end,
        })
}

/// The callback operand of a checked array invocation. The canonical checked
/// operation owns the argument position; a member name alone is not evidence.
fn array_callback_argument<'b, 'a>(
    call: &'b CallExpression<'a>,
    checked: &CheckedSource,
) -> Option<&'b Argument<'a>> {
    let Expression::StaticMemberExpression(member) = &call.callee else {
        return None;
    };
    let fact = checked
        .host_calls
        .array_callback_calls
        .get(&Site::of_oxc(member))?;
    // `join` takes no callback: its argument is the separator.
    (fact.method != ArrayCallbackMethod::Join).then_some(())?;
    call.arguments.first()
}

/// A direct synchronous callback can enter its exact lexical body zero or more
/// times during the checked call, never after it returns. This is an entrance
/// proof only: it does not assert that the body executes, or runs exactly once.
/// Other arguments, named or escaped callbacks and deferred bodies have no
/// authenticated execution home from this receipt.
pub(super) fn synchronous_array_callback_scope(
    call: &CallExpression<'_>,
    checked: &CheckedSource,
) -> Option<ScopeId> {
    if call.optional {
        return None;
    }
    match array_callback_argument(call, checked)?
        .as_expression()?
        .without_parentheses()
    {
        Expression::ArrowFunctionExpression(arrow) if !arrow.r#async => arrow.scope_id.get(),
        Expression::FunctionExpression(function) if !function.r#async && !function.generator => {
            function.scope_id.get()
        }
        _ => None,
    }
}

/// Whether the call runs its callback in a loop of its own, which moves in front of the
/// statement.
pub(super) fn loop_call(call: &CallExpression<'_>, checked: &CheckedSource) -> bool {
    if !matches!(&call.callee, Expression::StaticMemberExpression(_)) {
        return false;
    }
    array_callback_argument(call, checked).is_some()
        || (checked
            .regexp_string_replaces
            .contains(&Site::of_oxc_call(call))
            || checked
                .regexp_string_replace_alls
                .contains(&Site::of_oxc_call(call)))
            && call
                .arguments
                .iter()
                .filter_map(Argument::as_expression)
                .any(is_literal_function)
}

/// Whether the construction fills its Set or Map in a loop, which moves in front of the
/// statement: its entries are anything but a literal array of plain elements.
pub(super) fn collection_loop(new: &NewExpression<'_>, checked: &CheckedSource) -> bool {
    let [argument] = new.arguments.as_slice() else {
        return false;
    };
    checked
        .host_calls
        .map_constructors
        .contains_key(&Site::of_oxc_span(new.span))
        && argument.as_expression().is_some_and(|entries| {
            !matches!(
                entries.get_inner_expression(),
                Expression::ArrayExpression(list)
                    if !list.elements.iter().any(|item| {
                        matches!(item, ArrayExpressionElement::SpreadElement(_))
                    })
            )
        })
}

fn is_literal_function(argument: &Expression<'_>) -> bool {
    matches!(
        argument,
        Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_)
    )
}

/// Whether the loop of the call runs a callback that writes or calls. A callback that is no
/// literal may do either.
fn calls_back(call: &CallExpression<'_>, checked: &CheckedSource, bindings: &Bindings) -> bool {
    let mut callbacks = call.arguments.iter().filter_map(Argument::as_expression);
    loop_call(call, checked)
        && if callbacks.clone().any(is_literal_function) {
            callbacks.any(|argument| {
                is_literal_function(argument) && !only_reads(argument, checked, bindings)
            })
        } else {
            true
        }
}

/// Whether the `+` converts an array to text while one of its operands runs a callback loop.
/// The conversion is a loop in front of its statement too, and it runs after both operands, so
/// the other operand is read into a constant first.
///
/// Why only for an array that a name holds and nothing assigns again: the conversion is recorded
/// by the span of the operand, so a constant that held the array would convert it where it is
/// declared, before the other operand.
pub(super) fn converts_after_a_loop(
    binary: &BinaryExpression<'_>,
    checked: &CheckedSource,
    scoping: &Scoping,
) -> bool {
    let operands = [&binary.left, &binary.right];
    if binary.operator != BinaryOperator::Addition
        || !operands
            .iter()
            .any(|operand| array_converted(operand, checked))
        || operands
            .iter()
            .any(|operand| array_converted(operand, checked) && !never_assigned(operand, scoping))
    {
        return false;
    }
    operands
        .into_iter()
        .any(|operand| contains_callback_loop(operand, checked))
}

/// A deferred function body has its own statement scope. The enclosing
/// expression only owns loops it can execute itself.
pub fn contains_callback_loop(expression: &Expression<'_>, checked: &CheckedSource) -> bool {
    struct Loops<'c> {
        checked: &'c CheckedSource,
        found: bool,
    }
    impl<'a> Visit<'a> for Loops<'_> {
        fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
            self.found |= loop_call(call, self.checked);
            walk::walk_call_expression(self, call);
        }
        fn visit_function(&mut self, _: &Function<'a>, _: ScopeFlags) {}
        fn visit_arrow_function_expression(&mut self, _: &ArrowFunctionExpression<'a>) {}
    }
    let mut loops = Loops {
        checked,
        found: false,
    };
    loops.visit_expression(expression);
    loops.found
}

/// Whether some array that the expression converts to text is not what a name holds for good.
/// A constant that held it would convert it where it is declared.
fn converts_a_computed_array(
    expression: &Expression<'_>,
    checked: &CheckedSource,
    scoping: &Scoping,
) -> bool {
    struct Found<'c> {
        checked: &'c CheckedSource,
        scoping: &'c Scoping,
        found: bool,
    }
    impl<'a> Visit<'a> for Found<'_> {
        fn visit_expression(&mut self, expression: &Expression<'a>) {
            self.found |= array_converted(expression, self.checked)
                && !never_assigned(expression, self.scoping);
            walk::walk_expression(self, expression);
        }
        fn visit_function(&mut self, _: &Function<'a>, _: ScopeFlags) {}
        fn visit_arrow_function_expression(&mut self, _: &ArrowFunctionExpression<'a>) {}
    }
    let mut found = Found {
        checked,
        scoping,
        found: false,
    };
    found.visit_expression(expression);
    found.found
}

fn never_assigned(operand: &Expression<'_>, scoping: &Scoping) -> bool {
    let Expression::Identifier(name) = operand else {
        return false;
    };
    name.reference_id
        .get()
        .and_then(|reference| scoping.get_reference(reference).symbol_id())
        .is_some_and(|symbol| {
            !scoping
                .get_resolved_references(symbol)
                .any(oxc_semantic::Reference::is_write)
        })
}

fn array_converted(operand: &Expression<'_>, checked: &CheckedSource) -> bool {
    checked.host_calls.array_text_at(operand.span()).is_some()
}

/// Whether some function other than the one that declares the name writes it, so that code a
/// callback runs can change it.
fn written_elsewhere(name: &IdentifierReference<'_>, scoping: &Scoping) -> bool {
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
        .any(|reference| reference.is_write() && function_of(reference.scope_id()) != declared)
}

/// Walks a statement's expression in the order it is evaluated.
struct Order<'c> {
    checked: &'c CheckedSource,
    bindings: &'c Bindings,
    scoping: &'c Scoping,
    /// Something a callback could change has been evaluated.
    read: bool,
    /// Code that runs where it is written has been evaluated: a call, `new`, a write, a getter or
    /// a `toString`. No loop may move in front of it, whatever its callback does.
    effect: bool,
    /// Whether what ran so far is reason enough to read a loop's earlier operands into
    /// constants. Not where the statement converts an array that no constant may hold.
    effects_order: bool,
    needed: bool,
}

impl Order<'_> {
    /// A conversion of an array or of an object with a `toString` reads what it holds.
    fn converted(&mut self, operand: &Expression<'_>) {
        let calls = source_action::runs_primitive_conversion(self.checked, operand);
        self.read |= calls || array_converted(operand, self.checked);
        self.effect |= calls;
    }

    /// What was read and run before a choice between branches.
    fn state(&self) -> (bool, bool) {
        (self.read, self.effect)
    }

    fn restore(&mut self, (read, effect): (bool, bool)) {
        self.read = read;
        self.effect = effect;
    }
}

impl<'a> Visit<'a> for Order<'_> {
    // What the visitors below do not take up: a `delete`, a suspension, a conversion by a unary
    // operator and whatever `source_action` does not know count as run where they are written.
    fn visit_expression(&mut self, expression: &Expression<'a>) {
        if loop_operand(expression, self.checked) {
            self.needed |= self.effects_order && self.effect;
            // Consumption reads the live source and advances its shared cursor.
            self.read = true;
            self.effect = true;
            return;
        }
        walk::walk_expression(self, expression);
        match source_action::action(expression) {
            SourceAction::Write | SourceAction::Construct | SourceAction::Suspend => {
                self.read = true;
                self.effect = true;
            }
            SourceAction::Convert(operands) => {
                if matches!(expression, Expression::UnaryExpression(_)) {
                    for operand in operands.iter() {
                        self.converted(operand);
                    }
                }
            }
            // A call, an assignment, an update and a named read have visitors of their own.
            SourceAction::Call(_)
            | SourceAction::Read(_)
            | SourceAction::WriteName(_)
            | SourceAction::WritePattern
            | SourceAction::Nothing
            | SourceAction::Select
            | SourceAction::Arrow
            | SourceAction::Function => {}
        }
    }
    fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
        let looped = loop_call(call, self.checked);
        let writes = looped && calls_back(call, self.checked, self.bindings);
        self.needed |= self.read && writes || self.effects_order && self.effect && looped;
        // The method itself is no read that a callback could change.
        match &call.callee {
            Expression::StaticMemberExpression(member) => self.visit_expression(&member.object),
            callee => self.visit_expression(callee),
        }
        for argument in &call.arguments {
            self.visit_argument(argument);
        }
        self.read = true;
        // A built-in method may write too (`push`), and the lowering moves no loop past any call.
        self.effect |= writes || !looped;
    }
    fn visit_new_expression(&mut self, new: &NewExpression<'a>) {
        self.needed |= self.effects_order && self.effect && collection_loop(new, self.checked);
        walk::walk_new_expression(self, new);
        self.read = true;
        self.effect = true;
    }
    fn visit_static_member_expression(&mut self, member: &StaticMemberExpression<'a>) {
        walk::walk_static_member_expression(self, member);
        self.read = true;
        self.effect |= reads_getter(member, self.checked, self.bindings);
    }
    fn visit_computed_member_expression(&mut self, member: &ComputedMemberExpression<'a>) {
        walk::walk_computed_member_expression(self, member);
        self.read = true;
    }
    fn visit_identifier_reference(&mut self, name: &IdentifierReference<'a>) {
        self.read |= written_elsewhere(name, self.scoping);
    }
    fn visit_update_expression(&mut self, update: &UpdateExpression<'a>) {
        walk::walk_update_expression(self, update);
        self.read = true;
        self.effect = true;
    }
    fn visit_binary_expression(&mut self, binary: &BinaryExpression<'a>) {
        self.needed |= converts_after_a_loop(binary, self.checked, self.scoping);
        walk::walk_binary_expression(self, binary);
        if !binary.operator.is_equality() {
            self.converted(&binary.left);
            self.converted(&binary.right);
        }
        // `in` reads the object. A division of a .NET integer by zero throws here, before what
        // follows runs.
        self.read |= matches!(
            binary.operator,
            BinaryOperator::In | BinaryOperator::Division | BinaryOperator::Remainder
        );
    }
    fn visit_template_literal(&mut self, template: &TemplateLiteral<'a>) {
        for part in &template.expressions {
            self.visit_expression(part);
            self.converted(part);
        }
    }
    fn visit_assignment_expression(&mut self, assign: &AssignmentExpression<'a>) {
        self.visit_assignment_target(&assign.left);
        self.visit_expression(&assign.right);
        self.read = true;
        self.effect = true;
    }
    // What a lazy operator or a conditional reads to choose its branch is not ahead of the
    // branch: the lowering holds that choice in a temporary before the branch's loop runs. Only
    // what was read before the whole expression is.
    fn visit_logical_expression(&mut self, logical: &LogicalExpression<'a>) {
        let before = self.state();
        self.visit_expression(&logical.left);
        if logical.operator != LogicalOperator::Coalesce {
            self.restore(before);
        }
        self.visit_expression(&logical.right);
        self.read = true;
    }
    fn visit_conditional_expression(&mut self, conditional: &ConditionalExpression<'a>) {
        let before = self.state();
        self.visit_expression(&conditional.test);
        for branch in [&conditional.consequent, &conditional.alternate] {
            self.restore(before);
            self.visit_expression(branch);
        }
        self.read = true;
    }
    // A nested function runs when it is called, and its statements are prepared by themselves.
    fn visit_function(&mut self, _: &Function<'a>, _: ScopeFlags) {}
    fn visit_arrow_function_expression(&mut self, _: &ArrowFunctionExpression<'a>) {}
}

impl<'a> ClassNormalization<'_, 'a> {
    fn reads_before_callback(
        &self,
        expression: &Expression<'a>,
        ctx: &TraverseCtx<'a, ()>,
    ) -> bool {
        let mut order = Order {
            checked: self.checked,
            bindings: &self.bindings,
            scoping: ctx.scoping(),
            read: false,
            effect: false,
            effects_order: !converts_a_computed_array(expression, self.checked, ctx.scoping()),
            needed: false,
        };
        order.visit_expression(expression);
        order.needed
    }

    /// Whether the expression is pending for its callbacks alone, and reads nothing ahead of them.
    pub(super) fn ordered_inside(
        &mut self,
        expression: &Expression<'a>,
        ctx: &TraverseCtx<'a, ()>,
    ) -> bool {
        if !self.saves_before_callbacks || self.reads_before_callback(expression, ctx) {
            return false;
        }
        self.saves_before_callbacks = false;
        let other = self.pending(expression);
        self.saves_before_callbacks = true;
        !other
    }

    /// Sets whether the operands of this expression are saved ahead of its callbacks, and
    /// answers the previous setting.
    pub(super) fn enter_callback_order(
        &mut self,
        expression: &Expression<'a>,
        ctx: &TraverseCtx<'a, ()>,
    ) -> bool {
        let needed = self.reads_before_callback(expression, ctx);
        std::mem::replace(&mut self.saves_before_callbacks, needed)
    }
}
