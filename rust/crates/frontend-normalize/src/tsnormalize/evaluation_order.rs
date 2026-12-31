//! An operand that needs statements of its own (see `Pending`) and that `first_evaluation` could not
//! move in front of its statement: what the statement evaluates before it is read into constants, a lazy
//! operator becomes the `if` that evaluates its right side, and the condition of a loop is tested
//! at the top of its body; a spread is evaluated like any operand; the target of a compound assignment is read into a constant first.
//!
//! Why `first_evaluation` stays: it moves nothing but what is the same order without a temporary,
//! so the common programs gain no constants. Why constants and not a sequence: the lowering has no
//! expression that runs code and then answers another value. Why a probe on a copy first: a form
//! this does not follow would otherwise leave the statement half rewritten.
use super::callback_order;
use super::operand_order::{constant, only_reads, reads_getter};
use super::*;
use oxc_allocator::GetAddress;
use oxc_ast_visit::{Visit, walk};
use oxc_span::GetSpan;
use oxc_syntax::operator::{LogicalOperator, UnaryOperator};
use typeudon_frontend_registration::source_action::runs_primitive_conversion;

/// Test the saved left value for entry into the right operand. A ternary
/// selects its true and false arms by the same tests as AND and OR.
pub(super) fn branch_test<'a>(
    operator: LogicalOperator,
    read: Expression<'a>,
    ctx: &impl oxc_ast::builder::GetAstBuilder<'a>,
) -> Expression<'a> {
    match operator {
        LogicalOperator::And => read,
        LogicalOperator::Or => {
            Expression::new_unary_expression(SPAN, UnaryOperator::LogicalNot, read, ctx)
        }
        LogicalOperator::Coalesce => Expression::new_binary_expression(
            SPAN,
            read,
            BinaryOperator::Equality,
            Expression::new_null_literal(SPAN, ctx),
            ctx,
        ),
    }
}

/// Whether an operand that needs statements of its own (a spread tuple, a spilled JSON argument,
/// a callback loop, a promise executor) stands in the expression. A function or a class inside it is another statement list's business.
struct Pending<'c> {
    found: bool,
    /// Whether the loop of a callback counts too.
    callbacks: bool,
    sequences: bool,
    checked: &'c CheckedSource,
}

impl<'a> Visit<'a> for Pending<'_> {
    fn visit_expression(&mut self, expression: &Expression<'a>) {
        if self
            .checked
            .arrays
            .list_value_writes
            .contains(&Site::of_oxc_expr(expression))
            || self.callbacks && callback_order::loop_operand(expression, self.checked)
            || self.sequences
                && (checked_sequence(expression, self.checked)
                    || held_read_sequence(expression, self.checked)
                    || trailing_receiver_sequence(expression, self.checked))
        {
            self.found = true;
        }
        walk::walk_expression(self, expression);
    }
    fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
        if spills_tuple(&call.arguments, self.checked)
            || json_argument_to_spill(call, self.checked)
            || self.callbacks && callback_order::loop_call(call, self.checked)
        {
            self.found = true;
        }
        walk::walk_call_expression(self, call);
    }
    fn visit_new_expression(&mut self, new: &NewExpression<'a>) {
        if spills_tuple(&new.arguments, self.checked)
            || self.callbacks && callback_order::collection_loop(new, self.checked)
        {
            self.found = true;
        }
        if self
            .checked
            .host_calls
            .promise_executors
            .contains_key(&typeudon_frontend_registration::site::Site::of_oxc_new(new))
        {
            self.found = true;
        } else {
            walk::walk_new_expression(self, new);
        }
    }
    fn visit_array_expression(&mut self, array: &ArrayExpression<'a>) {
        if length_barrier(array, self.checked).is_some()
            || array.elements.iter().any(|element| {
                matches!(element, ArrayExpressionElement::SpreadElement(spread)
                if unbound_tuple_operand(&spread.argument, self.checked))
            })
        {
            self.found = true;
        }
        walk::walk_array_expression(self, array);
    }
    fn visit_static_member_expression(&mut self, member: &StaticMemberExpression<'a>) {
        if receiver_to_spill(member, self.checked) {
            self.found = true;
        }
        walk::walk_static_member_expression(self, member);
    }
    fn visit_computed_member_expression(&mut self, member: &ComputedMemberExpression<'a>) {
        if !member.optional && single_evaluation(&member.expression, self.checked) {
            self.found = true;
        }
        walk::walk_computed_member_expression(self, member);
    }
    fn visit_function(&mut self, _: &Function<'a>, _: ScopeFlags) {}
    fn visit_arrow_function_expression(&mut self, _: &ArrowFunctionExpression<'a>) {}
    fn visit_class(&mut self, _: &Class<'a>) {}
}

/// An erased final receiver is carried only until ordered decomposition.
/// Its sequence uses the checked invocation site, never an authored comma.
pub(super) fn trailing_receiver_sequence(
    expression: &Expression<'_>,
    checked: &CheckedSource,
) -> bool {
    let Expression::SequenceExpression(sequence) = expression.without_parentheses() else {
        return false;
    };
    let span = crate::check::SourceSpan {
        start: sequence.span.start,
        end: sequence.span.end,
    };
    checked.function_tags.trailing_receivers.contains_key(&span)
}

pub(super) fn require_consumed_trailing_receivers(
    program: &Program<'_>,
    checked: &CheckedSource,
) -> anyhow::Result<()> {
    if checked.function_tags.trailing_receivers.is_empty() {
        return Ok(());
    }
    struct Remaining<'c> {
        checked: &'c CheckedSource,
        span: Option<crate::check::SourceSpan>,
    }
    impl<'a> Visit<'a> for Remaining<'_> {
        fn visit_expression(&mut self, expression: &Expression<'a>) {
            if trailing_receiver_sequence(expression, self.checked) {
                let span = expression.without_parentheses().span();
                self.span = Some(crate::check::SourceSpan {
                    start: span.start,
                    end: span.end,
                });
            } else {
                walk::walk_expression(self, expression);
            }
        }
    }
    let mut remaining = Remaining {
        checked,
        span: None,
    };
    remaining.visit_program(program);
    if let Some(span) = remaining.span {
        return Err(checked.function_tags.trailing_receiver_error(span));
    }
    Ok(())
}

/// Closure normalization keeps the checked read site on the sequence that
/// evaluates its receiver. An authored comma cannot share that member site.
fn held_read_sequence(expression: &Expression<'_>, checked: &CheckedSource) -> bool {
    let Expression::SequenceExpression(sequence) = expression else {
        return false;
    };
    typeudon_frontend_registration::site::InstanceSpan::from_oxc(sequence.span)
        .and_then(|site| checked.function_tags.closure_named.get(&site))
        .is_some_and(|read| read.computed_receiver)
}

/// A surviving authored sequence with a checked primitive result or an
/// authenticated object value has a value, not a member-reference or callable
/// carrier. The same type census records operands an ordered rewrite holds.
fn checked_sequence(expression: &Expression<'_>, checked: &CheckedSource) -> bool {
    checked_sequence_type(expression, checked).is_some_and(super::operand_order::present_primitive)
        || checked_object_sequence(expression, checked).is_some()
}

fn present_object(ty: &crate::hir::ValueType) -> bool {
    !ty.nullable() && matches!(ty.payload, Some(crate::hir::PayloadKind::Object(_)))
}

/// The existing source-origin proof selects the same final value that is
/// still present in Oxc, with the same checked physical object carrier.
/// Moving the other operands does not copy or reinterpret that allocation.
fn checked_object_sequence(
    expression: &Expression<'_>,
    checked: &CheckedSource,
) -> Option<crate::hir::ValueType> {
    let ty = *checked_sequence_type(expression, checked)?;
    if !present_object(&ty) {
        return None;
    }
    let Expression::SequenceExpression(sequence) = expression else {
        return None;
    };
    let span = sequence.expressions.last()?.span();
    let value = crate::check::SourceSpan {
        start: span.start,
        end: span.end,
    };
    let selected = checked
        .erased
        .ordered_sequences
        .get(&Site::of_oxc_expr(expression))?;
    (*selected == Some(value) && checked.erased.spilled_operands.get(&value) == Some(&ty))
        .then_some(ty)
}

fn checked_sequence_type<'c>(
    expression: &Expression<'_>,
    checked: &'c CheckedSource,
) -> Option<&'c crate::hir::ValueType> {
    if !matches!(expression, Expression::SequenceExpression(_))
        || !checked
            .erased
            .ordered_sequences
            .contains_key(&Site::of_oxc_expr(expression))
    {
        return None;
    }
    if let Some(ty) = checked
        .erased
        .projected_sequence_types
        .get(&Site::of_oxc_expr(expression))
    {
        return Some(ty);
    }
    checked
        .erased
        .spilled_operands
        .get(&crate::check::SourceSpan {
            start: expression.span().start,
            end: expression.span().end,
        })
}

/// Whether the checked operand authority requires this exact expression to be evaluated once.
fn single_evaluation(expression: &Expression<'_>, checked: &CheckedSource) -> bool {
    checked.operand_needs_single_evaluation(expression)
}

/// A tag or a held method can ask several classes about the same receiver.
fn receiver_to_spill(member: &StaticMemberExpression<'_>, checked: &CheckedSource) -> bool {
    if member.optional || matches!(member.object, Expression::Identifier(_)) {
        return false;
    }
    checked
        .view_facts
        .variant_tag_values
        .get(&Site::of_oxc(member))
        .is_some_and(|read| read.requires_stable_receiver())
        || (!matches!(member.object, Expression::ThisExpression(_))
            && typeudon_frontend_registration::site::InstanceSpan::from_oxc(member.span)
                .is_some_and(|site| checked.function_tags.closure_dispatch.contains_key(&site)))
}

/// Whether the call is a `JSON.stringify` whose object the lowering reads once for each property,
/// and whose argument is no name: it is read into a constant first.
fn json_argument_to_spill(call: &CallExpression<'_>, checked: &CheckedSource) -> bool {
    let Expression::StaticMemberExpression(member) = &call.callee else {
        return false;
    };
    let [argument] = &call.arguments[..] else {
        return false;
    };
    !call.optional
        && !matches!(argument, Argument::SpreadElement(_))
        && !matches!(
            innermost(argument.to_expression()),
            Expression::Identifier(_) | Expression::ThisExpression(_)
        )
        && checked
            .host_calls
            .json_stringify_spills
            .contains(&typeudon_frontend_registration::site::Site::of_oxc(member))
}

/// The expression inside any parentheses, where the lowering converts a number to text.
fn innermost<'x, 'a>(mut expression: &'x Expression<'a>) -> &'x Expression<'a> {
    while let Expression::ParenthesizedExpression(parenthesized) = expression {
        expression = &parenthesized.expression;
    }
    expression
}

/// The literal variant reads the length before its items. Prepare the
/// prefix first when it could change the value that read observes.
fn length_barrier(array: &ArrayExpression<'_>, checked: &CheckedSource) -> Option<usize> {
    let index = array.elements.iter().position(|element| {
        let ArrayExpressionElement::SpreadElement(spread) = element else {
            return false;
        };
        let at = Site::of_oxc_expr(&spread.argument);
        checked
            .object_facts
            .tuple_literal_segments
            .get(&at)
            .is_some_and(|segment| segment.may_append)
    })?;
    array.elements[..index]
        .iter()
        .any(|item| {
            item.as_expression()
                .is_some_and(|value| !typeudon_frontend_support::syntax_effects::reads_only(value))
        })
        .then_some(index)
}

/// Whether the spread tuple of the argument list is no variable: it is read into a constant first.
fn spreads_tuple_value(argument: &Argument<'_>, checked: &CheckedSource) -> bool {
    let Argument::SpreadElement(spread) = argument else {
        return false;
    };
    unbound_tuple_operand(&spread.argument, checked)
}

/// Whether this operand needs a constant before a call reads its tuple positions.
fn unbound_tuple_operand(operand: &Expression<'_>, checked: &CheckedSource) -> bool {
    let at = Site::of_oxc_expr(operand);
    !matches!(innermost(operand), Expression::Identifier(_))
        && (checked.host_calls.call_tuple_spreads.contains_key(&at)
            || checked
                .host_calls
                .optional_call_tuple_spreads
                .contains_key(&at)
            || checked.object_facts.tuple_spreads.contains_key(&at))
}

fn spills_tuple(arguments: &[Argument<'_>], checked: &CheckedSource) -> bool {
    arguments
        .iter()
        .any(|argument| spreads_tuple_value(argument, checked))
}

/// What an argument evaluates: the iterable of a spread, or the value.
fn argument_value<'x, 'a>(argument: &'x Argument<'a>) -> &'x Expression<'a> {
    match argument {
        Argument::SpreadElement(spread) => &spread.argument,
        other => other.to_expression(),
    }
}

/// May a tuple's positions be read after later operands have been moved?
enum TupleReads<'a, 's> {
    /// No snapshot and no proof that a later moved operand cannot change the tuple.
    Adjacent,
    /// Snapshot a checked finite tuple if a later operand moves.
    Array { through: Option<usize> },
    /// The argument-order proof found no later moved effect that could write it.
    ReadOnly,
    /// Read each fixed position into a constant before the following operands.
    Snapshot(&'s mut std::vec::Vec<(usize, std::vec::Vec<BoundIdentifier<'a>>)>),
}

struct ComputedTargetSpills {
    receiver: bool,
    index: bool,
    receiver_plan: ReadyOperand,
    index_plan: ReadyOperand,
    key_site: Option<Site<CheckedExpr>>,
}

/// A complete borrowed proof of an operand that can be moved without
/// another fallible ordered transformation. A checked operation can nest
/// another complete plan; any other pending descendant retains its
/// existing authority.
enum ReadyOperand {
    Keep,
    Sequence(std::vec::Vec<ReadyOperand>),
    ListWrite(Box<ListValueWritePlan>),
    Binary(Box<ReadyBinary>),
    Conditional(Box<ReadyConditional>),
    NumberTextRead(Box<ReadyOperand>, InstanceSpan),
}

impl ReadyOperand {
    /// A conversion receipt alone does not require moving raw evaluation.
    /// The actual consumer may retain its authored conversion boundary.
    fn raw_unchanged(&self) -> bool {
        match self {
            Self::Keep => true,
            Self::NumberTextRead(plan, _) => matches!(**plan, Self::Keep),
            _ => false,
        }
    }
}

struct ReadyBinary {
    left: ReadyOperand,
    right: ReadyOperand,
}

struct ReadyConditional {
    test: ReadyOperand,
    yes: ReadyOperand,
    no: ReadyOperand,
}

#[derive(Clone, Copy)]
enum ListValueOperator {
    Plain,
    Arithmetic(BinaryOperator),
    ExactUpdate(oxc_syntax::operator::UpdateOperator),
    Logical(LogicalOperator),
}

struct ListValueWritePlan {
    captures: ComputedTargetSpills,
    operator: ListValueOperator,
    postfix: bool,
    right: Option<ReadyOperand>,
}

impl<'a> ClassNormalization<'_, 'a> {
    pub(super) fn pending(&self, expression: &Expression<'_>) -> bool {
        self.pending_with_sequences(expression, true)
    }

    fn pending_with_sequences(&self, expression: &Expression<'_>, sequences: bool) -> bool {
        let mut scan = Pending {
            found: false,
            callbacks: self.saves_before_callbacks,
            sequences,
            checked: self.checked,
        };
        scan.visit_expression(expression);
        scan.found
    }

    /// Follows the expression in the order it is evaluated, if a form it does not follow is not
    /// in the way of such an operand.
    pub(super) fn evaluate_in_order(
        &mut self,
        expression: &mut Expression<'a>,
        out: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        let outer = self.enter_callback_order(expression, ctx);
        self.follow_probed(expression, out, ctx);
        self.saves_before_callbacks = outer;
    }

    fn follow_probed(
        &mut self,
        expression: &mut Expression<'a>,
        out: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        if !self.pending(expression) {
            return;
        }
        let mut probe = expression.clone_in_with_semantic_ids(ctx.allocator());
        let mut scratch = Vec::new_in(ctx);
        self.bindings.begin_ordered_source_receipts();
        let followed = self.follow(&mut probe, &mut scratch, ctx);
        self.bindings.finish_ordered_source_receipts(false);
        // A module publishes one binding per initializer. A branch or a
        // mutable temporary needs an executable block, so leave it in place.
        if matches!(ctx.parent(), Ancestor::ProgramBody(_))
            && !scratch.iter().all(|statement| {
                let Statement::VariableDeclaration(declaration) = statement else {
                    return false;
                };
                declaration.kind == VariableDeclarationKind::Const
                    && declaration.declarations.iter().all(|declarator| {
                        let BindingPattern::BindingIdentifier(id) = &declarator.id else {
                            return false;
                        };
                        id.symbol_id.get().is_some_and(|symbol| {
                            matches!(
                                self.bindings.locals.get(&symbol),
                                Some(SyntheticBinding::Spilled { .. })
                            )
                        })
                    })
            })
        {
            return;
        }
        if followed.is_some() {
            self.bindings.begin_ordered_source_receipts();
            let actual = self.follow(expression, out, ctx);
            self.bindings
                .finish_ordered_source_receipts(actual.is_some());
        }
    }

    /// The condition of a loop whose body then starts with the test, so that it runs on every
    /// pass. Why not a `do` loop: its `continue` goes to the condition, which a test in the body
    /// would skip.
    pub(super) fn loop_condition(
        &mut self,
        test: Option<&mut Expression<'a>>,
        body: &mut Statement<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> bool {
        let Some(test) = test else {
            return false;
        };
        let outer = self.enter_callback_order(test, ctx);
        if !self.pending(test) {
            self.saves_before_callbacks = outer;
            return false;
        }
        let mut statements = Vec::new_in(ctx);
        self.after_read = false;
        self.first_evaluation(test, &mut statements, ctx);
        self.evaluate_in_order(test, &mut statements, ctx);
        self.saves_before_callbacks = outer;
        if statements.is_empty() {
            return false;
        }
        let span = test.span();
        let value = std::mem::replace(test, Expression::new_boolean_literal(SPAN, true, ctx));
        let stop = Statement::new_if_statement(
            span,
            Expression::new_unary_expression(span, UnaryOperator::LogicalNot, value, ctx),
            Statement::new_break_statement(span, None, ctx),
            None,
            ctx,
        );
        statements.push(stop);
        statements.push(std::mem::replace(
            body,
            Statement::new_empty_statement(SPAN, ctx),
        ));
        *body = self.block(statements, ctx);
        true
    }

    /// The condition of a `do` loop is tested at the top of the body on every pass but the first:
    /// a flag in front of the loop says whether the first pass has started. Why the test is not
    /// moved to the end of the body: `continue` jumps to the condition, and a statement at the
    /// end of the body would be skipped by it.
    pub(super) fn do_condition(
        &mut self,
        test: &mut Expression<'a>,
        body: &mut Statement<'a>,
        prelude: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        let outer = self.enter_callback_order(test, ctx);
        if !self.pending(test) {
            self.saves_before_callbacks = outer;
            return;
        }
        let mut statements = Vec::new_in(ctx);
        self.after_read = false;
        self.first_evaluation(test, &mut statements, ctx);
        self.evaluate_in_order(test, &mut statements, ctx);
        self.saves_before_callbacks = outer;
        if statements.is_empty() {
            return;
        }
        let span = test.span();
        let value = std::mem::replace(test, Expression::new_boolean_literal(SPAN, true, ctx));
        statements.push(Statement::new_if_statement(
            span,
            Expression::new_unary_expression(span, UnaryOperator::LogicalNot, value, ctx),
            Statement::new_break_statement(span, None, ctx),
            None,
            ctx,
        ));
        let first = ctx.generate_uid_in_current_scope("first", SymbolFlags::BlockScopedVariable);
        let declarator = VariableDeclarator::new(
            SPAN,
            first.create_binding_pattern(ctx),
            None,
            Some(Expression::new_boolean_literal(SPAN, true, ctx)),
            false,
            ctx,
        );
        prelude.push(Statement::new_variable_declaration(
            SPAN,
            VariableDeclarationKind::Let,
            Vec::from_array_in([declarator], ctx),
            false,
            ctx,
        ));
        self.bindings
            .locals
            .insert(first.symbol_id, SyntheticBinding::FirstPass);
        let tested = self.block(statements, ctx);
        let guarded = Statement::new_if_statement(
            SPAN,
            Expression::new_unary_expression(
                SPAN,
                UnaryOperator::LogicalNot,
                first.create_read_expression(ctx),
                ctx,
            ),
            tested,
            None,
            ctx,
        );
        let started = Statement::new_expression_statement(
            SPAN,
            Expression::new_assignment_expression(
                SPAN,
                AssignmentOperator::Assign,
                first.create_write_target(ctx),
                Expression::new_boolean_literal(SPAN, false, ctx),
                ctx,
            ),
            ctx,
        );
        let mut inside = Vec::new_in(ctx);
        inside.push(guarded);
        inside.push(started);
        inside.push(std::mem::replace(
            body,
            Statement::new_empty_statement(SPAN, ctx),
        ));
        *body = self.block(inside, ctx);
    }

    fn block(
        &mut self,
        statements: Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> Statement<'a> {
        let scope = ctx.create_child_scope_of_current(ScopeFlags::empty());
        Statement::new_block_statement_with_scope_id(SPAN, statements, scope, ctx)
    }

    fn declare(
        &mut self,
        constant: bool,
        initializer: impl Into<Option<Expression<'a>>>,
        origin: Span,
        out: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> BoundIdentifier<'a> {
        let flags = if constant {
            SymbolFlags::BlockScopedVariable | SymbolFlags::ConstVariable
        } else {
            SymbolFlags::BlockScopedVariable
        };
        let binding = ctx.generate_uid_in_current_scope("operand", flags);
        // Capturing a receiver or key breaks TypeScript's narrowing of an
        // indexed read. Preserve presence only when checked at this read.
        let initializer = initializer.into().map(|value| {
            if let Expression::ComputedMemberExpression(member) = &value
                && member.span == origin
                && self.spill_type(origin).is_some_and(|ty| !ty.nullable())
            {
                Expression::new_ts_non_null_expression(SPAN, value, ctx)
            } else {
                value
            }
        });
        let declarator = VariableDeclarator::new(
            SPAN,
            binding.create_binding_pattern(ctx),
            None,
            initializer,
            false,
            ctx,
        );
        out.push(Statement::new_variable_declaration(
            SPAN,
            if constant {
                VariableDeclarationKind::Const
            } else {
                VariableDeclarationKind::Let
            },
            Vec::from_array_in([declarator], ctx),
            false,
            ctx,
        ));
        self.bindings.locals.insert(
            binding.symbol_id,
            SyntheticBinding::Spilled {
                origin,
                value: SPAN,
            },
        );
        binding
    }

    /// Exact local identity of a receiver snapshot minted by FunctionTemps.
    fn captured_receiver(
        &self,
        expression: &Expression<'_>,
        ctx: &TraverseCtx<'_, ()>,
    ) -> Option<ReceiverTemp> {
        let Expression::Identifier(name) = expression else {
            return None;
        };
        let symbol = ctx
            .scoping()
            .get_reference(name.reference_id.get()?)
            .symbol_id()?;
        match self.bindings.locals.get(&symbol)? {
            SyntheticBinding::Receiver(receiver) => Some(*receiver),
            _ => None,
        }
    }

    /// Whether reading the member before the arguments run gives what reading it after them
    /// would: a method of the project, or a member of a host value. Why not a member of a project
    /// object otherwise: it may be a function-valued field, which an argument can replace.
    fn callee_is_fixed(
        &self,
        member: &StaticMemberExpression<'_>,
        call: Span,
        ctx: &TraverseCtx<'_, ()>,
    ) -> bool {
        if super::operand_order::fixed_member_site(member, call, self.checked) {
            return true;
        }
        let object = member.object.span();
        // Why an untyped receiver passes: a name of the host (`Debug`, `Math`) has no value type.
        let receiver_type = self
            .checked
            .erased
            .spilled_operands
            .get(&crate::check::SourceSpan {
                start: object.start,
                end: object.end,
            })
            .copied();
        let receiver_type = if let Some(receiver) = self.captured_receiver(&member.object, ctx) {
            let Ok(ty) = receiver.storage_type(self.checked) else {
                return false;
            };
            Some(ty)
        } else {
            receiver_type
        };
        super::operand_order::fixed_member_receiver(receiver_type)
    }

    /// Whether the lowering converts the number that the expression answers to text where the
    /// source writes it. Why such a lazy or conditional result is not followed: the conversion is
    /// found by the span of the expression, and a read of the result that stood at that span would
    /// also take the offset-indexed meaning of the identifier the expression begins with.
    fn converts_to_text(&self, span: Span) -> bool {
        InstanceSpan::from_oxc(span).is_some_and(|span| self.checked.converts_number_to_text(span))
    }

    fn has_type(&self, span: Span) -> bool {
        self.spill_type(span).is_some()
    }

    /// Reads the text of the operand into a constant.
    fn bind_text(
        &mut self,
        operand: &mut Expression<'a>,
        out: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        let origin = operand.span();
        let value = std::mem::replace(operand, Expression::new_null_literal(SPAN, ctx));
        let quasi = |tail, ctx: &mut TraverseCtx<'a, ()>| {
            let empty = TemplateElementValue {
                raw: "".into(),
                cooked: Some("".into()),
            };
            TemplateElement::new(SPAN, empty, tail, ctx)
        };
        let quasis = Vec::from_array_in([quasi(false, ctx), quasi(true, ctx)], ctx);
        let text =
            Expression::new_template_literal(SPAN, quasis, Vec::from_array_in([value], ctx), ctx);
        let binding = self.declare(true, text, origin, out, ctx);
        self.bindings
            .locals
            .insert(binding.symbol_id, SyntheticBinding::ConvertedText);
        *operand = binding.create_read_expression(ctx);
    }

    /// Reads the operand into a constant unless it answers the same wherever it is evaluated.
    fn spill(
        &mut self,
        operand: &mut Expression<'a>,
        origin: Span,
        out: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> Option<()> {
        if constant(operand, ctx) {
            return Some(());
        }
        self.bind(operand, origin, out, ctx)
    }

    /// Reads the operand into a constant, whatever it is. Why a tag receiver is not left to
    /// `spill`: a variable in parentheses or under a cast is constant, but the lowering reads the
    /// receiver of the tag as a bare variable.
    fn bind(
        &mut self,
        operand: &mut Expression<'a>,
        origin: Span,
        out: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> Option<()> {
        if !self.has_type(origin) {
            return None;
        }
        self.bind_typed(operand, origin, out, ctx);
        Some(())
    }

    /// The shared binding operation after the ordered preflight established
    /// that this exact operand has a checked type.
    fn bind_typed(
        &mut self,
        operand: &mut Expression<'a>,
        origin: Span,
        out: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        let value_span = innermost(operand).span();
        let value = std::mem::replace(operand, Expression::new_null_literal(SPAN, ctx));
        let binding = self.declare(true, value, origin, out, ctx);
        self.bindings.locals.insert(
            binding.symbol_id,
            SyntheticBinding::Spilled {
                origin,
                value: value_span,
            },
        );
        *operand = binding.create_read_expression(ctx);
    }

    /// Evaluates the operands in order up to the last pending one, reading each
    /// operand before that into a constant.
    fn in_order(
        &mut self,
        operands: std::vec::Vec<&mut Expression<'a>>,
        out: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> Option<()> {
        self.in_order_spreading(
            operands
                .into_iter()
                .map(|operand| (operand, false))
                .collect(),
            TupleReads::Adjacent,
            out,
            ctx,
        )
    }

    /// A saved receiver alone would see later writes. Keep a shallow copy at
    /// this point in the normalized program and identify its exact receiver
    /// for lowering to a projection of the same checked record.
    fn snapshot_array_tuple(
        &mut self,
        operand: &mut Expression<'a>,
        origin: Span,
        out: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> Option<()> {
        let at = Site::of_oxc_span(origin);
        self.bind(operand, origin, out, ctx)?;
        let Expression::Identifier(read) = &*operand else {
            return None;
        };
        self.bindings
            .tuple_snapshots
            .insert(read.reference_id.get()?, at);
        let receiver = std::mem::replace(operand, Expression::new_null_literal(SPAN, ctx));
        let spread = ArrayExpressionElement::new_spread_element(SPAN, receiver, ctx);
        let copy = Expression::new_array_expression(SPAN, Vec::from_array_in([spread], ctx), ctx);
        let binding = self.declare(true, copy, origin, out, ctx);
        *operand = binding.create_read_expression(ctx);
        let Expression::Identifier(read) = &*operand else {
            return None;
        };
        self.bindings
            .tuple_spread_reads
            .insert(read.reference_id.get()?, at);
        Some(())
    }

    /// The operands again, each with whether it is spread.
    fn in_order_spreading(
        &mut self,
        operands: std::vec::Vec<(&mut Expression<'a>, bool)>,
        mut tuple_reads: TupleReads<'a, '_>,
        out: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> Option<()> {
        let through = match &tuple_reads {
            TupleReads::Array { through } => *through,
            _ => None,
        };
        let last = operands
            .iter()
            .rposition(|(operand, spread)| {
                self.pending(operand) || (*spread && unbound_tuple_operand(operand, self.checked))
            })
            .max(through)?;
        for (index, (operand, spread)) in operands.into_iter().enumerate() {
            if index > last {
                break;
            }
            let origin = operand.span();
            let evaluated = innermost(operand).span();
            self.follow(operand, out, ctx)?;
            if index < last
                && spread
                && matches!(tuple_reads, TupleReads::Array { .. })
                && let Some(tuple) = self
                    .checked
                    .object_facts
                    .tuple_spreads
                    .get(&Site::of_oxc_span(origin))
            {
                let fields = &self.checked.object_facts.record_shapes[&tuple.shape].fields;
                if fields
                    .iter()
                    .any(|field| field.role == crate::check::FieldRole::TupleRest)
                {
                    // Copying a rest field would keep an alias to its backing array.
                    return None;
                }
                self.snapshot_array_tuple(operand, origin, out, ctx)?;
                continue;
            }
            let tuple = spread && unbound_tuple_operand(operand, self.checked);
            if tuple {
                // A saved receiver is not a snapshot of its positions. Without the
                // call's proof or position snapshots, no later pending evaluation
                // may move ahead of the actual reads of this tuple.
                if index < last
                    && matches!(
                        &tuple_reads,
                        TupleReads::Adjacent | TupleReads::Array { .. }
                    )
                {
                    return None;
                }
                // Hold the tuple itself; its positions are read where the spread stands.
                self.bind(operand, origin, out, ctx)?;
                if let Expression::Identifier(read) = &*operand
                    && let Some(reference) = read.reference_id.get()
                {
                    self.bindings
                        .tuple_spread_reads
                        .insert(reference, Site::of_oxc_span(origin));
                }
                if let TupleReads::Snapshot(snapshots) = &mut tuple_reads {
                    // Why each position is read here: what the operands after it run could write
                    // the tuple before the call reads its positions.
                    let count = self.snapshot_positions(origin)?;
                    let mut positions = std::vec::Vec::with_capacity(count);
                    for position in 0..count {
                        let Expression::Identifier(read) = &*operand else {
                            return None;
                        };
                        let read = Expression::new_computed_member_expression(
                            origin,
                            Expression::Identifier(
                                read.clone_in_with_semantic_ids(ctx.allocator()),
                            ),
                            Expression::new_numeric_literal(
                                origin,
                                position as f64,
                                None,
                                oxc_syntax::number::NumberBase::Decimal,
                                ctx,
                            ),
                            false,
                            ctx,
                        );
                        let at =
                            crate::check::tuple_position_span(origin.start, origin.end, position);
                        let binding = self.declare_typed(read, at, out, ctx)?;
                        positions.push(binding);
                    }
                    snapshots.push((index, positions));
                }
                continue;
            }
            if index < last {
                // Why a rewritten operand that is converted is not followed: the conversion is
                // found by the span of the expression, which the rewrite has replaced.
                if innermost(operand).span() != evaluated && self.converts_to_text(evaluated) {
                    return None;
                }
                // Why a spread of anything but a literal is not followed: it reads the elements
                // where it is evaluated, which what runs after it may write, and a copy would need
                // a call that the lowering cannot type for an expression made up here.
                if spread && !matches!(innermost(operand), Expression::ArrayExpression(_)) {
                    return None;
                }
                self.spill(operand, origin, out, ctx)?;
            }
        }
        Some(())
    }

    fn ordered_arguments(
        &mut self,
        arguments: &mut Vec<'a, Argument<'a>>,
        out: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> Option<()> {
        // Why the positions of a spread tuple are read into constants when what follows it is
        // moved: Node reads them where the spread stands, and a moved argument that runs code
        // would run before them and could write the tuple.
        let first_tuple = arguments
            .iter()
            .position(|argument| spreads_tuple_value(argument, self.checked));
        let hazard = first_tuple.is_some_and(|first| {
            !arguments[first + 1..].iter().all(|argument| {
                // Why only an argument that is moved: one that stays where it is runs after the
                // positions are read, as Node does.
                !(self.pending(argument_value(argument))
                    || spreads_tuple_value(argument, self.checked))
                    || only_reads(argument_value(argument), self.checked, &self.bindings)
            })
        });
        let operands = arguments
            .iter_mut()
            .map(|argument| match argument {
                Argument::SpreadElement(spread) => (&mut spread.argument, true),
                other => (other.to_expression_mut(), false),
            })
            .collect();
        let mut snapshots = std::vec::Vec::new();
        let tuple_reads = if hazard {
            TupleReads::Snapshot(&mut snapshots)
        } else {
            TupleReads::ReadOnly
        };
        self.in_order_spreading(operands, tuple_reads, out, ctx)?;
        if hazard {
            let old = std::mem::replace(arguments, Vec::new_in(ctx));
            let mut snapshots = snapshots.into_iter().peekable();
            for (index, argument) in old.into_iter().enumerate() {
                match snapshots.next_if(|(at, _)| *at == index) {
                    Some((_, positions)) => {
                        for position in positions {
                            arguments.push(Argument::from(position.create_read_expression(ctx)));
                        }
                    }
                    None => arguments.push(argument),
                }
            }
        }
        Some(())
    }

    /// The number of positions of a spread tuple that is no variable, when they can be read one
    /// by one: a fixed tuple whose position types the checker recorded.
    fn snapshot_positions(&self, origin: Span) -> Option<usize> {
        let at = Site::of_oxc_span(origin);
        let count = self
            .checked
            .host_calls
            .call_tuple_spreads
            .get(&at)
            .copied()
            .or_else(|| {
                self.checked
                    .object_facts
                    .tuple_spreads
                    .get(&at)
                    .map(|tuple| tuple.required)
            })?;
        (count > 0
            && self.has_type_at(crate::check::tuple_position_span(
                origin.start,
                origin.end,
                count - 1,
            )))
        .then_some(count)
    }

    fn has_type_at(&self, span: crate::check::SourceSpan) -> bool {
        self.checked.erased.spilled_operands.contains_key(&span)
    }

    /// Reads the value into a constant whose type the checker recorded at `at`.
    fn declare_typed(
        &mut self,
        value: Expression<'a>,
        at: crate::check::SourceSpan,
        out: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> Option<BoundIdentifier<'a>> {
        let origin = Span::new(at.start, at.end);
        if !self.has_type(origin) {
            return None;
        }
        Some(self.declare(true, value, origin, out, ctx))
    }

    /// The exact checked sequence whose value can be moved. A real authored
    /// type wrapper remains in place; every edge must carry the same checked
    /// value, and no wrapper may perform a recorded conversion. In a
    /// checked place only, the exact receiver carrier may be held instead
    /// of a primitive result.
    fn ready_sequence<'e>(
        &self,
        expression: &'e Expression<'a>,
        carrier: Option<crate::hir::ValueType>,
        text: Option<Span>,
    ) -> Option<&'e Expression<'a>> {
        let inner = expression.get_inner_expression();
        let ty = checked_sequence_type(inner, self.checked)?;
        if !carrier.map_or_else(
            || {
                super::operand_order::present_primitive(ty)
                    || checked_object_sequence(inner, self.checked).is_some()
            },
            |carrier| {
                *ty == carrier
                    && (!present_object(ty)
                        || checked_object_sequence(inner, self.checked).is_some())
            },
        ) || self.converts_to_text_except(expression.span(), text)
            || self.converts_to_text_except(inner.span(), text)
        {
            return None;
        }
        if !std::ptr::eq(expression.without_parentheses(), inner) {
            let at = crate::check::SourceSpan {
                start: inner.span().start,
                end: inner.span().end,
            };
            let ty = self.checked.erased.spilled_operands.get(&at)?;
            if !typeudon_frontend_registration::wrappers::matches_authored_path(
                expression,
                inner,
                |wrapper| {
                    let span = wrapper.span();
                    let at = crate::check::SourceSpan {
                        start: span.start,
                        end: span.end,
                    };
                    if self.checked.erased.spilled_operands.get(&at) != Some(ty)
                        || self.converts_to_text(span)
                    {
                        return None;
                    }
                    self.checked
                        .erased
                        .ordered_sequence_wrappers
                        .get(&Site::of_oxc_expr(wrapper))
                        .copied()
                        .flatten()
                },
            ) {
                return None;
            }
        }
        Some(inner)
    }

    fn ready_operand(
        &self,
        expression: &Expression<'a>,
        ctx: &TraverseCtx<'a, ()>,
    ) -> Option<ReadyOperand> {
        self.ready_operand_as(expression, ctx, None)
    }

    /// Only the final value of a selected receiver must carry the exact
    /// checked reference type. Leading expressions use the usual operand
    /// proof; nested final sequences propagate the same carrier obligation.
    fn ready_operand_as(
        &self,
        expression: &Expression<'a>,
        ctx: &TraverseCtx<'a, ()>,
        carrier: Option<crate::hir::ValueType>,
    ) -> Option<ReadyOperand> {
        self.ready_operand_with_text(expression, ctx, carrier, None)
    }

    fn ready_operand_with_text(
        &self,
        expression: &Expression<'a>,
        ctx: &TraverseCtx<'a, ()>,
        carrier: Option<crate::hir::ValueType>,
        text: Option<Span>,
    ) -> Option<ReadyOperand> {
        if let Some(carrier) = carrier
            && (self.spill_type(expression.span()) != Some(&carrier)
                || self.converts_to_text(expression.span()))
        {
            return None;
        }
        // Recognize complete checked operations before scanning for unknown
        // pending descendants. In particular a chain of nested stores does
        // not rescan every already-authenticated RHS subtree.
        let inner = expression.without_parentheses();
        if carrier.is_none()
            && self
                .checked
                .arrays
                .list_value_writes
                .contains(&Site::of_oxc_expr(inner))
        {
            return self
                .list_value_write_plan(inner, ctx, text)
                .map(|plan| ReadyOperand::ListWrite(Box::new(plan)));
        }
        if let Some(inner) = self.ready_sequence(expression, carrier, text) {
            let Expression::SequenceExpression(sequence) = inner else {
                unreachable!("checked sequence")
            };
            if sequence.expressions.len() < 2 {
                return None;
            }
            let (last, leading) = sequence.expressions.split_last()?;
            let mut plans = leading
                .iter()
                .map(|operand| self.ready_operand(operand, ctx))
                .collect::<Option<std::vec::Vec<_>>>()?;
            let carrier = carrier.or_else(|| checked_object_sequence(inner, self.checked));
            plans.push(self.ready_operand_as(last, ctx, carrier)?);
            return Some(ReadyOperand::Sequence(plans));
        }
        if carrier.is_none() {
            match inner {
                Expression::BinaryExpression(binary) => {
                    if let Some(plan) = self.ready_binary(expression, binary, ctx, text) {
                        return Some(plan);
                    }
                }
                Expression::ConditionalExpression(conditional) => {
                    if let Some(plan) = self.ready_conditional(expression, conditional, ctx, text) {
                        return Some(plan);
                    }
                }
                _ => {}
            }
        }
        (!self.pending(expression)).then_some(ReadyOperand::Keep)
    }

    fn converts_to_text_except(&self, span: Span, text: Option<Span>) -> bool {
        text != Some(span) && self.converts_to_text(span)
    }

    /// A raw value held across another evaluation has an exact checked scalar
    /// carrier, separately from the authored Number-to-text receipt.
    fn raw_primitive_type(&self, expression: &Expression<'a>) -> Option<crate::hir::ValueType> {
        let ty = *self.spill_type(expression.span())?;
        (super::operand_order::present_primitive(&ty)
            && matches!(ty.payload, Some(crate::hir::PayloadKind::Scalar(_))))
        .then_some(ty)
    }

    fn ready_primitive_type_except(
        &self,
        expression: &Expression<'a>,
        text: Option<Span>,
    ) -> Option<crate::hir::ValueType> {
        let ty = self.raw_primitive_type(expression)?;
        (!self.converts_to_text_except(expression.span(), text)
            && !self.converts_to_text_except(expression.get_inner_expression().span(), text))
        .then_some(ty)
    }

    fn ready_primitive_type(&self, expression: &Expression<'a>) -> Option<crate::hir::ValueType> {
        self.ready_primitive_type_except(expression, None)
    }

    /// Plan raw evaluation and transport of an ordinary Number conversion
    /// receipt to its actual generated read. The consumer decides when text
    /// is needed: addition after both sides, a template before its next part.
    /// Other admitted primitives keep their existing value path.
    fn ready_primitive_text_operand(
        &self,
        expression: &Expression<'a>,
        ctx: &TraverseCtx<'a, ()>,
    ) -> Option<ReadyOperand> {
        use crate::hir::{ScalarKind as S, ValueType as T};
        let ty = self.raw_primitive_type(expression)?;
        if ty == T::plain(S::String) || ty == T::plain(S::Boolean) {
            self.ready_primitive_type(expression)?;
            return self.ready_operand(expression, ctx);
        }
        if !matches!(ty.payload, Some(crate::hir::PayloadKind::Scalar(kind)) if kind.is_number_backed())
        {
            return None;
        }
        let inner = expression.without_parentheses();
        let span = inner.span();
        let at = InstanceSpan::from_oxc(span)?;
        if self.raw_primitive_type(inner)? != ty
            || !self.checked.number_text_operands.contains(&at)
            || self.checked.strict_number_text_operands.contains(&at)
            || self.checked.nullable_number_text_operands.contains(&at)
            || self.checked.mixed_number_text_operands.contains(&at)
        {
            return None;
        }
        self.ready_primitive_type_except(expression, Some(span))?;
        let plan = self.ready_operand_with_text(expression, ctx, None, Some(span))?;
        Some(ReadyOperand::NumberTextRead(Box::new(plan), at))
    }

    /// Prove the two original operands before moving either. The ordinary
    /// binary node still chooses the operator and its admission in lowering;
    /// this proof only authorizes the eager evaluation order.
    fn ready_binary(
        &self,
        expression: &Expression<'a>,
        binary: &BinaryExpression<'a>,
        ctx: &TraverseCtx<'a, ()>,
        text: Option<Span>,
    ) -> Option<ReadyOperand> {
        let result = self.ready_primitive_type_except(expression, text)?;
        if self.ready_primitive_type_except(expression.without_parentheses(), text)? != result
            || callback_order::converts_after_a_loop(binary, self.checked, ctx.scoping())
        {
            return None;
        }
        let lhs = self.raw_primitive_type(&binary.left)?;
        let rhs = self.raw_primitive_type(&binary.right)?;
        let (left, right) =
            if binary.operator == BinaryOperator::Addition && lhs.addition_uses_text(rhs) {
                (
                    self.ready_primitive_text_operand(&binary.left, ctx)?,
                    self.ready_primitive_text_operand(&binary.right, ctx)?,
                )
            } else {
                self.ready_primitive_type(&binary.left)?;
                self.ready_primitive_type(&binary.right)?;
                (
                    self.ready_operand(&binary.left, ctx)?,
                    self.ready_operand(&binary.right, ctx)?,
                )
            };
        if left.raw_unchanged() && right.raw_unchanged() {
            return Some(ReadyOperand::Keep);
        }
        Some(ReadyOperand::Binary(Box::new(ReadyBinary { left, right })))
    }

    /// Both possible branches must have the same exact result carrier and
    /// complete borrowed plans. The condition is evaluated once, and only
    /// the selected branch is materialized into its own statement list.
    fn ready_conditional(
        &self,
        expression: &Expression<'a>,
        conditional: &ConditionalExpression<'a>,
        ctx: &TraverseCtx<'a, ()>,
        text: Option<Span>,
    ) -> Option<ReadyOperand> {
        let result = self.ready_primitive_type_except(expression, text)?;
        if self.ready_primitive_type_except(expression.without_parentheses(), text)? != result
            || self.ready_primitive_type(&conditional.consequent)? != result
            || self.ready_primitive_type(&conditional.alternate)? != result
        {
            return None;
        }
        self.ready_primitive_type(&conditional.test)?;
        let test = self.ready_operand(&conditional.test, ctx)?;
        let yes = self.ready_operand(&conditional.consequent, ctx)?;
        let no = self.ready_operand(&conditional.alternate, ctx)?;
        if matches!(test, ReadyOperand::Keep)
            && matches!(yes, ReadyOperand::Keep)
            && matches!(no, ReadyOperand::Keep)
        {
            return Some(ReadyOperand::Keep);
        }
        Some(ReadyOperand::Conditional(Box::new(ReadyConditional {
            test,
            yes,
            no,
        })))
    }

    fn materialize_ready_operand(
        &mut self,
        expression: &mut Expression<'a>,
        plan: ReadyOperand,
        out: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        match plan {
            ReadyOperand::Keep => {}
            ReadyOperand::NumberTextRead(plan, receipt) => {
                let origin = expression.span();
                let original = expression.without_parentheses();
                self.bindings.record_ordered_number_text(
                    original.address(),
                    OrderedNumberText::Raw(receipt),
                );
                self.materialize_ready_operand(expression, *plan, out, ctx);
                let raw = std::mem::replace(expression, Expression::new_null_literal(SPAN, ctx));
                let binding = self.declare(true, raw, origin, out, ctx);
                *expression = binding.create_read_expression(ctx);
                self.bindings.record_ordered_number_text(
                    expression.address(),
                    OrderedNumberText::Deferred(receipt),
                );
            }
            ReadyOperand::Sequence(children) => self
                .follow_sequence(expression, Some(children), out, ctx)
                .expect("the borrowed ordered sequence plan"),
            ReadyOperand::ListWrite(plan) => self.materialize_list_value_write(
                expression.without_parentheses_mut(),
                *plan,
                out,
                ctx,
            ),
            ReadyOperand::Binary(plan) => {
                let Expression::BinaryExpression(binary) = expression.without_parentheses_mut()
                else {
                    unreachable!("the borrowed binary plan")
                };
                let origin = binary.left.span();
                let right_origin = binary.right.span();
                let deferred_left = matches!(plan.left, ReadyOperand::NumberTextRead(..));
                let deferred_right = matches!(plan.right, ReadyOperand::NumberTextRead(..));
                let right_moves = !matches!(plan.right, ReadyOperand::Keep);
                self.materialize_ready_operand(&mut binary.left, plan.left, out, ctx);
                if right_moves && !deferred_left {
                    // The existing eager snapshot operation; the source type
                    // and conversion boundary were proved before moving either side.
                    self.spill(&mut binary.left, origin, out, ctx)
                        .expect("checked eager operand");
                }
                self.materialize_ready_operand(&mut binary.right, plan.right, out, ctx);
                if deferred_left && !deferred_right {
                    self.spill(&mut binary.right, right_origin, out, ctx)
                        .expect("checked eager text operand");
                }
            }
            ReadyOperand::Conditional(plan) => {
                let expression = expression.without_parentheses_mut();
                let origin = expression.span();
                self.follow_conditional(expression, origin, Some(plan), out, ctx)
                    .expect("the borrowed conditional plan");
            }
        }
    }

    /// The single decomposition for both the complete borrowed sequence plan
    /// and the existing path whose other pending work needs the general
    /// fallible follow. Leading expressions are discarded in source order.
    fn follow_sequence(
        &mut self,
        expression: &mut Expression<'a>,
        plan: Option<std::vec::Vec<ReadyOperand>>,
        out: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> Option<()> {
        let inner = if plan.is_some() {
            expression.get_inner_expression_mut()
        } else {
            expression.without_parentheses_mut()
        };
        let Expression::SequenceExpression(sequence) = inner else {
            return None;
        };
        let mut operands = std::mem::replace(&mut sequence.expressions, Vec::new_in(ctx));
        let mut last = operands.pop()?;
        let mut plans = plan.map(|items| items.into_iter());
        for mut operand in operands {
            if let Some(plans) = &mut plans {
                self.materialize_ready_operand(
                    &mut operand,
                    plans.next().expect("planned operand"),
                    out,
                    ctx,
                );
            } else {
                self.follow(&mut operand, out, ctx)?;
            }
            out.push(Statement::new_expression_statement(SPAN, operand, ctx));
        }
        if let Some(mut plans) = plans {
            self.materialize_ready_operand(
                &mut last,
                plans.next().expect("planned value"),
                out,
                ctx,
            );
            assert!(plans.next().is_none());
            self.bindings.record_hoisted_sequence();
        } else {
            self.follow(&mut last, out, ctx)?;
        }
        *inner = last;
        Some(())
    }

    fn follow(
        &mut self,
        expression: &mut Expression<'a>,
        out: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> Option<()> {
        // Why not into a part that reads nothing ahead of its own callbacks: once what stands
        // before it is in constants, the lowering orders it as it is written.
        if !self.pending(expression) || self.ordered_inside(expression, ctx) {
            return Some(());
        }
        if let Some(plan) = self.ready_operand(expression, ctx) {
            self.materialize_ready_operand(expression, plan, out, ctx);
            return Some(());
        }
        let origin = expression.span();
        if self
            .checked
            .arrays
            .list_value_writes
            .contains(&Site::of_oxc_span(origin))
        {
            // A checked List write whose complete plan failed must not
            // fall through into a different assignment rewrite.
            return None;
        }
        match expression {
            Expression::ParenthesizedExpression(inner) => {
                self.follow(&mut inner.expression, out, ctx)
            }
            Expression::TSAsExpression(cast) => self.follow(&mut cast.expression, out, ctx),
            Expression::TSTypeAssertion(cast) => self.follow(&mut cast.expression, out, ctx),
            Expression::TSSatisfiesExpression(inner) => {
                self.follow(&mut inner.expression, out, ctx)
            }
            Expression::UnaryExpression(unary) if unary.operator != UnaryOperator::Delete => {
                self.follow(&mut unary.argument, out, ctx)
            }
            Expression::TSNonNullExpression(assertion) => {
                self.follow(&mut assertion.expression, out, ctx)
            }
            Expression::BinaryExpression(binary) => {
                let converted =
                    callback_order::converts_after_a_loop(binary, self.checked, ctx.scoping());
                let BinaryExpression { left, right, .. } = &mut **binary;
                if !converted {
                    return self.in_order(vec![left, right], out, ctx);
                }
                for operand in [left, right] {
                    let origin = operand.span();
                    self.follow(operand, out, ctx)?;
                    self.spill(operand, origin, out, ctx)?;
                }
                Some(())
            }
            Expression::StaticMemberExpression(member)
                if receiver_to_spill(member, self.checked) =>
            {
                let origin = member.object.span();
                self.follow(&mut member.object, out, ctx)?;
                self.bind(&mut member.object, origin, out, ctx)
            }
            Expression::StaticMemberExpression(member) if !member.optional => {
                self.follow(&mut member.object, out, ctx)
            }
            Expression::ComputedMemberExpression(member)
                if !member.optional && single_evaluation(&member.expression, self.checked) =>
            {
                let receiver_origin = member.object.span();
                self.follow(&mut member.object, out, ctx)?;
                if !constant(&member.object, ctx) {
                    self.bind(&mut member.object, receiver_origin, out, ctx)?;
                }
                let origin = member.expression.span();
                self.follow(&mut member.expression, out, ctx)?;
                self.bind(&mut member.expression, origin, out, ctx)
            }
            Expression::ComputedMemberExpression(member) if !member.optional => {
                let ComputedMemberExpression {
                    object, expression, ..
                } = &mut **member;
                // Why a key that runs code is not passed: Node evaluates the key before the
                // access throws for a null, and a test made in front of it would come first.
                if self.pending(object) && !only_reads(expression, self.checked, &self.bindings) {
                    return None;
                }
                self.in_order(vec![object, expression], out, ctx)
            }
            Expression::CallExpression(call) if json_argument_to_spill(call, self.checked) => {
                let argument = call.arguments[0].to_expression_mut();
                let origin = argument.span();
                self.follow(argument, out, ctx)?;
                self.bind(argument, origin, out, ctx)
            }
            Expression::CallExpression(call) if !call.optional => self.follow_call(call, out, ctx),
            Expression::NewExpression(new)
                if self
                    .checked
                    .host_calls
                    .promise_executors
                    .contains_key(&typeudon_frontend_registration::site::Site::of_oxc_new(new)) =>
            {
                self.bind(expression, origin, out, ctx)
            }
            Expression::AwaitExpression(awaited) => self.follow(&mut awaited.argument, out, ctx),
            Expression::NewExpression(new) => {
                let arguments_pending = spills_tuple(&new.arguments, self.checked)
                    || new
                        .arguments
                        .iter()
                        .any(|argument| self.pending(argument_value(argument)));
                // A collection that a loop fills evaluates its entries itself: there is
                // nothing inside to follow.
                if !arguments_pending
                    && self.saves_before_callbacks
                    && callback_order::collection_loop(new, self.checked)
                {
                    return Some(());
                }
                if !arguments_pending
                    || !matches!(&new.callee, callee @ Expression::Identifier(_) if constant(callee, ctx))
                {
                    return None;
                }
                self.ordered_arguments(&mut new.arguments, out, ctx)
            }
            // Each substitution is converted to a string as soon as it is evaluated. Why only a
            // scalar is read into a constant: converting it later runs no code, while converting an
            // object runs its `toString`, whose effects would then come after the pending operand.
            Expression::TemplateLiteral(template) => self.follow_template(template, out, ctx),
            Expression::ArrayExpression(array) => {
                let through = length_barrier(array, self.checked);
                let mut operands = std::vec::Vec::new();
                for element in array.elements.iter_mut() {
                    operands.push(match element {
                        ArrayExpressionElement::SpreadElement(spread) => {
                            (&mut spread.argument, true)
                        }
                        ArrayExpressionElement::Elision(_) => return None,
                        other => (other.to_expression_mut(), false),
                    });
                }
                self.in_order_spreading(operands, TupleReads::Array { through }, out, ctx)
            }
            Expression::ObjectExpression(object) => {
                let mut operands = std::vec::Vec::new();
                for property in object.properties.iter_mut() {
                    let ObjectPropertyKind::ObjectProperty(property) = property else {
                        return None;
                    };
                    if property.computed || property.kind != PropertyKind::Init || property.method {
                        return None;
                    }
                    property.shorthand = false;
                    operands.push(&mut property.value);
                }
                self.in_order(operands, out, ctx)
            }
            Expression::SequenceExpression(_) => {
                // The previous mixed pending path is not a new admission for
                // a sequence whose own complete borrowed plan failed.
                if !held_read_sequence(expression, self.checked)
                    && !trailing_receiver_sequence(expression, self.checked)
                    && !self.pending_with_sequences(expression, false)
                {
                    return None;
                }
                self.follow_sequence(expression, None, out, ctx)
            }
            // The target is resolved before the right side runs; a name or a member of `this`
            // runs no code doing so, and a compound operator would read it first.
            Expression::AssignmentExpression(assign)
                if assign.operator == AssignmentOperator::Assign
                    && (matches!(
                        &assign.left,
                        AssignmentTarget::AssignmentTargetIdentifier(_)
                    ) || matches!(
                        &assign.left,
                        AssignmentTarget::StaticMemberExpression(member)
                            if matches!(member.object, Expression::ThisExpression(_))
                    )) =>
            {
                self.follow(&mut assign.right, out, ctx)
            }
            // The object and the key of the target are evaluated before the right side.
            Expression::AssignmentExpression(assign)
                if assign.operator == AssignmentOperator::Assign =>
            {
                if self.saves_before_callbacks {
                    match &mut assign.left {
                        AssignmentTarget::StaticMemberExpression(member) if !member.optional => {
                            let origin = member.object.span();
                            self.spill(&mut member.object, origin, out, ctx)?;
                        }
                        AssignmentTarget::ComputedMemberExpression(member) if !member.optional => {
                            self.spill_computed_target(member, out, ctx)?;
                        }
                        _ => return None,
                    }
                    return self.follow(&mut assign.right, out, ctx);
                }
                // A plain assignment uses the selected reference even after its
                // RHS changes the receiver or index binding. The common capture
                // is sufficient for a checked present indexed array and Number
                // key: resolving that reference runs no getter or key coercion.
                // Commit only after both target and ordered value are proved.
                let AssignmentExpression { left, right, .. } = &mut **assign;
                let ready = self.ready_operand(right, ctx)?;
                match left {
                    AssignmentTarget::ComputedMemberExpression(member) => {
                        let captures = self.checked_computed_place_spills(member, right, ctx)?;
                        self.capture_computed_target(member, captures, out, ctx);
                    }
                    AssignmentTarget::StaticMemberExpression(member) if !member.optional => {
                        let carrier = *self.spill_type(member.object.span())?;
                        if !present_object(&carrier) {
                            return None;
                        }
                        let capture = self.target_capture(&member.object, ctx)?;
                        let receiver = self.ready_operand_as(&member.object, ctx, Some(carrier))?;
                        self.capture_target_operand(
                            &mut member.object,
                            capture,
                            receiver,
                            out,
                            ctx,
                        );
                    }
                    _ => return None,
                }
                self.materialize_ready_operand(right, ready, out, ctx);
                Some(())
            }
            // The old value of the target is read before the right side runs, so it is read into a
            // constant first and the assignment becomes `target = old op right`. Another object or
            // a key is kept in a constant too, ahead of a callback only.
            Expression::AssignmentExpression(assign)
                if assign.operator.to_binary_operator().is_some() =>
            {
                self.follow_compound_assignment(assign, out, ctx)
            }
            Expression::LogicalExpression(_) => self.follow_logical(expression, origin, out, ctx),
            Expression::ConditionalExpression(_) => {
                self.follow_conditional(expression, origin, None, out, ctx)
            }
            _ => None,
        }
    }

    fn follow_call(
        &mut self,
        call: &mut CallExpression<'a>,
        out: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> Option<()> {
        let arguments_pending = spills_tuple(&call.arguments, self.checked)
            || call
                .arguments
                .iter()
                .any(|argument| self.pending(argument_value(argument)));
        if detached_member_callee(&call.callee) {
            // The sequence yields the detached function value, not a
            // property reference that supplies its receiver.
            return None;
        }
        if !arguments_pending {
            return self.follow(&mut call.callee, out, ctx);
        }
        let call_span = call.span;
        match &mut call.callee {
            // The method is read before the arguments run, which is no observable step
            // unless a getter serves it.
            Expression::StaticMemberExpression(member)
                if !member.optional
                    && !reads_getter(member, self.checked, &self.bindings)
                    && self.callee_is_fixed(member, call_span, ctx) =>
            {
                let origin = member.object.span();
                self.follow(&mut member.object, out, ctx)?;
                // ReceiverTemp bindings are private to one capture site; source
                // arguments cannot replace their already selected receiver.
                if self.captured_receiver(&member.object, ctx).is_none() {
                    self.spill(&mut member.object, origin, out, ctx)?;
                }
            }
            callee @ Expression::Identifier(_) if constant(callee, ctx) => {}
            _ => return None,
        }
        let trailing = call.arguments.iter().position(|argument| {
            trailing_receiver_sequence(argument_value(argument), self.checked)
        });
        self.ordered_arguments(&mut call.arguments, out, ctx)?;
        // The discarded receiver's effects have run at the last operand
        // position. The synthetic value must not become an extra argument.
        if let Some(trailing) = trailing {
            call.arguments.remove(trailing);
        }
        self.expand_host_spreads(call, ctx);
        Some(())
    }

    /// Both operands are authenticated before either is moved. The same
    /// constant proof used by spill decides which bindings must be captured;
    /// a name that the RHS can assign is not constant.
    fn computed_target_spills(
        &self,
        member: &ComputedMemberExpression<'a>,
        ctx: &TraverseCtx<'a, ()>,
    ) -> Option<ComputedTargetSpills> {
        Some(ComputedTargetSpills {
            receiver: self.target_capture(&member.object, ctx)?,
            index: self.target_capture(&member.expression, ctx)?,
            receiver_plan: ReadyOperand::Keep,
            index_plan: ReadyOperand::Keep,
            key_site: None,
        })
    }

    fn target_capture(&self, operand: &Expression<'a>, ctx: &TraverseCtx<'a, ()>) -> Option<bool> {
        let capture = !constant(operand, ctx);
        (!capture || self.has_type(operand.span())).then_some(capture)
    }

    /// A checked place may have complete ordered receiver and key
    /// computations. Prove both before capturing either operand; the
    /// receiver must keep its exact present indexed carrier. The
    /// legacy callback-only capture keeps its existing admission contract.
    fn ready_computed_target(
        &self,
        member: &ComputedMemberExpression<'a>,
        carrier: crate::hir::ValueType,
        key_type: crate::hir::ValueType,
        ctx: &TraverseCtx<'a, ()>,
    ) -> Option<ComputedTargetSpills> {
        let mut plan = self.computed_target_spills(member, ctx)?;
        // Callers prove the receiver's access contract before planning.
        // Keep that exact carrier through each moved operand.
        plan.receiver_plan = self.ready_operand_as(&member.object, ctx, Some(carrier))?;
        plan.index_plan = self.ready_operand(&member.expression, ctx)?;
        // A newly moved key must keep the exact primitive carrier required
        // by the already-checked place, with no deferred key conversion.
        if !matches!(plan.index_plan, ReadyOperand::Keep)
            && self.spill_type(member.expression.span()) != Some(&key_type)
        {
            return None;
        }
        Some(plan)
    }

    /// Commit the authenticated captures in reference evaluation order.
    fn capture_computed_target(
        &mut self,
        member: &mut ComputedMemberExpression<'a>,
        plan: ComputedTargetSpills,
        out: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        self.capture_target_operand(
            &mut member.object,
            plan.receiver,
            plan.receiver_plan,
            out,
            ctx,
        );
        self.capture_target_operand(
            &mut member.expression,
            plan.index,
            plan.index_plan,
            out,
            ctx,
        );
        if plan.index
            && let Some(source) = plan.key_site
        {
            self.bindings.record_ordered_place_key(
                member.expression.address(),
                OrderedPlaceKey {
                    place: Site::of_oxc_span(member.span),
                    source,
                },
            );
        }
    }

    /// Preserve the selected place operand before the RHS evaluates. The
    /// actual original member access remains responsible for its write.
    fn capture_target_operand(
        &mut self,
        operand: &mut Expression<'a>,
        capture: bool,
        plan: ReadyOperand,
        out: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        let origin = operand.span();
        self.materialize_ready_operand(operand, plan, out, ctx);
        if capture {
            self.bind_typed(operand, origin, out, ctx);
        }
    }

    fn spill_computed_target(
        &mut self,
        member: &mut ComputedMemberExpression<'a>,
        out: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> Option<()> {
        let plan = self.computed_target_spills(member, ctx)?;
        self.capture_computed_target(member, plan, out, ctx);
        Some(())
    }

    fn spill_type(&self, span: Span) -> Option<&crate::hir::ValueType> {
        self.checked
            .erased
            .spilled_operands
            .get(&crate::check::SourceSpan {
                start: span.start,
                end: span.end,
            })
    }

    fn checked_number_operand(&self, span: Span) -> bool {
        self.spill_type(span)
            == Some(&crate::hir::ValueType::plain(
                crate::hir::ScalarKind::Number,
            ))
    }

    /// Only the reference and primitive key move. The original assignment
    /// still performs its member/index checks and storage conversion after
    /// the RHS, and yields the original source value.
    fn checked_computed_place_spills(
        &self,
        member: &ComputedMemberExpression<'a>,
        right: &Expression<'a>,
        ctx: &TraverseCtx<'a, ()>,
    ) -> Option<ComputedTargetSpills> {
        use crate::hir::{PayloadKind, ScalarKind, ValueType};
        let receiver = self.spill_type(member.object.span())?;
        if member.optional || receiver.nullable() {
            return None;
        }
        let (key_type, key_site) = match receiver.payload? {
            PayloadKind::Array(_) => (ScalarKind::Number, None),
            PayloadKind::NativeArray(kind)
                if kind.element() == ScalarKind::Number
                    && self.checked_number_operand(right.span()) =>
            {
                (ScalarKind::Number, None)
            }
            PayloadKind::TypedArray(_) if self.checked_number_operand(right.span()) => {
                (ScalarKind::Number, None)
            }
            PayloadKind::Object(shape) => {
                let (site, key_kind) = self.checked_record_place_key(member, shape)?;
                (key_kind, Some(site))
            }
            _ => return None,
        };
        let key_type = ValueType::plain(key_type);
        if self.spill_type(member.expression.span()) != Some(&key_type) {
            return None;
        }
        let mut plan = self.ready_computed_target(member, *receiver, key_type, ctx)?;
        plan.key_site = key_site;
        Some(plan)
    }

    /// The checker already authenticated every finite member selection. The
    /// capture evaluates the key before the right side, so an effectful key
    /// keeps source order; the original lower write still checks field storage
    /// and value.
    fn checked_record_place_key(
        &self,
        member: &ComputedMemberExpression<'a>,
        shape: crate::hir::ShapeId,
    ) -> Option<(Site<CheckedExpr>, crate::hir::ScalarKind)> {
        if self.converts_to_text(member.expression.span()) {
            return None;
        }
        let site = Site::of_oxc_expr(&member.expression);
        let fields = self.checked.object_facts.union_key_reads.get(&site)?;
        let targets = fields
            .targets(crate::check::UnionKeyUse::PresentOnly)
            .ok()?;
        (!targets.is_empty() && targets.iter().all(|(_, target)| target.shape == shape))
            .then_some((site, fields.key_kind()))
    }

    /// Borrow the original operation while every potentially failing check
    /// runs. A nested operand must carry the same complete borrowed shared
    /// order plan as any expression; other pending forms remain refused.
    fn list_value_write_plan(
        &self,
        expression: &Expression<'a>,
        ctx: &TraverseCtx<'a, ()>,
        text: Option<Span>,
    ) -> Option<ListValueWritePlan> {
        let origin = expression.span();
        let (member, operator, postfix, right) = match expression {
            Expression::AssignmentExpression(assign) => {
                let AssignmentTarget::ComputedMemberExpression(member) = &assign.left else {
                    return None;
                };
                let operator = if assign.operator.is_assign() {
                    ListValueOperator::Plain
                } else if let Some(logical) = assign.operator.to_logical_operator() {
                    ListValueOperator::Logical(logical)
                } else {
                    ListValueOperator::Arithmetic(assign.operator.to_binary_operator()?)
                };
                (member, operator, false, Some(&assign.right))
            }
            Expression::UpdateExpression(update) => {
                let SimpleAssignmentTarget::ComputedMemberExpression(member) = &update.argument
                else {
                    return None;
                };
                (
                    member,
                    ListValueOperator::Arithmetic(super::list_element::update_binary(
                        update.operator,
                    )),
                    !update.prefix,
                    None,
                )
            }
            _ => return None,
        };
        let &checked_kind = self
            .checked
            .arrays
            .list_indexes
            .get(&Site::of_oxc_span(member.span))?;
        if member.optional {
            return None;
        }
        // The checked receiver's actual List carrier determines the exact
        // element type. A plain Set only saves and returns that same value;
        // neither the temporary nor the Set may silently change its kind.
        let receiver = self.spill_type(member.object.span())?;
        let Some(crate::hir::PayloadKind::List(kind)) = receiver.payload else {
            return None;
        };
        let element = crate::hir::ValueType::plain(kind.element());
        if kind != checked_kind || receiver.nullable() || self.converts_to_text_except(origin, text)
        {
            return None;
        }
        let result = self.spill_type(origin)?;
        // Only the checked, range-preserving update has an Int32 write
        // receipt. Its TS expression can have the unbranded bigint type.
        if kind == crate::hir::NativeArrayKind::Int32
            && let Expression::UpdateExpression(update) = expression
        {
            if self
                .checked
                .literals
                .branded_updates
                .get(&Site::of_oxc_span(member.span))
                != Some(&crate::hir::ScalarKind::UdonInt)
                || self.spill_type(member.span)? != &element
                || self.converts_to_text(member.span)
                || (*result != element
                    && *result != crate::hir::ValueType::plain(crate::hir::ScalarKind::BigInt))
            {
                return None;
            }
            return Some(ListValueWritePlan {
                captures: self.ready_computed_target(
                    member,
                    *receiver,
                    crate::hir::ValueType::plain(crate::hir::ScalarKind::Number),
                    ctx,
                )?,
                operator: ListValueOperator::ExactUpdate(update.operator),
                postfix,
                right: None,
            });
        }
        let arithmetic = if let ListValueOperator::Arithmetic(operation) = operator {
            let addition = right.is_some() && operation == BinaryOperator::Addition;
            if !element.same_carrier_compound(addition) {
                return None;
            }
            true
        } else {
            false
        };
        let logical = matches!(operator, ListValueOperator::Logical(_));
        if logical || arithmetic {
            // A checked List Get faults on an invalid index; once it
            // returns, it carries the exact element. The checker may
            // conservatively mark an indexed value undefined, but must
            // not assign a different present carrier. Keep the existing
            // stricter Number arithmetic admission unchanged.
            if arithmetic && kind == crate::hir::NativeArrayKind::Number {
                if !self.checked_number_operand(member.span) {
                    return None;
                }
            } else {
                let read = self.spill_type(member.span)?;
                if read.present() != element || read.null || self.converts_to_text(member.span) {
                    return None;
                }
            }
        }
        if if logical {
            result.present() != element || result.null
        } else {
            *result != element
        } {
            return None;
        }
        let right = if let Some(right) = right {
            let right_type = *self.spill_type(right.span())?;
            if matches!(
                operator,
                ListValueOperator::Arithmetic(BinaryOperator::Addition)
            ) && element == crate::hir::ValueType::plain(crate::hir::ScalarKind::String)
            {
                Some(self.ready_primitive_text_operand(right, ctx)?)
            } else {
                if right_type != element {
                    return None;
                }
                Some(self.ready_operand(right, ctx)?)
            }
        } else {
            None
        };
        let captures = self.ready_computed_target(
            member,
            *receiver,
            crate::hir::ValueType::plain(crate::hir::ScalarKind::Number),
            ctx,
        )?;
        Some(ListValueWritePlan {
            captures,
            operator,
            postfix,
            right,
        })
    }

    /// A value-used List write is another operand that needs ordered
    /// statements. Every fallible check precedes moving the operation; only
    /// the existing exact-kind List Set, logical selection and checked
    /// same-carrier binary operations are emitted.
    fn materialize_list_value_write(
        &mut self,
        expression: &mut Expression<'a>,
        plan: ListValueWritePlan,
        out: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        let origin = expression.span();
        let taken = std::mem::replace(expression, Expression::new_null_literal(SPAN, ctx));
        let (mut member, mut right) = match taken {
            Expression::AssignmentExpression(assign) => {
                let assign = assign.unbox();
                let AssignmentTarget::ComputedMemberExpression(member) = assign.left else {
                    unreachable!("the checked list assignment target")
                };
                (member, assign.right)
            }
            Expression::UpdateExpression(update) => {
                let update = update.unbox();
                let SimpleAssignmentTarget::ComputedMemberExpression(member) = update.argument
                else {
                    unreachable!("the checked list update target")
                };
                let one = Expression::new_numeric_literal(
                    SPAN,
                    1.0,
                    None,
                    oxc_syntax::number::NumberBase::Decimal,
                    ctx,
                );
                (member, one)
            }
            _ => unreachable!("the checked list write"),
        };
        let target = member.span;
        self.capture_computed_target(&mut member, plan.captures, out, ctx);
        if let ListValueOperator::ExactUpdate(operator) = plan.operator {
            // Use the original update operation on the native temporary.
            // A Number one would be a mixed bigint operation in Node.
            let read = Expression::ComputedMemberExpression(
                member.clone_in_with_semantic_ids(ctx.allocator()),
            );
            let read = Expression::new_ts_non_null_expression(SPAN, read, ctx);
            let value = self.declare(false, read, target, out, ctx);
            let update = Expression::new_update_expression(
                SPAN,
                operator,
                !plan.postfix,
                value.create_read_write_simple_target(ctx),
                ctx,
            );
            let result = self.declare(true, update, origin, out, ctx);
            self.ordered_list_store(member, &value, origin, out, ctx);
            *expression = result.create_read_expression(ctx);
            return;
        }
        if let ListValueOperator::Logical(operator) = plan.operator {
            let result = self.declare(
                false,
                Expression::ComputedMemberExpression(
                    member.clone_in_with_semantic_ids(ctx.allocator()),
                ),
                origin,
                out,
                ctx,
            );
            let mut lazy = Vec::new_in(ctx);
            let right_origin = right.span();
            self.materialize_ready_operand(
                &mut right,
                plan.right.expect("logical write has a proved RHS"),
                &mut lazy,
                ctx,
            );
            // The Set consumes the RHS's exact element type, not the
            // checker-conservative optional result of the lazy operator.
            let value = self.declare(true, right, right_origin, &mut lazy, ctx);
            self.ordered_list_store(member, &value, origin, &mut lazy, ctx);
            self.assign_ordered_result(&result, value.create_read_expression(ctx), &mut lazy, ctx);
            self.append_logical_branch(operator, &result, lazy, out, ctx);
            *expression = result.create_read_expression(ctx);
            return;
        }
        let old = matches!(plan.operator, ListValueOperator::Arithmetic(_)).then(|| {
            let read = Expression::ComputedMemberExpression(
                member.clone_in_with_semantic_ids(ctx.allocator()),
            );
            self.declare(true, read, target, out, ctx)
        });
        if let Some(right_plan) = plan.right {
            self.materialize_ready_operand(&mut right, right_plan, out, ctx);
        }
        let value = if let ListValueOperator::Arithmetic(operator) = plan.operator {
            Expression::new_binary_expression(
                SPAN,
                old.as_ref()
                    .expect("compound target")
                    .create_read_expression(ctx),
                operator,
                right,
                ctx,
            )
        } else {
            right
        };
        let value = self.declare(true, value, origin, out, ctx);
        self.ordered_list_store(member, &value, origin, out, ctx);
        *expression = if plan.postfix {
            old.expect("the plan reads the old update value")
                .create_read_expression(ctx)
        } else {
            value.create_read_expression(ctx)
        };
    }

    /// Emit the existing source-keyed plain List Set for either a selected
    /// lazy branch or an eager ordered write.
    fn ordered_list_store(
        &mut self,
        member: oxc_allocator::Box<'a, ComputedMemberExpression<'a>>,
        value: &BoundIdentifier<'a>,
        origin: Span,
        out: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        let store = Expression::new_assignment_expression(
            origin,
            AssignmentOperator::Assign,
            AssignmentTarget::ComputedMemberExpression(member),
            value.create_read_expression(ctx),
            ctx,
        );
        out.push(Statement::new_expression_statement(origin, store, ctx));
        self.record_list_store(origin);
    }

    fn follow_compound_assignment(
        &mut self,
        assign: &mut AssignmentExpression<'a>,
        out: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> Option<()> {
        let target = match &assign.left {
            AssignmentTarget::AssignmentTargetIdentifier(name) => name.span,
            AssignmentTarget::StaticMemberExpression(member)
                if (self.saves_before_callbacks
                    || matches!(member.object, Expression::ThisExpression(_)))
                    && !member.optional
                    && !reads_getter(member, self.checked, &self.bindings) =>
            {
                member.span
            }
            AssignmentTarget::ComputedMemberExpression(member)
                if self.saves_before_callbacks && !member.optional =>
            {
                member.span
            }
            _ => return None,
        };
        if !self.has_type(target) {
            return None;
        }
        let operator = assign.operator.to_binary_operator()?;
        // The object and the key are resolved once, before the old value is read.
        match &mut assign.left {
            AssignmentTarget::StaticMemberExpression(member) => {
                let origin = member.object.span();
                self.spill(&mut member.object, origin, out, ctx)?;
            }
            AssignmentTarget::ComputedMemberExpression(member) => {
                self.spill_computed_target(member, out, ctx)?;
            }
            _ => {}
        }
        let old = match &assign.left {
            AssignmentTarget::AssignmentTargetIdentifier(name) => {
                Expression::Identifier(name.clone_in_with_semantic_ids(ctx.allocator()))
            }
            AssignmentTarget::StaticMemberExpression(member) => Expression::StaticMemberExpression(
                member.clone_in_with_semantic_ids(ctx.allocator()),
            ),
            AssignmentTarget::ComputedMemberExpression(member) => {
                Expression::ComputedMemberExpression(
                    member.clone_in_with_semantic_ids(ctx.allocator()),
                )
            }
            _ => return None,
        };
        let old = self.declare(true, old, target, out, ctx);
        self.follow(&mut assign.right, out, ctx)?;
        let right = std::mem::replace(&mut assign.right, Expression::new_null_literal(SPAN, ctx));
        assign.operator = AssignmentOperator::Assign;
        assign.right = Expression::new_binary_expression(
            SPAN,
            old.create_read_expression(ctx),
            operator,
            right,
            ctx,
        );
        Some(())
    }

    fn follow_logical(
        &mut self,
        expression: &mut Expression<'a>,
        origin: Span,
        out: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> Option<()> {
        let Expression::LogicalExpression(logical) = &mut *expression else {
            return None;
        };
        self.follow(&mut logical.left, out, ctx)?;
        if !self.pending(&logical.right) {
            return Some(());
        }
        if !self.has_type(origin) || self.converts_to_text(origin) {
            return None;
        }
        // A flow-narrowed logical result (for example `const c: boolean = false; c && x`)
        // excludes the right operand's checked carrier. The shared spill result must hold both
        // arms; leave that narrowing to its typed refusal instead of assigning an excluded arm.
        if let (Some(result_type), Some(right_type)) = (
            self.spill_type(origin).copied(),
            self.spill_type(logical.right.span()).copied(),
        ) && result_type != right_type
            && !result_type
                .join(right_type)
                .is_ok_and(|joined| joined == result_type)
        {
            return None;
        }
        let operator = logical.operator;
        let left = std::mem::replace(&mut logical.left, Expression::new_null_literal(SPAN, ctx));
        let mut right =
            std::mem::replace(&mut logical.right, Expression::new_null_literal(SPAN, ctx));
        let result = self.declare(false, None, origin, out, ctx);
        self.assign_ordered_result(&result, left, out, ctx);
        let mut lazy = Vec::new_in(ctx);
        self.follow(&mut right, &mut lazy, ctx)?;
        self.assign_ordered_result(&result, right, &mut lazy, ctx);
        self.append_logical_branch(operator, &result, lazy, out, ctx);
        *expression = result.create_read_expression(ctx);
        Some(())
    }

    fn assign_ordered_result(
        &self,
        result: &BoundIdentifier<'a>,
        value: Expression<'a>,
        out: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        out.push(Statement::new_expression_statement(
            SPAN,
            Expression::new_assignment_expression(
                SPAN,
                AssignmentOperator::Assign,
                result.create_write_target(ctx),
                value,
                ctx,
            ),
            ctx,
        ));
    }

    /// The same selected lazy result branch serves logical expressions and
    /// logical assignment after the place's old value has been captured.
    fn append_logical_branch(
        &mut self,
        operator: LogicalOperator,
        result: &BoundIdentifier<'a>,
        lazy: Vec<'a, Statement<'a>>,
        out: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        let read = result.create_read_expression(ctx);
        let test = branch_test(operator, read, ctx);
        let branch = self.block(lazy, ctx);
        out.push(Statement::new_if_statement(SPAN, test, branch, None, ctx));
    }

    fn follow_conditional(
        &mut self,
        expression: &mut Expression<'a>,
        origin: Span,
        plan: Option<Box<ReadyConditional>>,
        out: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> Option<()> {
        let Expression::ConditionalExpression(conditional) = &mut *expression else {
            return None;
        };
        let mut branches_plan = None;
        if let Some(plan) = plan {
            let ReadyConditional { test, yes, no } = *plan;
            self.materialize_ready_operand(&mut conditional.test, test, out, ctx);
            if matches!(yes, ReadyOperand::Keep) && matches!(no, ReadyOperand::Keep) {
                return Some(());
            }
            branches_plan = Some([yes, no].into_iter());
        } else {
            self.follow(&mut conditional.test, out, ctx)?;
            if !self.pending(&conditional.consequent) && !self.pending(&conditional.alternate) {
                return Some(());
            }
        }
        if !self.has_type(origin) || (branches_plan.is_none() && self.converts_to_text(origin)) {
            return None;
        }
        let test = std::mem::replace(
            &mut conditional.test,
            Expression::new_null_literal(SPAN, ctx),
        );
        let mut yes = std::mem::replace(
            &mut conditional.consequent,
            Expression::new_null_literal(SPAN, ctx),
        );
        let mut no = std::mem::replace(
            &mut conditional.alternate,
            Expression::new_null_literal(SPAN, ctx),
        );
        let result = self.declare(false, None, origin, out, ctx);
        let mut branches = std::vec::Vec::new();
        for value in [&mut yes, &mut no] {
            let mut statements = Vec::new_in(ctx);
            if let Some(plans) = &mut branches_plan {
                self.materialize_ready_operand(
                    value,
                    plans.next().expect("checked conditional branch"),
                    &mut statements,
                    ctx,
                );
            } else {
                self.follow(value, &mut statements, ctx)?;
            }
            let value = std::mem::replace(value, Expression::new_null_literal(SPAN, ctx));
            self.assign_ordered_result(&result, value, &mut statements, ctx);
            branches.push(self.block(statements, ctx));
        }
        let no = branches.pop()?;
        let yes = branches.pop()?;
        out.push(Statement::new_if_statement(SPAN, test, yes, Some(no), ctx));
        *expression = result.create_read_expression(ctx);
        Some(())
    }

    fn follow_template(
        &mut self,
        template: &mut TemplateLiteral<'a>,
        out: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> Option<()> {
        let last = template
            .expressions
            .iter()
            .rposition(|operand| self.pending(operand))?;
        for (index, operand) in template.expressions.iter_mut().enumerate() {
            if index > last {
                break;
            }
            let origin = operand.span();
            let evaluated = innermost(operand).span();
            // The same checked conversion that lowering consumes, including a
            // view's actual toString dispatch. Its authored operand must survive.
            let method_text = runs_primitive_conversion(self.checked, operand)
                .then_some((Site::of_oxc_expr(operand), operand.address()));
            let scalar = self
                .checked
                .erased
                .spilled_operands
                .get(&crate::check::SourceSpan {
                    start: origin.start,
                    end: origin.end,
                })
                .is_some_and(|ty| matches!(ty.payload, Some(crate::hir::PayloadKind::Scalar(_))));
            let number_plan = (self.pending(operand) && self.converts_to_text(evaluated))
                .then(|| self.ready_primitive_text_operand(operand, ctx))
                .flatten()
                .filter(|plan| {
                    matches!(plan, ReadyOperand::NumberTextRead(..)) && !plan.raw_unchanged()
                });
            let projected_number = if let Some(plan) = number_plan {
                self.materialize_ready_operand(operand, plan, out, ctx);
                true
            } else {
                // Existing callback and other ordered operands can preserve
                // the source conversion without moving its receipt.
                self.follow(operand, out, ctx)?;
                false
            };
            if method_text.is_some_and(|(site, address)| {
                site != Site::of_oxc_expr(operand) || address != operand.address()
            }) {
                // No copied or changed source operand authenticates that method.
                return None;
            }
            if index == last {
                break;
            }
            if projected_number {
                // The exact raw Number read already holds its original
                // conversion receipt. Finish its text here, before the next
                // substitution's ordered statements, rather than applying
                // addition's deferred conversion boundary.
                self.bind_text(operand, out, ctx);
                continue;
            }
            if innermost(operand).span() != evaluated && self.converts_to_text(evaluated) {
                return None;
            }
            if scalar {
                self.spill(operand, origin, out, ctx)?;
            } else if method_text.is_some() || self.saves_before_callbacks {
                // Template conversion happens before evaluating the next
                // substitution, not after both operands as with addition.
                // Keep the actual original expression inside the one-part
                // template so lowering consumes the same conversion receipt.
                self.bind_text(operand, out, ctx);
            } else {
                return None;
            }
        }
        Some(())
    }
}
