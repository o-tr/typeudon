//! Member-only optional chains become lazy conditionals. Temporaries are declared
//! in the function body, but receiver assignments stay at their evaluation site.
pub(super) use super::function_temps::undefined;
use super::function_temps::{FunctionTemps, ReceiverTemp};
use super::*;
use crate::check::optional_guards::Comparison;
use crate::check::view_tests::Operand;
use oxc_ast::builder::AstBuilder;
use oxc_ast_visit::{VisitMut, walk_mut};
use oxc_span::{ContentEq, GetSpan};
use oxc_syntax::operator::{BinaryOperator, LogicalOperator, UnaryOperator};

/// An optional member of a proven-present receiver has no nullish arm.
/// Run this shared simplification before any pass that consumes the receiver's
/// binding without materializing its object. Remove only that guard along the
/// member-chain spine: later optional links, separate chains and calls retain
/// their own evaluation.
pub fn elide_proven_present_optional_members<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    scoping: &Scoping,
) -> bool {
    let mut pass = PresentMembers {
        builder: AstBuilder::new(allocator),
        scoping,
        changed: false,
    };
    pass.visit_program(program);
    pass.changed
}

struct PresentMembers<'a, 's> {
    builder: AstBuilder<'a>,
    scoping: &'s Scoping,
    changed: bool,
}

impl<'a> VisitMut<'a> for PresentMembers<'a, '_> {
    fn visit_expression(&mut self, expression: &mut Expression<'a>) {
        walk_mut::walk_expression(self, expression);
        let Expression::ChainExpression(chain) = expression else {
            return;
        };
        let Some(member) = chain.expression.as_member_expression_mut() else {
            return;
        };
        if !elide_present_member_prefix(member, self.scoping) {
            return;
        }
        self.changed = true;
        if member.optional() || has_optional(member.object()) {
            return;
        }
        let Expression::ChainExpression(chain) = std::mem::replace(
            expression,
            Expression::new_null_literal(SPAN, &self.builder),
        ) else {
            unreachable!()
        };
        *expression = Expression::from(chain.unbox().expression);
    }
}

// Follow only the member spine of this chain, never a call or a separately
// parenthesized chain. Non-null assertions forward a chain's short circuit.
fn elide_present_receiver_prefix(receiver: &mut Expression<'_>, scoping: &Scoping) -> bool {
    if let Expression::TSNonNullExpression(asserted) = receiver {
        return elide_present_receiver_prefix(&mut asserted.expression, scoping);
    }
    receiver
        .as_member_expression_mut()
        .is_some_and(|member| elide_present_member_prefix(member, scoping))
}

fn elide_present_member_prefix(member: &mut MemberExpression<'_>, scoping: &Scoping) -> bool {
    let (optional, receiver) = match member {
        MemberExpression::StaticMemberExpression(member) => {
            let member = &mut **member;
            (&mut member.optional, &mut member.object)
        }
        MemberExpression::ComputedMemberExpression(member) => {
            let member = &mut **member;
            (&mut member.optional, &mut member.object)
        }
        _ => return false,
    };
    if *optional && super::lexical_arguments::known_present_receiver(receiver, scoping) {
        *optional = false;
        return true;
    }
    elide_present_receiver_prefix(receiver, scoping)
}

pub(super) fn normalize<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    scoping: Scoping,
    checked: &CheckedSource,
    bindings: &mut Bindings,
) -> Scoping {
    let mut pass = OptionalChains {
        checked,
        bindings,
        functions: FunctionTemps::default(),
        retained_view_chains: HashSet::default(),
    };
    traverse_mut(&mut pass, allocator, program, scoping, ())
}
struct OptionalChains<'s, 'a> {
    checked: &'s CheckedSource,
    bindings: &'s mut Bindings,
    functions: FunctionTemps<'a>,
    retained_view_chains: HashSet<(u32, u32)>,
}
impl<'a> Traverse<'a, ()> for OptionalChains<'_, 'a> {
    fn enter_function(&mut self, _: &mut Function<'a>, _: &mut TraverseCtx<'a, ()>) {
        self.functions.enter_function();
    }
    fn exit_function(&mut self, _: &mut Function<'a>, _: &mut TraverseCtx<'a, ()>) {
        self.functions.exit_function();
    }
    fn enter_arrow_function_body(
        &mut self,
        body: &mut ArrowFunctionBody<'a>,
        _: &mut TraverseCtx<'a, ()>,
    ) {
        self.functions.enter_arrow(body);
    }
    fn exit_arrow_function_body(
        &mut self,
        body: &mut ArrowFunctionBody<'a>,
        _: &mut TraverseCtx<'a, ()>,
    ) {
        self.functions.exit_arrow(body);
    }
    fn enter_function_body(&mut self, _: &mut FunctionBody<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        self.functions.enter_body(ctx.current_scope_id());
    }
    fn exit_function_body(&mut self, body: &mut FunctionBody<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        self.functions.exit_body(body, ctx);
    }
    fn enter_expression(&mut self, expression: &mut Expression<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        if !self.functions.has_scope() {
            return;
        }
        if let Expression::BinaryExpression(binary) = expression
            && let Some(test) = self.checked.view_facts.view_tests.get(
                &typeudon_frontend_registration::site::Site::of_oxc_span(binary.span),
            )
        {
            let operand = match test.operand {
                Operand::MemberLeft => Some(&binary.left),
                Operand::MemberRight => Some(&binary.right),
                Operand::InRight => None,
            };
            if let Some((span, _)) = operand.and_then(direct_checked_view_chain) {
                // HIR tests the view itself and accounts for absence. Keep the optional read
                // for either source-language output rather than replacing it with a throwing read.
                self.retained_view_chains.insert((span.start, span.end));
            } else {
                self.compare_through_chain(expression, None, ctx);
            }
            return;
        }
        if let Expression::BinaryExpression(binary) = expression
            && let Some(proof) = self
                .checked
                .erased
                .optional_guard_comparisons
                .get(&typeudon_frontend_registration::site::Site::of_oxc_span(
                    binary.span,
                ))
                .copied()
        {
            self.compare_through_chain(expression, Some(proof), ctx);
            return;
        }
        if self.typeof_through_chain(expression, ctx) {
            return;
        }
        let Expression::ChainExpression(chain) = expression else {
            return;
        };
        if self
            .retained_view_chains
            .remove(&(chain.span.start, chain.span.end))
        {
            return;
        }
        let supported = match &chain.expression {
            ChainElement::StaticMemberExpression(member) => {
                self.supported(member.optional, member.span, &member.object)
            }
            ChainElement::ComputedMemberExpression(member) => {
                self.supported(member.optional, member.span, &member.object)
            }
            // A method called at the end of the chain: `s?.toUpperCase()`. The call itself is
            // not optional (`f?.()` has no receiver to test), and the callee is a member.
            ChainElement::CallExpression(call) => {
                !call.optional
                    && match &call.callee {
                        Expression::StaticMemberExpression(member) => {
                            self.supported(member.optional, member.span, &member.object)
                        }
                        Expression::ComputedMemberExpression(member) => {
                            self.supported(member.optional, member.span, &member.object)
                        }
                        _ => false,
                    }
            }
            _ => false,
        };
        if !supported {
            return;
        }
        let Expression::ChainExpression(chain) =
            std::mem::replace(expression, Expression::new_null_literal(SPAN, ctx))
        else {
            unreachable!()
        };
        let member = match chain.unbox().expression {
            ChainElement::StaticMemberExpression(member) => {
                Expression::StaticMemberExpression(member)
            }
            ChainElement::ComputedMemberExpression(member) => {
                Expression::ComputedMemberExpression(member)
            }
            ChainElement::CallExpression(call) => Expression::CallExpression(call),
            _ => unreachable!(),
        };
        let mut links = std::vec::Vec::new();
        let base = split(member, &mut links, ctx);
        *expression = self.build(base, &mut links.into_iter(), false, ctx);
        self.bindings.rewritten_optional_chains = true;
    }
}
impl<'a> OptionalChains<'_, 'a> {
    /// Whether reading `receiver` again gives the same value with no effect: a name, or a
    /// field of `this` that no getter stands behind.
    fn rereadable(&self, receiver: &Expression<'_>) -> bool {
        match receiver {
            Expression::Identifier(_) => true,
            Expression::StaticMemberExpression(member) => {
                matches!(member.object, Expression::ThisExpression(_))
                    && !super::reads_getter(member, self.checked, self.bindings)
            }
            _ => false,
        }
    }
    /// Whether `side`, through parentheses, is a supported chain that ends in a member read.
    fn chain_member(&self, side: &Expression<'_>) -> bool {
        match side {
            Expression::ParenthesizedExpression(parenthesized) => {
                self.chain_member(&parenthesized.expression)
            }
            Expression::ChainExpression(chain) => self.terminal_optional_member(chain).is_some(),
            _ => false,
        }
    }
    /// Whether `side`, through parentheses, is a chain whose `typeof` consumes the
    /// checked interface method at the terminal member read.
    fn typeof_chain_member(&self, side: &Expression<'_>) -> bool {
        match side {
            Expression::ParenthesizedExpression(parenthesized) => {
                self.typeof_chain_member(&parenthesized.expression)
            }
            Expression::ChainExpression(chain) => self.typeof_terminal_view_method(chain).is_some(),
            _ => false,
        }
    }
    /// The checked interface method at the end of `chain` when `typeof` consumes it.
    /// The terminal access may be optional (`p?.init`) or required after optional links
    /// (`holder?.inner.init`).
    fn typeof_terminal_view_method(
        &self,
        chain: &ChainExpression<'_>,
    ) -> Option<(crate::hir::ViewId, crate::hir::ViewMemberId)> {
        let (optional, span, receiver, view, id) = match &chain.expression {
            ChainElement::StaticMemberExpression(member) => {
                let (view, id) = self.bindings.view_field_read(member, self.checked)?;
                (member.optional, member.span, &member.object, view, id)
            }
            ChainElement::ComputedMemberExpression(member) => {
                let (view, id) = self
                    .checked
                    .view_facts
                    .view_fields
                    .get(&crate::check::SourceOffset(member.expression.span().start))?;
                (member.optional, member.span, &member.object, *view, *id)
            }
            _ => return None,
        };
        if !matches!(
            self.checked
                .view_facts
                .views
                .get(&view)
                .and_then(|facts| facts.members.get(&id)),
            Some(crate::hir::ViewMember::Method { .. })
        ) || !self.supported(optional, span, receiver)
        {
            return None;
        }
        if optional {
            if !self
                .checked
                .erased
                .optional_receivers
                .get(&crate::check::SourceSpan {
                    start: span.start,
                    end: span.end,
                })
                .is_some_and(|ty| ty.payload == Some(crate::hir::PayloadKind::View(view)))
            {
                return None;
            }
        } else if !has_optional(receiver) {
            return None;
        }
        Some((view, id))
    }
    fn terminal_optional_member<'e>(
        &self,
        chain: &'e ChainExpression<'_>,
    ) -> Option<&'e Expression<'e>> {
        match &chain.expression {
            ChainElement::StaticMemberExpression(member)
                if self.supported(member.optional, member.span, &member.object) =>
            {
                Some(&member.object)
            }
            ChainElement::ComputedMemberExpression(member)
                if self.supported(member.optional, member.span, &member.object) =>
            {
                Some(&member.object)
            }
            _ => None,
        }
    }
    /// A comparison of a tag read whose `?.` is not the one of the tag itself
    /// (`box?.entry.kind === "a"`): the chain is lowered as usual and the comparison moves to
    /// where the tag is read, with the absent arms answering what `undefined` compared gives.
    fn compare_through_chain(
        &mut self,
        expression: &mut Expression<'a>,
        ordinary: Option<Comparison>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        let Expression::BinaryExpression(binary) = expression else {
            return;
        };
        let (left, right) = if let Some(proof) = ordinary {
            let Some(left) = proof.chain_on_left(binary) else {
                return;
            };
            let (chain, other) = if left {
                (&binary.left, &binary.right)
            } else {
                (&binary.right, &binary.left)
            };
            if !self.chain_member(chain)
                || !super::operand_order::only_reads(other, self.checked, self.bindings)
            {
                return;
            }
            // TypeScript cannot narrow a repeated element access through a
            // mutable index. Record the checked comparison only when the same
            // read can be repeated by the executable guard below.
            if let Some((_, receiver)) = direct_checked_view_chain(chain)
                && matches!(
                    receiver.without_parentheses(),
                    Expression::ComputedMemberExpression(_)
                )
                && super::operand_order::repeatable_read(receiver, self.checked, self.bindings)
            {
                self.bindings.output_optional_members.insert(
                    crate::check::SourceSpan {
                        start: binary.span.start,
                        end: binary.span.end,
                    },
                    PrintableMember::Indexed {
                        proof,
                        receiver: receiver.span(),
                    },
                );
            }
            (left, !left)
        } else {
            let left = self.chain_member(&binary.left);
            (left, !left && self.chain_member(&binary.right))
        };
        if !left && !right {
            return;
        }
        let Expression::BinaryExpression(mut binary) =
            std::mem::replace(expression, Expression::new_null_literal(SPAN, ctx))
        else {
            unreachable!()
        };
        let side = if left {
            &mut binary.left
        } else {
            &mut binary.right
        };
        let side = std::mem::replace(side, Expression::new_null_literal(SPAN, ctx));
        let lowered = self.lower_chain_member(side, ordinary.is_some(), ctx);
        let absent = ordinary.map_or_else(
            || {
                matches!(
                    binary.operator,
                    BinaryOperator::StrictInequality | BinaryOperator::Inequality
                )
            },
            |proof| proof.absent,
        );
        let origin = binary.span;
        *expression = map_chain_result(
            lowered,
            &|span, test, present, ctx| {
                if ordinary.is_some() {
                    let (operator, left) = if absent {
                        (LogicalOperator::Or, test)
                    } else {
                        (
                            LogicalOperator::And,
                            Expression::new_unary_expression(
                                SPAN,
                                UnaryOperator::LogicalNot,
                                test,
                                ctx,
                            ),
                        )
                    };
                    Expression::new_logical_expression(origin, left, operator, present, ctx)
                } else {
                    Expression::new_conditional_expression(
                        span,
                        test,
                        Expression::new_boolean_literal(SPAN, absent, ctx),
                        present,
                        ctx,
                    )
                }
            },
            |member, _| {
                if left {
                    binary.left = member;
                } else {
                    binary.right = member;
                }
                Expression::BinaryExpression(binary)
            },
            ctx,
        );
        self.bindings.rewritten_optional_chains = true;
    }

    /// A method read through a view has no value to carry through a conditional.
    /// Its authored `typeof` can instead consume the checked member where the chain
    /// reaches it, with the absent arms answering the type of undefined.
    fn typeof_through_chain(
        &mut self,
        expression: &mut Expression<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> bool {
        let Expression::UnaryExpression(unary) = expression else {
            return false;
        };
        if unary.operator != UnaryOperator::Typeof || !self.typeof_chain_member(&unary.argument) {
            return false;
        }
        let Expression::ChainExpression(chain) = unary.argument.without_parentheses() else {
            return false;
        };
        // The terminal receiver is the checked optional temporary of this very link.
        // A narrowed projection of a different view is not recovered from a new name here.
        if self.typeof_terminal_view_method(chain).is_none() {
            return false;
        }
        let Expression::UnaryExpression(mut unary) =
            std::mem::replace(expression, Expression::new_null_literal(SPAN, ctx))
        else {
            unreachable!()
        };
        let side = std::mem::replace(&mut unary.argument, Expression::new_null_literal(SPAN, ctx));
        let lowered = self.lower_chain_member(side, false, ctx);
        *expression = map_chain_result(
            lowered,
            &|span, test, present, ctx| {
                Expression::new_conditional_expression(
                    span,
                    test,
                    Expression::new_string_literal(SPAN, "undefined", None, ctx),
                    present,
                    ctx,
                )
            },
            |member, _| {
                unary.argument = member;
                Expression::UnaryExpression(unary)
            },
            ctx,
        );
        self.bindings.rewritten_optional_chains = true;
        true
    }

    /// The supported terminal member chain, built with the same receiver temporaries
    /// as a chain whose value is read directly.
    fn lower_chain_member(
        &mut self,
        mut side: Expression<'a>,
        preserve_guard: bool,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> Expression<'a> {
        while let Expression::ParenthesizedExpression(parenthesized) = side {
            side = parenthesized.unbox().expression;
        }
        let Expression::ChainExpression(chain) = side else {
            unreachable!()
        };
        let member = match chain.unbox().expression {
            ChainElement::StaticMemberExpression(member) => {
                Expression::StaticMemberExpression(member)
            }
            ChainElement::ComputedMemberExpression(member) => {
                Expression::ComputedMemberExpression(member)
            }
            _ => unreachable!(),
        };
        let mut links = std::vec::Vec::new();
        let base = split(member, &mut links, ctx);
        self.build(base, &mut links.into_iter(), preserve_guard, ctx)
    }
    fn supported(&self, optional: bool, span: Span, receiver: &Expression<'_>) -> bool {
        if optional
            && !self
                .checked
                .erased
                .optional_receivers
                .contains_key(&crate::check::SourceSpan {
                    start: span.start,
                    end: span.end,
                })
        {
            return false;
        }
        match receiver {
            Expression::StaticMemberExpression(member) => {
                self.supported(member.optional, member.span, &member.object)
            }
            Expression::ComputedMemberExpression(member) => {
                self.supported(member.optional, member.span, &member.object)
            }
            Expression::CallExpression(call) => {
                !call.optional
                    && match &call.callee {
                        Expression::StaticMemberExpression(member) => {
                            self.supported(member.optional, member.span, &member.object)
                        }
                        Expression::ComputedMemberExpression(member) => {
                            self.supported(member.optional, member.span, &member.object)
                        }
                        _ => true,
                    }
            }
            // Within a chain `!` passes the short circuit on: `a?.b!.c`.
            Expression::TSNonNullExpression(asserted) => {
                self.supported(false, span, &asserted.expression)
            }
            _ => true,
        }
    }
    fn build(
        &mut self,
        receiver: Expression<'a>,
        links: &mut std::vec::IntoIter<Expression<'a>>,
        preserve_guard: bool,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> Expression<'a> {
        let Some(mut link) = links.next() else {
            return receiver;
        };
        let origin = link.span();
        // Only a terminal call can stay on this member without rebuilding
        // the rest of the chain and its short-circuit boundaries.
        let called_member =
            matches!(links.as_slice(), [Expression::CallExpression(call)] if !call.optional)
                .then_some(origin);
        let printable_receiver = ((links.as_slice().is_empty() || called_member.is_some())
            && matches!(&receiver, Expression::Identifier(_))
            && matches!(
                &link,
                Expression::StaticMemberExpression(_) | Expression::ComputedMemberExpression(_)
            ))
        .then(|| receiver.span());
        // A short circuit yields the value of the whole remaining chain, not
        // the type of the member selected at this guard.
        let result_origin = links.as_slice().last().map_or(origin, GetSpan::span);
        let looped = std::iter::once(&link)
            .chain(links.as_slice())
            .any(passes_a_function);
        let (optional, object) = match &mut link {
            Expression::StaticMemberExpression(member) => {
                let member = &mut **member;
                (&mut member.optional, &mut member.object)
            }
            Expression::ComputedMemberExpression(member) => {
                let member = &mut **member;
                (&mut member.optional, &mut member.object)
            }
            // A call in the chain calls what the links before it built.
            Expression::CallExpression(call) => {
                let call = &mut **call;
                (&mut call.optional, &mut call.callee)
            }
            Expression::TSNonNullExpression(asserted) => {
                asserted.expression = receiver;
                return self.build(link, links, preserve_guard, ctx);
            }
            _ => unreachable!(),
        };
        if !*optional {
            *object = receiver;
            return self.build(link, links, preserve_guard, ctx);
        }
        *optional = false;
        // A callback method under `?.` runs its loop under the test, and the loop needs the
        // receiver proven present by it, which a test of a temporary assigned inside it is not.
        if (looped && self.rereadable(&receiver))
            || (preserve_guard
                && super::operand_order::repeatable_read(&receiver, self.checked, self.bindings))
        {
            let test = Expression::new_binary_expression(
                SPAN,
                receiver.clone_in_with_semantic_ids(ctx.allocator()),
                BinaryOperator::Equality,
                Expression::new_null_literal(SPAN, ctx),
                ctx,
            );
            match &mut link {
                Expression::StaticMemberExpression(member) => member.object = receiver,
                Expression::ComputedMemberExpression(member) => member.object = receiver,
                Expression::CallExpression(call) => call.callee = receiver,
                _ => unreachable!("only these links are optional"),
            }
            let present = self.build(link, links, preserve_guard, ctx);
            return Expression::new_conditional_expression(
                result_origin,
                test,
                undefined(ctx),
                present,
                ctx,
            );
        }
        let binding = self
            .functions
            .bind(ReceiverTemp::Optional { origin }, self.bindings, ctx);
        if let Some(receiver) = printable_receiver {
            self.bindings.output_optional_members.insert(
                crate::check::SourceSpan {
                    start: result_origin.start,
                    end: result_origin.end,
                },
                PrintableMember::Temporary(TemporaryMember {
                    temporary: binding.name.to_string(),
                    receiver,
                    called_member,
                }),
            );
        }
        let assign = Expression::new_assignment_expression(
            SPAN,
            AssignmentOperator::Assign,
            binding.create_write_target(ctx),
            receiver,
            ctx,
        );
        // A callback method's loop needs the temporary proven present, which a test of the name
        // gives and a test of the assignment does not.
        let (first, tested) = if looped {
            (Some(assign), binding.create_read_expression(ctx))
        } else {
            (None, assign)
        };
        let mut test = Expression::new_binary_expression(
            SPAN,
            tested,
            BinaryOperator::Equality,
            Expression::new_null_literal(SPAN, ctx),
            ctx,
        );
        if let Some(first) = first {
            test = Expression::new_sequence_expression(
                SPAN,
                oxc_allocator::Vec::from_array_in([first, test], ctx),
                ctx,
            );
        }
        *object = binding.create_read_expression(ctx);
        let present = self.build(link, links, preserve_guard, ctx);
        Expression::new_conditional_expression(result_origin, test, undefined(ctx), present, ctx)
    }
}
/// A receipt from the optional-member normalization, not a recognition of a
/// user-written conditional or a generated name by spelling alone.
#[derive(Clone, Debug)]
pub(super) enum PrintableMember {
    Temporary(TemporaryMember),
    Indexed { proof: Comparison, receiver: Span },
}

#[derive(Clone, Debug)]
pub(super) struct TemporaryMember {
    temporary: String,
    receiver: Span,
    called_member: Option<Span>,
}

pub(super) fn restore_printable_members<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    members: &HashMap<crate::check::SourceSpan, PrintableMember>,
) {
    if members.is_empty() {
        return;
    }
    struct Restore<'a, 'm> {
        allocator: &'a Allocator,
        members: &'m HashMap<crate::check::SourceSpan, PrintableMember>,
    }
    impl<'a> VisitMut<'a> for Restore<'a, '_> {
        fn visit_expression(&mut self, expression: &mut Expression<'a>) {
            walk_mut::walk_expression(self, expression);
            if !matches!(
                expression,
                Expression::ConditionalExpression(_) | Expression::LogicalExpression(_)
            ) {
                return;
            }
            let span = expression.span();
            let Some(member) = self.members.get(&crate::check::SourceSpan {
                start: span.start,
                end: span.end,
            }) else {
                return;
            };
            let member = match member {
                PrintableMember::Indexed { proof, receiver } => {
                    restore_indexed_comparison(expression, *proof, *receiver, self.allocator);
                    return;
                }
                PrintableMember::Temporary(member) => member,
            };
            let Expression::ConditionalExpression(conditional) = expression else {
                return;
            };
            let Some(receiver) = member.direct_receiver(conditional) else {
                return;
            };
            // The receipt also requires the actual alternate to be the same direct
            // member of that generated receiver. Later rewrites that changed the
            // conditional are deliberately not reconstructed.
            let receiver = receiver.clone_in(self.allocator);
            let builder = AstBuilder::new(self.allocator);
            let Expression::ConditionalExpression(conditional) =
                std::mem::replace(expression, Expression::new_null_literal(SPAN, &builder))
            else {
                unreachable!()
            };
            let mut present = conditional.unbox().alternate;
            // Keep the call on its member. Wrapping only the callee would
            // evaluate arguments and call undefined on the nullish arm.
            let link = match &mut present {
                Expression::CallExpression(call) => &mut call.callee,
                member => member,
            };
            match link {
                Expression::StaticMemberExpression(value) => {
                    value.object = receiver;
                    value.optional = true;
                }
                Expression::ComputedMemberExpression(value) => {
                    value.object = receiver;
                    value.optional = true;
                }
                _ => unreachable!("checked printable member"),
            }
            let chain = present
                .into_chain_element()
                .expect("checked printable chain");
            *expression = Expression::new_chain_expression(span, chain, &builder);
        }
    }
    Restore { allocator, members }.visit_program(program);
}

/// Reuse the actual comparison and both normalized operands. Drop the
/// duplicated read only while the checked guard and its two copies agree.
fn restore_indexed_comparison<'a>(
    expression: &mut Expression<'a>,
    proof: Comparison,
    receiver: Span,
    allocator: &'a Allocator,
) {
    let Expression::LogicalExpression(logical) = expression else {
        return;
    };
    let logical = &mut **logical;
    let test = match (proof.absent, logical.operator, &logical.left) {
        (true, LogicalOperator::Or, test) => test,
        (false, LogicalOperator::And, Expression::UnaryExpression(negated))
            if negated.operator == UnaryOperator::LogicalNot =>
        {
            &negated.argument
        }
        _ => return,
    };
    let Expression::BinaryExpression(test) = test else {
        return;
    };
    let Expression::BinaryExpression(binary) = &mut logical.right else {
        return;
    };
    if binary.span != logical.span
        || test.operator != BinaryOperator::Equality
        || !matches!(test.right, Expression::NullLiteral(_))
        || test.left.span() != receiver
    {
        return;
    }
    let side = match proof.chain_on_left(binary) {
        Some(true) => &mut binary.left,
        Some(false) => &mut binary.right,
        None => return,
    };
    let Expression::StaticMemberExpression(member) = side else {
        return;
    };
    if member.optional || member.object.span() != receiver || !member.object.content_eq(&test.left)
    {
        return;
    }
    member.optional = true;
    let span = member.span;
    let builder = AstBuilder::new(allocator);
    let link = std::mem::replace(side, Expression::new_null_literal(SPAN, &builder));
    *side = Expression::new_chain_expression(
        span,
        link.into_chain_element().expect("checked member"),
        &builder,
    );
    *expression = std::mem::replace(
        &mut logical.right,
        Expression::new_null_literal(SPAN, &builder),
    );
}

impl TemporaryMember {
    fn direct_receiver<'e, 'a>(
        &self,
        conditional: &'e ConditionalExpression<'a>,
    ) -> Option<&'e Expression<'a>> {
        let Expression::BinaryExpression(test) = conditional.test.without_parentheses() else {
            return None;
        };
        let Expression::AssignmentExpression(assign) = test.left.without_parentheses() else {
            return None;
        };
        let AssignmentTarget::AssignmentTargetIdentifier(target) = &assign.left else {
            return None;
        };
        let Expression::UnaryExpression(absent) = conditional.consequent.without_parentheses()
        else {
            return None;
        };
        if test.operator != BinaryOperator::Equality
            || !matches!(test.right.without_parentheses(), Expression::NullLiteral(_))
            || assign.operator != AssignmentOperator::Assign
            || target.name.as_str() != self.temporary
            || !matches!(&assign.right, Expression::Identifier(id) if id.span == self.receiver)
            || absent.operator != UnaryOperator::Void
            || !matches!(&absent.argument, Expression::NumericLiteral(value) if value.value == 0.0)
        {
            return None;
        }
        let link = match (self.called_member, &conditional.alternate) {
            (Some(span), Expression::CallExpression(call))
                if !call.optional
                    && call.span == conditional.span
                    && call.callee.span() == span =>
            {
                &call.callee
            }
            (None, member) => member,
            _ => return None,
        };
        let object = match link {
            Expression::StaticMemberExpression(member) if !member.optional => &member.object,
            Expression::ComputedMemberExpression(member) if !member.optional => &member.object,
            _ => return None,
        };
        matches!(object, Expression::Identifier(id) if id.name.as_str() == self.temporary)
            .then_some(&assign.right)
    }
}

/// Whether reading `receiver` again gives the same value with no effect: a name.
fn passes_a_function(link: &Expression<'_>) -> bool {
    matches!(link, Expression::CallExpression(call) if call.arguments.iter().any(|argument| {
        matches!(
            argument.as_expression().map(Expression::get_inner_expression),
            Some(Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_))
        )
    }))
}
fn split<'a>(
    mut expression: Expression<'a>,
    links: &mut std::vec::Vec<Expression<'a>>,
    ctx: &TraverseCtx<'a, ()>,
) -> Expression<'a> {
    let object = match &mut expression {
        Expression::StaticMemberExpression(member) => &mut member.object,
        Expression::ComputedMemberExpression(member) => &mut member.object,
        Expression::CallExpression(call) => &mut call.callee,
        Expression::TSNonNullExpression(asserted) => &mut asserted.expression,
        _ => return expression,
    };
    let receiver = std::mem::replace(object, Expression::new_null_literal(SPAN, ctx));
    let base = split(receiver, links, ctx);
    links.push(expression);
    base
}
/// A registered view test can ask a direct optional receiver for its arm without reading the tag.
/// This is only valid for the checker-selected operand, and not for an earlier optional link.
pub fn direct_checked_view_chain<'e, 'a>(
    side: &'e Expression<'a>,
) -> Option<(Span, &'e Expression<'a>)> {
    // The checker registers the same test through parentheses.
    if let Expression::ParenthesizedExpression(parenthesized) = side {
        return direct_checked_view_chain(&parenthesized.expression);
    }
    let Expression::ChainExpression(chain) = side else {
        return None;
    };
    let ChainElement::StaticMemberExpression(member) = &chain.expression else {
        return None;
    };
    (member.optional && !has_optional(&member.object)).then_some((chain.span, &member.object))
}
/// Maps the result at the terminal member of a built chain, and all of its
/// short-circuit arms. The receiver tests and assignments themselves stay in place.
fn map_chain_result<'a>(
    lowered: Expression<'a>,
    guard: &impl Fn(Span, Expression<'a>, Expression<'a>, &TraverseCtx<'a, ()>) -> Expression<'a>,
    present: impl FnOnce(Expression<'a>, &TraverseCtx<'a, ()>) -> Expression<'a>,
    ctx: &TraverseCtx<'a, ()>,
) -> Expression<'a> {
    match lowered {
        Expression::ConditionalExpression(conditional) => {
            let conditional = conditional.unbox();
            guard(
                conditional.span,
                conditional.test,
                map_chain_result(conditional.alternate, guard, present, ctx),
                ctx,
            )
        }
        member => present(member, ctx),
    }
}
/// Whether a `?.` link occurs in the chain `expression` reads from.
fn has_optional(expression: &Expression<'_>) -> bool {
    match expression {
        Expression::StaticMemberExpression(member) => {
            member.optional || has_optional(&member.object)
        }
        Expression::ComputedMemberExpression(member) => {
            member.optional || has_optional(&member.object)
        }
        Expression::CallExpression(call) => call.optional || has_optional(&call.callee),
        Expression::TSNonNullExpression(asserted) => has_optional(&asserted.expression),
        _ => false,
    }
}
