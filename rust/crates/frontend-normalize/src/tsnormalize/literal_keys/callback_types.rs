//! Type repair after the post-check rewrite substitutes a callback's own bindings
//! (`arguments[...]`, `arguments.length`, `new.target`) with typed values.
//!
//! The original check typed those expressions as `any` (or gave them the callbacks' inferred
//! return type), while lowering reads the facts of the rewritten tree. This module updates the
//! affected facts from the replacement types and the checked expression types recorded before
//! the rewrite, without running a second type check.

use super::*;
use oxc_ast_visit::{Visit, walk};
use oxc_syntax::operator::{AssignmentOperator, BinaryOperator, UnaryOperator};
use typeudon_frontend_registration::check::SourceSpan;
use typeudon_frontend_registration::site::InstancePosition;
use typeudon_frontend_registration::site::Site;
use typeudon_hir::{ArrayElementKind, PayloadKind, ScalarKind, ValueType};

struct SuppliedMember {
    span: Span,
    offset: InstancePosition,
    target: ObjectFieldTarget,
    value: ValueType,
}

impl SuppliedMember {
    fn publish_target(&self, checked: &mut CheckedSource) {
        if self.value == ValueType::plain(ScalarKind::Number)
            && let Some(span) =
                typeudon_frontend_registration::site::InstanceSpan::from_oxc(self.span)
            && checked.pending_number_text_operands.remove(&span)
        {
            checked.number_text_operands.insert(span);
        }
        checked
            .object_facts
            .object_field_references
            .entry(self.offset)
            .or_insert(self.target);
    }
}

/// A checked expression type reader over the already rewritten tree and the facts of the
/// original check.
struct TypeReader<'k, 'a, 's, 'c, 'r> {
    keys: &'k LiteralKeys<'a, 's, 'c>,
    replacements: &'r HashMap<Span, ValueType>,
    member_reads: Option<&'r HashSet<Span>>,
    inferred: Vec<SuppliedMember>,
}

fn plain_scalar(value: ValueType) -> Option<ScalarKind> {
    if value.null || value.undefined {
        return None;
    }
    match value.payload {
        Some(PayloadKind::Scalar(kind)) => Some(kind),
        _ => None,
    }
}

fn numeric_kind(kind: ScalarKind) -> bool {
    matches!(
        kind,
        ScalarKind::Number
            | ScalarKind::Single
            | ScalarKind::UdonByte
            | ScalarKind::UdonInt
            | ScalarKind::UdonLong
            | ScalarKind::UdonUInt
            | ScalarKind::UdonULong
    )
}

impl<'a> TypeReader<'_, 'a, '_, '_, '_> {
    fn supplied_member(
        &self,
        member: &StaticMemberExpression<'a>,
        reads: &HashSet<Span>,
    ) -> Option<SuppliedMember> {
        if !reads.contains(&member.span) || self.keys.callees.contains(&member.span) {
            return None;
        }
        let receiver = *self
            .replacements
            .get(&member.object.without_parentheses().span())?;
        if receiver.nullable() && !member.optional {
            return None;
        }
        let (target, mut value) = self
            .keys
            .checked
            .object_facts
            .complete_data_member(receiver, member.property.name.as_str())?;
        value.undefined |= member.optional && receiver.nullable();
        Some(SuppliedMember {
            span: member.span,
            offset: InstancePosition::from_oxc(member.property.span.start),
            target,
            value,
        })
    }

    // An assignment or a type claim introduces its own expected domain. The
    // surrounding expression cannot authenticate the value crossing it.
    fn constrained(&mut self, expression: &Expression<'a>) -> Option<ValueType> {
        let reads = self.member_reads.take();
        let result = self.type_of(expression);
        self.member_reads = reads;
        result
    }

    fn checked_type(&self, expression: &Expression<'a>) -> Option<ValueType> {
        self.keys
            .checked
            .literal_keys
            .callback_expression_types
            .get(&Site::of_oxc_expr(expression))
            .copied()
    }

    fn type_of(&mut self, expression: &Expression<'a>) -> Option<ValueType> {
        if let Some(ty) = self.replacements.get(&expression.span()) {
            return Some(*ty);
        }
        let Some(checked) = self.checked_type(expression) else {
            return self.infer(expression);
        };
        // A checked operator result can hide an any-typed operand. Keep the
        // original result, but commit projections only if the same operator
        // rules accept their actual types and reproduce a compatible result.
        if self.member_reads.is_some()
            && matches!(
                expression,
                Expression::BinaryExpression(_)
                    | Expression::UnaryExpression(_)
                    | Expression::ParenthesizedExpression(_)
            )
        {
            let before = self.inferred.len();
            if !self.infer(expression).is_some_and(|ty| checked.accepts(ty)) {
                self.inferred.truncate(before);
            }
        }
        Some(checked)
    }

    fn infer(&mut self, expression: &Expression<'a>) -> Option<ValueType> {
        let number = ValueType::plain(ScalarKind::Number);
        let string = ValueType::plain(ScalarKind::String);
        let boolean = ValueType::plain(ScalarKind::Boolean);
        let bigint = ValueType::plain(ScalarKind::BigInt);
        match expression {
            Expression::ParenthesizedExpression(parenthesized) => {
                self.type_of(&parenthesized.expression)
            }
            Expression::TSAsExpression(assertion) => self.constrained(&assertion.expression),
            Expression::TSTypeAssertion(assertion) => self.constrained(&assertion.expression),
            Expression::TSNonNullExpression(assertion) => self.constrained(&assertion.expression),
            Expression::TSSatisfiesExpression(assertion) => self.constrained(&assertion.expression),
            Expression::NumericLiteral(_) => Some(number),
            Expression::BigIntLiteral(_) => Some(bigint),
            Expression::StringLiteral(_) | Expression::TemplateLiteral(_) => Some(string),
            Expression::BooleanLiteral(_) => Some(boolean),
            Expression::NullLiteral(_) => Some(ValueType::NULL),
            Expression::Identifier(identifier) => {
                if let Some(binding) = self
                    .keys
                    .reference_bindings
                    .get(&Site::of_oxc_ident(identifier))
                {
                    return self.keys.checked.locals.local_types.get(binding).copied();
                }
                let symbol = identifier
                    .reference_id
                    .get()
                    .and_then(|reference| self.keys.scoping.get_reference(reference).symbol_id())?;
                self.keys.local_types.get(&symbol).copied()
            }
            Expression::UnaryExpression(unary) => match unary.operator {
                UnaryOperator::LogicalNot | UnaryOperator::Delete => Some(boolean),
                UnaryOperator::Void => Some(ValueType::UNDEFINED),
                UnaryOperator::Typeof => Some(string),
                UnaryOperator::UnaryNegation
                | UnaryOperator::UnaryPlus
                | UnaryOperator::BitwiseNot => {
                    let operand = plain_scalar(self.type_of(&unary.argument)?)?;
                    if operand == ScalarKind::BigInt {
                        (unary.operator != UnaryOperator::UnaryPlus).then_some(bigint)
                    } else if numeric_kind(operand) {
                        Some(number)
                    } else {
                        None
                    }
                }
            },
            Expression::LogicalExpression(logical) => self
                .type_of(&logical.left)?
                .join(self.type_of(&logical.right)?)
                .ok(),
            Expression::BinaryExpression(binary) => {
                if matches!(
                    binary.operator,
                    BinaryOperator::Equality
                        | BinaryOperator::Inequality
                        | BinaryOperator::StrictEquality
                        | BinaryOperator::StrictInequality
                        | BinaryOperator::LessThan
                        | BinaryOperator::LessEqualThan
                        | BinaryOperator::GreaterThan
                        | BinaryOperator::GreaterEqualThan
                        | BinaryOperator::In
                        | BinaryOperator::Instanceof
                ) {
                    return Some(boolean);
                }
                let left = plain_scalar(self.type_of(&binary.left)?)?;
                let right = plain_scalar(self.type_of(&binary.right)?)?;
                match binary.operator {
                    BinaryOperator::Addition => {
                        if left == ScalarKind::String || right == ScalarKind::String {
                            let other = if left == ScalarKind::String {
                                right
                            } else {
                                left
                            };
                            if other == ScalarKind::String
                                || numeric_kind(other)
                                || other == ScalarKind::Boolean
                            {
                                Some(string)
                            } else {
                                None
                            }
                        } else if left == ScalarKind::BigInt && right == ScalarKind::BigInt {
                            Some(bigint)
                        } else if numeric_kind(left) && numeric_kind(right) {
                            Some(number)
                        } else {
                            None
                        }
                    }
                    BinaryOperator::Subtraction
                    | BinaryOperator::Multiplication
                    | BinaryOperator::Division
                    | BinaryOperator::Remainder
                    | BinaryOperator::Exponential
                    | BinaryOperator::BitwiseAnd
                    | BinaryOperator::BitwiseOR
                    | BinaryOperator::BitwiseXOR
                    | BinaryOperator::ShiftLeft
                    | BinaryOperator::ShiftRight => {
                        if left == ScalarKind::BigInt && right == ScalarKind::BigInt {
                            Some(bigint)
                        } else if numeric_kind(left) && numeric_kind(right) {
                            Some(number)
                        } else {
                            None
                        }
                    }
                    BinaryOperator::ShiftRightZeroFill => {
                        (numeric_kind(left) && numeric_kind(right)).then_some(number)
                    }
                    _ => None,
                }
            }
            Expression::ConditionalExpression(conditional) => self
                .type_of(&conditional.consequent)?
                .join(self.type_of(&conditional.alternate)?)
                .ok(),
            Expression::AssignmentExpression(assignment) => self.constrained(&assignment.right),
            Expression::SequenceExpression(sequence) => sequence
                .expressions
                .last()
                .and_then(|expression| self.type_of(expression)),
            Expression::StaticMemberExpression(member) => {
                if let Some(reads) = self.member_reads
                    && let Some(field) = self.supplied_member(member, reads)
                {
                    let value = field.value;
                    self.inferred.push(field);
                    return Some(value);
                }
                let object = self.type_of(&member.object)?;
                let property = member.property.name;
                if property == Ident::from("length")
                    && !object.null
                    && !object.undefined
                    && matches!(
                        object.payload,
                        Some(
                            PayloadKind::Array(_)
                                | PayloadKind::TypedArray(_)
                                | PayloadKind::Scalar(ScalarKind::String)
                        )
                    )
                {
                    return Some(number);
                }
                None
            }
            Expression::ComputedMemberExpression(member) => {
                let object = self.type_of(&member.object)?;
                let PayloadKind::Array(kind) = object.payload? else {
                    return None;
                };
                if matches!(&member.expression, Expression::NumericLiteral(_)) {
                    Some(kind.value_type())
                } else {
                    None
                }
            }
            Expression::CallExpression(call) => {
                if let Expression::StaticMemberExpression(member) = &call.callee
                    && let Some(fact) = self
                        .keys
                        .checked
                        .host_calls
                        .array_callback_calls
                        .get(&Site::of_oxc(member))
                    && let Some(result) = fact.result
                {
                    return Some(result);
                }
                None
            }
            _ => None,
        }
    }
}

/// Whether an expression contains a node whose span was replaced by the own-binding rewrite.
fn contains_replacement(
    expression: &Expression<'_>,
    replacements: &HashMap<Span, ValueType>,
) -> bool {
    struct Find<'r> {
        replacements: &'r HashMap<Span, ValueType>,
        found: bool,
    }
    impl Visit<'_> for Find<'_> {
        fn visit_expression(&mut self, expression: &Expression<'_>) {
            if self.found {
                return;
            }
            if self.replacements.contains_key(&expression.span()) {
                self.found = true;
                return;
            }
            walk::walk_expression(self, expression);
        }
    }
    if replacements.is_empty() {
        return false;
    }
    let mut find = Find {
        replacements,
        found: false,
    };
    find.visit_expression(expression);
    find.found
}

/// The array element kind for a callback return value, matching the checked array rules used by
/// the ordinary `map` result.
pub(super) fn array_kind_from_value_type(ty: ValueType) -> Option<ArrayElementKind> {
    if ty.is_opaque() || ty.payload.is_none() {
        return None;
    }
    Some(match ty.payload? {
        PayloadKind::Scalar(kind) => {
            if ty.null && ty.undefined {
                ArrayElementKind::NullableScalar(kind)
            } else if ty.null {
                ArrayElementKind::NullHoles(kind)
            } else {
                ArrayElementKind::Scalar(kind)
            }
        }
        PayloadKind::Mixed(kinds) => {
            if ty.null {
                ArrayElementKind::NullableMixed(kinds)
            } else {
                ArrayElementKind::Mixed(kinds)
            }
        }
        PayloadKind::Object(shape) => {
            ArrayElementKind::record_value_kind(shape, ty.null, ty.undefined)
        }
        PayloadKind::View(view) => {
            if ty.null {
                ArrayElementKind::NullableView(view)
            } else {
                ArrayElementKind::View(view)
            }
        }
        PayloadKind::Native(crate::hir::NativeKind::External(class)) => {
            if ty.null {
                ArrayElementKind::NullableExternal(class)
            } else {
                ArrayElementKind::External(class)
            }
        }
        PayloadKind::Native(kind) => ArrayElementKind::Vector(kind),
        PayloadKind::TypedArray(kind) => ArrayElementKind::TypedArray(kind),
        PayloadKind::List(kind) => ArrayElementKind::list_value_kind(kind, ty.null, ty.undefined),
        PayloadKind::NativeArray(kind) => ArrayElementKind::List(kind),
        PayloadKind::Array(inner) => {
            let array = inner.nested(1)?;
            if ty.null {
                array.with_nullable_outer()?
            } else {
                array
            }
        }
        _ => return None,
    })
}

struct BodyRepair<'k, 'a, 's, 'c, 'r> {
    keys: &'k mut LiteralKeys<'a, 's, 'c>,
    replacements: &'r HashMap<Span, ValueType>,
    returns: Vec<Option<ValueType>>,
    infer_result: bool,
    member_reads: &'r HashSet<Span>,
}

impl<'a> BodyRepair<'_, 'a, '_, '_, '_> {
    fn record_operand(&mut self, span: Span, ty: Option<ValueType>) {
        let Some(ty) = ty else { return };
        if ty == ValueType::UNKNOWN || span == SPAN {
            return;
        }
        self.keys.checked.operand_types.insert(
            SourceSpan {
                start: span.start,
                end: span.end,
            },
            ty,
        );
    }

    // An own-binding substitution may supply the receiver type that the
    // original checker could not register for an any-typed optional member.
    // Publish it through the same optional-receiver fact used by the general
    // chain lowering, preserving the supplied value's null/undefined flags.
    fn record_optional_receiver(&mut self, optional: bool, span: Span, receiver: &Expression<'a>) {
        if !optional || span == SPAN || !contains_replacement(receiver, self.replacements) {
            return;
        }
        if let Some(ty) = self.reader().type_of(receiver)
            && ty != ValueType::UNKNOWN
        {
            self.keys
                .checked
                .erased
                .optional_receivers
                .entry(SourceSpan {
                    start: span.start,
                    end: span.end,
                })
                .or_insert(ty);
        }
    }

    // The source checker typed the raw member as any, so an assertion
    // previously said nothing about its actual value. Admit a projected field
    // only when the checked assertion target accepts the authentic data
    // domain, including undefined from the optional receiver. Other uses still
    // require the general post-check expression/type-flow proof.
    fn record_asserted_member(&mut self, span: Span, operand: &Expression<'a>) {
        let site = Site::of_oxc_span(span);
        let facts = &self.keys.checked.literal_keys;
        if !facts.callback_ordinary_assertions.contains(&site) {
            return;
        }
        let Some(&asserted) = facts.callback_expression_types.get(&site) else {
            return;
        };
        let member = match operand.without_parentheses() {
            Expression::StaticMemberExpression(member) => member,
            Expression::ChainExpression(chain) => {
                let ChainElement::StaticMemberExpression(member) = &chain.expression else {
                    return;
                };
                member
            }
            _ => return,
        };
        let Some(field) = self.reader().supplied_member(member, self.member_reads) else {
            return;
        };
        if asserted.accepts(field.value) {
            field.publish_target(self.keys.checked);
        }
    }

    fn reader(&self) -> TypeReader<'_, 'a, '_, '_, '_> {
        TypeReader {
            keys: self.keys,
            replacements: self.replacements,
            member_reads: None,
            inferred: Vec::new(),
        }
    }
}

impl<'a> Visit<'a> for BodyRepair<'_, 'a, '_, '_, '_> {
    fn visit_variable_declarator(&mut self, declarator: &VariableDeclarator<'a>) {
        let BindingPattern::BindingIdentifier(id) = &declarator.id else {
            return;
        };
        if id.span == SPAN {
            return;
        }
        let site = Site::of_oxc_binding(id);
        let deferred = self
            .keys
            .checked
            .literal_keys
            .deferred_local_types
            .contains(&site);
        let affected = deferred
            || declarator
                .init
                .as_ref()
                .is_some_and(|init| contains_replacement(init, self.replacements));
        if affected && let Some(init) = &declarator.init {
            let ty = self.reader().type_of(init);
            if let Some(ty) = ty
                && ty != ValueType::UNKNOWN
            {
                self.keys.checked.locals.local_types.insert(site, ty);
                if let Some(symbol) = id.symbol_id.get() {
                    self.keys.local_types.insert(symbol, ty);
                }
                self.keys
                    .checked
                    .literal_keys
                    .deferred_local_types
                    .remove(&site);
            }
        }
        walk::walk_variable_declarator(self, declarator);
    }

    fn visit_binary_expression(&mut self, binary: &BinaryExpression<'a>) {
        if binary.operator == BinaryOperator::Addition
            && (contains_replacement(&binary.left, self.replacements)
                || contains_replacement(&binary.right, self.replacements))
        {
            let (left, right) = {
                let mut reader = self.reader();
                (reader.type_of(&binary.left), reader.type_of(&binary.right))
            };
            self.record_operand(binary.left.span(), left);
            self.record_operand(binary.right.span(), right);
        }
        walk::walk_binary_expression(self, binary);
    }

    fn visit_assignment_expression(&mut self, assignment: &AssignmentExpression<'a>) {
        if contains_replacement(&assignment.right, self.replacements) {
            let ty = self.reader().type_of(&assignment.right);
            if assignment.operator == AssignmentOperator::Assign
                && let Some(target) = assignment.left.as_simple_assignment_target()
                && let SimpleAssignmentTarget::AssignmentTargetIdentifier(identifier) = target
            {
                let target_ty = identifier
                    .reference_id
                    .get()
                    .and_then(|reference| self.keys.scoping.get_reference(reference).symbol_id())
                    .and_then(|symbol| self.keys.local_types.get(&symbol).copied());
                self.record_operand(identifier.span, target_ty);
                let _ = ty;
            }
        }
        walk::walk_assignment_expression(self, assignment);
    }

    fn visit_return_statement(&mut self, statement: &ReturnStatement<'a>) {
        let mut reader = self.reader();
        let ty = statement.argument.as_ref().and_then(|argument| {
            if self.infer_result || reader.checked_type(argument).is_some() {
                reader.member_reads = Some(self.member_reads);
            }
            reader.type_of(argument)
        });
        // Publish only projections consumed by a successful inference. A
        // speculative operand read must never authorize an unrelated use.
        if ty.is_some() {
            for field in reader.inferred {
                field.publish_target(self.keys.checked);
                self.keys
                    .checked
                    .literal_keys
                    .callback_expression_types
                    .insert(Site::of_oxc_span(field.span), field.value);
            }
        }
        self.returns.push(ty);
        walk::walk_return_statement(self, statement);
    }

    fn visit_ts_as_expression(&mut self, assertion: &TSAsExpression<'a>) {
        self.record_asserted_member(assertion.span, &assertion.expression);
        walk::walk_ts_as_expression(self, assertion);
    }

    fn visit_ts_type_assertion(&mut self, assertion: &TSTypeAssertion<'a>) {
        self.record_asserted_member(assertion.span, &assertion.expression);
        walk::walk_ts_type_assertion(self, assertion);
    }

    fn visit_static_member_expression(&mut self, member: &StaticMemberExpression<'a>) {
        self.record_optional_receiver(member.optional, member.span, &member.object);
        if member.property.name == Ident::from("length")
            && contains_replacement(&member.object, self.replacements)
        {
            let ty = self.reader().type_of(&member.object);
            if let Some(ty) = ty {
                self.keys.record_length_member(member, ty);
            }
        }
        walk::walk_static_member_expression(self, member);
    }

    fn visit_computed_member_expression(&mut self, member: &ComputedMemberExpression<'a>) {
        self.record_optional_receiver(member.optional, member.span, &member.object);
        walk::walk_computed_member_expression(self, member);
    }

    fn visit_function(&mut self, _: &Function<'a>, _: ScopeFlags) {}

    fn visit_arrow_function_expression(&mut self, _: &ArrowFunctionExpression<'a>) {}

    fn visit_class(&mut self, _: &Class<'a>) {}
}

impl<'a> LiteralKeys<'a, '_, '_> {
    fn record_length_member(&mut self, member: &StaticMemberExpression<'a>, receiver: ValueType) {
        let site = Site::of_oxc(member);
        match receiver.payload {
            Some(
                PayloadKind::Array(_)
                | PayloadKind::TypedArray(_)
                | PayloadKind::List(_)
                | PayloadKind::NativeArray(_),
            ) => {
                self.checked.arrays.array_lengths.insert(site);
            }
            Some(PayloadKind::Scalar(ScalarKind::String)) => {
                self.checked
                    .host_calls
                    .string_members
                    .insert(site, crate::hir::StringMember::Length);
            }
            _ => {}
        }
    }

    /// Update the facts of a rewritten callback body and return its inferred return type.
    pub(super) fn repair_callback_body(
        &mut self,
        body: &FunctionBody<'a>,
        replacements: &HashMap<Span, ValueType>,
        member_reads: &HashSet<Span>,
        infer_result: bool,
    ) -> Option<ValueType> {
        let mut repair = BodyRepair {
            keys: self,
            replacements,
            member_reads,
            returns: Vec::new(),
            infer_result,
        };
        repair.visit_function_body(body);
        let returns = repair.returns;
        if returns.is_empty() {
            return Some(ValueType::UNDEFINED);
        }
        let mut result: Option<ValueType> = None;
        for ty in returns {
            let ty = ty?;
            result = Some(match result {
                Some(result) => result.join(ty).ok()?,
                None => ty,
            });
        }
        result
    }

    /// Fill the pending callback result fact of an array call after its callback was rewritten.
    pub(super) fn finish_pending_callback_result(
        &mut self,
        member: &StaticMemberExpression<'a>,
        method: ArrayCallbackMethod,
        return_type: Option<ValueType>,
    ) {
        let site = Site::of_oxc(member);
        if !self
            .checked
            .literal_keys
            .pending_callback_results
            .contains(&site)
        {
            return;
        }
        let Some(return_type) = return_type else {
            return;
        };
        let result = match method {
            ArrayCallbackMethod::Map => {
                array_kind_from_value_type(return_type).map(ValueType::array)
            }
            ArrayCallbackMethod::Reduce | ArrayCallbackMethod::ReduceRight => {
                match return_type.payload {
                    Some(PayloadKind::Scalar(_) | PayloadKind::Array(_)) => Some(return_type),
                    _ => None,
                }
            }
            _ => None,
        };
        let Some(result) = result else {
            return;
        };
        if let Some(fact) = self.checked.host_calls.array_callback_calls.get_mut(&site) {
            fact.result = Some(result);
            self.checked
                .literal_keys
                .pending_callback_results
                .remove(&site);
        }
    }

    /// Resolve deferred local types and pending array `join` facts after all callback rewrites.
    pub(super) fn finish_program_facts(&mut self, program: &Program<'a>) {
        struct Finish<'k, 'a, 's, 'c> {
            keys: &'k mut LiteralKeys<'a, 's, 'c>,
            empty: HashMap<Span, ValueType>,
        }
        impl<'a> Finish<'_, 'a, '_, '_> {
            fn reader(&self) -> TypeReader<'_, 'a, '_, '_, '_> {
                TypeReader {
                    keys: self.keys,
                    replacements: &self.empty,
                    member_reads: None,
                    inferred: Vec::new(),
                }
            }
        }
        impl<'a> Visit<'a> for Finish<'_, 'a, '_, '_> {
            fn visit_variable_declarator(&mut self, declarator: &VariableDeclarator<'a>) {
                let BindingPattern::BindingIdentifier(id) = &declarator.id else {
                    return;
                };
                let site = Site::of_oxc_binding(id);
                if self
                    .keys
                    .checked
                    .literal_keys
                    .deferred_local_types
                    .contains(&site)
                    && let Some(init) = &declarator.init
                {
                    let ty = self.reader().type_of(init);
                    if let Some(ty) = ty
                        && ty != ValueType::UNKNOWN
                    {
                        self.keys.checked.locals.local_types.insert(site, ty);
                        if let Some(symbol) = id.symbol_id.get() {
                            self.keys.local_types.insert(symbol, ty);
                        }
                        self.keys
                            .checked
                            .literal_keys
                            .deferred_local_types
                            .remove(&site);
                    }
                }
                walk::walk_variable_declarator(self, declarator);
            }

            fn visit_static_member_expression(&mut self, member: &StaticMemberExpression<'a>) {
                if member.property.name == Ident::from("length") {
                    let ty = self.reader().type_of(&member.object);
                    if let Some(ty) = ty {
                        self.keys.record_length_member(member, ty);
                    }
                }
                walk::walk_static_member_expression(self, member);
            }

            fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
                if let Expression::StaticMemberExpression(member) = &call.callee {
                    let site = Site::of_oxc(member);
                    if self
                        .keys
                        .checked
                        .literal_keys
                        .pending_array_join_calls
                        .contains(&site)
                    {
                        let ty = self.reader().type_of(&member.object);
                        if let Some(ty) = ty
                            && let Some(PayloadKind::Array(kind)) = ty.payload
                        {
                            let element = ValueType {
                                null: kind.null_holes() || kind.null_payload(),
                                ..kind.value_type()
                            };
                            self.keys.checked.host_calls.array_callback_calls.insert(
                                site,
                                crate::check::ArrayCallback {
                                    method: ArrayCallbackMethod::Join,
                                    array: ty,
                                    element,
                                    result: None,
                                    require_dense: false,
                                    excludes_undefined: false,
                                    result_excludes_undefined: false,
                                    result_admits_undefined: false,
                                },
                            );
                            self.keys.checked.host_calls.array_join_calls.insert(site);
                            self.keys
                                .checked
                                .literal_keys
                                .pending_array_join_calls
                                .remove(&site);
                        }
                    }
                }
                walk::walk_call_expression(self, call);
            }
        }
        let mut finish = Finish {
            keys: self,
            empty: HashMap::new(),
        };
        finish.visit_program(program);
    }
}
