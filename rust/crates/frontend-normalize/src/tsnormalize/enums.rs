use super::number_long::constant_number;
use crate::check::CheckedSource;
use crate::check::SourceOffset;
use anyhow::Result;
use oxc_allocator::CloneIn;
use oxc_allocator::{Allocator, GetAllocator, Vec};
use oxc_ast::{ast::*, builder::AstBuilder};
use oxc_ast_visit::{VisitMut, walk_mut};
use oxc_semantic::{ScopeId, Scoping};
use oxc_span::GetSpan;
use oxc_syntax::{
    number::NumberBase,
    operator::{BinaryOperator, UnaryOperator},
    reference::ReferenceId,
    symbol::SymbolId,
};
use typeudon_hir::{HashMap, HashSet};
use typeudon_semantics::constant::{Constant, evaluate_source};

/// A member the pass has seen: its name, its value, the offset of the declaration that gave it and
/// the function nesting of that declaration.
type Member = (String, Value, u32, usize);

/// The constant a member stands for. Why no mixed enums: TypeScript gives a numeric member a
/// reverse entry and a text member none, so one enum of both has two object shapes, and the
/// compiler supports neither shape for the other's members.
#[derive(Clone, PartialEq)]
enum Value {
    Number(f64),
    Text(String),
}

impl Value {
    fn number(&self) -> Option<f64> {
        match self {
            Value::Number(value) => Some(*value),
            Value::Text(_) => None,
        }
    }
}

/// The canonical checked value of a static enum member. Only receiver/member pairs authenticated
/// by source or trusted host registration appear in these facts.
fn checked_member(checked: &CheckedSource, member: &StaticMemberExpression<'_>) -> Option<Value> {
    let site = typeudon_frontend_registration::site::Site::of_oxc(member);
    checked
        .erased
        .enum_values
        .get(&site)
        .map(|value| Value::Number(*value))
        .or_else(|| {
            checked
                .erased
                .enum_strings
                .get(&site)
                .map(|text| Value::Text(text.clone()))
        })
}

/// Authenticate the exact local source enum reference against its actual semantic declaration.
/// Initialization is proved separately for the use's execution.
fn local_identity(
    checked: &CheckedSource,
    scoping: &Scoping,
    object: &Expression<'_>,
) -> Option<(SourceOffset, ReferenceId, SymbolId)> {
    let Expression::Identifier(receiver) = object.get_inner_expression() else {
        return None;
    };
    local_identifier_identity(checked, scoping, receiver)
}

/// The same original nominal declaration identity for value and type references.
pub(super) fn local_identifier_identity(
    checked: &CheckedSource,
    scoping: &Scoping,
    receiver: &IdentifierReference<'_>,
) -> Option<(SourceOffset, ReferenceId, SymbolId)> {
    use typeudon_frontend_registration::site::Site;
    let reference = receiver.reference_id.get()?;
    let symbol = scoping.get_reference(reference).symbol_id()?;
    if scoping.symbol_scope_id(symbol) == scoping.root_scope_id() {
        return None;
    }
    let receiver_site = Site::of_oxc_ident(receiver);
    let identity = checked.references.enum_identities.get(&receiver_site)?;
    if checked
        .erased
        .enum_declarations
        .get(&Site::of_oxc_ident_span(scoping.symbol_span(symbol)))
        != Some(identity)
    {
        return None;
    }
    Some((*identity, reference, symbol))
}

/// A module or potentially early reference is not a plain initialized capture.
fn initialized_identity(
    checked: &CheckedSource,
    scoping: &Scoping,
    object: &Expression<'_>,
) -> Option<(SourceOffset, ReferenceId, SymbolId)> {
    let result = local_identity(checked, scoping, object)?;
    let Expression::Identifier(receiver) = object.get_inner_expression() else {
        return None;
    };
    let site = typeudon_frontend_registration::site::Site::of_oxc_ident(receiver);
    (checked
        .references
        .initialized_local_enum_references
        .get(&site)
        == Some(&result.0)
        && !checked.references.early_enum_reads.contains(&site))
    .then_some(result)
}

/// A static enum member read that can be materialized before its actual lexical body moves.
/// The lifetime is that of the current semantic census: both member site and reference must
/// still match when consumed, and the planner uses the very same reference ID.
pub(super) struct ErasedEnumRead {
    reference: ReferenceId,
    symbol: SymbolId,
    site: typeudon_frontend_registration::site::Site<
        typeudon_frontend_registration::site::MemberName,
    >,
    span: Span,
    value: Option<Value>,
}

impl ErasedEnumRead {
    pub(super) fn reference(&self) -> ReferenceId {
        self.reference
    }

    pub(super) fn span(&self) -> Span {
        self.span
    }

    pub(super) fn receiver_reference(member: &StaticMemberExpression<'_>) -> Option<ReferenceId> {
        let Expression::Identifier(receiver) = member.object.get_inner_expression() else {
            return None;
        };
        receiver.reference_id.get()
    }

    fn authenticates(&self, scoping: &Scoping, member: &StaticMemberExpression<'_>) -> bool {
        Self::receiver_reference(member).is_some_and(|reference| {
            reference == self.reference
                && scoping.get_reference(reference).symbol_id() == Some(self.symbol)
                && typeudon_frontend_registration::site::Site::of_oxc(member) == self.site
                && member.span == self.span
        })
    }

    pub(super) fn materialize<'a>(
        &self,
        allocator: &'a Allocator,
        scoping: &Scoping,
        member: &StaticMemberExpression<'a>,
    ) -> Option<Expression<'a>> {
        self.authenticates(scoping, member)
            .then(|| render_observation(allocator, member.span, self.value.as_ref()))
    }
}

pub(super) fn erased_static_read(
    checked: &CheckedSource,
    scoping: &Scoping,
    member: &StaticMemberExpression<'_>,
) -> Option<ErasedEnumRead> {
    let (_, reference, symbol) = initialized_identity(checked, scoping, &member.object)?;
    Some(ErasedEnumRead {
        reference,
        symbol,
        site: typeudon_frontend_registration::site::Site::of_oxc(member),
        span: member.span,
        value: Some(checked_member(checked, member)?),
    })
}

/// A representable observation of the checked inventory at a proved declaration prefix.
pub(super) struct ObservedValue(Option<Value>);

fn render_observation<'a>(
    allocator: &'a Allocator,
    span: Span,
    value: Option<&Value>,
) -> Expression<'a> {
    match value {
        Some(value) => enum_constant(allocator, span, value),
        None => unmatched(allocator, span),
    }
}

impl ObservedValue {
    pub(super) fn ty(&self) -> typeudon_hir::ValueType {
        use typeudon_hir::{ScalarKind, ValueType};
        match self.0 {
            Some(Value::Number(_)) => ValueType::plain(ScalarKind::Number),
            Some(Value::Text(_)) => ValueType::plain(ScalarKind::String),
            None => ValueType::UNDEFINED,
        }
    }

    /// The exact primitive domain of a present enum value. The checker primitive keyword
    /// authority owns its source spelling; absence carries no primitive.
    pub(super) fn primitive(
        &self,
    ) -> Option<typeudon_frontend_registration::check::primitive_aliases::Primitive> {
        use typeudon_frontend_registration::check::primitive_aliases::Primitive;
        match self.0 {
            Some(Value::Number(_)) => Some(Primitive::Number),
            Some(Value::Text(_)) => Some(Primitive::String),
            None => None,
        }
    }

    pub(super) fn expression<'a>(&self, allocator: &'a Allocator, span: Span) -> Expression<'a> {
        render_observation(allocator, span, self.0.as_ref())
    }
}

/// A computed read is a candidate until the validated inventory proves a numeric enum.
enum ReverseKey {
    Closed(f64),
    Binding {
        reference: ReferenceId,
        symbol: SymbolId,
        literal: Option<f64>,
    },
}

pub(super) struct ReverseRead {
    identity: SourceOffset,
    reference: ReferenceId,
    symbol: SymbolId,
    span: Span,
    key_span: Span,
    key: ReverseKey,
    execution: ScopeId,
}

impl ReverseRead {
    pub(super) fn reference(&self) -> ReferenceId {
        self.reference
    }

    pub(super) fn new<'a>(
        checked: &CheckedSource,
        scoping: &Scoping,
        execution: ScopeId,
        member: &ComputedMemberExpression<'a>,
    ) -> Option<Self> {
        let (identity, reference, symbol) = initialized_numeric_identity(checked, scoping, member)?;
        let index = member.expression.get_inner_expression();
        let key = if let Some(value) = constant_number(index) {
            ReverseKey::Closed(value)
        } else if let Expression::Identifier(index) = index {
            let reference = index.reference_id.get()?;
            let symbol = scoping.get_reference(reference).symbol_id()?;
            ReverseKey::Binding {
                reference,
                symbol,
                literal: None,
            }
        } else {
            return None;
        };
        Some(Self {
            identity,
            reference,
            symbol,
            span: member.span,
            key_span: index.span(),
            key,
            execution,
        })
    }

    fn erased_key(&self) -> Option<(ReferenceId, SymbolId, ScopeId)> {
        match self.key {
            ReverseKey::Binding {
                reference,
                symbol,
                literal: Some(_),
            } => Some((reference, symbol, self.execution)),
            _ => None,
        }
    }

    pub(super) fn validate(
        mut self,
        inventory: &EnumInventory,
        literals: &super::literal_substitution::CapturedLiterals<'_>,
        scoping: &Scoping,
    ) -> Option<DirectRead> {
        let visible = inventory.numeric_visible(self.identity)?;
        if let ReverseKey::Binding {
            reference,
            symbol,
            literal,
        } = &mut self.key
            && !scoping.symbol_is_mutated(*symbol)
        {
            *literal = literals
                .value(*reference, scoping, self.execution)
                .and_then(constant_number);
        }
        Some(DirectRead::Reverse(ReverseReceipt {
            read: self,
            visible,
        }))
    }

    fn materialize<'a>(
        &self,
        member: &ComputedMemberExpression<'a>,
        visible: &[(String, Value)],
        ctx: &mut oxc_traverse::TraverseCtx<'a, ()>,
    ) -> Option<Expression<'a>> {
        let Expression::Identifier(receiver) = member.object.get_inner_expression() else {
            return None;
        };
        let reference = receiver.reference_id.get()?;
        if reference != self.reference
            || ctx.scoping().get_reference(reference).symbol_id() != Some(self.symbol)
            || member.span != self.span
        {
            return None;
        }
        let index = member.expression.get_inner_expression();
        if index.span() != self.key_span {
            return None;
        }
        let literal = match self.key {
            ReverseKey::Closed(value)
                if constant_number(index)
                    .is_some_and(|actual| actual.to_bits() == value.to_bits()) =>
            {
                None
            }
            ReverseKey::Binding {
                reference,
                symbol,
                literal,
            } => {
                let Expression::Identifier(identifier) = index else {
                    return None;
                };
                if identifier.reference_id.get() != Some(reference)
                    || ctx.scoping().get_reference(reference).symbol_id() != Some(symbol)
                {
                    return None;
                }
                literal.map(|value| {
                    enum_constant(ctx.allocator(), index.span(), &Value::Number(value))
                })
            }
            _ => return None,
        };
        let index = literal.as_ref().unwrap_or(index);
        bound_numeric_lookup(ctx.allocator(), member.span, index, visible, true, ctx)
    }
}

/// The exact occurrence required by a direct lift, regardless of member lookup form.
/// Static/deferred observation receipts retain their own canonical value authority.
pub(super) struct ReverseReceipt {
    read: ReverseRead,
    visible: std::vec::Vec<(String, Value)>,
}

pub(super) enum DirectRead {
    Static(ErasedEnumRead),
    Reverse(ReverseReceipt),
}

impl DirectRead {
    pub(super) fn span(&self) -> Span {
        match self {
            Self::Static(proof) => proof.span(),
            Self::Reverse(proof) => proof.read.span,
        }
    }
    pub(super) fn erased_key(&self) -> Option<(ReferenceId, SymbolId, ScopeId)> {
        match self {
            Self::Reverse(proof) => proof.read.erased_key(),
            _ => None,
        }
    }
    pub(super) fn needs_projection(&self) -> bool {
        matches!(self, Self::Reverse(_))
    }
    pub(super) fn receiver_reference(expression: &Expression<'_>) -> Option<ReferenceId> {
        let receiver = match expression {
            Expression::StaticMemberExpression(member) => &member.object,
            Expression::ComputedMemberExpression(member) => &member.object,
            _ => return None,
        };
        let Expression::Identifier(receiver) = receiver.get_inner_expression() else {
            return None;
        };
        receiver.reference_id.get()
    }
    pub(super) fn materialize<'a>(
        &self,
        expression: &Expression<'a>,
        ctx: &mut oxc_traverse::TraverseCtx<'a, ()>,
    ) -> Option<Expression<'a>> {
        match (self, expression) {
            (Self::Static(proof), Expression::StaticMemberExpression(member)) => {
                proof.materialize(ctx.allocator(), ctx.scoping(), member)
            }
            (Self::Reverse(proof), Expression::ComputedMemberExpression(member)) => {
                proof.read.materialize(member, &proof.visible, ctx)
            }
            _ => None,
        }
    }
}

pub(super) struct DeferredEnumRead {
    proof: ErasedEnumRead,
    identity: SourceOffset,
    name: String,
}

impl DeferredEnumRead {
    pub(super) fn reference(&self) -> ReferenceId {
        self.proof.reference
    }
    pub(super) fn symbol(&self) -> SymbolId {
        self.proof.symbol
    }
    pub(super) fn member(&self) -> &str {
        &self.name
    }
    pub(super) fn span(&self) -> Span {
        self.proof.span
    }
    pub(super) fn authenticates(
        &self,
        scoping: &Scoping,
        member: &StaticMemberExpression<'_>,
    ) -> bool {
        self.proof.authenticates(scoping, member)
    }
    fn values(
        &self,
        inventory: &EnumInventory,
        starts: &[u32],
    ) -> Option<std::vec::Vec<Result<Option<Value>, ()>>> {
        let members = inventory.members.get(&self.identity)?;
        if starts.len() < 2
            || members
                .iter()
                .any(|(_, _, start, _)| !starts.contains(start))
        {
            return None;
        }
        Some(
            (1..=starts.len())
                .map(|prefix| {
                    visible_static_member(members, &self.name, starts.get(prefix).copied())
                        .map(|value| value.cloned())
                })
                .collect(),
        )
    }
    pub(super) fn groups(
        &self,
        inventory: &EnumInventory,
        starts: &[u32],
    ) -> Option<std::vec::Vec<Option<usize>>> {
        let values = self.values(inventory, starts)?;
        // Signed zero is observable even when it compares equal numerically.
        Some(
            values
                .iter()
                .map(|value| {
                    let value = value.as_ref().ok()?;
                    values
                        .iter()
                        .position(|other| match (other.as_ref(), value) {
                            (Ok(Some(Value::Number(a))), Some(Value::Number(b))) => {
                                a.to_bits() == b.to_bits()
                            }
                            (Ok(other), value) => other == value,
                            _ => false,
                        })
                })
                .collect(),
        )
    }
    pub(super) fn observed_value(
        &self,
        inventory: &EnumInventory,
        starts: &[u32],
        prefix: usize,
    ) -> Option<ObservedValue> {
        Some(ObservedValue(
            self.values(inventory, starts)?
                .get(prefix.checked_sub(1)?)?
                .as_ref()
                .ok()?
                .clone(),
        ))
    }

    pub(super) fn resolve(
        mut self,
        inventory: &EnumInventory,
        starts: &[u32],
        prefix: usize,
    ) -> Option<ErasedEnumRead> {
        self.proof.value = self.observed_value(inventory, starts, prefix)?.0;
        Some(self.proof)
    }
}

pub(super) fn deferred_static_read(
    checked: &CheckedSource,
    scoping: &Scoping,
    member: &StaticMemberExpression<'_>,
) -> Option<DeferredEnumRead> {
    let (identity, reference, symbol) = local_identity(checked, scoping, &member.object)?;
    let Expression::Identifier(receiver) = member.object.get_inner_expression() else {
        return None;
    };
    if !checked.references.early_enum_reads.contains(
        &typeudon_frontend_registration::site::Site::of_oxc_ident(receiver),
    ) {
        return None;
    }
    checked_member(checked, member)?;
    Some(DeferredEnumRead {
        proof: ErasedEnumRead {
            reference,
            symbol,
            site: typeudon_frontend_registration::site::Site::of_oxc(member),
            span: member.span,
            value: None,
        },
        identity,
        name: member.property.name.to_string(),
    })
}

fn captured_member<'a>(
    allocator: &'a Allocator,
    checked: &CheckedSource,
    scoping: &Scoping,
    inner: ScopeId,
    member: &StaticMemberExpression<'a>,
) -> Option<Expression<'a>> {
    let proof = erased_static_read(checked, scoping, member)?;
    if !super::literal_substitution::outside_function(
        scoping,
        scoping.symbol_scope_id(proof.symbol),
        inner,
    ) {
        return None;
    }
    proof.materialize(allocator, scoping, member)
}

/// The validated declarations available before a tagged body leaves its lexical home.
pub(super) struct EnumInventory {
    members: HashMap<SourceOffset, std::vec::Vec<Member>>,
}

fn validated_inventory<'a>(
    program: &mut Program<'a>,
    checked: &CheckedSource,
    needed: bool,
) -> Option<EnumInventory> {
    if !needed {
        return None;
    }
    // The ordinary erasure pass owns declaration errors and their order.
    collect_members(program, checked, false)
        .ok()
        .map(|members| EnumInventory { members })
}

pub(super) fn lift_inventory<'a>(
    program: &mut Program<'a>,
    checked: &CheckedSource,
    needed: bool,
) -> Option<EnumInventory> {
    validated_inventory(program, checked, needed)
}

impl EnumInventory {
    pub(super) fn contains(&self, identity: SourceOffset) -> bool {
        self.members.contains_key(&identity)
    }

    fn numeric_visible(&self, identity: SourceOffset) -> Option<std::vec::Vec<(String, Value)>> {
        let members = self.members.get(&identity)?;
        let visible = visible_members(members, None);
        visible
            .iter()
            .all(|(_, value)| value.number().is_some())
            .then_some(visible)
    }
}

fn captured_inventory<'a>(
    program: &mut Program<'a>,
    checked: &CheckedSource,
) -> Option<EnumInventory> {
    validated_inventory(
        program,
        checked,
        !checked
            .references
            .initialized_local_enum_references
            .is_empty(),
    )
}

fn initialized_numeric_identity(
    checked: &CheckedSource,
    scoping: &Scoping,
    member: &ComputedMemberExpression<'_>,
) -> Option<(SourceOffset, ReferenceId, SymbolId)> {
    use typeudon_frontend_registration::site::Site;
    let proof = initialized_identity(checked, scoping, &member.object)?;
    let Expression::Identifier(receiver) = member.object.get_inner_expression() else {
        return None;
    };
    (!checked
        .references
        .enum_text_indexes
        .contains(&Site::of_oxc_ident(receiver)))
    .then_some(proof)
}

/// A retained key is reproduced by fresh semantic reads of the actual binding, not copied
/// reference IDs. Both direct lifts and captured function adoption use this renderer.
fn bound_numeric_lookup<'a>(
    allocator: &'a Allocator,
    span: Span,
    index: &Expression<'a>,
    visible: &[(String, Value)],
    repeatable: bool,
    ctx: &mut oxc_traverse::TraverseCtx<'a, ()>,
) -> Option<Expression<'a>> {
    use super::BoundIdentifier;
    let binding = if let Expression::Identifier(identifier) = index {
        let symbol = ctx
            .scoping()
            .get_reference(identifier.reference_id.get()?)
            .symbol_id()?;
        Some(BoundIdentifier::new(identifier.name, symbol))
    } else {
        None
    };
    numeric_lookup(allocator, span, index, visible, repeatable, |index| {
        if let Some(binding) = &binding {
            binding.create_spanned_read_expression(index.span(), ctx)
        } else {
            index.clone_in(allocator)
        }
    })
    .ok()?
}

fn captured_computed<'a>(
    allocator: &'a Allocator,
    checked: &CheckedSource,
    inner: ScopeId,
    member: &ComputedMemberExpression<'a>,
    inventory: &EnumInventory,
    literals: &super::literal_substitution::CapturedLiterals<'a>,
    ctx: &mut oxc_traverse::TraverseCtx<'a, ()>,
) -> Option<Expression<'a>> {
    let (identity, _, symbol) = initialized_numeric_identity(checked, ctx.scoping(), member)?;
    if !super::literal_substitution::outside_function(
        ctx.scoping(),
        ctx.scoping().symbol_scope_id(symbol),
        inner,
    ) {
        return None;
    }
    let visible = inventory.numeric_visible(identity)?;
    let original_index = member.expression.get_inner_expression();
    let literal = match original_index {
        Expression::Identifier(identifier) => {
            literals.read(identifier, ctx.scoping(), inner, allocator)
        }
        _ => None,
    };
    let index = literal.as_ref().unwrap_or(original_index);
    // A retained identifier must still resolve to a binding in this function (or a module
    // binding); captured literal reads use the same authority as ordinary captured constants.
    // Each emitted read has a fresh semantic reference to the actual retained binding.
    if let Expression::Identifier(identifier) = index {
        let symbol = ctx
            .scoping()
            .get_reference(identifier.reference_id.get()?)
            .symbol_id()?;
        let scope = ctx.scoping().symbol_scope_id(symbol);
        if scope != ctx.scoping().root_scope_id()
            && super::literal_substitution::outside_function(ctx.scoping(), scope, inner)
        {
            return None;
        }
    }
    let repeatable = checked.operand_is_repeatable(&member.expression)
        || checked.operand_is_repeatable(original_index);
    bound_numeric_lookup(allocator, member.span, index, &visible, repeatable, ctx)
}

/// A common materialization boundary for both the tagged and closure-view adoption passes.
pub(super) struct CapturedEnums<'s> {
    checked: &'s CheckedSource,
    inventory: Option<EnumInventory>,
    scopes: std::vec::Vec<Option<ScopeId>>,
}

impl<'s> CapturedEnums<'s> {
    pub(super) fn new(
        program: &mut Program<'_>,
        checked: &'s CheckedSource,
        has_adoptions: bool,
    ) -> Self {
        Self {
            checked,
            inventory: has_adoptions
                .then(|| captured_inventory(program, checked))
                .flatten(),
            scopes: std::vec::Vec::new(),
        }
    }

    fn function_scope(
        expression: &Expression<'_>,
    ) -> Option<(crate::check::SourceSpan, Option<ScopeId>)> {
        let (span, scope) = match expression {
            Expression::ArrowFunctionExpression(arrow) => (arrow.span, arrow.scope_id.get()),
            Expression::FunctionExpression(function) => (function.span, function.scope_id.get()),
            _ => return None,
        };
        Some((
            crate::check::SourceSpan {
                start: span.start,
                end: span.end,
            },
            scope,
        ))
    }

    pub(super) fn enter(
        &mut self,
        expression: &Expression<'_>,
        adopted: impl FnOnce(crate::check::SourceSpan) -> bool,
    ) {
        if let Some((span, scope)) = Self::function_scope(expression)
            && adopted(span)
        {
            self.scopes.push(scope);
        }
    }

    pub(super) fn leave(
        &mut self,
        expression: &Expression<'_>,
        adopted: impl FnOnce(crate::check::SourceSpan) -> bool,
    ) {
        if let Some((span, _)) = Self::function_scope(expression)
            && adopted(span)
        {
            self.scopes.pop();
        }
    }

    pub(super) fn scope(&self) -> Option<ScopeId> {
        self.scopes.last().copied().flatten()
    }

    pub(super) fn replace<'a>(
        &self,
        expression: &mut Expression<'a>,
        literals: &super::literal_substitution::CapturedLiterals<'a>,
        allocator: &'a Allocator,
        ctx: &mut oxc_traverse::TraverseCtx<'a, ()>,
    ) -> bool {
        let Some(inner) = self.scope() else {
            return false;
        };
        let written = match expression {
            Expression::StaticMemberExpression(member) => {
                captured_member(allocator, self.checked, ctx.scoping(), inner, member)
            }
            Expression::ComputedMemberExpression(member) => {
                self.inventory.as_ref().and_then(|inventory| {
                    captured_computed(
                        allocator,
                        self.checked,
                        inner,
                        member,
                        inventory,
                        literals,
                        ctx,
                    )
                })
            }
            _ => None,
        };
        if let Some(written) = written {
            *expression = written;
            true
        } else {
            false
        }
    }
}

/// The literal that both initialized moved reads and ordinary enum erasure consume.
fn enum_constant<'a>(allocator: &'a Allocator, span: Span, value: &Value) -> Expression<'a> {
    let builder = AstBuilder::new(allocator);
    match value {
        Value::Number(value) => enum_number(span, *value, &builder),
        Value::Text(text) => enum_text(allocator, span, text, &builder),
    }
}

fn enum_text<'a>(
    allocator: &'a Allocator,
    span: Span,
    text: &str,
    builder: &AstBuilder<'a>,
) -> Expression<'a> {
    Expression::new_string_literal(span, allocator.alloc_str(text), None, builder)
}

fn enum_number<'a>(span: Span, value: f64, builder: &AstBuilder<'a>) -> Expression<'a> {
    // TypeScript emits a numeric enum's -0 as 0.
    let literal =
        Expression::new_numeric_literal(span, value.abs(), None, NumberBase::Decimal, builder);
    if value.is_sign_negative() && value != 0.0 {
        Expression::new_unary_expression(span, UnaryOperator::UnaryNegation, literal, builder)
    } else {
        literal
    }
}

fn top_level_declaration<'a, 'b>(
    statement: &'b Statement<'a>,
) -> Option<&'b TSEnumDeclaration<'a>> {
    match statement {
        Statement::TSEnumDeclaration(declaration) => Some(declaration.as_ref()),
        Statement::ExportDeclaration(export) => match &export.declaration {
            Declaration::TSEnumDeclaration(declaration) => Some(declaration.as_ref()),
            _ => None,
        },
        _ => None,
    }
}

fn collect_members<'a>(
    program: &mut Program<'a>,
    checked: &CheckedSource,
    erase: bool,
) -> Result<HashMap<SourceOffset, std::vec::Vec<Member>>> {
    let mut members: HashMap<SourceOffset, std::vec::Vec<Member>> = HashMap::default();
    let mut seen = (!erase).then(HashSet::default);
    for statement in &program.body {
        if let Some(declaration) = top_level_declaration(statement) {
            record_members(declaration, checked, &mut members, &mut seen, 0)?;
        }
    }
    if erase {
        program
            .body
            .retain(|statement| top_level_declaration(statement).is_none());
    }
    let mut local = LocalEnums {
        deferred: 0,
        checked,
        members: &mut members,
        seen: &mut seen,
        erase,
        failure: None,
    };
    // Top-level declarations were already recorded. Only visit their nested statement lists.
    for statement in &mut program.body {
        local.visit_statement(statement);
    }
    if let Some(error) = local.failure {
        return Err(error);
    }
    Ok(members)
}

fn record_members(
    declaration: &TSEnumDeclaration<'_>,
    checked: &CheckedSource,
    members: &mut HashMap<SourceOffset, std::vec::Vec<Member>>,
    seen: &mut Option<HashSet<u32>>,
    deferred: usize,
) -> Result<()> {
    if seen
        .as_mut()
        .is_some_and(|seen| !seen.insert(declaration.span.start))
    {
        anyhow::bail!("enum declaration occurs more than once in capture inventory");
    }
    let first = validate(declaration, checked, members)?;
    let values = member_values(declaration, deferred, members.get(&first));
    members.entry(first).or_default().extend(values);
    Ok(())
}

pub fn normalize<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    checked: &CheckedSource,
) -> Result<()> {
    let members = collect_members(program, checked, true)?;
    let mut normalizer = EnumReads {
        allocator,
        checked,
        members,
        early: None,
        deferred: 0,
        visible_from: None,
        unknown_name: None,
        inherited: None,
        refused: None,
    };
    normalizer.visit_program(program);
    for (at, reason) in [
        (
            normalizer.early,
            "a merged enum of a function body is read by a function that can run before its last declaration",
        ),
        (
            normalizer.inherited,
            "an enum member read before its declaration would observe an inherited Object.prototype property",
        ),
        (
            normalizer.unknown_name,
            "an enum is indexed by a string that is not the literal name of one of its members",
        ),
        (
            normalizer.refused,
            "an enum is read back by a number written as a literal or a name (any other index is evaluated once in Node: bind it to a local first)",
        ),
    ] {
        if let Some(at) = at {
            let origin = typeudon_hir::Origin {
                start: at.start,
                end: at.end,
            };
            return Err(typeudon_hir::Unsupported::reject_at(origin, reason));
        }
    }
    Ok(())
}
/// The value of each member of a validated enum declaration: an initializer, or one more than the
/// member before it (0 for the first), as TypeScript numbers them. The count starts again in each
/// declaration of a merged enum.
fn member_values(
    declaration: &TSEnumDeclaration<'_>,
    deferred: usize,
    prior: Option<&std::vec::Vec<Member>>,
) -> std::vec::Vec<Member> {
    let start = declaration.span.start;
    let mut next = 0.0;
    let mut known = Known::new(declaration, prior);
    let mut members = std::vec::Vec::new();
    for member in &declaration.body.members {
        let text = match &member.initializer {
            Some(Expression::StringLiteral(text)) => text.value.as_str().map(str::to_owned),
            _ => None,
        };
        let value = member.initializer.as_ref().map_or(next, |initializer| {
            constant_value(initializer, &known).unwrap_or(f64::NAN)
        });
        // A name `validate` refused is not reached: the pass stops at its error.
        if let Some(name) = member_name(&member.id) {
            match text {
                Some(text) => members.push((name.to_string(), Value::Text(text), start, deferred)),
                None => {
                    known.values.insert(name.to_owned(), value);
                    members.push((name.to_string(), Value::Number(value), start, deferred));
                }
            }
        }
        next = value + 1.0;
    }
    members
}
/// The members an initializer may name: those of the declarations of the enum before this one and
/// the ones of this declaration written above it, by bare name or as `E.name`. Why a lookup alone:
/// a name that is not one of them (a later member, a constant outside the enum) is not constant
/// for the compiler, which does not evaluate it.
struct Known<'e> {
    enum_name: &'e str,
    values: HashMap<String, f64>,
}
impl<'e> Known<'e> {
    fn new(declaration: &'e TSEnumDeclaration<'_>, prior: Option<&std::vec::Vec<Member>>) -> Self {
        Known {
            enum_name: declaration.id.name.as_str(),
            values: prior
                .into_iter()
                .flatten()
                .filter_map(|(name, value, _, _)| Some((name.clone(), value.number()?)))
                .collect(),
        }
    }
}
/// The value of a constant enum expression, `None` where it is not one: a name is one only where
/// it is a member written before, bare or as `E.name`.
fn constant_value(expression: &Expression<'_>, known: &Known<'_>) -> Option<f64> {
    evaluate_source(expression, &mut |leaf| {
        let name = match leaf {
            Expression::Identifier(name) => name.name.as_str(),
            Expression::StaticMemberExpression(member) => match &member.object {
                Expression::Identifier(object) if object.name == known.enum_name => {
                    member.property.name.as_str()
                }
                _ => return None,
            },
            _ => return None,
        };
        known.values.get(name).copied().map(Constant::Number)
    })?
    .number()
}
/// The name of the first declaration of the enum `declaration` belongs to, which stands for the
/// enum: a merged enum has several declarations and one set of members.
fn validate(
    declaration: &TSEnumDeclaration<'_>,
    checked: &CheckedSource,
    members: &HashMap<SourceOffset, std::vec::Vec<Member>>,
) -> Result<SourceOffset> {
    let first = checked
        .erased
        .enum_declarations
        .get(&typeudon_frontend_registration::site::Site::of_oxc_binding(
            &declaration.id,
        ))
        .filter(|_| !declaration.declare);
    let Some(first) = first else {
        typeudon_hir::bail_unsupported!("enum requires ordinary declarations")
    };
    let mut known = Known::new(declaration, members.get(first));
    let mut next = 0.0;
    let (mut texts, mut numbers) = (false, false);
    for member in &declaration.body.members {
        let Some(name) = member_name(&member.id) else {
            typeudon_hir::bail_unsupported!(
                "enum member names must be identifiers or well-formed strings"
            )
        };
        // The enum object takes `E["__proto__"] = value` as a write of its prototype, which a
        // number or a string does not change: the member is never there to read.
        typeudon_hir::ensure_supported!(
            name != "__proto__",
            "an enum member named __proto__ is unsupported"
        );
        if let Some(Expression::StringLiteral(text)) = &member.initializer {
            typeudon_hir::ensure_supported!(
                text.value.as_str().is_some(),
                "an enum member text with a lone surrogate is unsupported"
            );
            texts = true;
            continue;
        }
        numbers = true;
        let value = match &member.initializer {
            Some(initializer) => {
                let value = constant_value(initializer, &known).filter(|value| value.is_finite());
                typeudon_hir::ensure_supported!(
                    value.is_some(),
                    "enum initializers must be constant numeric expressions of finite value"
                );
                value.unwrap_or_default()
            }
            None => next,
        };
        known.values.insert(name.to_owned(), value);
        next = value + 1.0;
    }
    for (_, value, _, _) in members.get(first).into_iter().flatten() {
        texts |= matches!(value, Value::Text(_));
        numbers |= matches!(value, Value::Number(_));
    }
    typeudon_hir::ensure_supported!(
        !(texts && numbers),
        "an enum whose members are both numbers and texts is unsupported"
    );
    Ok(*first)
}
/// The name of a member written as an identifier or as a string. Why not a name in brackets
/// (`["a b"]`): the Node oracle's transform refuses that spelling, so nothing would show what the
/// compiler made of it. A string with a lone surrogate is not text the reverse entry `E[value]`
/// can be written as.
fn member_name<'e>(name: &'e TSEnumMemberName<'_>) -> Option<&'e str> {
    match name {
        TSEnumMemberName::Identifier(name) => Some(name.name.as_str()),
        TSEnumMemberName::String(name) => name.value.as_str(),
        TSEnumMemberName::ComputedString(_) | TSEnumMemberName::ComputedTemplateString(_) => None,
    }
}
struct LocalEnums<'b> {
    deferred: usize,
    checked: &'b CheckedSource,
    members: &'b mut HashMap<SourceOffset, std::vec::Vec<Member>>,
    seen: &'b mut Option<HashSet<u32>>,
    erase: bool,
    failure: Option<anyhow::Error>,
}
impl<'a> VisitMut<'a> for LocalEnums<'_> {
    fn visit_function(
        &mut self,
        function: &mut Function<'a>,
        flags: oxc_syntax::scope::ScopeFlags,
    ) {
        self.deferred += 1;
        walk_mut::walk_function(self, function, flags);
        self.deferred -= 1;
    }
    fn visit_arrow_function_expression(&mut self, function: &mut ArrowFunctionExpression<'a>) {
        self.deferred += 1;
        walk_mut::walk_arrow_function_expression(self, function);
        self.deferred -= 1;
    }
    fn visit_class(&mut self, class: &mut Class<'a>) {
        self.deferred += 1;
        walk_mut::walk_class(self, class);
        self.deferred -= 1;
    }
    // Why an enum of a case is refused: the cases of a `switch` share one scope and control
    // enters at any of them, so a declaration in a case that is skipped never runs while a read
    // in a later case still names the enum. Everywhere else the statements of a list run in
    // order, so a read after a declaration follows it.
    fn visit_switch_case(&mut self, case: &mut SwitchCase<'a>) {
        if case
            .consequent
            .iter()
            .any(|statement| matches!(statement, Statement::TSEnumDeclaration(_)))
        {
            self.failure
                .get_or_insert(typeudon_hir::Unsupported::reject(
                    "an enum declared in a case of a switch is unsupported".to_owned(),
                ));
        }
        walk_mut::walk_switch_case(self, case);
    }
    fn visit_statements(&mut self, statements: &mut Vec<'a, Statement<'a>>) {
        walk_mut::walk_statements(self, statements);
        statements.retain(|statement| {
            let Statement::TSEnumDeclaration(declaration) = statement else {
                return true;
            };
            match record_members(
                declaration,
                self.checked,
                self.members,
                self.seen,
                self.deferred,
            ) {
                Ok(()) => !self.erase,
                Err(error) => {
                    self.failure.get_or_insert(error);
                    true
                }
            }
        });
    }
}
struct EnumReads<'a, 'b> {
    allocator: &'a Allocator,
    checked: &'b CheckedSource,
    members: HashMap<SourceOffset, std::vec::Vec<Member>>,
    early: Option<Span>,
    // Why a count and not a flag: a function, an arrow or a class body runs when something calls
    // it, which a read written before a declaration cannot tell from one that runs after it.
    deferred: usize,
    visible_from: Option<u32>,
    unknown_name: Option<Span>,
    inherited: Option<Span>,
    refused: Option<Span>,
}
impl<'a> VisitMut<'a> for EnumReads<'a, '_> {
    fn visit_function(
        &mut self,
        function: &mut Function<'a>,
        flags: oxc_syntax::scope::ScopeFlags,
    ) {
        self.deferred += 1;
        walk_mut::walk_function(self, function, flags);
        self.deferred -= 1;
    }
    fn visit_arrow_function_expression(&mut self, function: &mut ArrowFunctionExpression<'a>) {
        self.deferred += 1;
        walk_mut::walk_arrow_function_expression(self, function);
        self.deferred -= 1;
    }
    fn visit_class(&mut self, class: &mut Class<'a>) {
        self.deferred += 1;
        walk_mut::walk_class(self, class);
        self.deferred -= 1;
    }
    fn visit_expression(&mut self, expression: &mut Expression<'a>) {
        if let Expression::StaticMemberExpression(member) = expression
            && let Some(value) = checked_member(self.checked, member)
        {
            let span = member.span;
            if let Some(declaration) = self.early_view(&member.object) {
                let name = member.property.name.as_str();
                match visible_static_member(&self.members[&declaration], name, Some(span.start)) {
                    Ok(Some(value)) => *expression = self.constant(span, value),
                    Ok(None) => *expression = self.unmatched(span),
                    Err(()) => {
                        self.inherited.get_or_insert(span);
                    }
                };
                return;
            }
            if self.reads_early(&member.object) {
                self.early.get_or_insert(member.span);
            }
            *expression = self.constant(span, &value);
            return;
        }
        walk_mut::walk_expression(self, expression);
        // A finite numeric index selects the last name assigned to that value, or `undefined`.
        // A nonfinite index can instead name a forward property of the enum.
        // `Dir["name"]` is the value of the member of that name, the only way to read a member
        // whose name is not an identifier.
        if let Expression::ComputedMemberExpression(member) = expression
            && let Expression::Identifier(object) = member.object.get_inner_expression()
            && let Some(declaration) = self.checked.references.enum_identities.get(
                &typeudon_frontend_registration::site::Site::of_oxc_ident(object),
            )
        {
            let span = member.span;
            let declaration = if let Some(early) = self.early_view(&member.object) {
                self.visible_from = Some(span.start);
                early
            } else {
                if self.reads_early(&member.object) {
                    self.early.get_or_insert(member.span);
                }
                self.visible_from = None;
                *declaration
            };
            let visible = self.visible(&declaration);
            if let Expression::StringLiteral(name) = member.expression.get_inner_expression() {
                // Why a name that is not a member is refused and not `undefined`: the checker
                // types a numeric name such as `Dir["0"]` as the reverse entry, a string.
                let Some(name) = name.value.as_str() else {
                    self.unknown_name.get_or_insert(span);
                    return;
                };
                let members = &self.members[&declaration];
                let declared = members.iter().any(|(member, _, _, _)| name == member);
                match visible_static_member(members, name, self.visible_from) {
                    Ok(Some(value)) => *expression = self.constant(span, value),
                    Ok(None) if declared && self.visible_from.is_some() => {
                        *expression = self.unmatched(span)
                    }
                    Err(()) if declared && self.visible_from.is_some() => {
                        self.inherited.get_or_insert(span);
                    }
                    _ => {
                        self.unknown_name.get_or_insert(span);
                    }
                }
                return;
            }
            if self.checked.references.enum_text_indexes.contains(
                &typeudon_frontend_registration::site::Site::of_oxc_ident(object),
            ) {
                {
                    self.unknown_name.get_or_insert(span);
                };
                return;
            }
            let index = member.expression.get_inner_expression();
            let repeatable = self.checked.operand_is_repeatable(index);
            match numeric_lookup(self.allocator, span, index, &visible, repeatable, |index| {
                index.clone_in(self.allocator)
            }) {
                Ok(Some(rebuilt)) => *expression = rebuilt,
                Ok(None) => {
                    self.refused.get_or_insert(span);
                }
                Err(()) => {
                    self.unknown_name.get_or_insert(span);
                }
            }
        }
    }
}
impl<'a> EnumReads<'a, '_> {
    /// The enum a read of it names when the read runs before a later declaration of the enum has
    /// run and can be placed among the declarations by where it is written: straight-line code
    /// of the scope, which runs the declarations in order.
    fn early_view(&self, object: &Expression<'a>) -> Option<SourceOffset> {
        let Expression::Identifier(identifier) = object.get_inner_expression() else {
            return None;
        };
        let start = typeudon_frontend_registration::site::Site::of_oxc_ident(identifier);
        (self.checked.references.early_enum_reads.contains(&start))
            .then(|| self.checked.references.enum_identities.get(&start).copied())
            .flatten()
            .filter(|declaration| {
                self.members[declaration]
                    .iter()
                    .all(|(_, _, _, depth)| *depth == self.deferred)
            })
    }
    /// The members a read has seen: those of the declarations written before it, or all of them
    /// when the read is not an early one.
    fn visible(&self, declaration: &SourceOffset) -> std::vec::Vec<(String, Value)> {
        visible_members(&self.members[declaration], self.visible_from)
    }
    fn reads_early(&self, object: &Expression<'a>) -> bool {
        matches!(object.get_inner_expression(), Expression::Identifier(object) if self
            .checked
            .references
            .early_enum_reads
            .contains(&typeudon_frontend_registration::site::Site::of_oxc_ident(object)))
    }
    fn constant(&self, span: oxc_span::Span, value: &Value) -> Expression<'a> {
        enum_constant(self.allocator, span, value)
    }
    fn unmatched(&self, span: oxc_span::Span) -> Expression<'a> {
        unmatched(self.allocator, span)
    }
}

/// A missing own enum property is not necessarily undefined: the runtime object inherits
/// Object.prototype until the corresponding declaration writes that name.
fn visible_static_member<'a>(
    members: &'a [Member],
    name: &str,
    before: Option<u32>,
) -> Result<Option<&'a Value>, ()> {
    let own = members
        .iter()
        .rev()
        .find(|(member, _, start, _)| member == name && before.is_none_or(|read| *start < read))
        .map(|(_, value, _, _)| value);
    if own.is_none() && typeudon_frontend_registration::check::PROTOTYPE_KEYS.contains(&name) {
        return Err(());
    }
    Ok(own)
}

fn visible_members(members: &[Member], before: Option<u32>) -> std::vec::Vec<(String, Value)> {
    members
        .iter()
        .filter(|(_, _, start, _)| before.is_none_or(|read| *start < read))
        .map(|(name, value, _, _)| (name.clone(), value.clone()))
        .collect()
}

/// Ordinary erasure and pre-adoption materialization use the same reverse lookup. The caller
/// determines how to produce each repeated *binding read* (or clone a constant), not its value.
fn numeric_lookup<'a>(
    allocator: &'a Allocator,
    span: Span,
    index: &Expression<'a>,
    visible: &[(String, Value)],
    repeatable: bool,
    mut read_index: impl FnMut(&Expression<'a>) -> Expression<'a>,
) -> std::result::Result<Option<Expression<'a>>, ()> {
    let builder = AstBuilder::new(allocator);
    // A later assignment replaces the reverse name for a numeric value. Text members
    // have no numeric reverse entry.
    let mut named: std::vec::Vec<(&str, f64)> = std::vec::Vec::new();
    for (name, value) in visible {
        let Some(value) = value.number() else {
            return Err(());
        };
        named.retain(|(_, seen)| *seen != value);
        named.push((name.as_str(), value));
    }
    let mut forward_number_keys = || {
        let mut chain = unmatched(allocator, span);
        for (name, value) in visible {
            // Nonfinite Number spellings may be actual forward property names.
            if !tsrs_ast::is_infinity_or_nan_string(name) {
                continue;
            }
            // Number keys are strings. A call to String might name a local binding.
            let key = Expression::new_binary_expression(
                span,
                enum_text(allocator, span, "", &builder),
                BinaryOperator::Addition,
                read_index(index),
                &builder,
            );
            let test = Expression::new_binary_expression(
                span,
                key,
                BinaryOperator::StrictEquality,
                enum_text(allocator, span, name, &builder),
                &builder,
            );
            chain = Expression::new_conditional_expression(
                span,
                test,
                enum_constant(allocator, span, value),
                chain,
                &builder,
            );
        }
        chain
    };
    let result = match (constant_number(index), index) {
        (Some(value), _) => Some(
            named
                .iter()
                .find(|(_, member)| *member == value)
                .map_or_else(&mut forward_number_keys, |(name, _)| {
                    enum_text(allocator, span, name, &builder)
                }),
        ),
        // A checked repeatable expression answers the same value each time it is read.
        (None, _) if repeatable => {
            let mut chain = forward_number_keys();
            for (name, value) in named.iter().rev() {
                let test = Expression::new_binary_expression(
                    span,
                    read_index(index),
                    BinaryOperator::StrictEquality,
                    enum_number(span, *value, &builder),
                    &builder,
                );
                chain = Expression::new_conditional_expression(
                    span,
                    test,
                    enum_text(allocator, span, name, &builder),
                    chain,
                    &builder,
                );
            }
            Some(chain)
        }
        (None, _) => None,
    };
    Ok(result)
}

fn unmatched<'a>(allocator: &'a Allocator, span: Span) -> Expression<'a> {
    let builder = AstBuilder::new(allocator);
    Expression::new_unary_expression(
        span,
        UnaryOperator::Void,
        enum_number(span, 0.0, &builder),
        &builder,
    )
}
