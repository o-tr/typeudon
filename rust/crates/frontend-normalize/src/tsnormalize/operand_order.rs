//! Which operands of one statement can be prepared in front of it although they are not the first
//! thing it evaluates. A preparation moves the evaluation of an operand (and the test that follows
//! it) in front of everything the statement evaluates before that operand, which is the same order
//! in two cases: what is evaluated before is constant, or it only reads and the moved operand only
//! reads as well, so that neither can change what the other sees.
use super::*;
use oxc_allocator::{Address, GetAddress};
use oxc_ast_visit::{Visit, walk};
use oxc_span::GetSpan;
use typeudon_frontend_registration::lexical_identity;
use typeudon_frontend_registration::site::InstancePosition;
use typeudon_frontend_registration::source_action::{
    self, SourceAction, runs_primitive_conversion,
};
use typeudon_frontend_support::syntax_effects::is_constant;

/// A held value can cross another evaluation without retaining a reference
/// or invoking user code when a primitive conversion is requested.
pub(super) fn present_primitive(ty: &crate::hir::ValueType) -> bool {
    ty.is_primitive() && !ty.nullable()
}

/// An exact operand that must run before a suspension. The source span
/// supplies its checked carrier, but only this arena node may be moved.
pub(super) struct HeldOperand {
    pub address: Address,
    pub ty: crate::hir::ValueType,
}

impl HeldOperand {
    pub(super) fn checked(operand: &Expression<'_>, checked: &CheckedSource) -> Option<Self> {
        Self::checked_guard(operand, checked).filter(|held| present_primitive(&held.ty))
    }

    /// A condition is tested directly, never converted by an enclosing
    /// operator. In particular a nullish test must keep absence intact.
    pub(super) fn checked_guard(operand: &Expression<'_>, checked: &CheckedSource) -> Option<Self> {
        use oxc_span::GetSpan;
        let span = operand.span();
        let ty = *checked
            .erased
            .spilled_operands
            .get(&crate::check::SourceSpan {
                start: span.start,
                end: span.end,
            })?;
        ty.is_primitive().then(|| Self {
            address: operand.address(),
            ty,
        })
    }
}

/// Reads of private slots whose last store has already been emitted in this
/// statement's prelude. The caller discards the set before rebuilding scopes.
/// A copied node may share the span or name, but never the arena allocation.
#[derive(Default)]
pub(super) struct CompletedOperands {
    reads: HashSet<Address>,
    guards: HashSet<Address>,
    /// Exact private reads of delegated nullable reference completions that
    /// truthiness may test without retaining the carrier.
    reference_guards: HashSet<Address>,
    /// Exact private reads of present plain structural record completions.
    plain_records: HashMap<Address, crate::hir::ValueType>,
    /// Exact checked plain-record data member reads whose present primitive
    /// result replaced a private record completion read.
    plain_record_members: HashSet<Address>,
    rewritten: HashSet<Address>,
    rewritten_calls: HashSet<Address>,
    unproved: HashSet<Address>,
    stores: usize,
    /// Completed stores that advance the ordered scan, including a guard-only reference.
    proved_stores: usize,
    /// Substitutions that cannot certify their enclosing calculation as a whole.
    unproved_stores: usize,
}

impl CompletedOperands {
    pub(super) fn record(&mut self, read: &Expression<'_>, ty: &crate::hir::ValueType) {
        self.stores += 1;
        if ty.is_primitive() {
            self.guards.insert(read.without_parentheses().address());
        }
        if present_primitive(ty) {
            self.proved_stores += 1;
            self.reads.insert(read.without_parentheses().address());
        } else if ty.is_primitive() {
            // A nullable primitive substitution can be consumed by an enclosing
            // present primitive operand, which is then evaluated once at the
            // ordered point.
            self.proved_stores += 1;
        } else {
            // A substitution retaining a reference or an unrepresented carrier
            // still disqualifies its ancestors.
            self.unproved_stores += 1;
        }
    }

    /// A declared nullable array completion has an exact printable checked source type and
    /// unchanged array carrier. It can contribute to a whole present scalar expression evaluated
    /// at its ordered point. A source-projected reference can be tested by its exact private read,
    /// but does not become a present primitive.
    pub(super) fn record_delegated(
        &mut self,
        read: &Expression<'_>,
        ty: &crate::hir::ValueType,
        source: Option<&crate::check::type_projection::PrintableType>,
    ) {
        if source.is_some_and(|source| source.compatible_with(*ty)) {
            match ty.payload {
                Some(crate::hir::PayloadKind::Array(_)) => {
                    self.stores += 1;
                    self.proved_stores += 1;
                    self.guards.insert(read.without_parentheses().address());
                    return;
                }
                Some(crate::hir::PayloadKind::Object(_)) => {
                    // The exact private read itself can be tested. This is not permission to
                    // carry a reference through a rewritten enclosing computation.
                    let address = read.without_parentheses().address();
                    self.guards.insert(address);
                    self.reference_guards.insert(address);
                    self.proved_stores += 1;
                    if !ty.null
                        && !ty.undefined
                        && source.is_some_and(|source| source.structural_record_completion())
                    {
                        self.plain_records.insert(address, *ty);
                    }
                }
                _ => {}
            }
        }
        self.record(read, ty);
    }

    /// Snapshot before visiting a subtree. An unproved substitution disqualifies its enclosing
    /// calculations, even when the same visit also saves other, proven reads.
    pub(super) fn checkpoint(&self) -> (usize, usize) {
        (self.stores, self.unproved_stores)
    }

    pub(super) fn finish_rewrite(&mut self, operand: &Expression<'_>, before: (usize, usize)) {
        if before != self.checkpoint() {
            self.rewritten.insert(operand.address());
        }
        if before.1 != self.unproved_stores {
            self.unproved.insert(operand.address());
        }
    }

    pub(super) fn record_call(&mut self, call: &Expression<'_>) {
        self.rewritten_calls.insert(call.address());
    }

    /// The entire operand is evaluated once, where the ordered scan reached
    /// it. No purity assumption about its conversions or calls is needed.
    /// Its original carrier survives only substitutions by exact private
    /// reads. This does not justify deferring any part across a later effect.
    fn can_capture(&self, operand: &Expression<'_>, held: &HeldOperand) -> bool {
        let value = operand.without_parentheses();
        self.proved_stores > 0
            && held.address == operand.address()
            && present_primitive(&held.ty)
            && !self.unproved.contains(&held.address)
            && value.get_inner_expression().address() == value.address()
    }

    pub(super) fn guard_capture(&self, operand: &Expression<'_>, held: &HeldOperand) -> bool {
        if !self.can_capture(operand, held) {
            return false;
        }
        let value = operand.without_parentheses();
        match source_action::action(value) {
            SourceAction::Nothing
            | SourceAction::Select
            | SourceAction::Convert(_)
            | SourceAction::Call(_) => true,
            SourceAction::Read(_) => self.plain_record_members.contains(&value.address()),
            _ => false,
        }
    }

    /// An untouched nonconstant candidate whose checked present primitive carrier
    /// already passed `can_capture` keeps its exact source evaluation point.
    /// Evaluating the whole operand once into a private result before the next
    /// delegation moves no part of its effects, faults or conversions across the
    /// suspension. Constants need no temporary. Rewritten operands lost that
    /// source identity and need an explicit receipt below.
    fn ordered_capture(&self, operand: &Expression<'_>, held: &HeldOperand) -> bool {
        let value = operand.without_parentheses();
        self.unchanged(held.address) && !is_constant(value)
    }

    /// A calculation must itself contain completed substitutions when its tree
    /// was rewritten. Untouched ordered operands use their exact source receipt;
    /// rewritten calls still require the checked call receipt.
    pub(super) fn prefix_capture(&self, operand: &Expression<'_>, held: &HeldOperand) -> bool {
        if !self.can_capture(operand, held) {
            return false;
        }
        if self.unchanged(held.address) {
            return self.ordered_capture(operand, held);
        }
        let value = operand.without_parentheses();
        match source_action::action(value) {
            SourceAction::Convert(_) => true,
            SourceAction::Call(_) => self.rewritten_calls.contains(&value.address()),
            SourceAction::Select => self.selection_capture(value),
            SourceAction::Read(_) => self.plain_record_members.contains(&value.address()),
            _ => false,
        }
    }

    /// The exact private read of a present plain structural record completion.
    pub(super) fn completed_plain_record(
        &self,
        receiver: &Expression<'_>,
    ) -> Option<crate::hir::ValueType> {
        self.plain_records
            .get(&receiver.without_parentheses().address())
            .copied()
    }

    /// The checked plain data field read consumes the delegated record
    /// reference into its present primitive result. Its ancestors keep only
    /// that checked primitive substitution, never the reference.
    pub(super) fn record_plain_record_member(
        &mut self,
        read: &Expression<'_>,
        before: (usize, usize),
        chain: &[Address],
    ) {
        if self.unproved_stores > before.1 {
            self.unproved_stores -= 1;
        }
        for address in chain {
            self.unproved.remove(address);
        }
        self.plain_record_members
            .insert(read.without_parentheses().address());
    }

    /// Selection preserves the original short-circuit expression as a whole. Every changed
    /// call within it must still carry the same checked call receipt as a direct prefix call.
    fn selection_capture(&self, value: &Expression<'_>) -> bool {
        struct Calls<'c> {
            completed: &'c CompletedOperands,
            valid: bool,
        }
        impl<'a> Visit<'a> for Calls<'_> {
            fn visit_expression(&mut self, expression: &Expression<'a>) {
                if self.valid
                    && matches!(source_action::action(expression), SourceAction::Call(_))
                    && !self.completed.unchanged(expression.address())
                    && !self
                        .completed
                        .rewritten_calls
                        .contains(&expression.address())
                {
                    self.valid = false;
                }
                if self.valid {
                    walk::walk_expression(self, expression);
                }
            }
        }
        let mut calls = Calls {
            completed: self,
            valid: true,
        };
        calls.visit_expression(value);
        calls.valid
    }

    /// A direct condition reads the captured value itself, including absence.
    pub(super) fn contains_guard(&self, expression: &Expression<'_>) -> bool {
        let value = expression.without_parentheses();
        if self.guards.contains(&value.address()) {
            return true;
        }
        let Expression::UnaryExpression(unary) = value else {
            return false;
        };
        if unary.operator != oxc_syntax::operator::UnaryOperator::LogicalNot {
            return false;
        }
        self.reference_guards
            .contains(&unary.argument.without_parentheses().address())
    }

    pub(super) fn unchanged(&self, address: Address) -> bool {
        !self.rewritten.contains(&address)
    }

    /// When continuing past a saved operand, do not move unsaved computations
    /// across the next effect. Even primitive arithmetic can throw.
    pub(super) fn permits_unsaved(&self, operand: &Expression<'_>) -> bool {
        self.proved_stores == 0 || is_constant(operand)
    }

    pub(super) fn contains(&self, operand: &Expression<'_>) -> bool {
        !self.reads.is_empty()
            && self
                .reads
                .contains(&operand.without_parentheses().address())
    }
}

/// Site facts that keep a member call fixed before its arguments run.
/// Reused by the general ordered pass and by the used generator result scan
/// so both read one owner's checked call facts.
pub(super) fn fixed_member_site(
    member: &StaticMemberExpression<'_>,
    call: Span,
    checked: &CheckedSource,
) -> bool {
    let site = Site::of_oxc_call_span(call);
    if checked.project_calls.method_calls.contains_key(&site)
        || checked
            .host_calls
            .fixed_library_spread_calls
            .contains(&site)
        || typeudon_frontend_registration::check::literal_methods::object_method_target_for_member(
            checked, member,
        )
        .is_some()
    {
        return true;
    }
    let at = crate::check::SourceSpan {
        start: call.start,
        end: call.end,
    };
    typeudon_frontend_registration::site::InstanceSpan::from_oxc(call)
        .is_some_and(|site| checked.function_tags.closure_calls.contains_key(&site))
        && checked.function_tags.operations.contains_key(&at)
}

/// A checked receiver carrier whose method selection does not change while
/// later operands run. An untyped host name passes because it has no carrier.
pub(super) fn fixed_member_receiver(receiver_type: Option<crate::hir::ValueType>) -> bool {
    receiver_type.is_none_or(|ty| {
        !matches!(
            ty.payload,
            Some(
                crate::hir::PayloadKind::Object(_)
                    | crate::hir::PayloadKind::View(_)
                    | crate::hir::PayloadKind::Unknown
                    | crate::hir::PayloadKind::OpaqueNonThenable
            ) | None
        )
    })
}

pub(super) fn fixed_member_call(
    member: &StaticMemberExpression<'_>,
    call: Span,
    checked: &CheckedSource,
    receiver_type: Option<crate::hir::ValueType>,
) -> bool {
    fixed_member_site(member, call, checked) || fixed_member_receiver(receiver_type)
}

fn checked_operand_type(checked: &CheckedSource, span: Span) -> Option<&crate::hir::ValueType> {
    checked
        .erased
        .spilled_operands
        .get(&crate::check::SourceSpan {
            start: span.start,
            end: span.end,
        })
}

/// A static member-read chain ending in a required ordinary primitive data
/// field through the exact checked physical plain-record completion carrier.
/// Every member site, receiver carrier and checked result agrees; getter
/// reads keep their separate boundary.
fn plain_record_member_chain(
    expression: &Expression<'_>,
    completed: &CompletedOperands,
    checked: &CheckedSource,
    bindings: &Bindings,
) -> Option<(crate::hir::ValueType, std::vec::Vec<Address>)> {
    let expression = expression.without_parentheses();
    let Expression::StaticMemberExpression(member) = expression else {
        return None;
    };
    if member.optional || reads_getter(member, checked, bindings) {
        return None;
    }
    let object = member.object.without_parentheses();
    let (receiver, mut chain) = if let Some(receiver) = completed.completed_plain_record(object) {
        (receiver, std::vec::Vec::new())
    } else if matches!(object, Expression::StaticMemberExpression(_)) {
        plain_record_member_chain(object, completed, checked, bindings)?
    } else {
        return None;
    };
    if receiver.nullable() || !matches!(receiver.payload, Some(crate::hir::PayloadKind::Object(_)))
    {
        return None;
    }
    let name = member.property.name.as_str();
    let result = checked_operand_type(checked, member.span)?;
    let (target, field_ty) = if present_primitive(result) {
        let (target, field_ty) = checked.object_facts.complete_data_member(receiver, name)?;
        (target, field_ty)
    } else {
        if result.nullable() || !matches!(result.payload, Some(crate::hir::PayloadKind::Object(_)))
        {
            return None;
        }
        checked.object_facts.complete_record_field(receiver, name)?
    };
    if *result != field_ty {
        return None;
    }
    if checked
        .object_facts
        .object_field_references
        .get(&InstancePosition::from_oxc(member.property.span.start))
        != Some(&target)
    {
        return None;
    }
    chain.push(expression.address());
    Some((field_ty, chain))
}

/// The checked plain-record member read is one exact present primitive data
/// field (optionally through plain record data fields) over a completed
/// private completion read. Return the exact member-read chain to consume.
pub(super) fn checked_plain_record_member_receipt(
    expression: &Expression<'_>,
    completed: &CompletedOperands,
    checked: &CheckedSource,
    bindings: &Bindings,
) -> Option<std::vec::Vec<Address>> {
    let (ty, chain) = plain_record_member_chain(expression, completed, checked, bindings)?;
    present_primitive(&ty).then_some(chain)
}

/// Whether evaluating the receiver expression only reads a stable binding
/// or a literal and therefore can wait until after a delegation runs.
fn stable_receiver(expression: &Expression<'_>, scoping: &Scoping) -> bool {
    match expression {
        Expression::ParenthesizedExpression(inner) => stable_receiver(&inner.expression, scoping),
        Expression::TSAsExpression(inner) => stable_receiver(&inner.expression, scoping),
        Expression::TSSatisfiesExpression(inner) => stable_receiver(&inner.expression, scoping),
        Expression::TSTypeAssertion(inner) => stable_receiver(&inner.expression, scoping),
        Expression::TSNonNullExpression(inner) => stable_receiver(&inner.expression, scoping),
        Expression::ThisExpression(_)
        | Expression::NullLiteral(_)
        | Expression::BooleanLiteral(_)
        | Expression::NumericLiteral(_)
        | Expression::BigIntLiteral(_)
        | Expression::StringLiteral(_) => true,
        Expression::Identifier(id) => {
            let Some(reference) = id.reference_id.get() else {
                return false;
            };
            let Some(symbol) = scoping.get_reference(reference).symbol_id() else {
                return false;
            };
            let scope = scoping.get_reference(reference).scope_id();
            lexical_identity::resolved_read(id, reference, scope, scoping).is_some()
                && !scoping.symbol_is_mutated(symbol)
        }
        _ => false,
    }
}

/// The exact call operand receipt: the checked plain call, its stable
/// receiver and checked argument operands, and its present primitive result.
pub(super) fn checked_call_receipt(
    call: &CallExpression<'_>,
    checked: &CheckedSource,
    scoping: &Scoping,
    bindings: &Bindings,
) -> bool {
    if call.optional
        || call.type_arguments.is_some()
        || call.arguments.iter().any(Argument::is_spread)
    {
        return false;
    }
    if !checked_operand_type(checked, call.span).is_some_and(present_primitive) {
        return false;
    }
    for argument in &call.arguments {
        let Some(expression) = argument.as_expression() else {
            return false;
        };
        if checked_operand_type(checked, expression.span()).is_none() {
            return false;
        }
    }
    match &call.callee {
        Expression::Identifier(callee) => {
            let Some(reference) = callee.reference_id.get() else {
                return false;
            };
            let scope = scoping.get_reference(reference).scope_id();
            let Some(declaration) =
                lexical_identity::resolved_direct_call(call, reference, scope, scoping)
            else {
                return false;
            };
            let flags = scoping.symbol_flags(declaration.symbol);
            if scoping.symbol_is_mutated(declaration.symbol)
                || !(flags.is_function()
                    || flags.is_const_variable()
                    || flags.is_import()
                    || flags.is_class())
            {
                return false;
            }
            let site = Site::of_oxc_call(call);
            flags.is_import()
                || checked
                    .project_calls
                    .function_calls
                    .get(&site)
                    .is_some_and(|selection| selection.ordinary().is_some())
        }
        Expression::StaticMemberExpression(member) => {
            if member.optional
                || reads_getter(member, checked, bindings)
                || !stable_receiver(&member.object, scoping)
            {
                return false;
            }
            let receiver_type = checked_operand_type(checked, member.object.span()).copied();
            if !fixed_member_call(member, call.span, checked, receiver_type) {
                return false;
            }
            let site = Site::of_oxc_call(call);
            let static_ordinary = checked
                .project_calls
                .static_calls
                .get(&site)
                .is_some_and(|selection| selection.ordinary().is_some());
            let object_method =
                typeudon_frontend_registration::check::literal_methods::object_method_target_for_member(
                    checked, member,
                )
                .is_some_and(|target| {
                    receiver_type.is_none_or(|ty| {
                    !ty.nullable()
                        && matches!(
                            ty.payload,
                            Some(crate::hir::PayloadKind::Object(shape)) if shape == target.shape
                        )
                })
                });
            let behaviour_method = checked.project_calls.method_calls.contains_key(&site);
            let import_receiver = matches!(
                &member.object,
                Expression::Identifier(id)
                    if id.reference_id.get().and_then(|reference| {
                        scoping.get_reference(reference).symbol_id()
                    }).is_some_and(|symbol| scoping.symbol_flags(symbol).is_import())
            );
            let primitive_receiver =
                receiver_type.is_some_and(|ty| ty.is_primitive() && !ty.nullable());
            static_ordinary
                || object_method
                || behaviour_method
                || import_receiver
                || primitive_receiver
        }
        _ => false,
    }
}

impl ClassNormalization<'_, '_> {
    /// Whether the operand after `evaluated` can still be prepared. After an operand that only
    /// reads, `after_read` limits the preparations to operands that only read.
    pub(super) fn passes(&mut self, evaluated: &Expression<'_>, ctx: &TraverseCtx<'_, ()>) -> bool {
        if constant(evaluated, ctx) {
            return true;
        }
        if only_reads(evaluated, self.checked, &self.bindings) {
            self.after_read = true;
            return true;
        }
        false
    }
}

/// An operand whose evaluation runs no code and answers the same value wherever in the statement
/// it is evaluated: a literal, `this`, or a name that nothing writes.
pub(super) fn constant(expression: &Expression<'_>, ctx: &TraverseCtx<'_, ()>) -> bool {
    match expression {
        Expression::ParenthesizedExpression(inner) => constant(&inner.expression, ctx),
        Expression::TSAsExpression(inner) => constant(&inner.expression, ctx),
        Expression::TSSatisfiesExpression(inner) => constant(&inner.expression, ctx),
        Expression::TSTypeAssertion(inner) => constant(&inner.expression, ctx),
        Expression::TSNonNullExpression(inner) => constant(&inner.expression, ctx),
        Expression::NumericLiteral(_)
        | Expression::StringLiteral(_)
        | Expression::BooleanLiteral(_)
        | Expression::NullLiteral(_)
        | Expression::BigIntLiteral(_)
        | Expression::ThisExpression(_) => true,
        // A name without a symbol is a global of the host, which the project cannot write.
        Expression::Identifier(name) => name
            .reference_id
            .get()
            .and_then(|reference| ctx.scoping().get_reference(reference).symbol_id())
            .is_none_or(|symbol| !ctx.scoping().symbol_is_mutated(symbol)),
        _ => false,
    }
}

/// Whether evaluating the expression runs no code of the project and writes nothing: it holds no
/// call, construction, spread, assignment, update, `delete`, suspension point, `toString` run by a
/// conversion or read of a getter, and no construct that `source_action` does not know. Why
/// the getters are asked of the checker: a getter read on a class that a view also serves, and a
/// property read through the view that some class serves with a getter, stay property reads until
/// the lowering; only the others are calls by now.
pub fn only_reads(
    expression: &Expression<'_>,
    checked: &CheckedSource,
    bindings: &Bindings,
) -> bool {
    let mut scan = EffectScan {
        safe: true,
        checked,
        goal: Goal::OnlyReads(bindings),
    };
    scan.visit_expression(expression);
    scan.safe
}

/// A key snapshot remains valid across local rebinding, but any change through
/// an alias, including a hidden call, invalidates it.
pub(super) fn preserves_dictionaries(statement: &Statement<'_>, checked: &CheckedSource) -> bool {
    let mut scan = EffectScan {
        safe: true,
        checked,
        goal: Goal::Dictionaries,
    };
    scan.visit_statement(statement);
    scan.safe
}

enum Goal<'c> {
    OnlyReads(&'c Bindings),
    Dictionaries,
}

struct EffectScan<'c> {
    safe: bool,
    checked: &'c CheckedSource,
    goal: Goal<'c>,
}
impl EffectScan<'_> {
    fn take<'a>(&mut self, action: SourceAction<'_, 'a>) {
        self.safe &= match action {
            SourceAction::Nothing | SourceAction::Select => true,
            SourceAction::Arrow | SourceAction::Function => matches!(self.goal, Goal::OnlyReads(_)),
            SourceAction::Read(member) => match self.goal {
                Goal::OnlyReads(bindings) => !reads_getter(member, self.checked, bindings),
                Goal::Dictionaries => {
                    source_action::read_preserves_dictionaries(self.checked, member)
                }
            },
            SourceAction::WriteName(converted) => {
                matches!(self.goal, Goal::Dictionaries)
                    && converted
                        .is_none_or(|operand| !runs_primitive_conversion(self.checked, operand))
            }
            SourceAction::Convert(operands) => !operands
                .iter()
                .any(|operand| runs_primitive_conversion(self.checked, operand)),
            SourceAction::Call(_)
            | SourceAction::Construct
            | SourceAction::Write
            | SourceAction::WritePattern
            | SourceAction::Suspend => false,
        };
    }
}
impl<'a> Visit<'a> for EffectScan<'_> {
    fn visit_statement(&mut self, statement: &Statement<'a>) {
        // Iteration, disposal and class initialization can run code outside the
        // expressions visited below.
        if matches!(self.goal, Goal::Dictionaries)
            && (matches!(
                statement,
                Statement::ForOfStatement(_)
                    | Statement::ForInStatement(_)
                    | Statement::ClassDeclaration(_)
                    | Statement::WithStatement(_)
            ) || matches!(statement, Statement::VariableDeclaration(decl) if decl.kind.is_using()))
        {
            self.safe = false;
            return;
        }
        walk::walk_statement(self, statement);
    }
    fn visit_expression(&mut self, expression: &Expression<'a>) {
        // A dynamic key or a chain does not certify a registered getter.
        if matches!(self.goal, Goal::Dictionaries)
            && matches!(
                expression,
                Expression::ComputedMemberExpression(_)
                    | Expression::ChainExpression(_)
                    | Expression::ObjectExpression(_)
            )
        {
            self.safe = false;
            return;
        }
        self.take(source_action::action(expression));
        if self.safe {
            walk::walk_expression(self, expression);
        }
    }
    fn visit_chain_element(&mut self, element: &ChainElement<'a>) {
        self.take(source_action::chain_action(element));
        walk::walk_chain_element(self, element);
    }
    fn visit_binding_pattern(&mut self, pattern: &BindingPattern<'a>) {
        self.take(source_action::pattern_action(pattern));
        walk::walk_binding_pattern(self, pattern);
    }
    fn visit_for_statement_left(&mut self, left: &ForStatementLeft<'a>) {
        if let Some(target) = left.as_assignment_target() {
            self.take(source_action::loop_target_action(target));
        }
        walk::walk_for_statement_left(self, left);
    }
    // Iterating runs the code of a generator.
    fn visit_spread_element(&mut self, _: &SpreadElement<'a>) {
        self.safe = false;
    }
}

/// Whether the expression is a name, `this`, a literal, or a field or element read of such
/// expressions, and `only_reads`: evaluating it twice is evaluating it once. Why only these forms:
/// the lowering repeats it where it stands, and another form may need statements of its own.
pub fn repeatable_read(
    expression: &Expression<'_>,
    checked: &CheckedSource,
    bindings: &Bindings,
) -> bool {
    fn is_path(expression: &Expression<'_>) -> bool {
        match expression {
            Expression::ParenthesizedExpression(inner) => is_path(&inner.expression),
            Expression::TSAsExpression(inner) => is_path(&inner.expression),
            Expression::TSSatisfiesExpression(inner) => is_path(&inner.expression),
            Expression::TSNonNullExpression(inner) => is_path(&inner.expression),
            Expression::Identifier(_)
            | Expression::ThisExpression(_)
            | Expression::StringLiteral(_)
            | Expression::NumericLiteral(_) => true,
            Expression::StaticMemberExpression(member) => {
                !member.optional && is_path(&member.object)
            }
            Expression::ComputedMemberExpression(member) => {
                !member.optional && is_path(&member.object) && is_path(&member.expression)
            }
            _ => false,
        }
    }
    is_path(expression) && only_reads(expression, checked, bindings)
}

/// Whether the property read is served by a getter: one the checker resolved, or, through a view,
/// one of any class that implements the view.
pub fn reads_getter(
    member: &StaticMemberExpression<'_>,
    checked: &CheckedSource,
    bindings: &Bindings,
) -> bool {
    if checked
        .project_calls
        .getter_reads
        .contains_key(&typeudon_frontend_registration::site::Site::of_oxc(member))
    {
        return true;
    }
    bindings
        .view_field_read(member, checked)
        .is_some_and(|(view, read)| {
            checked.view_facts.views[&view]
                .implementations
                .values()
                .any(|members| {
                    matches!(
                        members.get(&read),
                        Some(
                            crate::hir::ViewTarget::Getter(_)
                                | crate::hir::ViewTarget::Accessors { .. }
                        )
                    )
                })
        })
}
