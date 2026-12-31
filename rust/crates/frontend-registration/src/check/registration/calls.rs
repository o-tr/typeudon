use super::super::class_keys::Member;
use super::super::inheritance::{above_in, below_in};
use super::super::this_binding::{self, This};
use super::*;
use crate::files::GlobalPosition as _;
use crate::wrappers;
pub use typeudon_frontend_check::check::registration::calls::use_symbol;
pub(crate) use typeudon_frontend_check::check::registration::calls::{
    holds_function, never_a_thenable, never_an_array,
};

use super::promise_destination::PromiseDestination;
use crate::check::regexp_constant::pattern_of_call;

mod json_makers;

type RetainedCallSource = (
    SourceOffset,
    crate::site::Site<crate::site::Expr>,
    [Option<crate::site::Site<crate::site::Ident>>; 2],
);

/// Checked object layout of a local that names the member call's receiver.
fn literal_storage_shape_for_call(
    source: &str,
    member: &MemberAccess,
    checked: &CheckedSource,
) -> Option<ShapeId> {
    use tsrs_ast::Kind;
    let expr = member.expression();
    if expr.kind() != Kind::Identifier {
        return None;
    }
    let site = crate::site::Site::of_tsrs_ident(source, expr)?;
    match checked
        .locals
        .local_types
        .get(&site)
        .and_then(|ty| ty.payload)
    {
        Some(crate::hir::PayloadKind::Object(shape)) => Some(shape),
        _ => None,
    }
}

/// The checked method token starts after any leading trivia.
pub(super) fn method_offset(source: &str, name: P<Node>) -> Option<SourceOffset> {
    Some(SourceOffset(tsrs_scanner::skip_trivia(
        source,
        name.global_pos()?,
    )))
}

pub(super) fn array_callback_method(
    checker: &mut Checker,
    methods: &[(P<Node>, ArrayCallbackMethod)],
    member: &MemberAccess,
    signature: P<tsrs_checker::Signature>,
) -> Option<ArrayCallbackMethod> {
    let declaration = signature.declaration()?;
    let &(_, method) = methods
        .iter()
        .find(|(candidate, _)| *candidate == declaration)?;
    member
        .symbol(checker)?
        .declarations()
        .iter()
        .all(|candidate| methods.contains(&(*candidate, method)))
        .then_some(method)
}

impl Registration<'_> {
    pub(super) fn register_promise_reject(&mut self, call: &ResolvedMemberCall) {
        if !self.is_promise_reject(call.signature.declaration(), call.callee) {
            return;
        }
        let member = &call.member;
        if let Some(site) = crate::site::Site::of_tsrs(self.input.text, member.name()) {
            self.checked.host_calls.promise_reject_calls.insert(site);
        }
        if let Some(site) = crate::site::Site::of_tsrs_call(self.input.text, call.node)
            && Self::returned_from_async(call.node, true)
        {
            self.checked.host_calls.returned_async_rejects.insert(site);
        }
        // The reason is evaluated before the waits, so the lowering holds it in a temporary.
        if let Some(reason) = call.node.as_call_expression().arguments().nodes().first()
            && !self.holds_opaque_value(*reason)
        {
            self.register_expression_type(*reason);
        }
    }

    /// Whether the expression is, or contains under an assertion, a value of type `unknown`. The
    /// lowering drops an assertion, so the value stays opaque and no typed temporary can hold it.
    fn holds_opaque_value(&mut self, root: P<Node>) -> bool {
        let mut pending = vec![(root, true)];
        while let Some((node, checked)) = pending.pop() {
            let inner = match node.kind() {
                Kind::AsExpression | Kind::TypeAssertionExpression => node.expression(),
                _ => Some(node),
            };
            if checked
                && let Some(inner) = inner
                && self.checker.type_at(inner).flags() == TypeFlags::Unknown
            {
                return true;
            }
            // The operand of `void` is not consumed, and an erased wrapper hands the state of
            // its own value to the expression it wraps.
            let erased = wrappers::is_outer_expression(node, wrappers::ANY);
            let children_checked = !(node.kind() == Kind::VoidExpression || erased && !checked);
            node.for_each_child(&mut |child| {
                // Type syntax is erased, so only the runtime expressions are searched.
                if !tsrs_ast::is_type_node(child) {
                    pending.push((child, children_checked));
                }
                false
            });
        }
        false
    }

    pub(super) fn register_promise_static(&mut self, call: &ResolvedMemberCall) {
        let Some(declaration) = call.signature.declaration() else {
            return;
        };
        if !self.host.library.promise_statics.contains(&declaration)
            || call.callee.kind() != Kind::PropertyAccessExpression
        {
            return;
        }
        let member = &call.member;
        // The member must be one of the global `Promise`'s own methods, not a project declaration
        // that merges into it or a member of another object.
        if self.host.core.promise_symbol.is_none()
            || self.checker.symbol_at(member.expression()) != self.host.core.promise_symbol
        {
            return;
        }
        let Some(declarations) = member
            .symbol(self.checker)
            .map(|symbol| symbol.declarations().to_vec())
            .filter(|declarations| {
                declarations
                    .iter()
                    .all(|declaration| self.host.library.promise_statics.contains(declaration))
            })
        else {
            return;
        };
        let resolve = self.host.library.declares_promise_resolve(&declarations);
        let combinator = self.host.library.promise_combinator(&declarations);
        let Some(offset) = crate::site::Site::of_tsrs(self.input.text, member.name()) else {
            return;
        };
        let identity_argument = resolve
            .then(|| self.promise_identity_argument(call.node))
            .flatten();
        let identity = identity_argument.is_some();
        if let Some(argument) = identity_argument {
            let ty = self.checker.type_at(argument);
            if nullability::may_be_undefined(ty) {
                self.checked.host_calls.absent_identity_calls.insert(offset);
            }
        }
        if resolve
            && !identity
            && let Some(site) = crate::site::Site::of_tsrs_call(self.input.text, call.node)
            && Self::returned_from_async(call.node, false)
        {
            self.checked.host_calls.returned_async_resolves.insert(site);
        }
        if resolve && let Some(target) = self.thenable_resolve(call.node) {
            self.checked
                .host_calls
                .thenable_resolves
                .insert(offset, target);
            return;
        }
        // `Promise.resolve(value)` of a thenable adopts its state, which a settled cell and the
        // lowering of an awaited one to `await value` do not do.
        if resolve
            && !identity
            && let [argument] = call.node.as_call_expression().arguments().nodes()
            && argument.kind() != Kind::SpreadElement
            && let ty = self.checker.type_at(*argument)
            && self.may_have_then(ty)
            && self.project.records.builtin_type(self.checker, ty)
                != Some(ValueType::builtin(crate::hir::BuiltinKind::Promise))
        {
            self.metadata_error.get_or_insert_with(|| {
                typeudon_hir::Unsupported::reject(
                    "Promise.resolve is supported only for a value that cannot be a thenable: a primitive or an object type with no `then`",
                )
            });
        }
        let calls = &mut self.checked.host_calls;
        if identity {
            calls.promise_identity_calls.insert(offset);
        }
        if resolve {
            calls.promise_resolve_calls.insert(offset);
            if !identity {
                let promise = self.checker.type_at(call.node);
                if let Some(value) = self.settled_cell_type(promise) {
                    self.checked
                        .host_calls
                        .resolved_values
                        .insert(offset, value);
                }
            }
        } else if let Some(combinator) = combinator {
            calls.promise_combinator_calls.insert(offset, combinator);
            self.register_held_combinator(call.node, combinator, offset);
            self.register_combinator(call.node, offset);
        }
    }

    /// A `Promise.all` or `Promise.race` over an array value: its Promise settles with what a cell
    /// holds for the call's own Promise type.
    fn register_held_combinator(
        &mut self,
        node: P<Node>,
        combinator: PromiseCombinator,
        site: crate::site::Site<crate::site::MemberName>,
    ) {
        let [argument] = node.as_call_expression().arguments().nodes() else {
            return;
        };
        let mut argument = *argument;
        argument = wrappers::skip_outer_expressions(argument, wrappers::ANY);
        if argument.kind() == Kind::ArrayLiteralExpression {
            return;
        }
        let ty = self.checker.type_at(node);
        let value = self.held_combinator_value(ty, combinator);
        self.checked.host_calls.held_combinators.insert(site, value);
    }

    /// The checked entry is selected from the source before callable views.
    /// This inventories only the registration's actual calls, not declared
    /// methods named "then". Neither an unselected declaration nor a refused
    /// plan publishes resolver metadata.
    pub(super) fn prepare_thenable_resolves(&mut self) {
        if self.thenables.is_empty() {
            return;
        }
        for &call in &self.input.registered_nodes {
            if self.checked.set_iterators.skip.contains(&call) {
                continue;
            }
            let Some(argument) = self.explicit_resolve_argument(call) else {
                continue;
            };
            let plan = self.explicit_thenable_plan(call, argument);
            self.thenable_plans.insert(call, plan);
        }
    }

    fn explicit_thenable_plan(
        &mut self,
        call: P<Node>,
        argument: P<Node>,
    ) -> Option<super::constructors::PreparedThenable> {
        let ty = self.checker.type_at(argument);
        let plan = self.thenable_plan(ty, argument, call)?;
        Some(super::constructors::PreparedThenable::Selected(plan))
    }

    /// Both the ordinary call and awaited-cell consumer use the same actual
    /// source occurrence and publish its validated resolver uses only once.
    pub(super) fn thenable_resolve(&mut self, call: P<Node>) -> Option<ThenableTarget> {
        use super::constructors::PreparedThenable;
        let prepared = match self.thenable_plans.remove(&call) {
            Some(prepared) => prepared,
            None => {
                let argument = self.explicit_resolve_argument(call)?;
                self.explicit_thenable_plan(call, argument)
            }
        };
        let result = match prepared {
            Some(PreparedThenable::Selected(plan)) => Some(self.publish_thenable_plan(&plan)),
            Some(PreparedThenable::Published(target)) => Some(target),
            None => None,
        };
        self.thenable_plans
            .insert(call, result.map(PreparedThenable::Published));
        result
    }

    /// One authored argument of the actual library's Promise.resolve, without
    /// spread. Both thenable adoption and Promise identity start here.
    fn explicit_resolve_argument(&mut self, call: P<Node>) -> Option<P<Node>> {
        if call.kind() != Kind::CallExpression
            || !self.is_promise_resolve(call.as_call_expression().expression())
        {
            return None;
        }
        let [argument] = call.as_call_expression().arguments().nodes() else {
            return None;
        };
        (argument.kind() != Kind::SpreadElement).then_some(*argument)
    }

    /// The argument of a call of Promise.resolve with one Promise operand, whatever the operand is.
    pub(super) fn promise_resolve_operand(&mut self, call: P<Node>) -> Option<P<Node>> {
        let argument = self.explicit_resolve_argument(call)?;
        let ty = self.checker.type_at(argument);
        let present = nullability::beside_undefined(ty);
        let promise = Some(ValueType::builtin(crate::hir::BuiltinKind::Promise));
        (!present.is_empty()
            && present
                .into_iter()
                .all(|member| self.project.records.builtin_type(self.checker, member) == promise))
        .then_some(argument)
    }

    /// The Promise that `Promise.resolve(promise)` returns as it is: the argument of a call whose
    /// one argument is a Promise held in a cell or the call of an async function that a
    /// kept destination holds, however many resolutions are written around it.
    /// Any other argument may be a thenable that the resolution adopts through a job.
    pub(super) fn promise_identity_argument(&mut self, call: P<Node>) -> Option<P<Node>> {
        let argument = self.promise_resolve_operand(call)?;
        if self.is_stored_cell(argument) {
            return Some(argument);
        }
        let mut inner = argument;
        loop {
            if wrappers::is_outer_expression(inner, wrappers::ANY)
                && let Some(next) = inner.expression()
            {
                inner = next;
            } else if let Some(next) = self.promise_resolve_operand(inner) {
                inner = next;
            } else {
                break;
            }
        }
        let declaration = (inner.kind() == Kind::CallExpression)
            .then(|| self.checker.get_resolved_signature_exported(inner))?
            .declaration()?;
        ((tsrs_ast::get_function_flags(Some(declaration)) == tsrs_ast::FunctionFlags::Async
            || self.is_promise_combinator(inner, declaration))
            && self.promise_destination(call) == PromiseDestination::Kept)
            .then_some(argument)
    }

    /// Whether `call`, whose signature is declared at `declaration`, is the global `Promise.all` or
    /// `Promise.race`; held, such a call is started where it is written, as an async call is.
    pub(super) fn is_promise_combinator(&mut self, call: P<Node>, declaration: P<Node>) -> bool {
        let Some(callee) = call.expression() else {
            return false;
        };
        if !self.host.library.promise_statics.contains(&declaration)
            || callee.kind() != Kind::PropertyAccessExpression
        {
            return false;
        }
        let member = callee.as_property_access_expression();
        self.host
            .library
            .promise_combinator(&[declaration])
            .is_some()
            && self.host.core.promise_symbol.is_some()
            && self.checker.symbol_at(member.expression()) == self.host.core.promise_symbol
    }

    pub(super) fn is_promise_reject(
        &mut self,
        declaration: Option<P<Node>>,
        callee: P<Node>,
    ) -> bool {
        self.host
            .is_promise_reject(self.checker, declaration, callee)
    }
    /// Whether `node`, alone or under erased wrappers, is the whole operand of a `return` of an
    /// async function: the nearest enclosing function is the one that returns the Promise. The
    /// returned Promise is adopted after the function's own statements have completed, so the
    /// waits that stand for the adoption follow every `finally` of the return; with `any_try` a
    /// `catch` would also see a rejection that the adoption raises outside the `try`.
    pub(super) fn returned_from_async(node: P<Node>, any_try: bool) -> bool {
        let parent = wrappers::outer(node, wrappers::ANY).parent();
        if parent.is_none_or(|parent| parent.kind() != Kind::ReturnStatement) {
            return false;
        }
        let mut owner = parent.and_then(|parent| parent.parent());
        while let Some(node) = owner {
            if node.kind() == Kind::TryStatement && any_try {
                return false;
            }
            if tsrs_ast::is_function_like_declaration(node) {
                return tsrs_ast::get_function_flags(Some(node)) == tsrs_ast::FunctionFlags::Async;
            }
            owner = node.parent();
        }
        false
    }

    /// `Promise.resolve`, by the identity of the global `Promise` and of the declaration.
    pub(super) fn is_promise_resolve(&mut self, callee: P<Node>) -> bool {
        if callee.kind() != Kind::PropertyAccessExpression {
            return false;
        }
        let member = callee.as_property_access_expression();
        self.host.core.promise_symbol.is_some()
            && self.checker.symbol_at(member.expression()) == self.host.core.promise_symbol
            && self.checker.symbol_at(member.name()).is_some_and(|symbol| {
                self.host
                    .library
                    .declares_promise_resolve(symbol.declarations())
            })
    }
    pub(super) fn register_promise_then(
        &mut self,
        call: &ResolvedMemberCall,
        origins: &mut HashMap<P<Node>, bool>,
    ) {
        let member = &call.member;
        let Some(is_catch) = self.host.library.promise_handler_is_catch(
            self.checker,
            call.signature.declaration(),
            member,
        ) else {
            return;
        };
        if !self.promise_origin(member.expression(), origins) {
            return;
        }
        self.register_then_cell(member.expression(), member.name());
        self.reject_widened_then(call.node);
        self.reject_unadopted_handler_results(call.node);
        if !is_catch {
            self.reject_unrepresented_handler_parameter(call.node, member.expression());
        }
        if let Some(site) = crate::site::Site::of_tsrs(self.input.text, member.name()) {
            let calls = if is_catch {
                &mut self.checked.host_calls.promise_catch_calls
            } else {
                &mut self.checked.host_calls.promise_then_calls
            };
            calls.insert(site);
        }
        for (index, argument) in call.node.arguments().iter().enumerate() {
            let mut callback = *argument;
            callback = wrappers::skip_outer_expressions(callback, wrappers::PARENTHESES);
            if callback.kind() != Kind::ArrowFunction {
                continue;
            }
            let Some(site) = crate::site::Site::of_tsrs_node(self.input.text, callback) else {
                continue;
            };
            let assigned = self.input.assigned(self.checker);
            self.handler_cells(callback, assigned);
            let rejection_reason = (is_catch && index == 0) || (!is_catch && index == 1);
            self.placing(callback, |this| {
                match promise_callback_signature(
                    this.checker,
                    callback,
                    SignatureContext {
                        udon_int: this.host.core.udon_int,
                        array_targets: this.host.core.array_targets,
                        assigned,
                        source_shapes: &this.project.source_shapes,
                        records: &this.project.records,
                        return_carriers: this.returns,
                    },
                    rejection_reason,
                ) {
                    Ok(mut signature) => {
                        if !rejection_reason
                            && let Some(parameter) = signature.parameters.first_mut()
                            && let Some(name) =
                                callback.parameters().first().and_then(|param| param.name())
                        {
                            parameter.ty = this.strict_scalar_presence(name, false, parameter.ty);
                        }
                        this.checked
                            .host_calls
                            .promise_callbacks
                            .insert(site, signature);
                        if this.thenables.is_empty() {
                            this.checked.host_calls.thenable_free_callbacks.insert(site);
                        }
                    }
                    Err(error) => {
                        this.metadata_error.get_or_insert(error);
                    }
                }
            });
        }
    }

    pub(super) fn promise_origin(
        &mut self,
        mut value: P<Node>,
        cache: &mut HashMap<P<Node>, bool>,
    ) -> bool {
        let mut visited = Vec::new();
        let proven = loop {
            // These wrappers are erased from the program and change nothing Node computes.
            value = wrappers::skip_outer_expressions(value, wrappers::ANY);
            if let Some(&known) = cache.get(&value) {
                break known;
            }
            if self.is_stored_cell(value) {
                break true;
            }
            if value.kind() != Kind::CallExpression {
                break false;
            }
            visited.push(value);
            let signature = self.checker.get_resolved_signature_exported(value);
            let Some(declaration) = signature.declaration() else {
                break false;
            };
            if tsrs_ast::get_function_flags(Some(declaration)) == tsrs_ast::FunctionFlags::Async {
                break true;
            }
            if self.is_promise_reject(Some(declaration), value.as_call_expression().expression())
                || self.is_promise_resolve(value.as_call_expression().expression())
            {
                break true;
            }
            if Some(declaration) != self.host.library.promise_then
                && Some(declaration) != self.host.library.promise_catch
            {
                break false;
            }
            let callee = value.as_call_expression().expression();
            if callee.kind() != Kind::PropertyAccessExpression {
                break false;
            }
            let member = callee.as_property_access_expression();
            let Some(symbol) = self.checker.symbol_at(member.name()) else {
                break false;
            };
            if symbol.declarations() != [declaration] {
                break false;
            }
            value = member.expression();
        };
        for node in visited {
            cache.insert(node, proven);
        }
        proven
    }

    pub(super) fn register_identifier_call(&mut self, node: P<Node>, callee: P<Node>) {
        let parse_int_declarations = &self.host.library.parse_int_declarations;
        let parse_float_declarations = &self.host.library.parse_float_declarations;
        let global_predicate_declarations = &self.host.library.global_predicate_declarations;
        let boolean_call_declarations = &self.host.library.boolean_call_declarations;
        let number_signatures = &self.host.library.number_signatures;
        let bigint_signatures = &self.host.library.bigint_signatures;
        let udon_int = self.host.core.udon_int;
        let number_symbol = self.host.core.number_symbol;
        let bigint_symbol = self.host.core.bigint_symbol;
        let parse_int_symbol = self.host.core.parse_int_symbol;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        if callee.kind() == Kind::Identifier {
            let signature = checker.get_resolved_signature_exported(node);
            if self.host.string_call(checker, node, callee)
                && let Some(site) = crate::site::Site::of_tsrs_call(source, node)
            {
                checked.host_calls.string_calls.insert(site);
            }
            if parse_int_symbol.is_some()
                && checker.symbol_at(callee) == parse_int_symbol
                && signature
                    .declaration()
                    .is_some_and(|declaration| parse_int_declarations.contains(&declaration))
                // Why only a number: an absent radix is the same as zero, which `undefined` or a
                // union with it must reach as such, and the helper reads a `number`.
                && node.arguments().get(1).is_none_or(|radix| {
                    checker
                        .type_at(*radix)
                        .flags()
                        .intersects(TypeFlags::Number | TypeFlags::NumberLiteral)
                })
                && let Some(site) = crate::site::Site::of_tsrs_call(source, node)
            {
                checked.host_calls.parse_int_calls.insert(site);
            }
            // The declaration is the library's own, so a project function named `parseFloat` is not it.
            if signature
                .declaration()
                .is_some_and(|declaration| parse_float_declarations.contains(&declaration))
                && let Some(site) = crate::site::Site::of_tsrs_call(source, node)
            {
                checked.host_calls.parse_float_calls.insert(site);
            }
            // The declaration is the library's own, so a project function named `isNaN` is not it.
            if let Some(&(_, predicate)) = signature.declaration().and_then(|declaration| {
                global_predicate_declarations
                    .iter()
                    .find(|(candidate, _)| *candidate == declaration)
            }) && let Some(site) = crate::site::Site::of_tsrs_call(source, node)
            {
                checked
                    .host_calls
                    .global_predicate_calls
                    .insert(site, predicate);
            }
            // `Boolean(value)` of the library's own `Boolean`, not a project function of that name.
            if node.arguments().len() == 1
                && signature
                    .declaration()
                    .is_some_and(|declaration| boolean_call_declarations.contains(&declaration))
                && let Some(site) = crate::site::Site::of_tsrs_call(source, node)
            {
                checked.host_calls.boolean_calls.insert(site);
            }
            if number_symbol.is_some()
                && checker.symbol_at(callee) == number_symbol
                && signature
                    .declaration()
                    .is_some_and(|d| number_signatures.contains(&d))
                && let Some(site) = crate::site::Site::of_tsrs_call(source, node)
            {
                checked.host_calls.number_calls.insert(site);
                if let Some(argument) = node.arguments().first().copied() {
                    let ty = checker.type_at(argument);
                    if converts_through_text(ty, udon_int) {
                        checked.host_calls.number_of_bigint_calls.insert(site);
                    }
                }
            }
            if bigint_symbol.is_some()
                && checker.symbol_at(callee) == bigint_symbol
                && signature
                    .declaration()
                    .is_some_and(|d| bigint_signatures.contains(&d))
                && let Some(site) = crate::site::Site::of_tsrs_call(source, node)
            {
                let parent = wrappers::outer(node, wrappers::PARENTHESES).parent();
                let native = parent
                    .filter(|p| {
                        matches!(p.kind(), Kind::AsExpression | Kind::TypeAssertionExpression)
                    })
                    .is_some_and(|p| {
                        p.type_node()
                            .is_some_and(|ty| is_udon_int(checker.type_at(ty), udon_int))
                            && !crate::check::held_as::bigint::widened_by_assertion(
                                checker, p, udon_int,
                            )
                    });
                checked.host_calls.bigint_calls.insert(
                    site,
                    if native {
                        crate::hir::BigIntRepresentation::NativeInt32
                    } else {
                        crate::hir::BigIntRepresentation::DecimalString
                    },
                );
            }
            self.record_function_call(node);
        }
    }
    /// A call of a project function declared once, recorded by the span of the call: the lowering
    /// finds the function by it. A tagged template is the call of its tag.
    pub(super) fn record_function_call(&mut self, node: P<Node>) {
        let function_declarations = &self.input.function_declarations;
        let left_out = &self.input.left_out_functions;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        let recorded = |declaration: P<Node>| {
            function_declarations.contains(&declaration) || left_out.contains(&declaration)
        };
        // Why the signature first: most calls run no such function, and the owner reads the
        // program.
        if checker
            .get_resolved_signature_exported(node)
            .declaration()
            .is_some_and(recorded)
            && let Some(declaration) = self.calls.of(checker, &self.input.source_nodes, node)
            && recorded(declaration)
            && let Some(site) = crate::site::Site::of_tsrs_call(source, node)
            && let Some(name) = declaration.name()
            && let Some(name_start) = name.global_pos()
        {
            let target = crate::hir::FunctionId(tsrs_scanner::skip_trivia(source, name_start));
            let selection = if site.instance() == 0
                && function_declarations.contains(&declaration)
                && declaration.kind() == Kind::FunctionDeclaration
                && declaration
                    .parent()
                    .is_some_and(|parent| parent.kind() == Kind::SourceFile)
                && declaration.type_parameters().is_empty()
            {
                crate::check::ProjectFunctionCall::Ordinary(target)
            } else {
                crate::check::ProjectFunctionCall::Other(target)
            };
            checked.project_calls.function_calls.insert(site, selection);
        }
    }
    pub(super) fn register_array_from(
        &mut self,
        node: P<Node>,
        callee: P<Node>,
        signature: P<tsrs_checker::Signature>,
    ) {
        let array_from_signatures = &self.host.library.array_from_signatures;
        let array_targets = self.host.core.array_targets;
        let udon_int = self.host.core.udon_int;
        let source_shapes = &self.project.source_shapes;
        let records = &self.project.records;
        let array_constructor_symbol = self.host.core.array_constructor_symbol;
        let Some(member) = self.member(callee) else {
            return;
        };
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        if array_constructor_symbol.is_some()
            && member.expression().kind() == Kind::Identifier
            && checker.symbol_at(member.expression()) == array_constructor_symbol
            && let Some(declaration) = signature.declaration()
            && array_from_signatures.contains(&declaration)
            && member.symbol(checker).is_some_and(|symbol| {
                !symbol.declarations().is_empty()
                    && symbol
                        .declarations()
                        .iter()
                        .all(|d| array_from_signatures.contains(d))
            })
            && let Some(call_site) = crate::site::Site::of_tsrs_call(source, node)
            && let Some(expr_site) = crate::site::Site::of_tsrs_expr(source, node)
        {
            // The call shares its start with the call it is the receiver of, so the length fact is
            // keyed by the member name.
            let member_offset = crate::site::Site::of_tsrs(source, member.name());
            checked.host_calls.array_from_calls.insert(call_site);
            // A project array copies to an array of the same element kind.
            let arguments = node.as_call_expression().arguments().nodes();
            if let [object, callback] = arguments
                && object.kind() == Kind::ObjectLiteralExpression
                && matches!(
                    written_function(*callback).kind(),
                    Kind::ArrowFunction | Kind::Identifier | Kind::PropertyAccessExpression
                )
            {
                let result_type = checker.type_at(node);
                if let Some(result) = convert_callback_results(
                    checker,
                    checked,
                    node,
                    written_function(*callback),
                    array_targets,
                    udon_int,
                    source_shapes,
                    records,
                    source,
                ) && let Some(member_offset) = member_offset
                {
                    checked
                        .host_calls
                        .array_from_length_calls
                        .insert(member_offset, result);
                } else if let Ok(kind) = array_kind(
                    checker,
                    result_type,
                    array_targets,
                    udon_int,
                    source_shapes,
                    records,
                ) && !array_elements_admit_undefined(
                    checker,
                    result_type,
                    array_targets,
                    udon_int,
                ) && let Some(member_offset) = member_offset
                {
                    checked
                        .host_calls
                        .array_from_length_calls
                        .insert(member_offset, ValueType::array(kind));
                }
            }
            if let [argument] = arguments {
                let source_type = checker.type_at(*argument);
                if let Some(kind) = records.set_type(checker, source_type) {
                    checked
                        .host_calls
                        .set_to_array_calls
                        .insert(call_site, kind);
                }
                let result_type = checker.type_at(node);
                if source_type
                    .flags()
                    .intersects(TypeFlags::String | TypeFlags::StringLiteral)
                    && let Ok(kind) = array_kind(
                        checker,
                        result_type,
                        array_targets,
                        udon_int,
                        source_shapes,
                        records,
                    )
                {
                    checked.arrays.array_types.insert(expr_site, kind);
                    checked.host_calls.string_to_array_calls.insert(call_site);
                }
                if let (Ok(from), Ok(to)) = (
                    array_kind(
                        checker,
                        source_type,
                        array_targets,
                        udon_int,
                        source_shapes,
                        records,
                    ),
                    array_kind(
                        checker,
                        result_type,
                        array_targets,
                        udon_int,
                        source_shapes,
                        records,
                    ),
                ) && from == to
                {
                    checked.host_calls.array_copy_calls.insert(call_site);
                }
                // `matchAll` is lowered to the array of its matches; `Array.from` copies it.
                if records.is_regexp_string_iterator(source_type)
                    && array_kind(
                        checker,
                        result_type,
                        array_targets,
                        udon_int,
                        source_shapes,
                        records,
                    )
                    .is_ok()
                {
                    checked.host_calls.array_copy_calls.insert(call_site);
                }
            }
        }
    }
    /// `Array.isArray(value)` is a constant when the static type of `value` is an array or a type
    /// that cannot be one. A union with an array, `unknown` and `any` do not decide it.
    pub(super) fn register_array_is_array(
        &mut self,
        node: P<Node>,
        callee: P<Node>,
        signature: P<tsrs_checker::Signature>,
    ) {
        let array_is_array_signatures = &self.host.library.array_is_array_signatures;
        let array_constructor_symbol = self.host.core.array_constructor_symbol;
        let array_targets = self.host.core.array_targets;
        let Some(member) = self.member(callee) else {
            return;
        };
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        let arguments = node.as_call_expression().arguments().nodes();
        if array_constructor_symbol.is_some()
            && member.expression().kind() == Kind::Identifier
            && checker.symbol_at(member.expression()) == array_constructor_symbol
            && let Some(declaration) = signature.declaration()
            && array_is_array_signatures.contains(&declaration)
            && let [argument] = arguments
            && let Some(site) = crate::site::Site::of_tsrs_call(source, node)
        {
            // Why the declared type: the value may be of any kind the place holds by now.
            let decided = declared_types::declared_value(checker, *argument).and_then(|ty| {
                if arrays::is_canonical(ty, array_targets) {
                    Some(true)
                } else {
                    never_an_array(ty).then_some(false)
                }
            });
            if let Some(decided) = decided {
                checked
                    .host_calls
                    .array_is_array_calls
                    .insert(site, decided);
            }
        }
    }
    /// `Array.of(a, b, ...)` is the array of its arguments, unlike `Array(7)`, which makes seven
    /// holes: it is recorded with the element kind of the array type the call has.
    pub(super) fn register_array_of(
        &mut self,
        node: P<Node>,
        callee: P<Node>,
        signature: P<tsrs_checker::Signature>,
    ) {
        let array_of_signatures = &self.host.library.array_of_signatures;
        let array_constructor_symbol = self.host.core.array_constructor_symbol;
        let array_targets = self.host.core.array_targets;
        let udon_int = self.host.core.udon_int;
        let source_shapes = &self.project.source_shapes;
        let records = &self.project.records;
        let Some(member) = self.member(callee) else {
            return;
        };
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        if array_constructor_symbol.is_some()
            && member.expression().kind() == Kind::Identifier
            && checker.symbol_at(member.expression()) == array_constructor_symbol
            && let Some(declaration) = signature.declaration()
            && array_of_signatures.contains(&declaration)
            && member
                .symbol(checker)
                .is_some_and(|symbol| symbol.declarations().contains(&declaration))
            && let Some(expr_site) = crate::site::Site::of_tsrs_expr(source, node)
            && let Some(call_site) = crate::site::Site::of_tsrs_call(source, node)
        {
            let ty = checker.type_at(node);
            if let Ok(kind) =
                array_kind(checker, ty, array_targets, udon_int, source_shapes, records)
            {
                checked.arrays.array_types.insert(expr_site, kind);
                checked.host_calls.array_of_calls.insert(call_site);
            }
        }
    }
    /// Records that a call resolves to the default library's `RegExp.prototype.test`, keyed by
    /// the call's start. The checker already resolved the callee and signature; the lowering uses
    /// this fact only for a literal receiver when the typed RegExp path is selected.
    /// Records a `index`, `input` or `groups` read of a default-library match array, told by the
    /// declaration the property resolves to.
    /// Records an authenticated default-library `new RegExp(pattern[, flags])` whose arguments
    /// are string literals.
    pub(super) fn register_regexp_value_member(&mut self, node: P<Node>) {
        if node.kind() != Kind::PropertyAccessExpression {
            return;
        }
        let name = node.as_property_access_expression().name();
        if name.kind() != Kind::Identifier {
            return;
        }
        let Some(symbol) = super::super::called_body::declared_symbol(self.checker, node) else {
            return;
        };
        let declarations = symbol.declarations();
        if declarations.is_empty() {
            return;
        }
        let found = self
            .host
            .library
            .regexp_value_members
            .iter()
            .find(|(_, members)| {
                declarations
                    .iter()
                    .all(|declaration| members.contains(declaration))
            })
            .map(|(member, _)| *member);
        if let Some(member) = found
            && let Some(site) = crate::site::Site::of_tsrs(self.input.text, name)
        {
            self.checked.regexp_value_members.insert(site, member);
        }
    }

    pub(super) fn register_regexp_value_construction(&mut self, node: P<Node>) {
        let is_new = node.kind() == Kind::NewExpression;
        if !is_new && node.kind() != Kind::CallExpression {
            return;
        }
        let Some(callee) = node.expression() else {
            return;
        };
        if self.host.core.regexp_constructor_symbol.is_none()
            || self.checker.symbol_at(callee) != self.host.core.regexp_constructor_symbol
        {
            return;
        }
        let arguments = if is_new {
            let new = node.as_new_expression();
            if new.type_arguments().is_some() {
                return;
            }
            let Some(arguments) = new.arguments() else {
                return;
            };
            arguments.nodes()
        } else {
            let call = node.as_call_expression();
            if call.type_arguments().is_some() {
                return;
            }
            call.arguments().nodes()
        };
        if arguments.is_empty()
            || arguments.len() > 2
            || !arguments.iter().all(|argument| {
                argument.kind() == Kind::StringLiteral
                    || self
                        .checker
                        .type_at(*argument)
                        .flags()
                        .intersects(TypeFlags::String | TypeFlags::StringLiteral)
            })
        {
            return;
        }
        if is_new {
            if let Some(site) = crate::site::Site::of_tsrs_node(self.input.text, node) {
                self.checked.regexp_value_constructions.insert(site);
            }
        } else if let Some(site) = crate::site::Site::of_tsrs_call(self.input.text, node) {
            self.checked.regexp_value_call_constructions.insert(site);
        }
    }

    pub(super) fn register_library_array_type_reference(&mut self, node: P<Node>) {
        let name = match node.kind() {
            Kind::TypeReference => node.as_type_reference_node().type_name(),
            Kind::ExpressionWithTypeArguments => {
                node.as_expression_with_type_arguments().expression()
            }
            _ => return,
        };
        if name.kind() != Kind::Identifier {
            return;
        }
        let Some(symbol) = self.checker.symbol_at(name) else {
            return;
        };
        let declarations = symbol.declarations();
        if declarations.is_empty()
            || !declarations
                .iter()
                .all(|declaration| self.host.library.array_declarations.contains(declaration))
        {
            return;
        }
        if let Some(site) =
            crate::site::Site::<crate::site::Ident>::of_tsrs_ident(self.input.text, name)
        {
            self.checked.library_array_type_references.insert(site);
        }
    }

    pub(super) fn register_regexp_metadata_read(&mut self, node: P<Node>) {
        // `match["index"]` reads the member `match.index` does, and is written so after the check.
        let (name, spelled) = match node.kind() {
            Kind::PropertyAccessExpression => (
                node.as_property_access_expression().name(),
                Kind::Identifier,
            ),
            Kind::ElementAccessExpression => (
                node.as_element_access_expression().argument_expression(),
                Kind::StringLiteral,
            ),
            _ => return,
        };
        if name.kind() != spelled {
            return;
        }
        let Some(symbol) = self.checker.get_symbol_at_location_exported(name) else {
            return;
        };
        let declarations = symbol.declarations();
        if declarations.is_empty() {
            return;
        }
        let all_in = |members: &[P<Node>]| {
            declarations
                .iter()
                .all(|declaration| members.contains(declaration))
        };
        let member = if all_in(&self.host.library.regexp_metadata_index) {
            crate::check::RegexpMetadataMember::Index
        } else if all_in(&self.host.library.regexp_metadata_input) {
            crate::check::RegexpMetadataMember::Input
        } else if all_in(&self.host.library.regexp_metadata_groups) {
            crate::check::RegexpMetadataMember::Groups
        } else {
            return;
        };
        if let Some(site) = crate::site::Site::of_tsrs(self.input.text, name) {
            self.checked.regexp_metadata_reads.insert(site, member);
        }
    }

    pub(super) fn register_regexp_library_call(&mut self, call: &ResolvedMemberCall) {
        let Some(declaration) = call.signature.declaration() else {
            return;
        };
        if !self.host.library.regexp_tests.contains(&declaration) {
            return;
        }
        if let Some(site) = crate::site::Site::of_tsrs_call(self.input.text, call.node) {
            self.checked.regexp_library_tests.insert(site);
            self.register_regexp_constant(call.node, call.member.expression());
        }
    }

    pub(super) fn register_regexp_exec_call(&mut self, call: &ResolvedMemberCall) {
        let Some(declaration) = call.signature.declaration() else {
            return;
        };
        if !self.host.library.regexp_execs.contains(&declaration) {
            return;
        }
        if let Some(site) = crate::site::Site::of_tsrs_call(self.input.text, call.node) {
            self.checked.regexp_library_execs.insert(site);
            self.register_regexp_constant(call.node, call.member.expression());
        }
    }

    /// Records the literal the pattern argument of the string method call `node` always holds.
    fn register_regexp_constant_argument(&mut self, node: P<Node>) {
        if let Some(&argument) = node.as_call_expression().arguments().nodes().first() {
            self.register_regexp_constant(node, argument);
        }
    }

    /// Records the literal `pattern` always holds for the call `node`, if it is one.
    fn register_regexp_constant(&mut self, node: P<Node>, pattern: P<Node>) {
        if let Some(constant) = pattern_of_call(
            self.checker,
            self.input.text,
            &self.host.library,
            &self.input.source_nodes,
            node,
            pattern,
        ) && let Some(site) = crate::site::Site::of_tsrs_call(self.input.text, node)
        {
            self.checked.regexp_constant_patterns.insert(site, constant);
        }
    }

    fn register_regexp_value_pattern(&mut self, call: &ResolvedMemberCall) {
        let node = call.node.as_call_expression();
        let Some(argument) = node.arguments().nodes().first().copied() else {
            return;
        };
        let ty = self.checker.type_at(argument);
        let Some(shape) = self.project.records.regexp_value_shape_of(ty) else {
            return;
        };
        if let Some(site) =
            crate::site::Site::<crate::site::Expr>::of_tsrs_expr(self.input.text, argument)
        {
            self.checked
                .locals
                .expression_types
                .insert(site, crate::hir::ValueType::object(shape));
        }
    }

    pub(super) fn register_regexp_string_search_call(&mut self, call: &ResolvedMemberCall) {
        self.register_regexp_value_pattern(call);
        let Some(declaration) = call.signature.declaration() else {
            return;
        };
        if !self
            .host
            .library
            .regexp_string_searches
            .contains(&declaration)
        {
            return;
        }
        if let Some(site) = crate::site::Site::of_tsrs_call(self.input.text, call.node) {
            self.checked.regexp_string_searches.insert(site);
            self.register_regexp_constant_argument(call.node);
        }
    }

    pub(super) fn register_regexp_string_replace_call(&mut self, call: &ResolvedMemberCall) {
        self.register_regexp_value_pattern(call);
        let Some(declaration) = call.signature.declaration() else {
            return;
        };
        if !self
            .host
            .library
            .regexp_string_replaces
            .contains(&declaration)
        {
            return;
        }
        if let Some(site) = crate::site::Site::of_tsrs_call(self.input.text, call.node) {
            self.checked.regexp_string_replaces.insert(site);
            self.register_regexp_constant_argument(call.node);
            self.register_replace_callback_parameters(call.node);
            if self
                .checked
                .regexp_constant_patterns
                .get(&site)
                .is_none_or(|constant| !constant.acts_as_literal)
                && self.regexp_value_callback_call(call)
            {
                self.checked.regexp_value_replace_callbacks.insert(site);
            }
        }
    }

    /// Records what the checker types the unannotated parameters of a written replacement
    /// callback as.
    fn register_replace_callback_parameters(&mut self, node: P<Node>) {
        let Some(&replacement) = node.as_call_expression().arguments().nodes().get(1) else {
            return;
        };
        let callback = tsrs_ast::skip_parentheses(replacement);
        if !is_written_function(callback) {
            return;
        }
        for &parameter in callback.parameters() {
            let Some(name) = parameter
                .name()
                .filter(|name| name.kind() == Kind::Identifier && parameter.type_node().is_none())
            else {
                continue;
            };
            let ty = self.checker.type_at(name);
            let present = self.checker.get_non_nullable_type(ty);
            let held = if present.flags().intersects(TypeFlags::String) {
                if ty == present {
                    ReplaceParameterType::String
                } else {
                    ReplaceParameterType::StringOrUndefined
                }
            } else if ty.flags().intersects(TypeFlags::Number) {
                ReplaceParameterType::Number
            } else {
                continue;
            };
            if let Some(site) =
                crate::site::Site::<crate::site::Ident>::of_tsrs_node(self.input.text, name)
            {
                self.checked.regexp_callback_parameters.insert(site, held);
            }
        }
    }

    fn regexp_value_callback_call(&mut self, call: &ResolvedMemberCall) -> bool {
        let node = call.node.as_call_expression();
        let arguments = node.arguments().nodes();
        if arguments.len() != 2 || !is_written_function(tsrs_ast::skip_parentheses(arguments[1])) {
            return false;
        }
        let ty = self.checker.type_at(arguments[0]);
        let present = self.checker.get_non_nullable_type(ty);
        self.project.records.is_regexp_value(present)
    }

    pub(super) fn register_regexp_string_replace_all_call(&mut self, call: &ResolvedMemberCall) {
        self.register_regexp_value_pattern(call);
        let Some(declaration) = call.signature.declaration() else {
            return;
        };
        if !self
            .host
            .library
            .regexp_string_replace_alls
            .contains(&declaration)
        {
            return;
        }
        if let Some(site) = crate::site::Site::of_tsrs_call(self.input.text, call.node) {
            self.checked.regexp_string_replace_alls.insert(site);
            self.register_regexp_constant_argument(call.node);
            self.register_replace_callback_parameters(call.node);
            if self
                .checked
                .regexp_constant_patterns
                .get(&site)
                .is_none_or(|constant| !constant.acts_as_literal)
                && self.regexp_value_callback_call(call)
            {
                self.checked.regexp_value_replace_callbacks.insert(site);
            }
        }
    }

    pub(super) fn register_regexp_string_split_call(&mut self, call: &ResolvedMemberCall) {
        self.register_regexp_value_pattern(call);
        let Some(declaration) = call.signature.declaration() else {
            return;
        };
        if !self
            .host
            .library
            .regexp_string_splits
            .contains(&declaration)
        {
            return;
        }
        if let Some(site) = crate::site::Site::of_tsrs_call(self.input.text, call.node) {
            self.checked.regexp_string_splits.insert(site);
            self.register_regexp_constant_argument(call.node);
        }
    }

    pub(super) fn register_regexp_string_match_call(&mut self, call: &ResolvedMemberCall) {
        self.register_regexp_value_pattern(call);
        let Some(declaration) = call.signature.declaration() else {
            return;
        };
        if !self
            .host
            .library
            .regexp_string_matches
            .contains(&declaration)
        {
            return;
        }
        if let Some(site) = crate::site::Site::of_tsrs_call(self.input.text, call.node) {
            self.checked.regexp_string_matches.insert(site);
            self.register_regexp_constant_argument(call.node);
        }
    }

    pub(super) fn register_regexp_string_match_all_call(&mut self, call: &ResolvedMemberCall) {
        self.register_regexp_value_pattern(call);
        let Some(declaration) = call.signature.declaration() else {
            return;
        };
        if !self
            .host
            .library
            .regexp_string_match_alls
            .contains(&declaration)
        {
            return;
        }
        if let Some(site) = crate::site::Site::of_tsrs_call(self.input.text, call.node) {
            self.checked.regexp_string_match_alls.insert(site);
            self.register_regexp_constant_argument(call.node);
        }
    }

    fn register_literal_object_call(&mut self, call: &ResolvedMemberCall) {
        let records = &self.project.records;
        let udon_int = self.host.core.udon_int;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        let member = &call.member;
        let receiver_type = call.receiver_type;
        if checked.accessors.literal_methods.is_empty() {
            return;
        }
        let Some(shape) = literal_storage_shape_for_call(source, member, checked)
            .or_else(|| records.shape(checker, receiver_type, udon_int))
        else {
            return;
        };
        let actual = self
            .calls
            .retained_literal_method(
                checker,
                &self.input.source_nodes,
                tsrs_ast::skip_parentheses(call.callee),
                member.expression(),
                &member.name_text(),
            )
            .and_then(|declaration| {
                let identity = method_offset(source, declaration.name()?)?;
                let owner = declaration.parent()?;
                let literal = crate::site::Site::of_tsrs_expr(source, owner)?;
                let storage = match crate::check::value_flow::sink(
                    crate::check::value_flow::unwrapped(owner),
                ) {
                    crate::check::value_flow::Sink::Initializes(binding) => binding
                        .name()
                        .and_then(|name| crate::site::Site::of_tsrs_ident(source, name)),
                    _ => None,
                };
                let receiver = checker
                    .get_symbol_at_location_exported(member.expression())
                    .and_then(|symbol| symbol.value_declaration())
                    .and_then(|binding| binding.name())
                    .and_then(|name| crate::site::Site::of_tsrs_ident(source, name));
                Some((identity, literal, [storage, receiver]))
            });
        if let Some(actual) = actual {
            self.record_literal_target(call.node, member, shape, actual);
        } else if member.symbol(checker).is_some_and(|symbol| {
            symbol.declarations().iter().any(|&declaration| {
                tsrs_ast::is_method_declaration(declaration)
                    && declaration
                        .parent()
                        .is_some_and(tsrs_ast::is_object_literal_expression)
            })
        }) && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked.project_calls.unproven_literal_calls.insert(site);
        }
    }

    pub(super) fn record_literal_target(
        &mut self,
        call: P<Node>,
        member: &MemberAccess,
        shape: ShapeId,
        (authored, literal, storage): RetainedCallSource,
    ) {
        let source = self.input.text;
        let checked = &mut *self.checked;
        let Some(site) = crate::site::Site::of_tsrs(source, member.name()) else {
            return;
        };
        let method = self.environment.method_use(
            crate::site::Site::of_tsrs_call(source, call).map(|call| call.instance()),
            method_offset(source, member.name()),
        );
        self.pending_retained_calls.push(PendingRetainedCall {
            site,
            literal,
            authored,
            target: ObjectMethodTarget {
                shape,
                method: method.checked_offset(authored),
            },
            existing_layout: checked.accessors.literal_methods.get(&authored) == Some(&shape),
            storage,
        });
    }

    /// The receiver graph was checked at the original member occurrence.
    /// Only the final physical allocation and its own registered method may
    /// finish this receipt; the contextual signature alone cannot.
    pub(super) fn finish_retained_object_calls(&mut self) {
        let checked = &mut *self.checked;
        for pending in std::mem::take(&mut self.pending_retained_calls) {
            let printable = pending.storage.iter().flatten().any(|site| {
                checked
                    .locals
                    .printable_record_storage
                    .get(site)
                    .is_some_and(|projection| {
                        projection.retains_ordinary_method(pending.target.shape, pending.authored)
                    })
            });
            if (pending.existing_layout || printable)
                && checked.object_facts.record_literals.get(&pending.literal)
                    == Some(&pending.target.shape)
                && checked.accessors.literal_methods.get(&pending.authored)
                    == Some(&pending.target.shape)
            {
                checked
                    .project_calls
                    .object_method_calls
                    .insert(pending.site, pending.target);
            }
        }
    }

    /// Refuses a literal whose method has no function value where the property that holds it can
    /// be tested for a value. Why at the literal: each presence test, optional call and `typeof`
    /// would otherwise read an empty slot. A property that always holds a function is read only by
    /// a use that `RecordCallables::allows_storage` decides.
    pub(super) fn refuse_unstored_literal_methods(&mut self) {
        let source = self.input.text;
        let nodes = &self.input.source_nodes;
        let mut callables = super::super::value_methods::RecordCallables::new(self.checker, nodes);
        for &literal in nodes
            .iter()
            .filter(|node| tsrs_ast::is_object_literal_expression(**node))
        {
            let Some(shape) = crate::site::Site::of_tsrs_expr(source, literal)
                .and_then(|site| self.checked.object_facts.record_literals.get(&site))
                .and_then(|shape| self.project.records.shapes.get(shape))
            else {
                continue;
            };
            for field in &shape.fields {
                let holds_function = !field.optional
                    && !field.ty.null
                    && !field.ty.undefined
                    && field.ty.payload == Some(PayloadKind::Scalar(ScalarKind::Number));
                if holds_function
                    || callables.literal_stores(
                        self.checker,
                        nodes,
                        literal,
                        Some(std::slice::from_ref(&field.name)),
                    )
                {
                    continue;
                }
                self.metadata_error.get_or_insert_with(|| {
                    crate::files::at_node(
                        typeudon_hir::Unsupported::reject(format!(
                            "the method `{}` of an object literal uses `this`, `super` or `arguments`, or has no single function value, and the record type lets the property be absent or hold something else: declare the property as a required function, or write an arrow function that does not use them",
                            field.name
                        )),
                        literal,
                    )
                });
                return;
            }
        }
    }

    /// Refuses a text that calls the `toJSON` of one literal for a layout that another literal of
    /// the program also makes. Why after the walk: only then is every literal's layout known.
    pub(super) fn finish_to_json_literals(&mut self) {
        let source = self.input.text;
        for (shape, literal) in std::mem::take(&mut self.pending_to_json_literals) {
            let own = crate::site::Site::of_tsrs_expr(source, literal).map(|site| site.start());
            let shared = self
                .checked
                .object_facts
                .record_literals
                .iter()
                .any(|(site, &made)| made == shape && Some(site.start()) != own);
            if shared {
                self.metadata_error.get_or_insert_with(|| {
                    crate::files::at_node(
                        typeudon_hir::Unsupported::reject(
                            "JSON.stringify would call the `toJSON` method of an object literal here, but another object literal has the same type, so the compiler cannot tell whose `toJSON` runs: make the objects instances of classes",
                        ),
                        literal,
                    )
                });
            }
        }
        // Why the whole program and not the literals of the layout: a spread or a rest pattern copies
        // the empty slot into a layout that no literal has, and a value written inside another has
        // no expression to ask `RecordCallables::allows_storage` about.
        if let Some(written) = self.pending_held_to_json.take()
            && !super::super::value_methods::RecordCallables::new(
                self.checker,
                &self.input.source_nodes,
            )
            .stores_every_to_json()
        {
            self.metadata_error.get_or_insert_with(|| {
                crate::files::at_node(
                    typeudon_hir::Unsupported::reject(
                        "JSON.stringify would call the function that a `toJSON` property holds here, but an object literal of the program has a `toJSON` method that uses `this`, `super` or `arguments`, or has no single function value, so the property may hold none: make that object an instance of a class, or write its `toJSON` as an arrow function that does not use them",
                    ),
                    written,
                )
            });
        }
        self.checked
            .function_tags
            .json_dispatches
            .extend(std::mem::take(&mut self.pending_json_dispatches));
    }

    pub(super) fn register_object_calls(&mut self, call: &ResolvedMemberCall) {
        self.register_literal_object_call(call);
        let source_shapes = &self.project.source_shapes;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        let member = &call.member;
        let signature = call.signature;
        // A polymorphic receiver's constraint can authenticate the selected
        // declaration. Keep the existing lowering route for virtual calls.
        let receiver_type = without_polymorphic_this(checker, call.receiver_type);
        let by_super = member.expression().kind() == Kind::SuperKeyword;
        let symbol = member.symbol(checker);
        if let Some(declaration) = super::super::method_fields::called_method(symbol, signature)
            && !declaration.modifier_flags().contains(ModifierFlags::Static)
            && let Some((class, shape)) = (if by_super {
                self.project
                    .lexical_receiver(source, member.expression())
                    .filter(|(_, shape)| self.project.parents.contains_key(shape))
            } else {
                source_shapes
                    .iter()
                    .find(|(_, expected, _)| *expected == receiver_type)
                    .map(|&(class, _, shape)| (class, shape))
            })
            && let Some(owner) = self.project.member_shape(class, shape, declaration)
            && let Some(symbol) = member.symbol(checker)
            && symbol.declarations() == [declaration]
            && let Some(name) = declaration.name()
            && let Some(property) = crate::site::Site::of_tsrs(source, member.name())
            && let Some(authored) = method_offset(source, name)
        {
            let method = self
                .environment
                .method_use(
                    Some(property.instance()),
                    Some(SourceOffset(property.start())),
                )
                .copied_offset(authored)
                .unwrap_or_else(|| crate::check::shape_member(owner, authored.0));
            let target = ObjectMethodTarget {
                shape: if by_super { owner } else { shape },
                method,
            };
            if by_super || receiver_type == call.receiver_type {
                checked
                    .project_calls
                    .object_method_calls
                    .insert(property, target);
            }
            if !by_super
                && property.instance() == 0
                && method == crate::check::shape_member(shape, authored.0)
                && declaration.parent() == Some(class)
                && let Some(site) = crate::site::Site::of_tsrs_call(source, call.node)
                && let Some(entrances) =
                    super::super::shared_writes::flow::whole::stable_invocations(
                        checker,
                        &self.input.source_nodes,
                        &mut self.invocation_names,
                        declaration,
                        call.node,
                    )
            {
                checked
                    .project_calls
                    .fixed_object_calls
                    .insert(site, (target, entrances));
            }
            if by_super && let Some(start) = member.expression().global_pos() {
                checked
                    .object_facts
                    .super_receivers
                    .insert(SourceOffset(tsrs_scanner::skip_trivia(source, start)));
            }
        }
    }
    pub(super) fn register_system_array_call(&mut self, call: &ResolvedMemberCall) {
        let host = &self.host.host;
        let system_array_methods = &self.host.core.system_array_methods;
        let udon_int = self.host.core.udon_int;
        let udon_long = self.host.core.udon_long;
        let array_targets = self.host.core.array_targets;
        let native_array_targets = self.project.native_array_targets;
        let typed_array_targets = self.project.typed_array_targets;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        let node = call.node;
        let member = &call.member;
        let signature = call.signature;
        if member.expression().kind() == Kind::Identifier
            && let Some(receiver) = checker.symbol_at(member.expression())
            && host.has_singleton_identity(checker, receiver, &[HostSymbol::SystemArray])
            && let Some(declaration) = signature.declaration()
            && let Some((_, method_name, operation)) = system_array_methods
                .iter()
                .find(|(seed, _, _)| *seed == declaration)
            && let operation = {
                let parameter = checker.type_at(declaration.parameters()[0]);
                let byte = *operation == crate::hir::SystemArrayCall::CopyNative
                    && native_array_targets
                        .value_type(checker, parameter)
                        .is_some_and(|ty| {
                            ty.payload
                                == Some(PayloadKind::NativeArray(crate::hir::NativeArrayKind::Byte))
                        });
                let int32 = *operation == crate::hir::SystemArrayCall::CopyNative
                    && is_udon_int(checker.type_at(declaration.parameters()[1]), udon_int);
                match (*operation, byte, int32) {
                    (crate::hir::SystemArrayCall::CopyNative, true, true) => {
                        crate::hir::SystemArrayCall::CopyNativeByteInt32
                    }
                    (crate::hir::SystemArrayCall::CopyNative, false, true) => {
                        crate::hir::SystemArrayCall::CopyNativeInt32
                    }
                    (crate::hir::SystemArrayCall::CopyNative, true, false) => {
                        crate::hir::SystemArrayCall::CopyNativeByte
                    }
                    _ => *operation,
                }
            }
            && node.arguments().len() == operation.arity()
            && node
                .arguments()
                .iter()
                .enumerate()
                .all(|(index, argument)| {
                    let ty = checker.type_at(*argument);
                    if operation.array_arguments().contains(&index) {
                        if matches!(
                            operation,
                            crate::hir::SystemArrayCall::CopyNativeByte
                                | crate::hir::SystemArrayCall::CopyNativeByteInt32
                        ) {
                            return nullability::is_null(ty)
                                || native_array_targets.value_type(checker, ty).is_some_and(
                                    |value| {
                                        !value.undefined
                                            && value.payload
                                                == Some(PayloadKind::NativeArray(
                                                    crate::hir::NativeArrayKind::Byte,
                                                ))
                                    },
                                );
                        }
                        let actual = system_array_carrier(
                            checker,
                            ty,
                            operation,
                            array_targets,
                            typed_array_targets,
                            native_array_targets,
                            udon_int,
                        );
                        let first_ty = checker.type_at(node.arguments()[0]);
                        let first = system_array_carrier(
                            checker,
                            first_ty,
                            operation,
                            array_targets,
                            typed_array_targets,
                            native_array_targets,
                            udon_int,
                        );
                        actual.is_some_and(|value| !value.nullable()) && actual == first
                    } else {
                        is_udon_int(
                            ty,
                            if matches!(
                                operation,
                                crate::hir::SystemArrayCall::CopyNative
                                    | crate::hir::SystemArrayCall::CopyNativeByte
                            ) {
                                udon_long
                            } else {
                                udon_int
                            },
                        )
                    }
                })
            && let Some(symbol) = member.symbol(checker)
            && !symbol.declarations().is_empty()
            && symbol.declarations().iter().all(|declaration| {
                system_array_methods
                    .iter()
                    .any(|(seed, name, _)| seed == declaration && name == method_name)
            })
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            let first_ty = checker.type_at(node.arguments()[0]);
            let carrier = system_array_carrier(
                checker,
                first_ty,
                operation,
                array_targets,
                typed_array_targets,
                native_array_targets,
                udon_int,
            );
            let operation = match (operation, carrier.and_then(|ty| ty.payload)) {
                (crate::hir::SystemArrayCall::Copy, Some(PayloadKind::Array(_))) => {
                    crate::hir::SystemArrayCall::CopyJs
                }
                (crate::hir::SystemArrayCall::CopyRange, Some(PayloadKind::Array(_))) => {
                    crate::hir::SystemArrayCall::CopyJsRange
                }
                (operation, _) => operation,
            };
            checked
                .host_calls
                .system_array_calls
                .insert(site, operation);
        }
    }
    pub(super) fn register_numeric_calls(&mut self, call: &ResolvedMemberCall) {
        let host = &self.host.host;
        let convert_methods = &self.host.core.convert_methods;
        let mathf_methods = &self.host.core.mathf_methods;
        let native_declarations = &self.host.native.native_declarations;
        let behaviour_lookups = &self.host.native.behaviour_lookups;
        let udon_int = self.host.core.udon_int;
        let udon_double = self.host.core.udon_double;
        let udon_float = self.host.core.udon_float;
        let udon_long = self.host.core.udon_long;
        let udon_uint = self.host.core.udon_uint;
        let udon_ulong = self.host.core.udon_ulong;
        let udon_byte = self.host.core.udon_byte;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        let node = call.node;
        let member = &call.member;
        let signature = call.signature;
        if member.expression().kind() == Kind::Identifier
                    && let Some(receiver) = checker.symbol_at(member.expression())
                    && host.has_singleton_identity(checker, receiver, &[HostSymbol::Convert])
                    && let Some(declaration) = signature.declaration()
                    && let Some((_, method_name, capability)) = convert_methods
                        .iter()
                        .find(|(seed, _, _)| *seed == declaration)
                    && let [argument] = node.arguments()
                    // The reduced overload set must not resolve any/never to a
                    // different overload than the complete canonical API.
                    && is_udon_int(
                        checker.type_at(*argument),
                        match capability.input {
                            ScalarKind::UdonInt => udon_int,
                            ScalarKind::UdonLong => udon_long,
                            ScalarKind::UdonUInt => udon_uint,
                            ScalarKind::UdonULong => udon_ulong,
                            ScalarKind::UdonByte => udon_byte,
                            ScalarKind::Single => udon_float,
                            ScalarKind::Number => udon_double,
                            _ => unreachable!("numeric Convert input capability"),
                        },
                    )
                    && let Some(symbol) = member.symbol(checker)
                    && !symbol.declarations().is_empty()
                    && symbol.declarations().iter().all(|declaration| {
                        convert_methods
                            .iter()
                            .any(|(seed, name, _)| seed == declaration && name == method_name)
                    })
                    && let Some(member_site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked
                .host_calls
                .convert_calls
                .insert(member_site, *capability);
        }
        if member.expression().kind() == Kind::Identifier
            && let Some(receiver) = checker.symbol_at(member.expression())
            && host.has_singleton_identity(
                checker,
                receiver,
                &[
                    HostSymbol::Mathf,
                    HostSymbol::SystemSingle,
                    HostSymbol::SystemMath,
                ],
            )
            && let Some(declaration) = signature.declaration()
            && let Some((_, intrinsic)) =
                mathf_methods.iter().find(|(seed, _)| *seed == declaration)
            && let Some(symbol) = member.symbol(checker)
            // An overloaded method's symbol lists every overload; all of them must be authenticated.
            && symbol
                .declarations()
                .iter()
                .all(|node| mathf_methods.iter().any(|(seed, _)| seed == node))
            && let Some(member_site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked
                .host_calls
                .mathf_calls
                .insert(member_site, *intrinsic);
        }
        if let Some(declaration) = signature.declaration()
            && let Some((_, capability)) = native_declarations
                .iter()
                .find(|(seed, _)| *seed == declaration)
            && let Some(symbol) = member.symbol(checker)
            // Every overload of a member must be authenticated, as with the Mathf overloads. The
            // behaviour lookup is authenticated by its own registration, not by an extern.
            && symbol.declarations().iter().all(|node| {
                behaviour_lookups.contains(node)
                    || native_declarations.iter().any(|(seed, _)| seed == node)
            })
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked.host_calls.native_calls.insert(site, *capability);
            if let NativeMember::External(external) = capability {
                if crate::check::is_send_custom_event(external)
                    && let [argument] = node.arguments()
                    && let Some(argument_site) = crate::site::Site::of_tsrs_expr(source, *argument)
                    && !checked
                        .literal_keys
                        .constant_strings
                        .contains_key(&argument_site)
                    && let Some(names) = crate::check::value_flow::held_names(checker, *argument)
                {
                    checked.host_calls.event_choices.insert(site, names);
                }
            } else if declaration.modifier_flags().contains(ModifierFlags::Static) {
                // A static Unity member names its class and passes every argument to the extern.
                checked.host_calls.static_native_calls.insert(site);
            }
        }
        self.register_static_call(call);
    }
    /// A call of a static method of a project class, by the span of the call. A tagged template is
    /// the call of its tag.
    pub(super) fn register_static_call(&mut self, call: &ResolvedMemberCall) {
        let class_declarations = &self.input.class_declarations;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        let node = call.node;
        let member = &call.member;
        let signature = call.signature;
        if let Some(receiver_class) =
            static_receiver_class(checker, class_declarations, member.expression())
            && let Some(declaration) = signature.declaration()
            && declaration.kind() == Kind::MethodDeclaration
            && declaration.modifier_flags().contains(ModifierFlags::Static)
            // Why any class of the project and not the receiver's own: the checker found the
            // member through the receiver's `extends` chain, so its class is the receiver's or
            // one above it.
            && declaration
                .parent()
                .is_some_and(|owner| class_declarations.contains(&owner))
            && let Some(symbol) = member.symbol(checker)
            && symbol.declarations().contains(&declaration)
            && let Some(declaration) = if symbol.declarations() == [declaration] { Some(declaration) } else {
                crate::check::called_body::implementation(declaration).filter(|body| self.project.function_tags.overload_calls.get(body).is_some_and(|calls| calls.contains(&node)))
            }
            && let Some(name) = declaration.name()
            && let Some(site) = crate::site::Site::of_tsrs_call(source, node)
            && let Some(name_start) = name.global_pos()
            && let Some(class_name) = receiver_class.name()
            && let Some(class_start) = class_name.global_pos()
        {
            let shape = crate::hir::ShapeId(crate::site::checker_offset(
                tsrs_scanner::skip_trivia(source, class_start),
            ));
            let function = crate::hir::FunctionId(tsrs_scanner::skip_trivia(source, name_start));
            let target = if site.instance() == 0
                && member.expression().kind() == Kind::Identifier
                && declaration.parent() == Some(receiver_class)
                && receiver_class.type_parameters().is_empty()
                && declaration.type_parameters().is_empty()
            {
                ProjectFunctionCall::Ordinary(function)
            } else {
                ProjectFunctionCall::Other(function)
            };
            if target.ordinary().is_some()
                && declaration
                    .parameters()
                    .iter()
                    .any(|p| p.initializer().is_some())
                && let Some(entrances) =
                    super::super::shared_writes::flow::whole::stable_invocations(
                        checker,
                        &self.input.source_nodes,
                        &mut self.invocation_names,
                        declaration,
                        node,
                    )
            {
                checked
                    .project_calls
                    .static_default_calls
                    .insert(site, entrances);
            }
            checked.project_calls.static_calls.insert(site, target);
            let start = |node: P<Node>| {
                node.global_pos()
                    .map(|offset| SourceOffset(tsrs_scanner::skip_trivia(source, offset)))
            };
            match member.expression().kind() {
                Kind::ThisKeyword => {
                    if let Some(this) = start(member.expression()) {
                        checked.references.static_this_receivers.insert(this, shape);
                    }
                }
                Kind::SuperKeyword => {
                    if let Some(above) = start(member.expression()) {
                        checked
                            .references
                            .static_super_receivers
                            .insert(above, shape);
                    }
                }
                _ => {}
            }
            // The class the member is reached through, which a body that reads `this` is lowered
            // once for. `this` and `super` name the enclosing class here; when a member is copied
            // for another receiver class the HIR pass reads that class instead.
            checked
                .project_calls
                .static_call_receivers
                .insert(site, shape);
        }
    }
    pub(super) fn register_collection_calls(&mut self, call: &ResolvedMemberCall) {
        self.register_literal_key_calls(call);
        self.register_json_calls(call);
        let arity = call.expanded_arity(self.input.text, &self.checked.host_calls);
        self.register_converter_and_number_calls(call, arity);
        self.register_object_and_number_format_calls(call, arity);
        self.register_namespace_calls(call);
        self.register_array_query_calls(call);
        self.register_array_search_calls(call);
        let pending_array_storage = self.register_array_callback_calls(call);
        self.register_callback_returns(call);
        // Why here too: a callback held in a name is known to be one only once the call is.
        if call.callee.kind() == Kind::PropertyAccessExpression
            && let Some(site) = crate::site::Site::of_tsrs(
                self.input.text,
                call.callee.as_property_access_expression().name(),
            )
            && (pending_array_storage
                || self
                    .checked
                    .host_calls
                    .array_callback_calls
                    .contains_key(&site))
            && !call.node.arguments().is_empty()
        {
            self.record_ordered_operands(call.node);
        }
        self.register_array_mutator_calls(call);
    }
    /// Records the parser aliases and `Object.values` calls whose post-check normalization
    /// changes the callee or the call into the supported host operation.
    fn register_literal_key_calls(&mut self, call: &ResolvedMemberCall) {
        let number_parse_int = &self.host.library.number_parse_int_declarations;
        let number_parse_float = &self.host.library.number_parse_float_declarations;
        let object_values = &self.host.library.object_values_declarations;
        let array_targets = self.host.core.array_targets;
        let udon_int = self.host.core.udon_int;
        let source_shapes = &self.project.source_shapes;
        let records = &self.project.records;
        let number_symbol = self.host.core.number_symbol;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let input = self.input;
        let source = input.text;
        let member = &call.member;
        let signature = call.signature;
        let Some(declaration) = signature.declaration() else {
            return;
        };
        let is_number = member.expression().kind() == Kind::Identifier
            && checker.symbol_at(member.expression()) == number_symbol;
        if is_number
            && (number_parse_int.contains(&declaration)
                || number_parse_float.contains(&declaration))
            && let Some(symbol) = member.symbol(checker)
            && symbol.declarations().iter().all(|declared| {
                number_parse_int.contains(declared) || number_parse_float.contains(declared)
            })
            && let Some(site) = crate::site::Site::of_tsrs_call(source, call.node)
        {
            if number_parse_int.contains(&declaration)
                && call.node.arguments().get(1).is_none_or(|radix| {
                    checker
                        .type_at(*radix)
                        .flags()
                        .intersects(TypeFlags::Number | TypeFlags::NumberLiteral)
                })
            {
                checked.host_calls.parse_int_calls.insert(site);
            }
            if number_parse_float.contains(&declaration) {
                checked.host_calls.parse_float_calls.insert(site);
            }
        }
        if object_values.contains(&declaration)
            && let Some(symbol) = member.symbol(checker)
            && symbol
                .declarations()
                .iter()
                .all(|declared| object_values.contains(declared))
            && let Some(site) = crate::site::Site::of_tsrs_call(source, call.node)
        {
            let ty = checker.type_at(call.node);
            if let Ok(kind) =
                array_kind(checker, ty, array_targets, udon_int, source_shapes, records)
            {
                checked
                    .literal_keys
                    .object_values_calls
                    .insert(site, Some(kind));
            }
        }
    }
    fn register_json_calls(&mut self, call: &ResolvedMemberCall) {
        let records = &self.project.records;
        let udon_int = self.host.core.udon_int;
        let json_stringify_declarations = &self.host.library.json_stringify_declarations;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        let member = &call.member;
        let signature = call.signature;
        if let Some(declaration) = signature.declaration()
            && json_stringify_declarations.contains(&declaration)
            && let [argument] = call.node.arguments()
            && argument.kind() != Kind::SpreadElement
            && let Some(at) = crate::site::Site::of_tsrs(source, member.name())
            && let Some(scalar) = {
                let ty = checker.type_at(*argument);
                json_scalar(ty, udon_int)
            }
        {
            checked.host_calls.json_stringify_scalars.insert(at, scalar);
        } else if let Some(declaration) = signature.declaration()
            && json_stringify_declarations.contains(&declaration)
            && let [argument] = call.node.arguments()
            // The type of an expression fixes its elements as well as that of a name does.
            && argument.kind() != Kind::SpreadElement
            && let Some(at) = crate::site::Site::of_tsrs(source, member.name())
            && let Some(array) = {
                let scope = JsonScope {
                    source,
                    root: wrappers::skip_outer_expressions(*argument, wrappers::TYPED),
                    source_shapes: &self.project.source_shapes,
                    hierarchy: &self.project.class_bases,
                    fields: &self.input.fields,
                    array_targets: self.host.core.array_targets,
                    views: &checked.view_facts.views,
                    literal_methods: &checked.accessors.literal_methods,
                    tags: &self.project.function_tags,
                    tagged: &checked.function_tags,
                    made: Default::default(),
                    to_json_refused: Default::default(),
                    to_json_literals: Default::default(),
                    held_to_json: Default::default(),
                    json_dispatches: Default::default(),
                    again: Default::default(),
                    read_classes: Default::default(),
                };
                let ty = checker.type_at(*argument);
                json_scalar_array(checker, udon_int, &scope, ty)
            }
        {
            // The type of the array fixes its elements, so the text is the helper's whatever the
            // variable holds.
            checked.host_calls.json_stringify_arrays.insert(at, array);
        } else if let Some(declaration) = signature.declaration()
            && json_stringify_declarations.contains(&declaration)
            && let [argument] = call.node.arguments()
            && argument.kind() != Kind::SpreadElement
            && let Some(at) = crate::site::Site::of_tsrs(source, member.name())
            && let Some(element) = {
                let scope = JsonScope {
                    source,
                    root: wrappers::skip_outer_expressions(*argument, wrappers::TYPED),
                    source_shapes: &self.project.source_shapes,
                    hierarchy: &self.project.class_bases,
                    fields: &self.input.fields,
                    array_targets: self.host.core.array_targets,
                    views: &checked.view_facts.views,
                    literal_methods: &checked.accessors.literal_methods,
                    tags: &self.project.function_tags,
                    tagged: &checked.function_tags,
                    made: Default::default(),
                    to_json_refused: Default::default(),
                    to_json_literals: Default::default(),
                    held_to_json: Default::default(),
                    json_dispatches: Default::default(),
                    again: Default::default(),
                    read_classes: Default::default(),
                };
                let ty = checker.type_at(*argument);
                nullable_scalar_array_element(checker, udon_int, &scope, ty)
            }
        {
            checked
                .host_calls
                .json_stringify_null_arrays
                .insert(at, element);
        } else if let Some(declaration) = signature.declaration()
            && json_stringify_declarations.contains(&declaration)
            && let [argument] = call.node.arguments()
            && argument.kind() != Kind::SpreadElement
            && let Some(at) = crate::site::Site::of_tsrs(source, member.name())
        {
            let scope = JsonScope {
                source,
                root: wrappers::skip_outer_expressions(*argument, wrappers::TYPED),
                source_shapes: &self.project.source_shapes,
                hierarchy: &self.project.class_bases,
                fields: &self.input.fields,
                array_targets: self.host.core.array_targets,
                views: &checked.view_facts.views,
                literal_methods: &checked.accessors.literal_methods,
                tags: &self.project.function_tags,
                tagged: &checked.function_tags,
                made: Default::default(),
                to_json_refused: Default::default(),
                to_json_literals: Default::default(),
                held_to_json: Default::default(),
                json_dispatches: Default::default(),
                again: Default::default(),
                read_classes: Default::default(),
            };
            if let Some(root) = json_properties(checker, records, udon_int, &scope) {
                for (shape, made) in scope.again.into_inner() {
                    if let Some(mut made) = made {
                        trim_made_function(source, &mut made);
                        checked.object_facts.json_again.insert(shape, made);
                    }
                }
                // Why not the class of `this`: only its own method runs this writer, so a class
                // nothing uses keeps its members out of the program.
                let own = (scope.root.kind() == Kind::ThisKeyword)
                    .then(|| instance_in_method(scope.root))
                    .flatten()
                    .and_then(|own| scope.source_shapes.iter().find(|(c, _, _)| *c == own))
                    .map(|(_, _, shape)| *shape);
                self.pending_to_json_literals
                    .extend(scope.to_json_literals.into_inner());
                if scope.held_to_json.get() {
                    self.pending_held_to_json.get_or_insert(scope.root);
                }
                self.pending_json_dispatches
                    .extend(scope.json_dispatches.into_inner());
                let read = scope.read_classes.into_inner();
                checked.object_facts.json_written_shapes.extend(&read);
                checked
                    .object_facts
                    .member_receiver_shapes
                    .extend(read.into_iter().filter(|shape| Some(*shape) != own));
                for (call, function) in scope.made.into_inner() {
                    checked.host_calls.json_made_calls.insert(
                        call,
                        crate::hir::FunctionId(tsrs_scanner::skip_trivia(source, function)),
                    );
                }
                match root {
                    JsonRoot::This(mut properties, mut below) => {
                        for property in properties
                            .iter_mut()
                            .chain(below.iter_mut().flat_map(|(_, properties)| properties))
                        {
                            trim_made(source, &mut property.kind);
                        }
                        checked.host_calls.json_stringify_this.insert(at, below);
                        checked
                            .host_calls
                            .json_stringify_calls
                            .insert(at, properties);
                    }
                    JsonRoot::Plain(mut properties) => {
                        for property in &mut properties {
                            trim_made(source, &mut property.kind);
                        }
                        checked
                            .host_calls
                            .json_stringify_calls
                            .insert(at, properties);
                    }
                    JsonRoot::Made(mut made) => {
                        trim_made_function(source, &mut made);
                        checked.host_calls.json_stringify_made.insert(at, made);
                    }
                    JsonRoot::MadeRows(mut rows) => {
                        trim_rows(source, &mut rows);
                        checked.host_calls.json_stringify_made_rows.insert(at, rows);
                    }
                }
            } else if scope.to_json_refused.get() {
                self.metadata_error.get_or_insert_with(|| {
                    typeudon_hir::Unsupported::reject(
                        "JSON.stringify would call a `toJSON` here that is not supported: only a function that takes nothing or the key as a `string`, held by a property that is not optional or a method of an object literal or of a class that is not generic, that returns a boolean, a number, a string, an array of one of these or a record is called",
                    )
                });
            }
        }
    }
    fn register_converter_and_number_calls(&mut self, call: &ResolvedMemberCall, arity: usize) {
        let host = &self.host.host;
        let converter_methods = &self.host.host.converter_methods;
        let number_long_methods = &self.host.host.number_long_methods;
        let records = &self.project.records;
        let udon_int = self.host.core.udon_int;
        let number_symbol = self.host.core.number_symbol;
        let number_predicate_declarations = &self.host.library.number_predicate_declarations;
        let number_to_string_declarations = &self.host.library.number_to_string_declarations;
        let array_targets = self.host.core.array_targets;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        let member = &call.member;
        let signature = call.signature;
        let receiver_type = call.receiver_type;
        if let [argument] = call.node.arguments()
            && !matches!(
                wrappers::skip_outer_expressions(*argument, wrappers::PARENTHESES).kind(),
                Kind::Identifier | Kind::ThisKeyword | Kind::SpreadElement
            )
            && let Some(at) = crate::site::Site::of_tsrs(source, member.name())
        {
            let host_calls = &checked.host_calls;
            if host_calls.json_stringify_calls.contains_key(&at)
                || host_calls.json_stringify_made.contains_key(&at)
                || host_calls.json_stringify_made_rows.contains_key(&at)
                || host_calls.json_stringify_scalars.contains_key(&at)
            {
                // Why a constant: the lowering reads the object once for each property, which a
                // name allows; the normalization reads the expression into one first.
                let ty = checker.type_at(*argument);
                // Why the view beside the type: a parenthesized proven parameter spilled
                // here holds its class, not the interface its type names.
                let value = records
                    .array_like_expression(checker, *argument)
                    .map_or_else(
                        || {
                            stored_type(
                                checker,
                                ty,
                                Position::Signature,
                                udon_int,
                                array_targets,
                                &self.project.source_shapes,
                                records,
                            )
                        },
                        Ok,
                    );
                if let Ok(value) = value
                    && let (Some(from), Some(to)) = (argument.global_pos(), argument.global_end())
                {
                    checked.erased.spilled_operands.insert(
                        SourceSpan {
                            start: tsrs_scanner::skip_trivia(source, from),
                            end: to,
                        },
                        value,
                    );
                    checked.host_calls.json_stringify_spills.insert(at);
                    // The operands around the call too: they are read into constants before it.
                    super::super::operand_types::record_operands(
                        checker,
                        call.node,
                        udon_int,
                        array_targets,
                        &self.project.source_shapes,
                        records,
                        source,
                        checked,
                    );
                }
            }
        }
        if let Some(declaration) = call.authenticated_host_singleton_declaration(
            checker,
            host,
            &[HostSymbol::UdonTypeConverters],
        ) && let Some((_, capability)) = converter_methods
            .iter()
            .find(|(seed, _)| *seed == declaration)
            && let Some(member_site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked
                .host_calls
                .udon_converter_calls
                .insert(member_site, *capability);
        }
        if let Some(declaration) = call.authenticated_host_singleton_declaration(
            checker,
            host,
            &[HostSymbol::UdonTypeConverters],
        ) && let Some((_, unsigned)) = number_long_methods
            .iter()
            .find(|(seed, _)| *seed == declaration)
            && let Some(member_site) = crate::site::Site::of_tsrs(source, member.name())
        {
            let property = member_site;
            checked
                .host_calls
                .number_long_calls
                .insert(property, *unsigned);
            // After the rewrite the call is the converter of the same width.
            checked.host_calls.udon_converter_calls.insert(
                property,
                if *unsigned {
                    UdonConverter::ToUdonULong
                } else {
                    UdonConverter::ToUdonLong
                },
            );
        }
        if let Some(declaration) = call.authenticated_namespace_declaration(checker, number_symbol)
            && let Some(&(_, predicate)) = number_predicate_declarations
                .iter()
                .find(|(candidate, _)| *candidate == declaration)
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked
                .host_calls
                .number_predicate_calls
                .insert(site, predicate);
        }
        if arity == 0
            && let Some(declaration) = signature.declaration()
            && number_to_string_declarations.contains(&declaration)
            && {
                // `UdonInt` is the intersection `bigint & { brand }`, so its flags name neither.
                let receiver = checker.type_at(member.expression());
                is_udon_int(receiver, udon_int)
                    || receiver.flags().intersects(
                        TypeFlags::Number
                            | TypeFlags::NumberLiteral
                            | TypeFlags::BigInt
                            | TypeFlags::BigIntLiteral,
                    )
                    || records
                        .branded_scalar(receiver)
                        .is_some_and(crate::hir::ScalarKind::is_number_backed)
            }
            && let Some(symbol) = member.symbol(checker)
            && symbol.declarations() == [declaration]
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked.host_calls.number_to_string_calls.insert(site);
        }
        if arity == 1
            && let Some(declaration) = signature.declaration()
            && number_to_string_declarations.contains(&declaration)
            && receiver_type
                .flags()
                .intersects(TypeFlags::Number | TypeFlags::NumberLiteral)
            && let Some(symbol) = member.symbol(checker)
            && symbol.declarations() == [declaration]
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked.host_calls.number_to_radix_calls.insert(site);
        }
        if arity == 1
            && let Some(declaration) = signature.declaration()
            && number_to_string_declarations.contains(&declaration)
            && receiver_type
                .flags()
                .intersects(TypeFlags::BigInt | TypeFlags::BigIntLiteral)
            && !is_udon_int(receiver_type, udon_int)
            && let Some(symbol) = member.symbol(checker)
            && symbol.declarations() == [declaration]
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked.host_calls.bigint_to_radix_calls.insert(site);
        }
    }
    fn register_object_and_number_format_calls(&mut self, call: &ResolvedMemberCall, arity: usize) {
        let number_to_fixed_declarations = &self.host.library.number_to_fixed_declarations;
        let object_keys_declarations = &self.host.library.object_keys_declarations;
        let enum_declarations = &self.input.enum_declarations;
        let object_is_declarations = &self.host.library.object_is_declarations;
        let number_to_exponential_declarations =
            &self.host.library.number_to_exponential_declarations;
        let number_to_precision_declarations = &self.host.library.number_to_precision_declarations;
        let records = &self.project.records;
        let udon_int = self.host.core.udon_int;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        let member = &call.member;
        let signature = call.signature;
        let receiver_type = call.receiver_type;
        // The receiver is a name, so skipping its evaluation skips no effect.
        if let Some(declaration) = signature.declaration()
            && object_keys_declarations.contains(&declaration)
            && let Some(at) = crate::site::Site::of_tsrs(source, member.name())
        {
            let keys = if let [argument] = call.node.arguments()
                && member.expression().kind() == Kind::Identifier
                && argument.kind() == Kind::Identifier
            {
                super::super::for_in::enum_keys(checker, *argument, enum_declarations, |symbol| {
                    super::expressions::read_before_declaration(*argument, symbol)
                })
            } else {
                None
            };
            match keys {
                // By the position of `keys`, not of the call: `Object.keys(o).join(",")` starts
                // where `Object.keys(o)` does, and the outer call would read the keys of the inner
                // one.
                Some(keys) => {
                    checked.object_facts.object_keys_calls.insert(at, keys);
                }
                None => {
                    let listing = if let [argument] = call.node.arguments()
                        && member.expression().kind() == Kind::Identifier
                    {
                        self.listings.of(
                            checker,
                            records,
                            udon_int,
                            &self.input.source_nodes,
                            *argument,
                        )
                    } else {
                        None
                    };
                    match listing {
                        Some(listing) => {
                            checked.object_facts.object_key_listings.insert(at, listing);
                        }
                        None => {
                            checked.object_facts.object_keys_refused.insert(at);
                        }
                    }
                }
            }
        }
        // Why both operands must be numbers: SameValue differs from `===` only for numbers (`NaN`
        // equals itself, `+0` and `-0` differ), and the helper takes two numbers.
        if let [left, right] = call.node.arguments().to_vec().as_slice()
            && let Some(declaration) = signature.declaration()
            && object_is_declarations.contains(&declaration)
            && [*left, *right].into_iter().all(|argument| {
                checker
                    .type_at(argument)
                    .flags()
                    .intersects(TypeFlags::Number | TypeFlags::NumberLiteral)
            })
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked.host_calls.object_is_number_calls.insert(site);
        }
        // Why no number may be possible: SameValue is `===` for every type but number.
        if let [left, right] = call.node.arguments().to_vec().as_slice()
            && let Some(declaration) = signature.declaration()
            && object_is_declarations.contains(&declaration)
            && [*left, *right].into_iter().all(|argument| {
                let ty = checker.type_at(argument);
                holds_no_number(checker, ty)
            })
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked.host_calls.object_is_strict_calls.insert(site);
        }
        if arity <= 1
            && let Some(declaration) = signature.declaration()
            && number_to_fixed_declarations.contains(&declaration)
            && receiver_type
                .flags()
                .intersects(TypeFlags::Number | TypeFlags::NumberLiteral)
            && let Some(symbol) = member.symbol(checker)
            && symbol.declarations() == [declaration]
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked.host_calls.number_to_fixed_calls.insert(site);
        }
        if arity <= 1
            && let Some(declaration) = signature.declaration()
            && number_to_exponential_declarations.contains(&declaration)
            && receiver_type
                .flags()
                .intersects(TypeFlags::Number | TypeFlags::NumberLiteral)
            && let Some(symbol) = member.symbol(checker)
            && symbol.declarations() == [declaration]
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked.host_calls.number_to_exponential_calls.insert(site);
        }
        if arity <= 1
            && let Some(declaration) = signature.declaration()
            && number_to_precision_declarations.contains(&declaration)
            && receiver_type
                .flags()
                .intersects(TypeFlags::Number | TypeFlags::NumberLiteral)
            && let Some(symbol) = member.symbol(checker)
            && symbol.declarations() == [declaration]
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked.host_calls.number_to_precision_calls.insert(site);
        }
    }
    fn register_namespace_calls(&mut self, call: &ResolvedMemberCall) {
        let string_symbol = self.host.core.string_symbol;
        let string_from_char_code_declarations =
            &self.host.library.string_from_char_code_declarations;
        let string_from_code_point_declarations =
            &self.host.library.string_from_code_point_declarations;
        let bigint_symbol = self.host.core.bigint_symbol;
        let bigint_as_n_declarations = &self.host.library.bigint_as_n_declarations;
        let date_symbol = self.host.core.date_symbol;
        let date_now_declarations = &self.host.library.date_now_declarations;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        let member = &call.member;
        let signature = call.signature;
        let string_member = call.authenticated_namespace_declaration(checker, string_symbol);
        if let Some(declaration) = string_member
            && string_from_char_code_declarations.contains(&declaration)
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            let at = site;
            checked.host_calls.string_from_char_code_calls.insert(at);
            if let [only] = call.node.arguments()
                && only.kind() == Kind::SpreadElement
            {
                checked.host_calls.string_from_char_codes_calls.insert(at);
            }
        }
        if let Some(declaration) = string_member
            && string_from_code_point_declarations.contains(&declaration)
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
            && let [only] = call.node.arguments()
            && only.kind() != Kind::SpreadElement
        {
            checked.host_calls.string_from_code_point_calls.insert(site);
        }
        if let Some(declaration) = call.authenticated_namespace_declaration(checker, bigint_symbol)
            && let Some(&(_, signed)) = bigint_as_n_declarations
                .iter()
                .find(|(candidate, _)| *candidate == declaration)
            && let Some(member_site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked
                .host_calls
                .bigint_as_n_calls
                .insert(member_site, signed);
        }
        if let Some(declaration) = call.authenticated_namespace_declaration(checker, date_symbol)
            && date_now_declarations.contains(&declaration)
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked.host_calls.date_now_calls.insert(site);
        }
        if let Some((declaration, capability)) = member.authenticated_math(checker, self.host)
            && signature.declaration() == Some(declaration)
            && let Some(member_site) = crate::site::Site::of_tsrs(source, member.name())
        {
            let at = member_site;
            checked.host_calls.math_calls.insert(at, capability);
            if matches!(capability, MathIntrinsic::Max | MathIntrinsic::Min)
                && call
                    .node
                    .arguments()
                    .iter()
                    .any(|argument| argument.kind() == Kind::SpreadElement)
            {
                checked.host_calls.math_spread_calls.insert(at, capability);
            }
        }
    }
    fn register_array_query_calls(&mut self, call: &ResolvedMemberCall) {
        let array_slices = &self.host.library.array_slices;
        let array_concat = &self.host.library.array_concat;
        let array_splice = &self.host.library.array_splice;
        let records = &self.project.records;
        let source_shapes = &self.project.source_shapes;
        let array_push = self.host.library.array_push;
        let array_unshift = self.host.library.array_unshift;
        let udon_int = self.host.core.udon_int;
        let array_targets = self.host.core.array_targets;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        let member = &call.member;
        let signature = call.signature;
        let receiver_type = call.receiver_type;
        if let Some(declaration) = signature.declaration()
            && Some(declaration) == array_push
            && let Some(symbol) = member.symbol(checker)
            && symbol.declarations() == [declaration]
            && let Ok(element) = array_kind(
                checker,
                receiver_type,
                array_targets,
                udon_int,
                source_shapes,
                records,
            )
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked.host_calls.array_push_calls.insert(site);
            // The arguments of a call with a spread are read as an array literal of the
            // receiver's elements is.
            if call
                .node
                .as_call_expression()
                .arguments()
                .nodes()
                .iter()
                .any(|argument| argument.kind() == Kind::SpreadElement)
                && let Some(literal) = crate::site::Site::of_tsrs_expr(source, call.node)
            {
                checked.arrays.array_types.insert(literal, element);
            }
        }
        if let Some(declaration) = signature.declaration()
            && Some(declaration) == array_unshift
            && let Some(symbol) = member.symbol(checker)
            && symbol.declarations() == [declaration]
            && array_kind(
                checker,
                receiver_type,
                array_targets,
                udon_int,
                source_shapes,
                records,
            )
            .is_ok()
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked.host_calls.array_unshift_calls.insert(site);
        }
        if let Some(declaration) = signature.declaration()
            && array_slices.contains(&declaration)
            && let Some(symbol) = member.symbol(checker)
            && symbol.declarations() == [declaration]
            && array_kind(
                checker,
                receiver_type,
                array_targets,
                udon_int,
                source_shapes,
                records,
            )
            .is_ok()
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked.host_calls.array_slice_calls.insert(site);
        }
        if let Some(declaration) = signature.declaration()
            && let Some(declarations) = array_concat
                .iter()
                .find(|group| group.contains(&declaration))
            && let Some(symbol) = member.symbol(checker)
            && symbol.declarations() == declarations.as_slice()
            && array_kind(
                checker,
                receiver_type,
                array_targets,
                udon_int,
                source_shapes,
                records,
            )
            .is_ok()
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            let mut elements = 0u64;
            for (position, argument) in call.node.arguments().iter().take(64).enumerate() {
                if declared_types::declared_value(checker, *argument).is_some_and(never_an_array) {
                    elements |= 1 << position;
                }
            }
            checked.host_calls.array_concat_calls.insert(site, elements);
        }
        if let Some(declaration) = signature.declaration()
            && array_splice.contains(&declaration)
            && let Some(symbol) = member.symbol(checker)
            && symbol.declarations() == array_splice.as_slice()
            && array_kind(
                checker,
                receiver_type,
                array_targets,
                udon_int,
                source_shapes,
                records,
            )
            .is_ok()
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked.host_calls.array_splice_calls.insert(site);
        }
    }
    fn register_array_search_calls(&mut self, call: &ResolvedMemberCall) {
        let records = &self.project.records;
        let source_shapes = &self.project.source_shapes;
        let array_index_of = &self.host.library.array_index_of;
        let array_includes = &self.host.library.array_includes;
        let array_at = &self.host.library.array_at;
        let array_flat = &self.host.library.array_flat;
        let array_last_index_of = &self.host.library.array_last_index_of;
        let array_join = &self.host.library.array_join;
        let array_iterators = &self.host.library.array_iterators;
        let udon_int = self.host.core.udon_int;
        let array_targets = self.host.core.array_targets;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        let member = &call.member;
        let signature = call.signature;
        let receiver_type = call.receiver_type;
        if let Some(declaration) = signature.declaration()
            && array_index_of.contains(&declaration)
            && let Some(symbol) = member.symbol(checker)
            && symbol.declarations() == [declaration]
            && array_kind(
                checker,
                receiver_type,
                array_targets,
                udon_int,
                source_shapes,
                records,
            )
            .is_ok()
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked.host_calls.array_index_of_calls.insert(site);
        }
        if let Some(declaration) = signature.declaration()
            && array_includes.contains(&declaration)
            && let Some(symbol) = member.symbol(checker)
            && symbol.declarations() == [declaration]
            && array_kind(
                checker,
                receiver_type,
                array_targets,
                udon_int,
                source_shapes,
                records,
            )
            .is_ok()
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked.host_calls.array_includes_calls.insert(site);
        }
        if let Some(declaration) = signature.declaration()
            && array_at.contains(&declaration)
            && let Some(symbol) = member.symbol(checker)
            && symbol.declarations() == [declaration]
            && let Ok(element) = array_kind(
                checker,
                receiver_type,
                array_targets,
                udon_int,
                source_shapes,
                records,
            )
            && crate::shared::array_at_name(element).is_some()
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked.host_calls.array_at_calls.insert(site, element);
        }
        if let Some(declaration) = signature.declaration()
            && array_flat.contains(&declaration)
            && call.node.arguments().is_empty()
            && let Some(symbol) = member.symbol(checker)
            && symbol.declarations().contains(&declaration)
            && let Ok(ArrayElementKind::Array(nested)) = array_kind(
                checker,
                receiver_type,
                array_targets,
                udon_int,
                source_shapes,
                records,
            )
            && !nested.has_null_levels()
            && let ArrayElementKind::Scalar(
                kind @ (ScalarKind::Number | ScalarKind::String | ScalarKind::Boolean),
            ) = nested.element()
            // Why the rows' element type is checked: a hole and a stored `undefined` are one
            // representation here, and `flat` skips the first and keeps the second. Why not the
            // result's: a match array is no array to the type of `flat`, which keeps it whole.
            && let rows = checker.get_type_at_location(member.expression())
            && let rows = checker.get_non_nullable_type(rows)
            && let [row] = crate::type_arguments(checker, rows)
            && super::super::for_in::states_elements_without_undefined(
                checker,
                *row,
                array_targets,
            )
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked.host_calls.array_flat_calls.insert(site, kind);
        }
        if let Some(declaration) = signature.declaration()
            && array_last_index_of.contains(&declaration)
            && let Some(symbol) = member.symbol(checker)
            && symbol.declarations() == [declaration]
            && array_kind(
                checker,
                receiver_type,
                array_targets,
                udon_int,
                source_shapes,
                records,
            )
            .is_ok()
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked.host_calls.array_last_index_of_calls.insert(site);
        }
        if let Some(declaration) = signature.declaration()
            && array_join.contains(&declaration)
            && let Some(symbol) = member.symbol(checker)
            && symbol.declarations() == [declaration]
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            if array_kind(
                checker,
                receiver_type,
                array_targets,
                udon_int,
                source_shapes,
                records,
            )
            .is_ok()
            {
                checked.host_calls.array_join_calls.insert(site);
            } else if literal_keys::is_any_array(checker, receiver_type) {
                checked.literal_keys.pending_array_join_calls.insert(site);
            }
        }
        if let Some(declaration) = signature.declaration()
            && let Some(&(_, iteration)) = array_iterators
                .iter()
                .find(|(iterator, _)| *iterator == declaration)
            && let Some(symbol) = member.symbol(checker)
            && symbol.declarations() == [declaration]
            && let Ok(kind) = array_kind(
                checker,
                receiver_type,
                array_targets,
                udon_int,
                source_shapes,
                records,
            )
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            let pair = (iteration == crate::check::ArrayIteration::Entries)
                .then(|| {
                    let returned = checker.get_return_type_of_signature_exported(signature);
                    let pair = *crate::type_arguments(checker, returned).first()?;
                    records.pair_element(checker, pair)
                })
                .flatten();
            // Immediate values() consumers walk the receiver itself. Record only a
            // checked pair, never the element type of an arbitrary iterator.
            if iteration == crate::check::ArrayIteration::Values
                && let Some(parent) = call.node.parent()
                && let Some(at) = crate::site::Site::of_tsrs_expr(source, parent)
                && let Some(&map) = checked.host_calls.map_constructors.get(&at)
                && let Some(entry) = records.entry_element(checker, receiver_type, map)
            {
                checked.host_calls.map_entry_elements.insert(at, entry);
            }
            checked.host_calls.array_iterator_calls.insert(
                site,
                crate::check::ArrayIteratorCall {
                    iteration,
                    array: ValueType::array(kind),
                    pair,
                    presence: crate::hir::WalkPresence::for_elements(
                        receiver_elements_admit_undefined(
                            checker,
                            receiver_type,
                            array_targets,
                            udon_int,
                        ),
                    ),
                },
            );
        }
    }
    fn register_callback_returns(&mut self, call: &ResolvedMemberCall) {
        for argument in call.node.arguments() {
            let argument = written_function(*argument);
            if argument.kind() != Kind::ArrowFunction {
                continue;
            }
            let ty = self.checker.type_at(argument);
            let signatures = self
                .checker
                .get_signatures_of_type_exported(ty, tsrs_checker::SignatureKind::Call);
            let [signature] = signatures[..] else {
                continue;
            };
            let returned = self
                .checker
                .get_return_type_of_signature_exported(signature);
            if let Some(site) = crate::site::Site::of_tsrs_node(self.input.text, argument) {
                self.checked.host_calls.callback_returns.insert(
                    site,
                    (
                        nullability::may_be_undefined(returned),
                        nullability::may_be_null(returned),
                    ),
                );
            }
        }
    }
    fn register_array_callback_calls(&mut self, call: &ResolvedMemberCall) -> bool {
        let records = &self.project.records;
        let source_shapes = &self.project.source_shapes;
        let array_callbacks = &self.host.library.array_callbacks;
        let udon_int = self.host.core.udon_int;
        let array_targets = self.host.core.array_targets;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        let member = &call.member;
        let signature = call.signature;
        let receiver_type = call.receiver_type;
        let chained = super::in_optional_chain(call.callee);
        let mut async_element = None;
        let mut pending_storage = false;
        let callback_own_bindings = call.node.arguments().first().is_some_and(|&argument| {
            let argument = written_function(argument);
            argument.kind() == Kind::FunctionExpression
                && literal_keys::reads_own_bindings(checker, argument)
        });
        if let Some(method) = array_callback_method(checker, array_callbacks, member, signature)
            && let Ok(kind) = array_kind(
                checker,
                receiver_type,
                array_targets,
                udon_int,
                source_shapes,
                records,
            )
            // A callback parameter is never `undefined` here, so an element that may be would have
            // to be told apart from a hole: such an array is admitted only when the backend proves
            // it holds neither (`require_dense`). Not for `sort` and `join`, which place or write an
            // `undefined` element by their own rules: `sort` puts it last without calling the
            // comparison, and needs the array hole-free for that.
            && !(match method {
                ArrayCallbackMethod::Sort => false,
                // The loop of a number `join` reads a hole and an `undefined` alike.
                ArrayCallbackMethod::Join => !matches!(
                    kind,
                    ArrayElementKind::Scalar(ScalarKind::Number)
                        | ArrayElementKind::NullHoles(ScalarKind::Number)
                        | ArrayElementKind::NullableScalar(ScalarKind::Number)
                ),
                _ => false,
            } && receiver_elements_admit_undefined(
                    checker,
                    receiver_type,
                    array_targets,
                    udon_int,
                ))
            // Why not `map` and `filter`: their result is an array again, which a local cannot
            // take as an array of null holes, and `map` keeps a hole of its source as a hole.
            && let Some(result) = match method {
                // The array `filter` returns is the one its overload names: a type predicate
                // (`x => x !== null`, which TypeScript infers) gives the narrowed element type.
                // An unsupported result still retains the receiver's existing carrier.
                // Actual wider destinations of a payloadless result select storage after
                // registration, using the authenticated allocation origin.
                ArrayCallbackMethod::Filter => Some(Some(
                    filter_result(checker, signature, array_targets, udon_int, source_shapes, records, chained,)
                        .unwrap_or(ValueType::array(kind)),
                )),
                ArrayCallbackMethod::Reduce | ArrayCallbackMethod::ReduceRight => {
                    reduce_result(
                        checker,
                        signature,
                        udon_int,
                        call.node.arguments().len() == 2,
                        (method == ArrayCallbackMethod::Reduce).then_some(kind),
                        array_targets,
                        source_shapes,
                        records,
                        call.node.arguments().first().copied(), chained,)
                    .map(Some)
                    .or_else(|| callback_own_bindings.then_some(None))
                }
                // Why a null-holed result is admitted only for a receiver of null holes: such a
                // receiver has no hole, so every element the callback is given is a present one
                // and no hole of the source needs to stay a hole of the result.
                ArrayCallbackMethod::Map if kind.null_holes() => filter_result(
                    checker,
                    signature,
                    array_targets,
                    udon_int,
                    source_shapes,
                    records, chained,)
                .filter(|_| {
                    let returned = super::super::types::returned_type(checker, signature, chained);
                    !receiver_elements_admit_undefined(checker, returned, array_targets, udon_int)
                })
                .map(Some)
                .or_else(|| callback_own_bindings.then_some(None)),
                ArrayCallbackMethod::Map => call
                    .node
                    .arguments()
                    .first()
                    .and_then(|&callback| {
                        convert_callback_results(
                            checker, checked, call.node, written_function(callback), array_targets, udon_int,
                            source_shapes, records, source,
                        )
                    })
                    .or_else(|| {
                        map_result(
                            checker,
                            signature,
                            array_targets,
                            udon_int,
                            source_shapes,
                            records, chained,)
                    })
                    .map(Some)
                .or_else(|| callback_own_bindings.then_some(None)),
                ArrayCallbackMethod::FlatMap => match call.node.arguments() {
                    [callback] => {
                        let callback = checker.type_at(*callback);
                        flat_map_result(
                            checker,
                            signature,
                            callback,
                            array_targets,
                            udon_int,
                            source_shapes,
                            records, chained,)
                        .map(Some)
                    }
                    _ => None,
                },
                _ => Some(None),
            }
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            let pending_result = result.is_none()
                && matches!(
                    method,
                    ArrayCallbackMethod::Map
                        | ArrayCallbackMethod::Reduce
                        | ArrayCallbackMethod::ReduceRight
                );
            if pending_result {
                checked.literal_keys.pending_callback_results.insert(site);
            }
            if let Some(argument) = call.node.arguments().first()
                && matches!(
                    argument.kind(),
                    Kind::Identifier | Kind::PropertyAccessExpression
                )
                && let Some(argument_site) = crate::site::Site::of_tsrs_expr(source, *argument)
                && super::super::absent_values::callback_wrapper_facts(
                    checker,
                    self.input.ordered_nodes(),
                    &self.input.source_nodes,
                    &mut self.calls,
                    *argument,
                )
            {
                checked
                    .literal_keys
                    .named_callback_facts
                    .insert(argument_site);
            }
            if matches!(
                method,
                ArrayCallbackMethod::Map
                    | ArrayCallbackMethod::ForEach
                    | ArrayCallbackMethod::Reduce
                    | ArrayCallbackMethod::ReduceRight
            ) && let Some(&argument) = call.node.arguments().first()
                && let argument = written_function(argument)
                && argument.kind() == Kind::ArrowFunction
                && tsrs_ast::has_syntactic_modifier(argument, tsrs_ast::ModifierFlags::Async)
                && let Some(arrow_site) = crate::site::Site::of_tsrs_node(source, argument)
            {
                async_element = Some((arrow_site, argument));
            }
            let fact = ArrayCallback {
                require_dense: !kind.stores_undefined()
                    && receiver_elements_admit_undefined(
                        checker,
                        receiver_type,
                        array_targets,
                        udon_int,
                    ),
                excludes_undefined: super::super::for_in::is_array_without_stored_undefined(
                    checker,
                    member.expression(),
                    receiver_type,
                    array_targets,
                ),
                result_excludes_undefined: method == ArrayCallbackMethod::FlatMap && {
                    let returned = super::super::types::returned_type(checker, signature, chained);
                    super::super::for_in::states_elements_without_undefined(
                        checker,
                        returned,
                        array_targets,
                    )
                },
                result_admits_undefined: method == ArrayCallbackMethod::Filter && {
                    let returned = super::super::types::returned_type(checker, signature, chained);
                    receiver_elements_admit_undefined(checker, returned, array_targets, udon_int)
                },
                method,
                array: ValueType::array(kind),
                element: callback_element(
                    checker,
                    &self.local_uses,
                    self.host,
                    method,
                    kind,
                    call.node,
                ),
                result,
            };
            if let Some(pending) = super::array_storage::Pending::of(call.node, site, fact) {
                self.pending_array_storage.push(pending);
                pending_storage = true;
            } else {
                checked.host_calls.array_callback_calls.insert(site, fact);
            }
        }
        if let Some((site, arrow)) = async_element {
            self.register_async_element(site, arrow);
        }
        pending_storage
    }

    /// The signature and captures of an async arrow passed to an array method, which the
    /// lowering makes a function of its own.
    fn register_async_element(
        &mut self,
        site: crate::site::Site<crate::site::ArrowFn>,
        arrow: P<Node>,
    ) {
        let assigned = self.input.assigned(self.checker);
        self.handler_cells(arrow, assigned);
        if let Ok(signature) = promise_callback_signature(
            self.checker,
            arrow,
            SignatureContext {
                udon_int: self.host.core.udon_int,
                array_targets: self.host.core.array_targets,
                assigned,
                source_shapes: &self.project.source_shapes,
                records: &self.project.records,
                return_carriers: self.returns,
            },
            false,
        ) {
            self.checked
                .host_calls
                .promise_callbacks
                .insert(site, signature);
        }
    }
    fn register_array_mutator_calls(&mut self, call: &ResolvedMemberCall) {
        let records = &self.project.records;
        let source_shapes = &self.project.source_shapes;
        let array_pop = self.host.library.array_pop;
        let array_shift = self.host.library.array_shift;
        let array_reverse = self.host.library.array_reverse;
        let array_copy_within = self.host.library.array_copy_within;
        let array_fill = self.host.library.array_fill;
        let udon_int = self.host.core.udon_int;
        let array_targets = self.host.core.array_targets;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        let member = &call.member;
        let signature = call.signature;
        let receiver_type = call.receiver_type;
        if let Some(declaration) = signature.declaration()
            && Some(declaration) == array_pop
            && let Some(symbol) = member.symbol(checker)
            && symbol.declarations() == [declaration]
            && array_kind(
                checker,
                receiver_type,
                array_targets,
                udon_int,
                source_shapes,
                records,
            )
            .is_ok()
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked.host_calls.array_pop_calls.insert(site);
        }
        if let Some(declaration) = signature.declaration()
            && Some(declaration) == array_shift
            && let Some(symbol) = member.symbol(checker)
            && symbol.declarations() == [declaration]
            && array_kind(
                checker,
                receiver_type,
                array_targets,
                udon_int,
                source_shapes,
                records,
            )
            .is_ok()
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked.host_calls.array_shift_calls.insert(site);
        }
        if let Some(declaration) = signature.declaration()
            && Some(declaration) == array_reverse
            && let Some(symbol) = member.symbol(checker)
            && symbol.declarations() == [declaration]
            && array_kind(
                checker,
                receiver_type,
                array_targets,
                udon_int,
                source_shapes,
                records,
            )
            .is_ok()
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked.host_calls.array_reverse_calls.insert(site);
        }
        if let Some(declaration) = signature.declaration()
            && Some(declaration) == array_copy_within
            && let Some(symbol) = member.symbol(checker)
            && symbol.declarations() == [declaration]
            && array_kind(
                checker,
                receiver_type,
                array_targets,
                udon_int,
                source_shapes,
                records,
            )
            .is_ok()
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked.host_calls.array_copy_within_calls.insert(site);
        }
        if let Some(declaration) = signature.declaration()
            && Some(declaration) == array_fill
            && let Some(symbol) = member.symbol(checker)
            && symbol.declarations() == [declaration]
            && (array_kind(
                checker,
                receiver_type,
                array_targets,
                udon_int,
                source_shapes,
                records,
            )
            .is_ok()
                // An allocation with no type argument is an `any[]` to the checker; the
                // annotation of the binding that receives the filled array gives its kind.
                || {
                    let allocation = member.expression();
                    matches!(allocation.kind(), Kind::NewExpression | Kind::CallExpression)
                        && allocations::filled_annotation(checker, array_fill, allocation)
                            .is_some_and(|declared| {
                                array_kind(
                                    checker,
                                    declared,
                                    array_targets,
                                    udon_int,
                                    source_shapes,
                                    records,
                                )
                                .is_ok()
                            })
                })
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked.host_calls.array_fill_calls.insert(site);
        }
    }
    pub(super) fn register_string_calls(&mut self, call: &ResolvedMemberCall) {
        let string_declarations = &self.host.library.string_declarations;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        let member = &call.member;
        let signature = call.signature;
        if let Some(declaration) = signature.declaration()
            && let Some((_, StringMember::Transform(operation))) = string_declarations
                .iter()
                .find(|(candidate, _)| *candidate == declaration)
            && let Some(symbol) = member.symbol(checker)
            && symbol.declarations() == [declaration]
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked
                .host_calls
                .string_transform_calls
                .insert(site, *operation);
        }
        if let Some(declaration) = signature.declaration()
            && let Some((_, StringMember::Pad(start))) = string_declarations
                .iter()
                .find(|(candidate, _)| *candidate == declaration)
            && let Some(symbol) = member.symbol(checker)
            && symbol.declarations() == [declaration]
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked.host_calls.string_pad_calls.insert(site, *start);
        }
        if let Some(declaration) = signature.declaration()
            && let Some((_, StringMember::Refused(method))) = string_declarations
                .iter()
                .find(|(candidate, _)| *candidate == declaration)
            && let Some(symbol) = member.symbol(checker)
            // Why `contains`: the library declares `localeCompare` and `normalize` as overloads of
            // one symbol.
            && symbol.declarations().contains(&declaration)
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked
                .host_calls
                .refused_string_calls
                .insert(site, *method);
        }
        // Why `contains`: the library declares `normalize` as two overloads of one symbol, and every
        // call of it, whatever its form argument, is refused alike.
        if let Some(declaration) = signature.declaration()
            && let Some((_, StringMember::Normalize)) = string_declarations
                .iter()
                .find(|(candidate, _)| *candidate == declaration)
            && let Some(symbol) = member.symbol(checker)
            && symbol.declarations().contains(&declaration)
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked.host_calls.string_normalize_calls.insert(site);
        }
        // Why the arguments are checked and not only the declaration: the overloads for a pattern
        // and for a replacer function share the symbol, and the helper takes two strings.
        if let Some(declaration) = signature.declaration()
            && let Some((_, StringMember::ReplaceAll)) = string_declarations
                .iter()
                .find(|(candidate, _)| *candidate == declaration)
            && let Some(symbol) = member.symbol(checker)
            && symbol.declarations().contains(&declaration)
            && let [search, replacement] = call.node.arguments().to_vec().as_slice()
            && [*search, *replacement].into_iter().all(|argument| {
                let ty = checker.type_at(argument);
                // Why members are checked: `"-" | "_"` is a string, `string | undefined` is not.
                ty.flags().intersects(TypeFlags::StringLike)
                    || (ty.flags().intersects(TypeFlags::Union)
                        && ty
                            .types()
                            .iter()
                            .all(|member| member.flags().intersects(TypeFlags::StringLike)))
            })
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked.host_calls.string_replace_all_calls.insert(site);
        }
        if let Some(declaration) = signature.declaration()
            && let Some((_, StringMember::Search(operation))) = string_declarations
                .iter()
                .find(|(candidate, _)| *candidate == declaration)
            && let Some(symbol) = member.symbol(checker)
            && symbol.declarations() == [declaration]
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked
                .host_calls
                .string_search_calls
                .insert(site, *operation);
        }
        if let Some(declaration) = signature.declaration()
            && string_declarations.contains(&(declaration, StringMember::Slice))
            && let Some(symbol) = member.symbol(checker)
            && symbol.declarations() == [declaration]
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked.host_calls.string_slice_calls.insert(site);
        }
        if let Some(declaration) = signature.declaration()
            && string_declarations.contains(&(declaration, StringMember::Replace))
            && let Some(symbol) = member.symbol(checker)
            // `replace` has overloads for patterns and replacer functions, so the symbol holds
            // more than one declaration; the call is the one whose resolved signature is listed.
            && symbol.declarations().contains(&declaration)
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked.host_calls.string_replace_calls.insert(site);
        }
        if let Some(declaration) = signature.declaration()
            && string_declarations.contains(&(declaration, StringMember::Split))
            && let Some(symbol) = member.symbol(checker)
            // `split` has a second library overload for `Symbol.split`, so the symbol holds more
            // than one declaration; the call is the one whose resolved signature is the library's.
            && symbol.declarations().contains(&declaration)
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked.host_calls.string_split_calls.insert(site);
        }
        if let Some(declaration) = signature.declaration()
            && string_declarations.contains(&(declaration, StringMember::ToString))
            && let Some(symbol) = member.symbol(checker)
            && symbol.declarations() == [declaration]
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked.host_calls.string_to_string_calls.insert(site);
        }
    }
    /// `ref.method()` where `ref` has a behaviour class's type. The fact names the class and the
    /// method; a method that cannot be a cross-behaviour call carries the reason, so the
    /// lowering rejects the call with it instead of falling back to a call that does not exist.
    pub(super) fn register_behaviour_call(&mut self, call: &ResolvedMemberCall) {
        let Some(binding) = self.host.native.behaviour_invocation(
            self.checker,
            self.checked,
            call.node,
            call.receiver_type,
            &call.member,
            call.signature,
        ) else {
            return;
        };
        // A retained declaration can also be a local call. Only body reach can say so.
        if binding.retained
            && super::super::called_body::local_value_symbol(self.checker, call.callee).is_some()
        {
            return;
        }
        let this_is_instance = matches!(this_binding::this_at(call.node), This::Instance { .. });
        let Some(fact) = self.build_behaviour_call(binding, this_is_instance) else {
            return;
        };
        let Some(site) = crate::site::Site::of_tsrs_call(self.input.text, call.node) else {
            return;
        };
        self.checked
            .project_calls
            .behaviour_calls
            .insert(site, fact);
    }
    fn build_behaviour_call(
        &mut self,
        binding: super::super::host_registry::BehaviourInvocation,
        this_is_instance: bool,
    ) -> Option<BehaviourCall> {
        use super::super::host_registry::{BehaviourHandle, BehaviourInvocation};
        let BehaviourInvocation {
            held: BehaviourHandle {
                class, interface, ..
            },
            interface_method,
            name,
            owner,
            signature,
            retained,
            overloaded,
            layout: class_layout,
        } = binding;
        let contract = class_layout.as_ref().map(|layout| &layout.contract);
        let promise_symbol = self.host.core.promise_symbol;
        let checker = &mut *self.checker;
        // A real interface is authored in the linked program. A class surface
        // can only be supplied by its selected original declaration.
        let returns_promise = contract.map_or_else(
            || {
                if !interface {
                    return false;
                }
                let returned = checker.get_return_type_of_signature_exported(signature);
                promise_symbol.is_some()
                    && returned.object_flags().intersects(ObjectFlags::Reference)
                    && returned.target().and_then(|target| target.symbol()) == promise_symbol
            },
            |surface| surface.promise && (!surface.asynchronous || retained),
        );
        let mut refusal = if overloaded {
            Some("an overloaded method has no single parameter layout to export")
        } else if name.starts_with('_') || crate::hir::Event::from_method(&name).is_some() {
            Some(
                "a method named like a Unity event or starting with `_` is not exported as a custom event",
            )
        } else if contract.map_or_else(
            || interface_method.is_some_and(|m| m.question_token().is_some()),
            |surface| surface.optional,
        ) {
            Some("an optional method has no export to call")
        } else if returns_promise {
            Some(
                "an async method returns before its work is done, so the call would not wait for it",
            )
        } else {
            None
        };
        // The resolved types of the parameters and the result, and the names of their variables.
        let assigned = self.input.assigned(checker);
        let context = || SignatureContext {
            udon_int: self.host.core.udon_int,
            array_targets: self.host.core.array_targets,
            assigned,
            source_shapes: &self.project.source_shapes,
            records: &self.project.records,
            return_carriers: self.returns,
        };
        let nominal = class_layout
            .as_ref()
            .and_then(|layout| layout.nominal.clone());
        if retained && nominal.is_none() && refusal.is_none() {
            refusal =
                Some("a retained behaviour handle has no authenticated nominal export layout");
        }
        let layout = class_layout.as_ref().map(|layout| layout.names.clone());
        let resolved = signature;
        let signature = if interface {
            method_signature(checker, interface_method?, context()).ok()
        } else {
            contract.and_then(|surface| {
                surface.bind(
                    checker,
                    resolved,
                    context(),
                    &self.host.native.storage_types,
                )
            })
        };
        // An interface's names come from the interface alone, and the lowering writes them
        // because only it knows the name the interface was declared with. Here the member's own
        // name and its parameters' names are collected, with an empty result name when it returns.
        let layout = if interface {
            let declaration = interface_method?;
            let plain = declaration.type_parameters().is_empty()
                && declaration.parameters().iter().all(|parameter| {
                    parameter
                        .name()
                        .is_some_and(|pattern| pattern.kind() == Kind::Identifier)
                        && parameter
                            .as_parameter_declaration()
                            .dot_dot_dot_token()
                            .is_none()
                });
            signature
                .as_ref()
                .map(|signature| crate::behaviour_names::ExportNames {
                    nominal_path: None,
                    label: name.clone(),
                    parameters: declaration
                        .parameters()
                        .iter()
                        .filter_map(|parameter| parameter.name().map(|name| name.text().to_owned()))
                        .collect(),
                    result: matches!(signature.return_kind, crate::check::ReturnKind::Value(_))
                        .then(String::new),
                    patterns: Vec::new(),
                    plain,
                    defaulted: false,
                    rest: false,
                })
        } else {
            layout
        };
        let interface_parameters =
            interface_parameters(signature.as_ref(), &self.host.native.behaviour_interfaces);
        // A function value is a number or an object that only the program that made it can
        // call, so none may cross to or from another behaviour.
        let holds_functions = if interface {
            let returned = checker.get_return_type_of_signature_exported(resolved);
            let mut seen = HashSet::default();
            holds_function(checker, &self.host.native, false, returned, &mut seen)
                || (0..resolved.parameters().len())
                    .filter(|position| interface_parameters.get(*position) != Some(&true))
                    .any(|position| {
                        let ty = checker.get_type_at_position_exported(resolved, position);
                        holds_function(checker, &self.host.native, false, ty, &mut seen)
                    })
        } else {
            contract.is_some_and(|surface| surface.holds_functions)
        };
        // A record is copied by field when it is passed, so a getter behind one of its
        // fields would run once at the copy where the callee's reads run it each time. Which
        // class the argument is does not follow from its type, but an argument must have every
        // field of the record, so a class that declares an accessor of one field and cannot
        // have the others (no base class, no parameter property) is not a candidate.
        let extended = signature
            .as_ref()
            .is_some_and(|signature| {
                signature.parameters.iter().any(|parameter| {
                    matches!(
                        parameter.ty.payload,
                        Some(
                            crate::hir::PayloadKind::Object(_)
                                | crate::hir::PayloadKind::Array(
                                    crate::hir::ArrayElementKind::Object(_)
                                        | crate::hir::ArrayElementKind::NullableObject(_)
                                )
                        )
                    )
                })
            })
            .then(|| {
                // Why kept: the classes do not change between calls, and finding them reads
                // every node of the program.
                self.extended
                    .get_or_init(|| {
                        super::super::inheritance::extended_classes(self.checker, &self.input.nodes)
                    })
                    .clone()
            })
            .flatten();
        let accessor = signature.as_ref().is_some_and(|signature| {
            signature.parameters.iter().any(|parameter| {
                // The elements of an array of records are read by the callee as the record is.
                matches!(parameter.ty.payload, Some(
                    crate::hir::PayloadKind::Object(shape)
                    | crate::hir::PayloadKind::Array(
                        crate::hir::ArrayElementKind::Object(shape)
                        | crate::hir::ArrayElementKind::NullableObject(shape)
                        | crate::hir::ArrayElementKind::NullableUndefinedObject(shape),
                    ))
                if record_has_accessor(
                    &self.project.records.shapes,
                    &self.input.accessors,
                    extended.as_deref(),
                    shape,
                    &mut Vec::new(),
                ))
            })
        });
        let refusal = refusal.or_else(|| {
            layout_refusal(
                layout.as_ref(),
                signature.as_ref(),
                accessor,
                contract.map_or_else(|| resolved.parameters().len(), InvocationContract::arity),
                resolved
                    .declaration()
                    .is_some_and(super::super::rest_methods::untyped_rest),
                holds_functions,
            )
        });
        Some(BehaviourCall {
            class,
            method: name,
            nominal: if refusal.is_none() { nominal } else { None },
            refusal,
            layout: layout.map(|layout| BehaviourLayout {
                label: layout.label,
                parameters: layout.parameters,
                result: layout.result,
            }),
            signature,
            rest: contract.map_or_else(
                || interface && resolved.has_rest_parameter(),
                |surface| surface.rest,
            ),
            declared_in: owner,
            interface_parameters,
            this_is_instance,
            holds_functions,
        })
    }
    /// `gameObject.GetComponent<T>()` through the host's behaviour lookup. The type argument names
    /// the class; one that is no project behaviour is recorded without a class, so the lowering
    /// refuses it instead of looking something else up.
    pub(super) fn register_behaviour_lookup(&mut self, call: &ResolvedMemberCall) {
        let Some(declaration) = call.signature.declaration() else {
            return;
        };
        if !self.host.native.behaviour_lookups.contains(&declaration) {
            return;
        }
        let checker = &mut *self.checker;
        let class = call
            .node
            .as_call_expression()
            .type_arguments()
            .and_then(|arguments| match arguments.nodes() {
                [argument] => Some(*argument),
                _ => None,
            })
            .map(|argument| checker.get_type_from_type_node_exported(argument))
            .and_then(|ty| self.host.native.behaviour_handles.get(&ty))
            .map(|held| held.class);
        let Some(site) = crate::site::Site::of_tsrs_call(self.input.text, call.node) else {
            return;
        };
        self.checked
            .project_calls
            .behaviour_lookups
            .insert(site, BehaviourLookup { class });
    }
    pub(super) fn register_this_call(&mut self, node: P<Node>, callee: P<Node>) {
        let declarations = &self.input.declarations;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        let env = self.environment;
        // `super.name(...)` resolves to the method the base declares, which the lowering calls
        // directly where `this.name(...)` takes the override of the class below.
        if callee.kind() != Kind::PropertyAccessExpression {
            return;
        }
        let receiver = callee.as_property_access_expression().expression();
        if !matches!(receiver.kind(), Kind::ThisKeyword | Kind::SuperKeyword)
            && !crate::site::Site::of_tsrs_expr(source, receiver)
                .is_some_and(|site| checked.nominal_behaviours.current_held(site))
        {
            return;
        }
        let signature = checker.get_resolved_signature_exported(node);
        let symbol = super::super::called_body::local_value_symbol(checker, callee);
        if let Some(declaration) = super::super::method_fields::called_method(symbol, signature)
            // Why not the declaration of the type: it can be the method of another literal.
            && let Some(declaration) =
                match super::super::this_binding::literal_method_owner(receiver) {
                    Some(_) => self.calls.retained_literal_method(
                        checker,
                        &self.input.source_nodes,
                        callee,
                        receiver,
                        callee.as_property_access_expression().name().text(),
                    ),
                    None => Some(declaration),
                }
            && let Some(name) = declaration.name()
        {
            let site = crate::site::Site::of_tsrs_call(source, node);
            let member = callee.as_property_access_expression().name();
            let method = env.method_use(
                site.map(|call| call.instance()),
                method_offset(source, member),
            );
            if (declaration.kind() == Kind::PropertyDeclaration
                || declarations.contains(&declaration)
                || method.instance.is_some())
                && let Some(site) = site
                && let Some(authored) = method_offset(source, name)
            {
                let target = method.checked_offset(authored);
                checked
                    .project_calls
                    .method_calls
                    .insert(site, crate::hir::FunctionId(target));
            }
        }
    }
}

/// How `JSON.stringify` writes a value of `ty` that is a boolean, a number or a string, and
/// whether the value may be `null`, which is written as `null`. Why not one that may be
/// `undefined`: `JSON.stringify(undefined)` is `undefined`, no text.
fn json_scalar(ty: P<Type>, udon_int: Option<P<Type>>) -> Option<(JsonElement, bool)> {
    let value = value_type(ty, udon_int).ok()?;
    if value.undefined {
        return None;
    }
    let element = match value.payload? {
        PayloadKind::Scalar(ScalarKind::Boolean) => JsonElement::Boolean,
        PayloadKind::Scalar(ScalarKind::Number) => JsonElement::Number,
        PayloadKind::Scalar(ScalarKind::String) => JsonElement::String,
        _ => return None,
    };
    Some((element, value.null))
}

/// The properties `JSON.stringify(object)` writes for an object of numbers, booleans, strings and
/// objects of classes, in the order they are listed. Why only classes below the top: the object
/// of a literal has no declaration to resolve its properties from, and a class that contains
/// itself would not end.
/// The properties in the order `JSON.stringify` writes them: the keys that are array indexes
/// first, in ascending order, and the others as they came.
fn index_keys_first(mut properties: Vec<JsonProperty>) -> Vec<JsonProperty> {
    crate::integer_keys::order_keys(&mut properties, |property| property.name.as_str());
    properties
}

fn json_properties(
    checker: &mut Checker,
    records: &records::Records,
    udon_int: Option<P<Type>>,
    scope: &JsonScope<'_>,
) -> Option<JsonRoot> {
    if scope.root.kind() == Kind::ThisKeyword {
        let (class, own, shape) = scope.instance_receiver(checker, scope.root)?;
        if instance_in_method(scope.root)? != class {
            return None;
        }
        // Why only with a `toJSON`: a method a subclass inherits runs on that subclass's object,
        // which `JsonRoot::This` writes without the class being held as a view.
        if let Some(to_json) =
            json_makers::this_to_json_owner(checker, records, udon_int, scope, own)
        {
            return json_makers::to_json_made(
                checker,
                records,
                udon_int,
                scope,
                to_json,
                &mut Vec::new(),
            )
            .map(JsonRoot::Made);
        }
        let below = below_in(scope.hierarchy, class);
        if below.is_empty() {
            let properties =
                class_json_properties(checker, records, udon_int, scope, own, &mut Vec::new())?;
            if !properties.iter().any(json_property_optional) {
                return Some(JsonRoot::Plain(properties));
            }
            // Optional keys require the whole program's presence stores, not an eager writer.
            // A leaf of an admitted hierarchy is not a standalone class either.
            return (!scope.hierarchy.iter().any(|(derived, _)| *derived == class))
                .then(|| JsonRoot::declared(shape, properties));
        }
        // An instance of the class is the class itself or one below it, never a value of a
        // subclass with more properties, so each is written by its own layout.
        let exact = |checker: &mut Checker, class: P<Node>| {
            let (_, own, shape) = *scope.source_shapes.iter().find(|(c, _, _)| *c == class)?;
            let properties = class_json_properties_of(
                checker,
                records,
                udon_int,
                scope,
                own,
                &mut Vec::new(),
                true,
            )?;
            Some((shape, properties))
        };
        let (_, itself) = exact(checker, class)?;
        let mut alternatives = Vec::new();
        for class in below {
            alternatives.push(exact(checker, class)?);
        }
        // Why an optional property is refused here: the text of `this` of a hierarchy is written
        // where the call is, before the program's `delete`s are known, and a `delete` that is
        // stored again moves the key, which the declared order cannot say.
        if itself
            .iter()
            .chain(alternatives.iter().flat_map(|(_, properties)| properties))
            .any(json_property_optional)
        {
            return None;
        }
        return Some(JsonRoot::This(itself, alternatives));
    }
    let declared = checker.type_at(scope.root);
    if let Some(owner) = json_makers::to_json_owner(checker, records, udon_int, scope, declared) {
        return json_makers::to_json_made(
            checker,
            records,
            udon_int,
            scope,
            owner,
            &mut Vec::new(),
        )
        .map(JsonRoot::Made);
    }
    if let Some(made) =
        json_makers::rows_made(checker, records, udon_int, scope, declared, &mut Vec::new())
    {
        return Some(JsonRoot::MadeRows(made));
    }
    let inner = wrappers::skip_outer_expressions(scope.root, wrappers::TYPED);
    if inner.kind() == Kind::CallExpression
        && let Some(made) =
            json_makers::maker_properties(checker, records, udon_int, scope, inner, declared)
    {
        return Some(JsonRoot::Made(made));
    }
    if records.shape(checker, declared, udon_int).is_some() {
        return json_makers::shaped_properties(
            checker,
            records,
            udon_int,
            scope,
            declared,
            &mut Vec::new(),
        )
        .map(JsonRoot::Made);
    }
    let shape = scope
        .source_shapes
        .iter()
        .find(|(_, own, _)| *own == declared)
        .map(|(_, _, shape)| *shape)?;
    let properties =
        class_json_properties(checker, records, udon_int, scope, declared, &mut Vec::new())?;
    Some(JsonRoot::declared(shape, properties))
}

/// The function of a made object, by the position its name starts at after the trivia before it,
/// as the checker names functions.
fn trim_made_function(source: &str, made: &mut JsonMade) {
    if let JsonOrder::Returns(function)
    | JsonOrder::ToJson {
        call: ToJsonCall::Method(function),
        ..
    } = &mut made.order
    {
        *function = crate::hir::FunctionId(tsrs_scanner::skip_trivia(source, function.0));
    }
    if let JsonOrder::Classes { arms, .. } = &mut made.order {
        for arm in arms {
            trim_made_function(source, arm);
        }
    }
    for property in &mut made.properties {
        trim_made(source, &mut property.kind);
    }
}

fn trim_rows(source: &str, rows: &mut JsonRows) {
    match rows {
        JsonRows::Single(made) => trim_made_function(source, made),
        JsonRows::Again(_) => {}
        JsonRows::ClosedView { arms, .. } => {
            for made in arms {
                trim_made_function(source, made);
            }
        }
    }
}

fn trim_made(source: &str, kind: &mut JsonValueKind) {
    match kind {
        JsonValueKind::Made(made) => trim_made_function(source, made),
        JsonValueKind::MadeRows(rows) => trim_rows(source, rows),
        JsonValueKind::Object(children) => {
            for child in children {
                trim_made(source, &mut child.kind);
            }
        }
        _ => {}
    }
}

/// What the text of a `JSON.stringify` is made from.
enum JsonRoot {
    Plain(Vec<JsonProperty>),
    /// `this` of a method of a class that others in an admitted hierarchy extend: the properties of
    /// the class itself, and of each class below it, which `inherit_members` picks from.
    This(Vec<JsonProperty>, Vec<(ShapeId, Vec<JsonProperty>)>),
    /// The object a function makes, whose order the lowering reads from the function.
    Made(JsonMade),
    /// An array whose elements are written by the checked row plan.
    MadeRows(JsonRows),
}

impl JsonRoot {
    fn declared(shape: ShapeId, properties: Vec<JsonProperty>) -> Self {
        Self::Made(JsonMade {
            order: JsonOrder::Declared,
            shape,
            properties,
        })
    }
}

/// Whether a property, or a property of an object it holds, may be absent from the text.
fn json_property_optional(property: &JsonProperty) -> bool {
    property.optional
        || matches!(&property.kind, JsonValueKind::Object(children) if children.iter().any(json_property_optional))
}

/// The class whose instance `this` is at a `JSON.stringify(this)`. Why only in a method or an
/// accessor: in a constructor or a property initializer the instance may not have all its
/// properties yet. Why an instance of that class and not of another: the admission of the class
/// refuses one that has a subclass.
fn instance_in_method(this: P<Node>) -> Option<P<Node>> {
    match this_binding::this_at(this) {
        This::Instance { class, member }
            if class.kind() == Kind::ClassDeclaration
                && member.kind() != Kind::Constructor
                && member.kind() != Kind::PropertyDeclaration =>
        {
            Some(class)
        }
        This::Instance { .. } | This::Class { .. } | This::Neither => None,
    }
}

/// Checker facts and pending registrations for one `JSON.stringify(root)` call.
struct JsonScope<'a> {
    /// The methods that are members of an object literal, by the position of their name, with the
    /// layout of that literal.
    literal_methods: &'a HashMap<SourceOffset, ShapeId>,
    /// The signatures function values are held by.
    tags: &'a crate::check::function_tags::Tags,
    /// What the writer calls them by.
    tagged: &'a FunctionTagFacts,
    /// The literals whose `toJSON` method the writer calls for every object of a layout.
    to_json_literals: std::cell::RefCell<Vec<(ShapeId, P<Node>)>>,
    /// Set when the writer calls the function value that a `toJSON` property holds.
    held_to_json: std::cell::Cell<bool>,
    /// The tag dispatches the writer calls, which have no source reference to keep them.
    json_dispatches: std::cell::RefCell<HashSet<SourceOffset>>,
    /// Set when the call was refused because of a `toJSON`.
    to_json_refused: std::cell::Cell<bool>,
    source: &'a str,
    root: P<Node>,
    /// The project classes: the declaration, the instance type and the shape.
    source_shapes: &'a [(P<Node>, P<Type>, ShapeId)],
    /// Each admitted class that extends a project class, with that class.
    hierarchy: &'a [(P<Node>, P<Node>)],
    /// The identity of each field declaration of the project.
    fields: &'a [(P<Node>, u32)],
    /// The library's `Array` declarations, which a project declaration of the same name is not.
    array_targets: arrays::Targets,
    /// Finalized runtime layouts of the views already proved by the checker.
    views: &'a HashMap<crate::hir::ViewId, crate::hir::View>,
    /// The calls the text takes to make the objects it writes, keyed by the call's site. The
    /// lowering refuses the call when it does not run the function whose name position is stored.
    made: std::cell::RefCell<Vec<(crate::site::Site<crate::site::CallExpr>, u32)>>,
    /// The plans of the record shapes that hold themselves; `None` while one is being made.
    again: std::cell::RefCell<HashMap<ShapeId, Option<JsonMade>>>,
    /// The classes whose instances the writer writes.
    read_classes: std::cell::RefCell<Vec<ShapeId>>,
}

/// The scalar element and the number of array levels of a type that is an array of booleans,
/// numbers or strings, up to four levels.
fn json_scalar_array(
    checker: &mut Checker,
    udon_int: Option<P<Type>>,
    scope: &JsonScope<'_>,
    ty: P<Type>,
) -> Option<(JsonElement, usize)> {
    if let Some(element) = scalar_array_element(checker, udon_int, scope, ty) {
        return Some((element, 0));
    }
    if let Some(element) = scalar_rows_element(checker, udon_int, scope, ty) {
        return Some((element, 1));
    }
    if let Some(element) = scalar_cubes_element(checker, udon_int, scope, ty) {
        return Some((element, 2));
    }
    scalar_hypercubes_element(checker, udon_int, scope, ty).map(|element| (element, 3))
}

/// The element of an array type whose elements are booleans, numbers or strings or `null`. A
/// `null` element is written as `null`, so the type fixes the text of every element.
fn nullable_scalar_array_element(
    checker: &mut Checker,
    udon_int: Option<P<Type>>,
    scope: &JsonScope<'_>,
    ty: P<Type>,
) -> Option<(JsonElement, JsonHoles)> {
    if arrays::is_tuple(ty) || !arrays::is_canonical(ty, scope.array_targets) {
        return None;
    }
    let [element] = crate::type_arguments(checker, ty) else {
        return None;
    };
    let (kind, null, undefined) = holed_scalar(*element, udon_int)?;
    let holes = match (null, undefined) {
        (true, false) => JsonHoles::Null,
        (false, _) => JsonHoles::Undefined,
        (true, true) => JsonHoles::Both,
    };
    let element = match kind {
        ScalarKind::Boolean => JsonElement::Boolean,
        ScalarKind::Number => JsonElement::Number,
        ScalarKind::String => JsonElement::String,
        _ => return None,
    };
    Some((element, holes))
}

/// The element of an array type whose elements are all booleans, numbers or strings, which are
/// never `null` or `undefined` in such an array.
fn scalar_array_element(
    checker: &mut Checker,
    udon_int: Option<P<Type>>,
    scope: &JsonScope<'_>,
    ty: P<Type>,
) -> Option<JsonElement> {
    if arrays::is_tuple(ty) || !arrays::is_canonical(ty, scope.array_targets) {
        return None;
    }
    let [element] = crate::type_arguments(checker, ty) else {
        return None;
    };
    match value_type(*element, udon_int).ok()? {
        present if present == ValueType::plain(ScalarKind::Boolean) => Some(JsonElement::Boolean),
        present if present == ValueType::plain(ScalarKind::Number) => Some(JsonElement::Number),
        present if present == ValueType::plain(ScalarKind::String) => Some(JsonElement::String),
        _ => None,
    }
}

/// The element of an array type whose elements are arrays of booleans, numbers or strings.
fn scalar_rows_element(
    checker: &mut Checker,
    udon_int: Option<P<Type>>,
    scope: &JsonScope<'_>,
    ty: P<Type>,
) -> Option<JsonElement> {
    if arrays::is_tuple(ty) || !arrays::is_canonical(ty, scope.array_targets) {
        return None;
    }
    let [row] = crate::type_arguments(checker, ty) else {
        return None;
    };
    scalar_array_element(checker, udon_int, scope, *row)
}

/// Whether `ty` is the library's array type.
fn declared_is_object_array(checker: &mut Checker, scope: &JsonScope<'_>, ty: P<Type>) -> bool {
    !arrays::is_tuple(ty)
        && arrays::is_canonical(ty, scope.array_targets)
        && crate::type_arguments(checker, ty).len() == 1
}

/// The element of an array type whose elements are arrays of arrays of booleans, numbers or
/// strings.
fn scalar_cubes_element(
    checker: &mut Checker,
    udon_int: Option<P<Type>>,
    scope: &JsonScope<'_>,
    ty: P<Type>,
) -> Option<JsonElement> {
    if arrays::is_tuple(ty) || !arrays::is_canonical(ty, scope.array_targets) {
        return None;
    }
    let [plane] = crate::type_arguments(checker, ty) else {
        return None;
    };
    scalar_rows_element(checker, udon_int, scope, *plane)
}

fn scalar_hypercubes_element(
    checker: &mut Checker,
    udon_int: Option<P<Type>>,
    scope: &JsonScope<'_>,
    ty: P<Type>,
) -> Option<JsonElement> {
    if arrays::is_tuple(ty) || !arrays::is_canonical(ty, scope.array_targets) {
        return None;
    }
    let [cube] = crate::type_arguments(checker, ty) else {
        return None;
    };
    scalar_cubes_element(checker, udon_int, scope, *cube)
}

/// The fields the constructor must assign, in declaration order: the ones whose keys appear where
/// the body first assigns them. They are declared after every field with an initializer, so the
/// order of keys is the same whether TypeScript defines class fields or assigns them, once the
/// lowered constructor is proved to begin with those assignments in that order
/// (`ConstructorOrder` in the lowering). Why both modes: with `useDefineForClassFields` the
/// declaration defines the key before the body runs, and without it (TypeScript's default below
/// ES2022, which the Node oracle runs) the first assignment adds it.
fn pending_fields(fields: &[P<Node>]) -> Option<Vec<P<Node>>> {
    // A definite field is defined (as `undefined`) in place like an initialized one, so the
    // pending run it interrupts does not include it; one after the run starts is pending like
    // a plain field and must be assigned in place.
    let mut pending = Vec::new();
    for field in fields
        .iter()
        .copied()
        // An uninitialized optional field need not be assigned by the constructor.
        .filter(|field| field.initializer().is_some() || !optional_field(*field))
        .skip_while(|field| field.initializer().is_some() || definite_field(*field))
    {
        if field.initializer().is_some() {
            return None;
        }
        pending.push(field);
    }
    Some(pending)
}

/// The class and its bases in the admitted hierarchy, the base first.
fn base_first(hierarchy: &[(P<Node>, P<Node>)], class: P<Node>) -> Vec<P<Node>> {
    let mut chain = above_in(hierarchy, class);
    chain.reverse();
    chain
}

/// The properties of an instance of a project class whose instance properties all have an
/// initializer or are parameter properties, written in the order they are defined. Why not any
/// class: a value of the class's type may be an instance of a subclass with more properties, and
/// a property the constructor body may leave unassigned is absent from the text.
fn class_json_properties(
    checker: &mut Checker,
    records: &records::Records,
    udon_int: Option<P<Type>>,
    scope: &JsonScope<'_>,
    ty: P<Type>,
    outer: &mut Vec<ShapeId>,
) -> Option<Vec<JsonProperty>> {
    class_json_properties_of(checker, records, udon_int, scope, ty, outer, false)
}

/// `class_json_properties`, for an `exact` instance: the object is of the class itself, so a
/// class that others extend is written by its own layout too.
fn class_json_properties_of(
    checker: &mut Checker,
    records: &records::Records,
    udon_int: Option<P<Type>>,
    scope: &JsonScope<'_>,
    ty: P<Type>,
    outer: &mut Vec<ShapeId>,
    exact: bool,
) -> Option<Vec<JsonProperty>> {
    let (class, _, shape) = scope.source_shapes.iter().find(|(_, own, _)| *own == ty)?;
    if class.kind() != Kind::ClassDeclaration
        || !class.type_parameters().is_empty()
        || !(class.modifier_flags() & !ModifierFlags::Export).is_empty()
        || (!crate::check::inheritance::clause_entries(*class).is_empty()
            && !scope.hierarchy.iter().any(|(sub, _)| sub == class))
        || (!exact && scope.hierarchy.iter().any(|(_, base)| base == class))
    {
        return None;
    }
    // The classes whose members the instance has, the base first: a class of an admitted
    // hierarchy declares its own fields after those of its bases, as the instance does.
    let chain = base_first(scope.hierarchy, *class);
    let mut own_seeds = Vec::new();
    let mut seeds = Vec::new();
    for member in super::super::class_keys::members(&chain)? {
        let visibility = ModifierFlags::Public | ModifierFlags::Private | ModifierFlags::Protected;
        let member = match member {
            Member::ParameterProperty(parameter) => {
                seeds.push(parameter);
                continue;
            }
            // A static member is a property of the class, which no instance has.
            Member::Static(member) => {
                if !(member.modifier_flags()
                    & !(visibility | ModifierFlags::Static | ModifierFlags::Readonly))
                    .is_empty()
                {
                    return None;
                }
                continue;
            }
            // A method or an accessor is on the prototype: it adds no property of the instance, so
            // the text stays the properties in order. Why not `toJSON`: `JSON.stringify` reads it,
            // calls it and writes what it returns instead of the properties.
            Member::Method(member) => {
                if crate::check::called_body::is_to_json_name(member.name()?.text())
                    || !(member.modifier_flags() & !visibility).is_empty()
                {
                    return None;
                }
                continue;
            }
            Member::Field(member) => member,
        };
        // A field without an initializer, `!` or `?` of a class without a base is assigned a value
        // of its type, which the kinds below keep to ones without `undefined`; its place is
        // `pending_fields`'s. Why the assignment is not proved here: the lowering of the
        // constructor proves that every normal exit has assigned every such field and refuses the
        // class otherwise (`constructor normal exit does not establish every Ready field`).
        let constructed = member.postfix_token().is_none() || definite_field(member);
        if member.initializer().is_none() && !constructed && !optional_field(member) {
            return None;
        }
        own_seeds.push(member);
        seeds.push(member);
    }
    // A definite field outside the proven constructor writes can still be undefined.
    let constructed = pending_fields(&own_seeds)?;
    let mut properties = Vec::new();
    for member in &seeds {
        let key = member.name().filter(|key| {
            key.kind() == Kind::Identifier
                || matches!(key.kind(), Kind::StringLiteral | Kind::NumericLiteral)
        })?;
        // Why a private or protected property is written: the modifier is erased, so it is an
        // own property like a public one (`#x` is no identifier and is refused above).
        if !(member.modifier_flags()
            & !(ModifierFlags::Public
                | ModifierFlags::Private
                | ModifierFlags::Protected
                | ModifierFlags::Readonly))
            .is_empty()
        {
            return None;
        }
        let symbol = checker.symbol_at(key)?;
        let declared = super::super::element_types::symbol_type(checker, symbol);
        // A property that may be `undefined` is left out of the text while it is, and keeps its
        // place in the order when it is assigned, because the class defines every field up front.
        // `null` is written, which this path does not do for these kinds.
        let (declared, optional) = {
            let present = checker.get_non_nullable_type(declared);
            if present == declared {
                (declared, false)
            } else if nullability::may_be_null(declared) {
                return None;
            } else {
                (present, true)
            }
        };
        let is_constructed = constructed.contains(member);
        let optional = optional || (definite_field(*member) && !is_constructed);
        // Why the property of the type and not the symbol of its name: an access through the
        // variable resolves to the former, which the checks of what may change compare with.
        let property = checker
            .get_properties_of_type_exported(ty)
            .iter()
            .find(|property| property.name() == key.text())
            .copied()?;
        let kind = match value_type(declared, udon_int) {
            Ok(present) if present == ValueType::plain(ScalarKind::Boolean) => {
                JsonValueKind::Boolean
            }
            Ok(present) if present == ValueType::plain(ScalarKind::Number) => JsonValueKind::Number,
            Ok(present) if present == ValueType::plain(ScalarKind::String) => JsonValueKind::String,
            // The type of an array fixes its elements, so no other value can stand in it.
            _ => match scalar_array_element(checker, udon_int, scope, declared) {
                Some(element) => JsonValueKind::Array(element),
                None => match scalar_rows_element(checker, udon_int, scope, declared) {
                    Some(element) => JsonValueKind::Rows(element),
                    // An array that may hold `null` or `undefined`, with the writer of its kind.
                    None if let Some((element, holes)) =
                        nullable_scalar_array_element(checker, udon_int, scope, declared) =>
                    {
                        JsonValueKind::HoleArray(element, holes)
                    }
                    None if let Some(element) =
                        scalar_cubes_element(checker, udon_int, scope, declared) =>
                    {
                        JsonValueKind::Cubes(element)
                    }
                    None if let Some(element) =
                        scalar_hypercubes_element(checker, udon_int, scope, declared) =>
                    {
                        JsonValueKind::Hypercubes(element)
                    }
                    None if declared_is_object_array(checker, scope, declared) => {
                        JsonValueKind::MadeRows(json_makers::rows_made(
                            checker, records, udon_int, scope, declared, outer,
                        )?)
                    }
                    None => {
                        // The object literal or the `new` of a class written as the initializer
                        // of this property, which nothing assigns another object to: any other
                        // object of the type might carry more properties.
                        // Why not the default of a parameter property: an argument replaces it,
                        // and the argument may be any object of the type.
                        let nested = checker.get_non_nullable_type(declared);
                        // A class that others extend is written by the class the held
                        // object was built by, so whichever one is assigned is written.
                        if nested == declared
                            && let Some(&(class, _, shape)) = scope
                                .source_shapes
                                .iter()
                                .find(|(_, own, _)| *own == nested)
                            && !below_in(scope.hierarchy, class).is_empty()
                        {
                            json_makers::instance_value(
                                checker, records, udon_int, scope, nested, shape, outer,
                            )?
                        } else if member.kind() != Kind::PropertyDeclaration
                            || property.declarations() != [*member]
                        {
                            return None;
                        } else {
                            let written = member.initializer()?;
                            if let Some(made) = constructed_shape(checker, scope, written, nested) {
                                json_makers::instance_value(
                                    checker, records, udon_int, scope, nested, made, outer,
                                )?
                            } else {
                                // The wrapper does not replace the literal. Still require the
                                // same checked declaration and the literal's own plain fields.
                                let written =
                                    wrappers::skip_outer_expressions(written, wrappers::TYPED);
                                if written.kind() != Kind::ObjectLiteralExpression
                                    || !for_in::has_only_plain_properties(written)
                                    || nested
                                        .symbol()
                                        .is_none_or(|class| class.declarations() != [written])
                                {
                                    return None;
                                }
                                JsonValueKind::Made(json_makers::shaped_properties(
                                    checker, records, udon_int, scope, nested, outer,
                                )?)
                            }
                        }
                    }
                },
            },
        };
        let (_, field) = scope.fields.iter().find(|(seed, _)| seed == member)?;
        properties.push(JsonProperty {
            name: key.text().to_owned(),
            target: ObjectFieldTarget {
                shape: *shape,
                field: *field,
            },
            kind,
            nullable: false,
            optional,
            constructed: is_constructed,
        });
    }
    scope.read_classes.borrow_mut().push(*shape);
    Some(index_keys_first(properties))
}

/// Whether the field is declared `name?: T`.
fn optional_field(member: P<Node>) -> bool {
    member
        .postfix_token()
        .is_some_and(|token| token.kind() == Kind::QuestionToken)
}

/// Whether `member` is written `name!: T`: defined at construction (as `undefined`, until an
/// assignment the text may place anywhere) exactly as a field with an `= undefined` initializer
/// is, which is the form the carrier materialization gives it after the check.
fn definite_field(member: P<Node>) -> bool {
    member
        .postfix_token()
        .is_some_and(|token| token.kind() == Kind::ExclamationToken)
}

/// The shape of the project class `ty` when `written` is a `new` of exactly that class. Why the
/// callee and not the type of the expression: a property typed by a base class may hold a `new`
/// of a derived class, whose instance has more properties than the type lists.
fn constructed_shape(
    checker: &mut Checker,
    scope: &JsonScope<'_>,
    written: P<Node>,
    ty: P<Type>,
) -> Option<ShapeId> {
    if written.kind() != Kind::NewExpression {
        return None;
    }
    let (class, _, shape) = scope.source_shapes.iter().find(|(_, own, _)| *own == ty)?;
    let callee = written.expression()?;
    (checker
        .symbol_at(callee)
        .and_then(|symbol| symbol.value_declaration())
        == Some(*class))
    .then_some(*shape)
}

/// The properties of an instance that a property holds from its `new` on. Why the shape is kept
/// in `outer`: a class whose property holds a `new` of itself would not end.
fn instance_json_properties(
    checker: &mut Checker,
    records: &records::Records,
    udon_int: Option<P<Type>>,
    scope: &JsonScope<'_>,
    ty: P<Type>,
    shape: ShapeId,
    outer: &mut Vec<ShapeId>,
) -> Option<Vec<JsonProperty>> {
    if outer.contains(&shape) {
        return None;
    }
    outer.push(shape);
    let properties = class_json_properties(checker, records, udon_int, scope, ty, outer)?;
    outer.pop();
    Some(properties)
}

impl JsonScope<'_> {
    /// A lexical class alone is not a receiver proof: a nested function can bind its own
    /// `this`. Match the checker's instance type, including the constraint of polymorphic `this`,
    /// against the same class inventory used to register the writer.
    fn instance_receiver(
        &self,
        checker: &mut Checker,
        node: P<Node>,
    ) -> Option<(P<Node>, P<Type>, ShapeId)> {
        let receiver = checker.type_at(node);
        let instance = without_polymorphic_this(checker, receiver);
        self.source_shapes
            .iter()
            .copied()
            .find(|&(_, own, _)| own == instance)
    }
}

/// How a value that is no object and no array of objects is written, from its type alone: a
/// boolean, a number, a string, or an array of them up to four levels.
fn value_json_kind(present: ValueType) -> Option<JsonValueKind> {
    Some(if present == ValueType::plain(ScalarKind::Boolean) {
        JsonValueKind::Boolean
    } else if present == ValueType::plain(ScalarKind::Number) {
        JsonValueKind::Number
    } else if present == ValueType::plain(ScalarKind::String) {
        JsonValueKind::String
    } else if let Some(PayloadKind::Array(ArrayElementKind::NullHoles(element))) = present.payload {
        JsonValueKind::HoleArray(
            match element {
                ScalarKind::Boolean => JsonElement::Boolean,
                ScalarKind::Number => JsonElement::Number,
                ScalarKind::String => JsonElement::String,
                _ => return None,
            },
            JsonHoles::Null,
        )
    } else if let Some(PayloadKind::Array(ArrayElementKind::Scalar(element))) = present.payload {
        // The type of an array fixes its elements, so no other value can stand in it.
        JsonValueKind::Array(match element {
            ScalarKind::Boolean => JsonElement::Boolean,
            ScalarKind::Number => JsonElement::Number,
            ScalarKind::String => JsonElement::String,
            _ => return None,
        })
    } else if let Some(PayloadKind::Array(ArrayElementKind::Array(row))) = present.payload
        && !row.has_null_levels()
    {
        let scalar = |element: ScalarKind| match element {
            ScalarKind::Boolean => Some(JsonElement::Boolean),
            ScalarKind::Number => Some(JsonElement::Number),
            ScalarKind::String => Some(JsonElement::String),
            _ => None,
        };
        match row.element() {
            ArrayElementKind::Scalar(element) => JsonValueKind::Rows(scalar(element)?),
            // An array of arrays of arrays: the planes of rows of one scalar type.
            ArrayElementKind::Array(plane) => match plane.element() {
                ArrayElementKind::Scalar(element) => JsonValueKind::Cubes(scalar(element)?),
                ArrayElementKind::Array(space) => {
                    let ArrayElementKind::Scalar(element) = space.element() else {
                        return None;
                    };
                    JsonValueKind::Hypercubes(scalar(element)?)
                }
                _ => return None,
            },
            _ => return None,
        }
    } else {
        return None;
    })
}

/// Whether a class of the project declares an accessor of a field of the record `shape`, or of a
/// record nested in it, that can be the object the field holds. `open` are the records being
/// searched, which a record that contains itself would search again.
fn record_has_accessor(
    shapes: &HashMap<crate::hir::ShapeId, crate::check::RecordShape>,
    accessors: &[P<Node>],
    extended: Option<&[P<Node>]>,
    shape: crate::hir::ShapeId,
    open: &mut Vec<crate::hir::ShapeId>,
) -> bool {
    if open.contains(&shape) {
        return false;
    }
    let Some(record) = shapes.get(&shape) else {
        return false;
    };
    open.push(shape);
    let found = record.fields.iter().any(|field| {
        // The elements of an array of records are records of their own.
        if let Some(
            crate::hir::PayloadKind::Object(nested)
            | crate::hir::PayloadKind::Array(
                crate::hir::ArrayElementKind::Object(nested)
                | crate::hir::ArrayElementKind::NullableObject(nested)
                | crate::hir::ArrayElementKind::NullableUndefinedObject(nested),
            ),
        ) = field.ty.payload
            && record_has_accessor(shapes, accessors, extended, nested, open)
        {
            return true;
        }
        accessors.iter().any(|node| {
            node.name().is_some_and(|name| name.text() == field.name)
                && accessor_class_may_be_argument(
                    extended,
                    *node,
                    // An argument may leave an optional field out, so a class without it is
                    // still a candidate.
                    record
                        .fields
                        .iter()
                        .filter(|field| !field.optional)
                        .map(|field| field.name.as_str()),
                )
        })
    });
    open.pop();
    found
}

/// Whether the object that declares `accessor` can be an argument of a record with fields `names`:
/// it has to have all of them as properties or accessors (a method is not a field). Only a class of the plainest form is excluded; anything that can
/// bring members from elsewhere (a base class, a parameter property, a form that is not a class
/// declaration) is kept.
fn accessor_class_may_be_argument<'a>(
    extended: Option<&[P<Node>]>,
    accessor: P<Node>,
    names: impl Iterator<Item = &'a str>,
) -> bool {
    let Some(class) = accessor.parent() else {
        return true;
    };
    if class.kind() != Kind::ClassDeclaration
        || !crate::check::inheritance::clause_entries(class).is_empty()
    {
        return true;
    }
    // A class that extends this one inherits the accessor and may add the fields this one lacks.
    let extended = extended.is_none_or(|classes| classes.contains(&class));
    if extended {
        return true;
    }
    let members = class.as_class_declaration().members().nodes();
    let mut own: HashSet<&str> = members
        .iter()
        .filter(|member| {
            matches!(
                member.kind(),
                Kind::PropertyDeclaration | Kind::GetAccessor | Kind::SetAccessor
            )
        })
        .filter_map(|member| member.name())
        .map(|name| name.text())
        .collect();
    // A parameter property is a field of the instance, so it counts as one the class has; it
    // does not bring members from elsewhere.
    own.extend(
        members
            .iter()
            .filter(|member| member.kind() == Kind::Constructor)
            .flat_map(|member| member.parameters())
            .filter(|parameter| parameter.modifier_flags() != ModifierFlags::empty())
            .filter_map(|parameter| parameter.name())
            .map(|name| name.text()),
    );
    names.into_iter().all(|name| own.contains(name))
}

/// Whether `Number` of a value of type `ty` can reach the emitter's bigint conversion: a bigint,
/// or a bigint brand other than `UdonInt`, which converts exactly as an Int32.
fn converts_through_text(ty: P<Type>, udon_int: Option<P<Type>>) -> bool {
    if ty.flags() == TypeFlags::Union {
        return ty
            .types()
            .iter()
            .any(|member| converts_through_text(*member, udon_int));
    }
    ty.flags().intersects(TypeFlags::BigIntLike)
        || (ty.flags() == TypeFlags::Intersection
            && !is_udon_int(ty, udon_int)
            && ty
                .types()
                .iter()
                .any(|member| member.flags().intersects(TypeFlags::BigIntLike)))
}

/// Whether every member of `ty` is a string, boolean, bigint, `null`, `undefined` or object type
/// that a number is not assignable to. A type that is not listed (`any`, a type parameter, an enum,
/// an intersection) may hold a number, and so may `{}`, `Number` or an interface a number satisfies.
fn holds_no_number(checker: &mut Checker, ty: P<Type>) -> bool {
    let flags = ty.flags();
    if flags.intersects(TypeFlags::Union) {
        return ty
            .types()
            .iter()
            .all(|member| holds_no_number(checker, *member));
    }
    let allowed = TypeFlags::String
        | TypeFlags::StringLiteral
        | TypeFlags::Boolean
        | TypeFlags::BooleanLiteral
        | TypeFlags::BigInt
        | TypeFlags::BigIntLiteral
        | TypeFlags::Null
        | TypeFlags::Undefined
        | TypeFlags::Object;
    if flags.is_empty() || !allowed.contains(flags) {
        return false;
    }
    let number = checker.get_number_type();
    !(flags.intersects(TypeFlags::Object) && checker.is_type_assignable_to_exported(number, ty))
}
/// Whether each parameter is typed by a handle interface, which receives the program's own handle
/// for `this`; one typed by a behaviour class does not.
fn interface_parameters(
    signature: Option<&MethodSignature>,
    behaviour_interfaces: &[&'static str],
) -> Vec<bool> {
    signature
        .map(|signature| {
            signature
                .parameters
                .iter()
                .map(|parameter| {
                    matches!(
                        parameter.ty.payload,
                        Some(PayloadKind::Native(NativeKind::External(external)))
                            if external.0.behaviour.is_some_and(|name| {
                                behaviour_interfaces.contains(&name)
                            })
                    )
                })
                .collect()
        })
        .unwrap_or_default()
}

/// The refusal that the layout and the signature of an exported method call settle.
fn layout_refusal(
    layout: Option<&crate::behaviour_names::ExportNames>,
    signature: Option<&MethodSignature>,
    accessor: bool,
    arity: usize,
    untyped_rest: bool,
    holds_functions: bool,
) -> Option<&'static str> {
    // The element type of a rest array comes from the callee's declaration: an array of
    // `unknown` or `any` has none to give the variables that carry it.
    match (layout, signature) {
        (Some(_), _) if untyped_rest => Some(
            "its rest parameter is declared as an array of unknown or any, which has no element type that one variable can carry (declare a number, boolean, string, bigint or UdonInt element type)",
        ),
        // A callable has no storage in the other program. When a full signature
        // exists, lowering can give more specific refusals for other arguments first.
        (Some(_), None) if holds_functions => Some(BehaviourCall::FUNCTION_VALUE_REFUSAL),
        (Some(_), Some(_)) if accessor => Some(
            "a field of a record parameter is declared as an accessor by a class of the project, which the copy of the record would run once where the callee reads it each time",
        ),
        (Some(layout), Some(_)) if !layout.plain => Some(
            "a destructured parameter, or a default or rest parameter that an override changes from its root's, has no single variable to carry it",
        ),
        // The layout is the root declaration's, and the arguments of this call are those of
        // the declaration it names. Only a plain layout has a name for every parameter, so
        // only there do the two counts compare.
        // `this` is no argument, and the written parameters the layout names leave it out.
        (Some(layout), Some(_)) if layout.parameters.len() != arity => Some(
            "it is an override that declares fewer parameters than its root declaration, under whose layout it is exported: call it through the class of the root declaration, or declare every parameter",
        ),
        (Some(_), Some(_)) => None,
        _ => Some("the exported layout of the method cannot be derived"),
    }
}

/// The top-level class whose member holds `node`: the home class of `super`, whose static member
/// lookup starts at its base.
pub(super) fn enclosing_class(class_declarations: &[P<Node>], node: P<Node>) -> Option<P<Node>> {
    let mut current = node.parent();
    while let Some(parent) = current {
        if class_declarations.contains(&parent) {
            return Some(parent);
        }
        if matches!(parent.kind(), Kind::ClassExpression | Kind::SourceFile) {
            return None;
        }
        current = parent.parent();
    }
    None
}

/// Records each `this` evaluated in a static member as the class it names, including a `this`
/// read as a value rather than as the object of a member access.
pub(crate) fn collect_static_this(
    checker: &mut Checker,
    class_declarations: &[P<Node>],
    nodes: &[P<Node>],
    source: &str,
    checked: &mut crate::check::CheckedSource,
) {
    for &node in nodes {
        if node.kind() != Kind::ThisKeyword {
            continue;
        }
        let Some(class) = static_receiver_class(checker, class_declarations, node) else {
            continue;
        };
        let (Some(class_name), Some(start)) = (
            class.name().and_then(|name| name.global_pos()),
            node.global_pos(),
        ) else {
            continue;
        };
        let shape = crate::hir::ShapeId(crate::site::checker_offset(tsrs_scanner::skip_trivia(
            source, class_name,
        )));
        let at = SourceOffset(tsrs_scanner::skip_trivia(source, start));
        checked.references.static_this_receivers.insert(at, shape);
        if this_binding::in_static_initializer(node) {
            checked.references.static_initializer_this.insert(at);
        }
    }
}

/// The class declaration that the object of a static member stands for: a class named by its
/// identifier, `this` where it names the class in a static member, or `super` where it reaches the
/// base of the enclosing class's home object.
pub(super) fn static_receiver_class(
    checker: &mut Checker,
    class_declarations: &[P<Node>],
    object: P<Node>,
) -> Option<P<Node>> {
    let symbol = match object.kind() {
        Kind::Identifier => checker.symbol_at(object)?,
        Kind::ThisKeyword => {
            if !this_binding::names_class(object) {
                return None;
            }
            checker.type_at(object).symbol()?
        }
        Kind::SuperKeyword => {
            if !this_binding::names_class(object) {
                return None;
            }
            let class = enclosing_class(class_declarations, object)?;
            checker.symbol_at(class.name()?)?
        }
        _ => return None,
    };
    match symbol.declarations() {
        [class] if class_declarations.contains(class) => Some(*class),
        _ => None,
    }
}

/// A visiting method may pass an unset slot directly when every use
/// consumes the optional value. The source signature alone only promises T.
fn callback_element(
    checker: &mut Checker,
    uses: &source::LocalBindingUses<'_>,
    host: &HostRegistry,
    method: ArrayCallbackMethod,
    kind: ArrayElementKind,
    call: P<Node>,
) -> ValueType {
    let mut element = kind.value_type();
    element.null = kind.null_holes() || kind.null_payload();
    element.undefined = kind.stores_undefined();
    if matches!(
        method,
        ArrayCallbackMethod::Find | ArrayCallbackMethod::FindIndex
    ) && matches!(
        kind,
        ArrayElementKind::Scalar(ScalarKind::Number | ScalarKind::String | ScalarKind::Boolean)
            | ArrayElementKind::Object(_)
    ) && let Some(&argument) = call.arguments().first()
        && let callback = written_function(argument)
        && callback.kind() == Kind::ArrowFunction
        && let Some(&parameter) = callback.parameters().first()
    {
        element.undefined = super::super::tested::observes_optional_parameter(
            checker,
            uses,
            callback,
            parameter,
            matches!(kind, ArrayElementKind::Scalar(_)).then_some(host),
        );
    }
    element
}

/// A callback argument without the parentheses and `satisfies` around it, which the
/// normalization removes.
fn written_function(argument: P<Node>) -> P<Node> {
    tsrs_ast::skip_outer_expressions(
        argument,
        tsrs_ast::OuterExpressionKinds::Parentheses | tsrs_ast::OuterExpressionKinds::Satisfies,
    )
}

/// The array `map` or `Array.from` builds when it is stored as an array of a view and the inline
/// callback's results are only known as the classes it builds (`Base[] = xs.map(() => new Sub())`):
/// TypeScript infers the element type from the callback, but the array is new, so it can hold the
/// view from the start. Records the conversion of each returned value to that view.
#[allow(clippy::too_many_arguments)]
fn convert_callback_results(
    checker: &mut Checker,
    checked: &mut CheckedSource,
    call: P<Node>,
    callback: P<Node>,
    array_targets: arrays::Targets,
    udon_int: Option<P<Type>>,
    source_shapes: &[(P<Node>, P<Type>, ShapeId)],
    records: &records::Records,
    source: &str,
) -> Option<ValueType> {
    if !matches!(
        callback.kind(),
        Kind::ArrowFunction | Kind::FunctionExpression
    ) || callback.type_node().is_some()
    {
        return None;
    }
    // Why not under `satisfies`, however far: it gives a contextual type through conditionals,
    // literals and `!` while the value keeps its own type, so the array is still one of subclasses.
    if std::iter::successors(call.parent(), |node| node.parent())
        .any(|node| node.kind() == Kind::SatisfiesExpression)
    {
        return None;
    }
    let contextual =
        checker.get_contextual_type_exported(call, tsrs_checker::ContextFlags::None)?;
    let contextual = checker.get_non_nullable_type(contextual);
    let kind = array_kind(
        checker,
        contextual,
        array_targets,
        udon_int,
        source_shapes,
        records,
    )
    .ok()?;
    let Some(PayloadKind::View(view)) = kind.value_type().payload else {
        return None;
    };
    let body = callback.body()?;
    let mut returned = Vec::new();
    if body.kind() == Kind::Block {
        super::super::element_types::collect_return_expressions(body, &mut returned);
    } else {
        returned.push(body);
    }
    let implementations = &checked.view_facts.views.get(&view)?.implementations;
    let mut coercions = Vec::new();
    let mut narrower = false;
    for expression in returned {
        let expression = tsrs_ast::skip_parentheses(expression);
        let ty = checker.type_at(expression);
        if records.view_type(ty) == Some(ValueType::view(view)) {
            continue;
        }
        let members = if ty.flags() == TypeFlags::Union {
            ty.types().to_vec()
        } else {
            vec![ty]
        };
        if !members.iter().all(|member| {
            records
                .known_shape(*member)
                .is_some_and(|shape| implementations.contains_key(&shape))
        }) {
            return None;
        }
        narrower = true;
        let start = expression.global_pos()?;
        coercions.push(SourceSpan {
            start: tsrs_scanner::skip_trivia(source, start),
            end: expression.global_end()?,
        });
    }
    if !narrower {
        return None;
    }
    for span in coercions {
        checked.view_facts.view_coercions.insert(span, view);
    }
    Some(ValueType::array(kind))
}

/// Whether `node` is a function written where it stands.
fn is_written_function(node: P<Node>) -> bool {
    tsrs_ast::is_arrow_function(node) || tsrs_ast::is_function_expression(node)
}
