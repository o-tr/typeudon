//! Proved return carriers for Promise rejection handlers when the checker's signature type is `any`.
use super::types::{Position, SignatureContext, stored_type};
use super::*;
use crate::wrappers;
use tsrs_ast::Kind;
use tsrs_checker::{Checker, TypeFlags};
use tsrs_core::P;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Returned {
    Void,
    Reason,
    Value(ValueType),
    Unproved,
}

/// The carrier a rejection handler may return, from what its body returns.
pub(super) fn proved_rejection_return_carrier(
    checker: &mut Checker,
    arrow: P<Node>,
    context: SignatureContext<'_>,
) -> Result<ValueType> {
    let signature = checker.get_signature_from_declaration_exported(arrow);
    let reason = signature
        .parameters()
        .first()
        .and_then(|symbol| symbol.value_declaration())
        .and_then(|decl| decl.name())
        .and_then(|name| checker.get_symbol_at_location_exported(name));
    let mut value_paths = Vec::new();
    for expression in returned_value_expressions(arrow) {
        let expression = wrappers::skip_outer_expressions(expression, wrappers::PARENTHESES);
        match classify_return(expression, reason, checker, context) {
            Returned::Void => {}
            Returned::Reason => value_paths.push(ValueType::UNKNOWN),
            Returned::Value(value) => value_paths.push(value),
            Returned::Unproved => {
                return Err(crate::files::at_node(
                    typeudon_hir::Unsupported::reject(
                        "Promise rejection handler return requires a proved primitive, nullish or unknown carrier",
                    ),
                    expression,
                ));
            }
        }
    }
    let Some(first) = value_paths.first().copied() else {
        return Err(crate::files::at_node(
            typeudon_hir::Unsupported::reject(
                "Promise rejection handler return requires a proved primitive, nullish or unknown carrier",
            ),
            arrow,
        ));
    };
    let mut joined = first;
    for value in &value_paths[1..] {
        joined = joined.join(*value).map_err(|error| {
            crate::files::at_node(
                typeudon_hir::Unsupported::reject(format!(
                    "Promise rejection handler return mixes carriers: {error}"
                )),
                arrow,
            )
        })?;
    }
    Ok(joined)
}

fn classify_return(
    expression: P<Node>,
    reason: Option<P<tsrs_ast::Symbol>>,
    checker: &mut Checker,
    context: SignatureContext<'_>,
) -> Returned {
    if returns_reason(expression, reason, checker) {
        return Returned::Reason;
    }
    let ty = super::element_types::type_at(checker, expression);
    if ty.flags() == TypeFlags::Void {
        return Returned::Void;
    }
    if expression.kind() == Kind::CallExpression {
        return Returned::Unproved;
    }
    match stored_type(
        checker,
        ty,
        Position::Signature,
        context.udon_int,
        context.array_targets,
        context.source_shapes,
        context.records,
    ) {
        Ok(value) => Returned::Value(value),
        Err(_) => Returned::Unproved,
    }
}

fn returns_reason(
    expression: P<Node>,
    reason: Option<P<tsrs_ast::Symbol>>,
    checker: &mut Checker,
) -> bool {
    expression.kind() == Kind::Identifier
        && reason.is_some_and(|reason| {
            checker.get_symbol_at_location_exported(expression) == Some(reason)
        })
}

pub fn returned_value_expressions(arrow: P<Node>) -> Vec<P<Node>> {
    let Some(body) = arrow.body() else {
        return Vec::new();
    };
    if body.kind() != Kind::Block {
        return vec![body];
    }
    let mut expressions = Vec::new();
    tsrs_ast::for_each_return_statement(body, |statement| {
        if let Some(expression) = statement.expression() {
            expressions.push(expression);
        }
        false
    });
    expressions
}

/// A source claim on one of the ordinary physical reason carriers. A literal,
/// brand or unsupported primitive is not a claim this shared carrier proves.
pub(crate) fn ordinary_reason_target(ty: P<Type>) -> bool {
    crate::unsafe_assertions::ordinary_primitive_target(ty)
        && types::value_type(ty, None).is_ok_and(crate::hir::flow::ordinary_entry_carrier)
}

/// Checked immediate source reason for the exact immutable selected return
/// binding. The library argument role and actual receiver are the same
/// declarations used by Promise registration, never the member spelling.
/// The actual HIR reason root must still authenticate the physical carrier.
pub(crate) struct ImmediateReasons {
    host: Option<host_registry::HostRegistry>,
    census: ImmediateReasonCensus,
}

/// One checked program/file's exact direct reason receipts, shared by the
/// source claim and by the unknown callback entrance fallback.
pub(crate) struct ImmediateReasonCensus {
    root: P<Node>,
    assigned: Option<HashSet<P<Node>>>,
    references: Option<source::SymbolReferences>,
    checked: HashMap<(P<Node>, bool), Option<SelectedReason>>,
}

struct SelectedReason {
    receiver: P<Node>,
    returned_reads: HashSet<P<Node>>,
    all_selected: bool,
    all_reads_selected: bool,
    result: P<Type>,
    immediate: Option<P<Type>>,
}

impl ImmediateReasonCensus {
    pub(crate) fn new(root: P<Node>) -> Self {
        Self {
            root,
            assigned: None,
            references: None,
            checked: HashMap::default(),
        }
    }

    fn receipt(
        &mut self,
        host: &host_registry::HostRegistry,
        checker: &mut Checker,
        arrow: P<Node>,
        allow_async: bool,
    ) -> Option<&SelectedReason> {
        if arrow.kind() != Kind::ArrowFunction {
            return None;
        }
        self.checked
            .entry((arrow, allow_async))
            .or_insert_with(|| {
                selected_reason(
                    host,
                    checker,
                    arrow,
                    self.root,
                    &mut self.assigned,
                    &mut self.references,
                    allow_async,
                )
            })
            .as_ref()
    }

    /// The actual checked source selected immutable deferred return. This is
    /// only an obligation to prove the reason after lowering; both issuance
    /// and the unknown entrance consumer ask this same receipt.
    fn deferred_return(
        &mut self,
        host: &host_registry::HostRegistry,
        checker: &mut Checker,
        arrow: P<Node>,
    ) -> Option<&SelectedReason> {
        let receipt = self.receipt(host, checker, arrow, true)?;
        if receipt.immediate.is_some()
            || !receipt.all_selected
            || !receipt.all_reads_selected
            || !ordinary_reason_target(receipt.result)
        {
            return None;
        }
        let declaration = checker
            .get_resolved_signature_exported(receipt.receiver)
            .declaration()?;
        (tsrs_ast::has_syntactic_modifier(declaration, tsrs_ast::ModifierFlags::Async)
            && declaration.body().is_some())
        .then_some(receipt)
    }

    /// The exact outstanding claim, not just an async call or written result
    /// type, excludes this unrelated reference entrance. The final compiler
    /// must still prove the actual reason on every registered binding copy.
    pub(crate) fn consumes_deferred(
        &mut self,
        host: &host_registry::HostRegistry,
        checker: &mut Checker,
        arrow: P<Node>,
        ty: ValueType,
    ) -> bool {
        self.deferred_return(host, checker, arrow)
            .is_some_and(|receipt| types::value_type(receipt.result, None).ok() == Some(ty))
    }

    /// The actual direct entry of a selected immutable reason. A copied
    /// primitive cannot be an unrelated reference raised at another call.
    pub(crate) fn selected_type(
        &mut self,
        host: &host_registry::HostRegistry,
        checker: &mut Checker,
        argument: P<Node>,
    ) -> Option<P<Type>> {
        let arrow = wrappers::skip_outer_expressions(argument, wrappers::PARENTHESES);
        let receipt = self.receipt(host, checker, arrow, false)?;
        let ty = receipt.immediate?;
        (receipt.all_selected
            && ordinary_reason_target(receipt.result)
            && checker.is_type_assignable_to_exported(ty, receipt.result))
        .then_some(ty)
    }
}

impl ImmediateReasons {
    pub(crate) fn new(root: P<Node>) -> Self {
        Self {
            host: None,
            census: ImmediateReasonCensus::new(root),
        }
    }

    pub(crate) fn returned_type(
        &mut self,
        program: &tsrs_compiler::Program,
        checker: &mut Checker,
        operand: P<Node>,
    ) -> Option<P<Type>> {
        let operand = wrappers::skip_outer_expressions(operand, wrappers::PARENTHESES);
        if operand.kind() != Kind::Identifier {
            return None;
        }
        let arrow = value_flow::enclosing_function(operand)?;
        if arrow.kind() != Kind::ArrowFunction {
            return None;
        }
        let host = self
            .host
            .get_or_insert_with(|| host_registry::HostRegistry::promise_receipts(program, checker));
        let receipt = self.census.receipt(host, checker, arrow, false)?;
        receipt
            .returned_reads
            .contains(&operand)
            .then_some(receipt.immediate?)
    }

    /// The actual checked library rejection argument, selected immutable return,
    /// and ordinary written result. This only requests a later actual HIR proof:
    /// neither the async declaration nor its fulfilled result establishes a reason.
    pub(crate) fn deferred_claim(
        &mut self,
        program: &tsrs_compiler::Program,
        checker: &mut Checker,
        operand: P<Node>,
        target: P<Type>,
        source: &str,
    ) -> Option<crate::unsafe_assertions::DeferredReasonClaim> {
        let operand = wrappers::skip_outer_expressions(operand, wrappers::PARENTHESES);
        if operand.kind() != Kind::Identifier || !ordinary_reason_target(target) {
            return None;
        }
        let arrow = value_flow::enclosing_function(operand)?;
        if arrow.kind() != Kind::ArrowFunction {
            return None;
        }
        let host = self
            .host
            .get_or_insert_with(|| host_registry::HostRegistry::promise_receipts(program, checker));
        let receipt = self.census.deferred_return(host, checker, arrow)?;
        if !receipt.returned_reads.contains(&operand)
            || !checker.is_type_assignable_to_exported(receipt.result, target)
            || !checker.is_type_assignable_to_exported(target, receipt.result)
        {
            return None;
        }
        let site = crate::site::Site::<crate::site::ArrowFn>::of_tsrs_node(source, arrow)?;
        Some(crate::unsafe_assertions::DeferredReasonClaim::checked(
            crate::hir::Origin {
                start: site.start(),
                end: site.end(),
            },
            types::value_type(target, None).ok()?,
        ))
    }
}

fn selected_reason(
    host: &host_registry::HostRegistry,
    checker: &mut Checker,
    arrow: P<Node>,
    root: P<Node>,
    assigned: &mut Option<HashSet<P<Node>>>,
    references: &mut Option<source::SymbolReferences>,
    allow_async: bool,
) -> Option<SelectedReason> {
    let [parameter] = arrow.parameters() else {
        return None;
    };
    if parameter.type_node().is_some()
        || parameter.initializer().is_some()
        || tsrs_ast::has_syntactic_modifier(arrow, tsrs_ast::ModifierFlags::Async)
    {
        return None;
    }
    let reason = checker.get_symbol_at_location_exported(parameter.name()?)?;
    let argument = wrappers::outer(arrow, wrappers::PARENTHESES);
    let call = argument
        .parent()
        .filter(|node| node.kind() == Kind::CallExpression)?;
    let member = registration::MemberAccess::checked(call.expression()?, checker)?;
    let selected = checker.get_resolved_signature_exported(call).declaration();
    let catch = host
        .library
        .promise_handler_is_catch(checker, selected, &member)?;
    let position = usize::from(!catch);
    if call.arguments().get(position) != Some(&argument) {
        return None;
    }
    let receiver = wrappers::skip_outer_expressions(member.expression(), wrappers::PARENTHESES);
    if receiver.kind() != Kind::CallExpression {
        return None;
    }
    let declaration = checker
        .get_resolved_signature_exported(receiver)
        .declaration();
    let immediate = if host.is_promise_reject(checker, declaration, receiver.expression()?) {
        let [payload] = receiver.arguments() else {
            return None;
        };
        let ty = checker.get_type_at_location(*payload);
        (!ty.flags().intersects(TypeFlags::Any | TypeFlags::Unknown)).then_some(ty)
    } else if allow_async {
        None
    } else {
        return None;
    };
    if immediate.is_none() && !allow_async {
        return None;
    }
    let assigned = assigned.get_or_insert_with(|| {
        let mut nodes = Vec::new();
        collect_nodes(root, &mut nodes);
        types::assigned_symbols(checker, &nodes)
    });
    if assigned.contains(parameter) {
        return None;
    }
    let returned = returned_value_expressions(arrow);
    let returned_reads: HashSet<_> = returned
        .iter()
        .copied()
        .map(|value| wrappers::skip_outer_expressions(value, wrappers::ANY))
        .filter(|value| returns_reason(*value, Some(reason), checker))
        .collect();
    let signature = checker.get_signature_from_declaration_exported(arrow);
    let result = checker.get_return_type_of_signature_exported(signature);
    let all_selected = !returned.is_empty() && returned.len() == returned_reads.len();
    // A deferred source request is intentionally limited to the selected
    // read-only return itself. Other observations retain their existing source
    // typing rules. Reuse the actual checked symbol inventory once per file.
    let all_reads_selected = if allow_async && immediate.is_none() {
        let references = references.get_or_insert_with(|| {
            let mut nodes = Vec::new();
            collect_nodes(root, &mut nodes);
            source::reference_inventory(checker, &nodes, |_| {})
        });
        let name = parameter.name()?;
        references.get(&reason).is_some_and(|uses| {
            uses.iter()
                .all(|node| *node == name || returned_reads.contains(node))
        })
    } else {
        false
    };
    Some(SelectedReason {
        receiver,
        returned_reads,
        all_selected,
        all_reads_selected,
        result,
        immediate,
    })
}
