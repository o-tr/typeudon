//! Function values share a representation for one call signature. Validate
//! operations that would expose that representation, with the original types
//! in hand and after TypeScript has checked the source.
use super::super::registration::closure_views;
use super::super::value_flow;
use super::*;
use crate::files::GlobalPosition as _;
use crate::wrappers;

/// Only for diagnostics. A signature can be declared in a different file
/// from the expression that uses it.
fn diagnostic_label(node: P<Node>) -> Option<String> {
    let file = tsrs_ast::get_source_file_of_node(node)?;
    let source = file.text();
    let start = offset_of(node, source)?;
    source
        .get(start as usize..node.global_end()? as usize)
        .map(str::to_owned)
}

impl FunctionTagFacts {
    pub fn trailing_receiver_error(&self, call: SourceSpan) -> anyhow::Error {
        let site = crate::site::Site::of_oxc_span(oxc_span::Span::new(call.start, call.end));
        let text = self
            .receiver_sequences
            .get(&site)
            .expect("a checked trailing receiver has its operation owner");
        Self::unsupported_operation(text)
    }

    pub fn unsupported_operation(text: &str) -> anyhow::Error {
        typeudon_hir::Unsupported::reject(format!(
            "`{text}` on a function value is unsupported: call the function directly"
        ))
    }
}

fn generic_value(ty: P<Type>) -> Option<P<Node>> {
    if ty.flags() == TypeFlags::Union {
        return ty.types().iter().find_map(|&member| generic_value(member));
    }
    let declaration = ty
        .symbol()?
        .value_declaration()
        .or_else(|| ty.symbol()?.declarations().first().copied())?;
    (declaration.kind() == Kind::FunctionType && !declaration.type_parameters().is_empty())
        .then_some(declaration)
}

/// The return of an overload may also be an array or a map of functions.
/// Recognize the value carried by its type arguments, never the printed name.
fn carries_function(checker: &mut Checker, ty: P<Type>, seen: &mut HashSet<P<Type>>) -> bool {
    if !seen.insert(ty) {
        return false;
    }
    if is_function_value_type(checker, ty) {
        return true;
    }
    let inner = if ty.flags() == TypeFlags::Union {
        ty.types().to_vec()
    } else if ty.flags().intersects(TypeFlags::Object)
        && ty.object_flags().intersects(ObjectFlags::Reference)
    {
        crate::type_arguments(checker, ty).to_vec()
    } else {
        return false;
    };
    inner
        .into_iter()
        .any(|member| carries_function(checker, member, seen))
}

fn register_results(
    tags: &mut Tags,
    facts: &mut FunctionTagFacts,
    source: &str,
    nodes: &[P<Node>],
    checker: &mut Checker,
    node: P<Node>,
    declarations: &[P<Node>],
) -> Option<()> {
    let (body, calls) = super::super::registration::closed_results::overload(checker, nodes, node)?;
    let offset = |decl: P<Node>| {
        Some(SourceOffset(tsrs_scanner::skip_trivia(
            source,
            decl.name()?.global_pos()?,
        )))
    };
    let owner = offset(body)?;
    let mut erased = Vec::new();
    for &decl in declarations {
        let ty = checker.type_at(decl.type_node()?);
        if decl.kind() != body.kind()
            || !is_function_value_type(checker, ty)
            || !decl.type_parameters().is_empty()
        {
            return None;
        }
        if decl != body {
            if decl.body().is_some() {
                return None;
            }
            erased.push((offset(decl)?, owner));
        }
    }
    let signature = checker.get_signature_from_declaration_exported(body);
    let (own, false) = tags.of(checker.get_return_type_of_signature_exported(signature))? else {
        return None;
    };
    let mut forwards = Vec::new();
    for &call in &calls {
        let (expected, false) = tags.of(checker.type_at(call))? else {
            return None;
        };
        let Sink::Callee(invoke) = sink(call) else {
            return None;
        };
        if invoke.kind() != Kind::CallExpression
            || super::super::registration::in_optional_chain(invoke)
        {
            return None;
        }
        if own != expected {
            forwards.push(crate::check::mixed_reads::span(invoke, source)?);
        }
    }
    tags.overload_calls.insert(body, calls);
    facts.result_overloads.extend(erased);
    facts.result_forwards.extend(forwards);
    Some(())
}

fn overloads(
    tags: &mut Tags,
    facts: &mut FunctionTagFacts,
    source: &str,
    nodes: &[P<Node>],
    checker: &mut Checker,
    node: P<Node>,
) -> Result<()> {
    let Some(name) = node.name() else {
        return Ok(());
    };
    let Some(symbol) = checker.symbol_at(name) else {
        return Ok(());
    };
    let declarations = symbol.declarations();
    if declarations.len() < 2 || declarations.first() != Some(&node) {
        return Ok(());
    }
    let mut results = HashSet::default();
    let mut names = Vec::new();
    let mut callable = false;
    for &declaration in declarations {
        if declaration.kind() != node.kind() {
            continue;
        }
        let Some(result) = declaration.type_node() else {
            continue;
        };
        let ty = crate::check::element_types::type_at(checker, result);
        callable |= carries_function(checker, ty, &mut HashSet::default());
        if declaration.body().is_some()
            && ty.flags() == TypeFlags::Union
            && ty
                .types()
                .iter()
                .any(|member| !carries_function(checker, *member, &mut HashSet::default()))
        {
            continue;
        }
        if results.insert(part(checker, ty, 0)) {
            names.push(result);
        }
    }
    if callable && results.len() > 1 {
        if register_results(tags, facts, source, nodes, checker, node, declarations).is_some() {
            return Ok(());
        }
        let class = node
            .parent()
            .filter(|parent| parent.kind() == Kind::ClassDeclaration)
            .and_then(|class| class.name())
            .and_then(diagnostic_label)
            .map(|name| format!("{name}."))
            .unwrap_or_default();
        let name = diagnostic_label(name).unwrap_or_default();
        let names = names
            .into_iter()
            .filter_map(diagnostic_label)
            .map(|text| format!("`{text}`"))
            .collect::<Vec<_>>()
            .join(", ");
        typeudon_hir::bail_unsupported!(
            "the overloads of `{class}{name}` do not all return the same function type ({names}), and the selected calls lack a closed direct callable result representation"
        );
    }
    Ok(())
}

/// Moving a default into the body can change the binding of a free read.
/// Compare the two symbols at the original and destination scopes.
fn default_changes_binding(checker: &mut Checker, function: P<Node>) -> bool {
    let Some(body) = function.body().filter(|body| body.kind() == Kind::Block) else {
        return false;
    };
    let Some(&first) = body.as_block().statements().nodes().first() else {
        return false;
    };
    for parameter in function.parameters() {
        let Some(initial) = parameter.initializer() else {
            continue;
        };
        let mut nodes = Vec::new();
        collect_nodes(initial, &mut nodes);
        for node in nodes {
            if node.kind() != Kind::Identifier || !tsrs_ast::is_expression_node(node) {
                continue;
            }
            if let Some(found) =
                checker.resolve_name_exported(node.text(), first, SymbolFlags::Value, false)
                && found.value_declaration().is_some_and(|decl| {
                    decl.global_pos() >= body.global_pos() && decl.global_end() <= body.global_end()
                })
                && super::super::registration::use_symbol(checker, node) != Some(found)
            {
                return true;
            }
        }
    }
    false
}

/// A function array has one element dispatcher. A union of arrays has no
/// common one, and a field has no separate absent-array representation.
fn check_array(checker: &mut Checker, ty: P<Type>, field: bool) -> Result<()> {
    if ty.flags() != TypeFlags::Union {
        return Ok(());
    }
    let mut arrays = 0;
    for &member in ty.types() {
        if checker.is_array_type_exported(member)
            && carries_function(checker, member, &mut HashSet::default())
        {
            arrays += 1;
        }
    }
    if arrays > 1 || (field && arrays > 0) {
        typeudon_hir::bail_unsupported!(
            "a union containing function arrays has no supported representation here"
        );
    }
    Ok(())
}

fn inferred_factory(checker: &mut Checker, node: P<Node>) -> bool {
    if node.type_node().is_some() || node.body().is_none() {
        return false;
    }
    let signature = checker.get_signature_from_declaration_exported(node);
    let ty = checker.get_return_type_of_signature_exported(signature);
    let from_expression = |member: &P<Type>| {
        member.symbol().is_some_and(|symbol| {
            matches!(symbol.declarations(), [decl] if matches!(decl.kind(), Kind::ArrowFunction | Kind::FunctionExpression))
        })
    };
    ty.flags() == TypeFlags::Union
        && nullability::may_be_absent(ty)
        && ty.types().iter().any(from_expression)
}

impl Tags {
    fn check_storage(&self, checker: &mut Checker, node: P<Node>) -> Result<()> {
        let field = node.kind() == Kind::PropertyDeclaration;
        if let Some(annotation) = node.type_node() {
            if field {
                let ty = crate::check::element_types::type_at(checker, annotation);
                check_array(checker, ty, true)?;
            }
            return Ok(());
        }
        let Some(init) = node.initializer().map(tsrs_ast::skip_parentheses) else {
            return Ok(());
        };
        let function =
            |expr: P<Node>| matches!(expr.kind(), Kind::ArrowFunction | Kind::FunctionExpression);
        // Call-only arrows have already become methods. An inferred initializer
        // alone does not declare the storage of a field that can be replaced. A function that
        // holds `this` and writes its whole signature does: that is the field's written type.
        let written = || {
            init.type_node().is_some()
                && init.parameters().iter().all(|parameter| {
                    let declaration = parameter.as_parameter_declaration();
                    parameter.type_node().is_some()
                        && declaration.question_token().is_none()
                        && declaration.dot_dot_dot_token().is_none()
                        && parameter.initializer().is_none()
                })
        };
        let declares =
            || written() && crate::check::registration::closure_views::captures_owner(init);
        if field && function(init) && !declares() && self.callable(checker.type_at(init)) {
            let name = node
                .name()
                .filter(|name| name.kind() == Kind::Identifier)
                .map(|name| format!(" `{}`", name.text()))
                .unwrap_or_default();
            typeudon_hir::bail_unsupported!(
                "a stored function field{name} needs a written function type"
            );
        }
        // A table shares one dispatcher. Without a contextual signature each
        // initializer must give its own complete parameter and result types.
        if init.kind() == Kind::ArrayLiteralExpression {
            for &item in init.as_array_literal_expression().elements().nodes() {
                let entry = tsrs_ast::skip_parentheses(item);
                if function(entry)
                    && (entry.type_node().is_none()
                        || entry.parameters().iter().any(|p| p.type_node().is_none()))
                    && self.callable(checker.type_at(entry))
                {
                    typeudon_hir::bail_unsupported!(
                        "a function table needs a written signature on the array or each function"
                    );
                }
            }
        }
        Ok(())
    }

    /// Whether a value of the type can be a function, also beside members that are not.
    fn may_hold_function(&self, ty: P<Type>) -> bool {
        let held = |ty: &P<Type>| self.types.contains_key(ty) || self.views.contains_key(ty);
        held(&ty) || ty.flags() == TypeFlags::Union && ty.types().iter().any(held)
    }

    /// Every present member must be a function. In particular, a union
    /// with a non-function cannot use presence to decide callability.
    fn callable(&self, ty: P<Type>) -> bool {
        let held = |ty: &P<Type>| self.types.contains_key(ty) || self.views.contains_key(ty);
        if held(&ty) {
            return true;
        }
        if ty.flags() != TypeFlags::Union {
            return false;
        }
        let mut any = false;
        for member in ty.types().iter() {
            if nullability::is_nullish(*member) {
                continue;
            }
            if !held(member) {
                return false;
            }
            any = true;
        }
        any
    }

    /// The members of a union beside `null` and `undefined` when one of them is a held function
    /// type and another is not.
    fn mixed_with_function(&self, ty: P<Type>) -> Option<Vec<P<Type>>> {
        if ty.flags() != TypeFlags::Union {
            return None;
        }
        let held = |ty: &P<Type>| self.types.contains_key(ty) || self.views.contains_key(ty);
        let present: Vec<P<Type>> = ty
            .types()
            .iter()
            .copied()
            .filter(|member| !nullability::is_nullish(*member))
            .collect();
        (present.iter().any(held) && !present.iter().all(held))
            .then(|| present.into_iter().filter(|member| !held(member)).collect())
    }

    /// Whether storage of `ty` holds a function beside a number. A function value is held as a
    /// number, so no test at run time, `typeof` or `===`, tells the two apart.
    fn holds_function_or_number(
        &self,
        checker: &mut Checker,
        ty: P<Type>,
        seen: &mut HashSet<P<Type>>,
    ) -> bool {
        if !seen.insert(ty) || crate::check::expanding_types::contains(ty) {
            return false;
        }
        if self
            .mixed_with_function(ty)
            .is_some_and(|others| others.iter().any(is_number))
        {
            return true;
        }
        let inner = if ty.flags() == TypeFlags::Union {
            ty.types().to_vec()
        } else if ty.flags().intersects(TypeFlags::Object)
            && ty.object_flags().intersects(ObjectFlags::Reference)
        {
            let mut arguments = crate::type_arguments(checker, ty).to_vec();
            // A Map holds its values as `unknown` boxes, which keep a function apart.
            if ty.target().is_some() && self.map_targets.contains(&ty.target()) {
                arguments.truncate(1);
            }
            arguments
        } else {
            return false;
        };
        inner
            .into_iter()
            .any(|member| self.holds_function_or_number(checker, member, seen))
    }

    /// Refuses a declaration that stores a function beside a number.
    fn check_function_union(&self, checker: &mut Checker, node: P<Node>) -> Result<()> {
        let ty = match node.kind() {
            Kind::VariableDeclaration
            | Kind::Parameter
            | Kind::PropertyDeclaration
            | Kind::PropertySignature => match node.type_node() {
                Some(annotation) => crate::check::element_types::type_at(checker, annotation),
                None => checker.type_at(node),
            },
            Kind::FunctionDeclaration
            | Kind::MethodDeclaration
            | Kind::ArrowFunction
            | Kind::FunctionExpression
                if node.body().is_some() =>
            {
                let signature = checker.get_signature_from_declaration_exported(node);
                checker.get_return_type_of_signature_exported(signature)
            }
            _ => return Ok(()),
        };
        if ty.flags() == TypeFlags::Union
            && crate::check::types::function_or_primitive(checker, ty).is_some()
        {
            return Ok(());
        }
        if self.holds_function_or_number(checker, ty, &mut HashSet::default()) {
            typeudon_hir::bail_unsupported!(
                "a union of a function and a number has no supported representation: a function value is held as a number, which nothing at run time tells from the other"
            );
        }
        Ok(())
    }

    /// Refuses a `typeof` of a function or another value that would answer for the number a
    /// function value is held as: only a comparison with the name of another kind is right.
    fn check_mixed_typeof(&self, checker: &mut Checker, node: P<Node>) -> Result<()> {
        let Some(operand) = node.expression() else {
            return Ok(());
        };
        let operand = tsrs_ast::skip_parentheses(operand);
        // An operand of unknown type is refused by `check_typeof_values`.
        let Some(ty) = declared_types::declared_value(checker, operand) else {
            return Ok(());
        };
        if ty.flags() == TypeFlags::Union
            && crate::check::types::function_or_primitive(checker, ty).is_some()
        {
            return Ok(());
        }
        let Some(others) = self.mixed_with_function(ty) else {
            return Ok(());
        };
        // A number answers as the function would, whatever it is compared with.
        let number = others.iter().any(is_number);
        let mut kinds: Vec<&str> = others.iter().map(|&member| value_kind(member)).collect();
        for member in ty.types() {
            if nullability::is_undefined(*member) {
                kinds.push("undefined");
            } else if nullability::is_null(*member) {
                kinds.push("object");
            }
        }
        if !number && compared_kind(node).is_some_and(|(_, _, kind)| kinds.contains(&kind.as_str()))
        {
            return Ok(());
        }
        typeudon_hir::bail_unsupported!(
            "a typeof of a union of a function and another value is supported only in a comparison with the kind of the other value, which a number cannot be: a function value is held as a number"
        );
    }

    fn function_operand(&self, checker: &mut Checker, operand: P<Node>) -> bool {
        self.function_type_of(checker, operand).is_some()
    }

    /// The function type the value of `operand` may have. Why the declared type: a read
    /// narrowed to `null` or another kind still holds a function where a call or another name
    /// has written since the test.
    fn function_type_of(&self, checker: &mut Checker, operand: P<Node>) -> Option<P<Type>> {
        let declared = declared_types::declared_value(checker, operand)?;
        self.callable(declared).then_some(declared)
    }

    /// The signatures whose values the `typeof` expression `node` answers for other than in a
    /// comparison with "function": a tag is a number to `typeof`, so they are held as views.
    pub(in crate::check) fn typeof_signatures(
        &self,
        checker: &mut Checker,
        node: P<Node>,
    ) -> Vec<usize> {
        let Some(ty) = node
            .expression()
            .filter(|_| presence(node).is_none())
            .and_then(|operand| self.function_type_of(checker, operand))
        else {
            return Vec::new();
        };
        super::union_members(ty)
            .into_iter()
            .filter_map(|member| self.of(member))
            .map(|(index, _)| index)
            .collect()
    }

    /// Refuses a `typeof` of a function value that is used as a value while its signature is held
    /// as tags, which are numbers. Run after `demote`: an object or a box says it is a function.
    pub(in crate::check) fn check_typeof_values(
        &self,
        checker: &mut Checker,
        nodes: &[P<Node>],
    ) -> Result<()> {
        for &node in nodes {
            if node.kind() != Kind::TypeOfExpression {
                continue;
            }
            let Some(operand) = node.expression() else {
                continue;
            };
            let function = self.function_type_of(checker, operand);
            if function.is_none()
                && !self.declarations.is_empty()
                && declared_types::declared_value(checker, tsrs_ast::skip_parentheses(operand))
                    .is_none()
            {
                typeudon_hir::bail_unsupported!(
                    "a typeof of this expression is unsupported in a program that holds function values: what it may hold is not known from a declared type"
                );
            }
            if presence(node).is_none() && function.is_some_and(|ty| self.view_of(ty).is_none()) {
                typeudon_hir::bail_unsupported!(
                    "a typeof of a function value is supported only in a comparison with \"function\""
                );
            }
        }
        Ok(())
    }

    /// A bound value that never escapes the invocation needs no additional
    /// representation. Keep each prefix in evaluation order, including across
    /// repeated binds. Only the held signature can authorize receiver erasure.
    #[allow(clippy::too_many_arguments)]
    fn prototype_invocation(
        &mut self,
        checker: &mut Checker,
        (local_uses, tuple_sources): (
            &super::super::source::LocalBindingUses<'_>,
            &mut super::super::value_flow::HeldObjects,
        ),
        library: &LibraryDeclarations,
        operand: P<Node>,
        source: &str,
        covered: &mut HashSet<P<Node>>,
        stored: &mut Vec<bound::Bound>,
        facts: &mut FunctionTagFacts,
    ) -> Option<()> {
        let ty = checker.type_at(operand);
        self.of(ty).or_else(|| self.view_of(ty))?;
        let (parameters, result) = signature_parts(checker, ty, 0)?;
        let mut target = operand;
        let mut operations = Vec::new();
        let mut members = Vec::new();
        let mut receivers = Vec::new();
        let mut forwarded = None;
        let mut values = Vec::new();
        let mut projection = None;
        loop {
            let member = target.parent()?;
            if member.kind() == Kind::CallExpression
                && member.as_call_expression().expression() == target
            {
                let arguments = member.as_call_expression().arguments().nodes();
                if arguments
                    .iter()
                    .any(|arg| arg.kind() == Kind::SpreadElement)
                {
                    return None;
                }
                values.extend_from_slice(arguments);
                target = member;
                break;
            }
            if member.kind() != Kind::PropertyAccessExpression || member.expression()? != target {
                return None;
            }
            let operation = library.function_operation(checker, member)?;
            let call = member.parent()?;
            if call.kind() != Kind::CallExpression
                || call.as_call_expression().expression() != member
            {
                return None;
            }
            let (this_arg, args) = call
                .as_call_expression()
                .arguments()
                .nodes()
                .split_first()?;
            if this_arg.kind() == Kind::SpreadElement {
                return None;
            }
            let mut tuple_width = None;
            let supplied = if operation == FunctionOperation::Apply {
                let [list] = args else { return None };
                if list.kind() == Kind::ArrayLiteralExpression {
                    list.as_array_literal_expression().elements().nodes()
                } else {
                    let (length, element) = super::super::tuple_rows::held_projection(
                        checker,
                        local_uses,
                        tuple_sources,
                        library,
                        *list,
                    )?;
                    projection = Some((*list, element));
                    tuple_width = Some(length);
                    args
                }
            } else {
                args
            };
            if supplied.iter().any(|arg| {
                arg.kind() == Kind::SpreadElement || arg.kind() == Kind::OmittedExpression
            }) {
                return None;
            }
            let forward_receiver = operations.is_empty() && parameters.receiver.is_some();
            if forward_receiver {
                if Some(checker.type_at(*this_arg)) != parameters.receiver {
                    return None;
                }
                forwarded = Some(*this_arg);
            }
            let receiver_before = (!forward_receiver
                && !crate::syntax_effects::is_constant_node(*this_arg))
            .then_some(values.len());
            if receiver_before.is_some() {
                receivers.push(wrappers::skip_outer_expressions(*this_arg, wrappers::ANY));
            }
            values.extend_from_slice(supplied);
            target = call;
            members.push(member);
            operations.push(InvocationStep {
                forward_receiver,
                operation,
                tuple_width,
                receiver_before,
            });
            if operation != FunctionOperation::Bind {
                break;
            }
            if !matches!(sink(target), Sink::Member(_) | Sink::Callee(_))
                && values.len() <= parameters.arguments.len()
                && !super::super::registration::in_optional_chain(target)
            {
                stored.push(bound::Bound {
                    operand,
                    target,
                    steps: members.into_iter().zip(operations).collect(),
                    domain: parameters,
                    result,
                });
                return Some(());
            }
        }
        // A final tuple occupies one source evaluation slot but supplies
        // every checked position to the held signature.
        let count = values.len() + operations.last()?.tuple_width.map_or(0, |width| width - 1);
        if count > parameters.arguments.len()
            || super::super::registration::in_optional_chain(target)
        {
            return None;
        }
        let (_, span) = crate::check::value_methods::function_span(checker, source, target)?;
        let slots = operations.iter().filter_map(|step| step.receiver_before);
        // The final slot has no following value. Register its actual
        // receiver operands with the same ordered census as preceding values.
        let trailing = slots.clone().any(|slot| slot == values.len());
        let target_site = crate::site::Site::of_tsrs_expr(source, target)?;
        let (_, operand_span) =
            crate::check::value_methods::function_span(checker, source, operand)?;
        let label = if receivers.is_empty() {
            None
        } else {
            Some(diagnostic_label(*members.first()?)?)
        };
        if trailing {
            facts.trailing_receivers.insert(span, operand_span);
            // A receiver in an outer bind cannot witness the operands nested
            // in an earlier bind. Record each actual evaluation entrance.
            self.ordered_invocation_operands.extend(
                std::iter::once(operand)
                    .chain(forwarded)
                    .chain(values.iter().copied())
                    .chain(receivers.iter().copied()),
            );
        }
        // The generated sequence uses the argument site. If the ordered
        // rewrite discards a receiver, its own value can still be unrepresentable.
        let arguments = slots.filter_map(|slot| values.get(slot).copied());
        for argument in arguments.clone() {
            let ty = projection
                .filter(|(list, _)| *list == argument)
                .map(|(_, ty)| ty);
            self.sequenced_arguments.insert(argument, ty);
        }
        if let Some(label) = label {
            if trailing {
                facts.receiver_sequences.insert(target_site, label.clone());
            }
            for operand in receivers.into_iter().chain(arguments) {
                if let Some(site) = crate::site::Site::of_tsrs_expr(source, operand) {
                    facts.receiver_sequences.insert(site, label.clone());
                }
            }
        }
        self.invocations.insert(target, (operand, count));
        covered.extend(members);
        facts.operations.insert(span, operations);
        Some(())
    }

    #[allow(clippy::too_many_arguments)]
    pub(in crate::check) fn check_uses(
        &mut self,
        checker: &mut Checker,
        local_uses: &super::super::source::LocalBindingUses<'_>,
        library: &LibraryDeclarations,
        input: &crate::check::source::SourceInventory<'_>,
        checked: &mut CheckedSource,
        shapes: Option<bound::Shapes<'_>>,
    ) -> Result<()> {
        let (nodes, _) = input.judged();
        let source = input.text;
        let method_fields = &checked.project_calls.method_fields;
        let facts = &mut checked.function_tags;
        bound::record_targets(input, &checked.generated, facts);
        let held = !self.declarations.is_empty() || !self.view_declarations.is_empty();
        if !held
            && !nodes
                .iter()
                .any(|node| node.kind() == Kind::FunctionType && !node.type_parameters().is_empty())
        {
            return Ok(());
        }
        // A bind without a prefix can retain the original callable type.
        // Its parent member can therefore look like another held use before
        // we visit the identifier. Only a complete chain covers those nodes.
        let mut covered = HashSet::default();
        let mut record_callables =
            super::super::value_methods::RecordCallables::new(checker, nodes);
        if held {
            let mut stored = Vec::new();
            let mut tuple_sources = super::super::value_flow::HeldObjects::default();
            for &node in nodes {
                if node.kind() == Kind::PropertyAccessExpression
                    && let Some(operand) = node.expression()
                    && operand.kind() == Kind::Identifier
                    && self.function_operand(checker, operand)
                {
                    self.prototype_invocation(
                        checker,
                        (local_uses, &mut tuple_sources),
                        library,
                        operand,
                        source,
                        &mut covered,
                        &mut stored,
                        facts,
                    );
                }
            }
            if !stored.is_empty()
                && checked.generated.local_evaluation_initializers.is_empty()
                && let Some(shapes) = shapes
                && let Some(request) = bound::factories(checker, input, shapes, stored)
            {
                return Err(request.into());
            }
        }
        for &node in nodes {
            if crate::check::method_fields::is_arrow(source, method_fields, node) {
                continue;
            }
            if held
                && (super::super::value_methods::is_function_expression(checker, node)
                    || self.locals.contains(&node))
                && default_changes_binding(checker, node)
            {
                typeudon_hir::bail_unsupported!(
                    "a function parameter default would read a different binding inside the body"
                );
            }
            if held {
                self.check_function_union(checker, node)?;
                if node.kind() == Kind::TypeOfExpression {
                    self.check_mixed_typeof(checker, node)?;
                }
            }
            match node.kind() {
                Kind::MethodDeclaration | Kind::FunctionDeclaration => {
                    if held {
                        overloads(
                            self,
                            facts,
                            source,
                            local_uses.source_nodes(),
                            checker,
                            node,
                        )?;
                        if let Some(result) = node.type_node() {
                            let ty = crate::check::element_types::type_at(checker, result);
                            check_array(checker, ty, false)?;
                        } else if inferred_factory(checker, node) {
                            typeudon_hir::bail_unsupported!(
                                "a possibly absent inferred function result has no supported representation"
                            );
                        }
                    }
                }
                Kind::VariableDeclaration
                | Kind::Parameter
                | Kind::PropertyDeclaration
                | Kind::ArrowFunction
                | Kind::FunctionExpression => {
                    if held
                        && matches!(node.kind(), Kind::ArrowFunction | Kind::FunctionExpression)
                        && node.modifier_flags().contains(ModifierFlags::Async)
                        && self.callable(checker.type_at(node))
                    {
                        typeudon_hir::bail_unsupported!(
                            "an async function value has no supported representation"
                        );
                    }
                    if held
                        && matches!(
                            node.kind(),
                            Kind::PropertyDeclaration | Kind::VariableDeclaration
                        )
                        // A method field stores no value.
                        && !crate::check::method_fields::is_field(source, method_fields, node)
                    {
                        self.check_storage(checker, node)?;
                        if node.kind() == Kind::PropertyDeclaration
                            && self.may_hold_function(checker.type_at(node))
                            && let Some(at) = node.name().and_then(|name| name.global_pos())
                        {
                            facts
                                .stored_function_fields
                                .insert(SourceOffset(tsrs_scanner::skip_trivia(source, at)));
                        }
                    }
                    if let Some(annotation) = node.type_node()
                        && let Some(generic) =
                            generic_value(crate::check::element_types::type_at(checker, annotation))
                    {
                        let ty = diagnostic_label(generic).unwrap_or_default();
                        typeudon_hir::bail_unsupported!(
                            "the generic function type `{ty}` cannot be held as a value: a function value has one fixed call signature; declare a generic function and call it directly"
                        );
                    }
                }
                Kind::Identifier if held && tsrs_ast::is_expression_node(node) => {
                    if let Some(symbol) = super::super::registration::use_symbol(checker, node) {
                        if checker.is_arguments_symbol(symbol)
                            && crate::check::value_flow::enclosing_function(node)
                                .is_some_and(|function| function.kind() == Kind::FunctionExpression)
                        {
                            typeudon_hir::bail_unsupported!(
                                "arguments is unsupported in a function value"
                            );
                        }
                        if let Some(declaration) = symbol.value_declaration()
                            && declaration.kind() == Kind::FunctionDeclaration
                            && node.global_pos() < declaration.global_end()
                            && declaration.name() != Some(node)
                            && let Some(owner) = value_flow::enclosing_function(declaration)
                            && !node.parent().is_some_and(|parent| {
                                parent.kind() == Kind::CallExpression
                                    && parent.as_call_expression().expression() == node
                            })
                        {
                            // A different closure can enable tags for the whole program.
                            // Only a direct declaration can keep its hoisted binding. Its
                            // value must disappear in normalization or pass the lift proof.
                            if symbol.declarations() == [declaration]
                                && closure_views::direct_declaration(declaration, &self.locals)
                                && owner.body() == declaration.parent()
                                && value_flow::running_code(node) == Some(owner)
                                && declaration.body().is_some()
                                && !input.assigned(checker).contains(&declaration)
                                && let Some(span) =
                                    super::super::mixed_reads::span(declaration, source)
                                && node.global_pos().is_some_and(|start| start < span.start)
                                && !closure_views::holds_state_at(
                                    checker,
                                    declaration,
                                    source,
                                    Some(node),
                                )
                            {
                                facts.required_local_lifts.insert(
                                    crate::site::InstanceSpan::authored(span.start, span.end),
                                );
                            } else {
                                typeudon_hir::bail_unsupported!(
                                    "a local function used as a value before its declaration is unsupported"
                                );
                            }
                        }
                    }
                }
                Kind::BindingElement if held => {
                    if node
                        .name()
                        .is_some_and(|name| self.may_hold_function(checker.type_at(name)))
                        && !record_callables.allows_storage(checker, nodes, node)
                    {
                        typeudon_hir::bail_unsupported!(
                            "a destructured callable requires a stored function value"
                        );
                    }
                }
                Kind::PropertyAccessExpression | Kind::ElementAccessExpression if held => {
                    let use_ = sink(wrappers::outer(node, wrappers::TYPED));
                    // Why every use is asked, one that drops the value included: a condition and
                    // `!` drop it after they test it, and an unstored method tests as absent.
                    if self.may_hold_function(checker.type_at(node))
                        && !super::super::method_values::is_nameof_argument(checker, node)
                        && !record_callables.allows_storage(checker, nodes, node)
                    {
                        if let Sink::Callee(call) = use_ {
                            // A retained method can still have an ordinary receiver
                            // call. Only the numeric invocation owner needs a value.
                            if let Some((_, span)) =
                                super::super::value_methods::function_span(checker, source, call)
                            {
                                facts.record_calls_without_stored_value.insert(span);
                            }
                        } else {
                            typeudon_hir::bail_unsupported!(
                                "a record callable used outside a direct call requires a stored function value"
                            );
                        }
                    }
                    if !covered.contains(&node)
                        && let Some(operand) = node.expression()
                        && self.function_operand(checker, operand)
                    {
                        let text = diagnostic_label(node).unwrap_or_default();
                        let ty = checker.type_at(node);
                        if !checker
                            .get_signatures_of_type_exported(ty, SignatureKind::Call)
                            .is_empty()
                        {
                            return Err(FunctionTagFacts::unsupported_operation(&text));
                        }
                        typeudon_hir::bail_unsupported!(
                            "`{text}` reads a member of a function value, which is unsupported: only a direct call is represented"
                        );
                    }
                }
                Kind::TypeOfExpression if held => {
                    let Some(operand) = node.expression() else {
                        continue;
                    };
                    if !self.function_operand(checker, operand) {
                        continue;
                    }
                    if let Some((comparison, equal)) = presence(node)
                        && let Some(start) = offset_of(comparison, source)
                        && let Some(end) = comparison.global_end()
                    {
                        facts
                            .function_tests
                            .insert(SourceSpan { start, end }, equal);
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }
}

fn is_number(member: &P<Type>) -> bool {
    member.flags().intersects(TypeFlags::NumberLike)
        || member.flags().intersects(TypeFlags::Intersection)
            && member
                .types()
                .iter()
                .any(|part| part.flags().intersects(TypeFlags::NumberLike))
}

/// What `typeof` answers for a value of `member`, which holds neither a number nor a function.
fn value_kind(member: P<Type>) -> &'static str {
    // A branded primitive is the primitive at run time.
    let flags = if member.flags().intersects(TypeFlags::Intersection) {
        member
            .types()
            .iter()
            .fold(member.flags(), |flags, part| flags | part.flags())
    } else {
        member.flags()
    };
    if flags.intersects(TypeFlags::StringLike) {
        "string"
    } else if flags.intersects(TypeFlags::BooleanLike) {
        "boolean"
    } else if flags.intersects(TypeFlags::BigIntLike) {
        "bigint"
    } else {
        "object"
    }
}

/// The comparison of the `typeof` expression `node` with a string literal, whether it tests
/// equality, and the literal.
fn compared_kind(mut node: P<Node>) -> Option<(P<Node>, bool, String)> {
    node = wrappers::outer(node, wrappers::PARENTHESES);
    let parent = node
        .parent()
        .filter(|parent| parent.kind() == Kind::BinaryExpression)?;
    let binary = parent.as_binary_expression();
    let equal = match binary.operator_token().kind() {
        Kind::EqualsEqualsToken | Kind::EqualsEqualsEqualsToken => true,
        Kind::ExclamationEqualsToken | Kind::ExclamationEqualsEqualsToken => false,
        _ => return None,
    };
    let other = tsrs_ast::skip_parentheses(if binary.left() == node {
        binary.right()
    } else {
        binary.left()
    });
    (other.kind() == Kind::StringLiteral).then(|| (parent, equal, other.text().to_owned()))
}

fn presence(node: P<Node>) -> Option<(P<Node>, bool)> {
    compared_kind(node)
        .and_then(|(comparison, equal, kind)| (kind == "function").then_some((comparison, equal)))
}
