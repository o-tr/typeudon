//! The values of a closure signature: the function expressions that
//! become objects of the signature's view, with what each captures, and the calls through them.
use super::*;
use crate::check::constructions::Constructions;
use crate::check::function_tags::intersect_parameters;
use crate::check::initialized::owns_delayed_capture;
use crate::check::method_values::{read_context, read_symbol};
use crate::check::module_evaluation::module_owned_declaration;
use crate::check::type_projection::PrintableType;
use crate::check::value_flow::enclosing_function;
use crate::files::GlobalPosition as _;
pub(crate) use typeudon_frontend_check::check::registration::closure_views::{
    ThisOwner, captures_owner, direct_declaration, literal_constant, reads_as_value,
    resolver_parameter, this_owner,
};

mod owner_projection;
use super::function_tags::DomainHomes;

/// A closure view groups signatures by runtime shape. Intersect the checked
/// source types separately, including the actual function behind a contextual view.
fn entry_parameters(
    homes: DomainHomes<'_>,
    checker: &mut Checker,
    source: FunctionViewSource,
    parameters: &[ParameterSignature],
) -> Vec<Option<type_projection::PrintableType>> {
    let signature = match source {
        FunctionViewSource::Node(node) => checker.get_signature_from_declaration_exported(node),
        FunctionViewSource::Type(ty) => {
            let [call] = checker.get_signatures_of_type_exported(ty, SignatureKind::Call) else {
                return vec![None; parameters.len()];
            };
            *call
        }
    };
    if signature.parameters().len() != parameters.len()
        || !signature.type_parameters().is_empty()
        || signature.has_rest_parameter()
        || signature.this_parameter().is_some()
    {
        return vec![None; parameters.len()];
    }
    let domains = super::function_tags::incoming_domains(checker, signature, parameters.len());
    super::function_tags::printable_domains(homes, checker, &domains, parameters)
}

fn intersect_entry(
    homes: DomainHomes<'_>,
    checker: &mut Checker,
    group: &mut ClosureSignature,
    source: FunctionViewSource,
) {
    // A checked implementation may consume only a prefix of its contextual
    // entry. Intersect the written parameters with that entry. The remaining
    // arguments belong solely to the already checked view.
    let parameters = &group.signature.parameters;
    let count = match source {
        FunctionViewSource::Node(node)
            if super::function_tags::forwarded_parameters(node, parameters.len()) =>
        {
            node.parameters().len()
        }
        _ => parameters.len(),
    };
    let incoming = entry_parameters(homes, checker, source, &parameters[..count]);
    intersect_parameters(&mut group.exact_parameters[..count], &incoming);
}

fn intersect_views(
    homes: DomainHomes<'_>,
    checker: &mut Checker,
    views: &HashMap<P<Type>, usize>,
    by_signature: &HashMap<usize, usize>,
    closures: &mut [ClosureSignature],
) {
    for (&ty, index) in views {
        if let Some(&index) = by_signature.get(index) {
            intersect_entry(
                homes,
                checker,
                &mut closures[index],
                FunctionViewSource::Type(ty),
            );
        }
    }
}

/// The receiver parameter `this` names inside a member of an Error subclass, by the offset its
/// binding starts at: the end of the member's name.
fn error_member_receiver(
    source: &str,
    calls: &ProjectCalls,
    this: P<Node>,
) -> Option<SourceOffset> {
    let mut current = this;
    loop {
        current = current.parent()?;
        match current.kind() {
            Kind::MethodDeclaration | Kind::GetAccessor => break,
            Kind::Constructor => {
                let start = super::super::builtins::error_constructors::identity(source, current)?;
                return calls
                    .error_members
                    .contains(&crate::site::InstancePosition::authored(start))
                    .then_some(SourceOffset(start + "constructor".len() as u32));
            }
            Kind::ArrowFunction => {}
            Kind::FunctionExpression | Kind::FunctionDeclaration => return None,
            _ => {}
        }
    }
    let name = current.name()?;
    let start = tsrs_scanner::skip_trivia(source, name.global_pos()?);
    calls
        .error_members
        .contains(&crate::site::InstancePosition::authored(start))
        .then(|| name.global_end().map(SourceOffset))?
}

/// Whether the one object made where `node` reads a resolver is the only object the program can
/// compare: the executor runs the read at most once and no other read makes another.
fn one_object_suffices(checker: &mut Checker, node: P<Node>, executor: P<Node>) -> bool {
    let mut ancestor = node.parent();
    while let Some(parent) = ancestor.filter(|parent| *parent != executor) {
        if matches!(
            parent.kind(),
            Kind::ForStatement
                | Kind::ForInStatement
                | Kind::ForOfStatement
                | Kind::WhileStatement
                | Kind::DoStatement
                | Kind::ArrowFunction
                | Kind::FunctionExpression
                | Kind::FunctionDeclaration
                | Kind::MethodDeclaration
                | Kind::GetAccessor
                | Kind::SetAccessor
                | Kind::Constructor
        ) {
            return false;
        }
        ancestor = parent.parent();
    }
    let symbol = super::use_symbol(checker, node);
    let mut nodes = Vec::new();
    crate::check::collect_nodes(executor, &mut nodes);
    nodes
        .into_iter()
        .filter(|other| {
            other.kind() == Kind::Identifier
                && reads_as_value(*other)
                && super::use_symbol(checker, *other) == symbol
        })
        .count()
        == 1
}

/// A method that a read may give, the class that declares it and a built class that has it.
struct MethodValue {
    method: P<Node>,
    class: P<Node>,
    built: ShapeId,
}

/// The checked ordinary function owning inherited implicit argument references.
pub(super) struct ArgumentCaptures {
    owner: P<Node>,
    pub(super) owner_span: crate::site::InstanceSpan,
    pub(super) reads: Vec<crate::site::InstanceSpan>,
}

impl ArgumentCaptures {
    pub(super) fn of_arrow(function: P<Node>, source: &str) -> Option<Self> {
        if function.kind() != Kind::ArrowFunction {
            return None;
        }
        let owner = crate::check::this_binding::container(function);
        if owner.kind() != Kind::FunctionExpression {
            return None;
        }
        Some(Self {
            owner,
            owner_span: crate::site::InstanceSpan::authored(
                tsrs_scanner::skip_trivia(source, owner.global_pos()?),
                owner.global_end()?,
            ),
            reads: Vec::new(),
        })
    }

    /// The actual ordinary owner's checked parameter declarations are the source
    /// of any subsequently generated immutable entry snapshot. No carrier guesses.
    pub(super) fn parameter_projections(
        &self,
        checker: &mut Checker,
        source: &str,
    ) -> HashMap<crate::site::Site<crate::site::Ident>, crate::check::type_projection::PrintableType>
    {
        crate::check::type_projection::parameter_projections(
            checker,
            source,
            self.owner,
            crate::check::arrays::Targets::default(),
        )
    }

    fn record(&mut self, node: P<Node>, source: &str) -> Option<()> {
        if crate::check::this_binding::container(node) != self.owner {
            return None;
        }
        self.reads.push(crate::site::InstanceSpan::authored(
            tsrs_scanner::skip_trivia(source, node.global_pos()?),
            node.global_end()?,
        ));
        Some(())
    }
}

pub(super) struct CapturePlan {
    pub(super) captures: Vec<ClosureCapture>,
    pub(super) owner: Option<ClosureOwner>,
    owner_printable: Option<PrintableType>,
    static_read: Option<P<Node>>,
    /// A late local cell has no valid held function creation representation.
    /// Every actual invocation must be discharged by the direct lift.
    pub(super) late_direct_cell: bool,
    late_held_cells: Vec<(crate::site::InstancePosition, crate::site::InstancePosition)>,
}

impl Registration<'_> {
    /// A function with unsupported parameters or captures has no view implementation.
    /// Lowering then refuses it instead of silently dropping part of its environment.
    pub fn closure_views(&mut self) {
        let tags = &self.project.function_tags;
        if tags.views.is_empty() {
            return;
        }
        let source = self.input.text;
        let assigned = self.input.assigned(self.checker);
        let mut by_signature = HashMap::default();
        let mut closures = Vec::new();
        let homes = self.domain_homes();
        for (index, (declaration, start)) in tags.view_declarations.iter().enumerate() {
            let context = SignatureContext {
                udon_int: self.host.core.udon_int,
                array_targets: self.host.core.array_targets,
                assigned,
                source_shapes: &self.project.source_shapes,
                records: &self.project.records,
                return_carriers: self.returns,
            };
            let signature = match declaration {
                FunctionViewSource::Node(declaration) => {
                    method_signature(self.checker, *declaration, context)
                }
                FunctionViewSource::Type(ty) => function_type_signature(
                    self.checker,
                    *ty,
                    context.udon_int,
                    context.array_targets,
                    context.source_shapes,
                    context.records,
                )
                .map(|(signature, _)| signature),
            };
            let Ok(mut signature) = signature else {
                continue;
            };
            if let FunctionViewSource::Node(declaration) = declaration {
                super::function_tags::omittable_defaults(*declaration, &mut signature.parameters);
            }
            let view = crate::hir::ViewId(start.0);
            let Some(member) = self.checked.view_facts.function_members.get(&view).copied() else {
                continue;
            };
            by_signature.insert(index, closures.len());
            closures.push(ClosureSignature {
                exact_parameters: entry_parameters(
                    homes,
                    self.checker,
                    *declaration,
                    &signature.parameters,
                ),
                signature,
                view,
                member,
            });
        }
        intersect_views(
            homes,
            self.checker,
            &tags.views,
            &by_signature,
            &mut closures,
        );
        let mut functions = HashMap::default();
        let mut static_reads = Vec::new();
        let mut calls = HashMap::default();
        let mut optional_receivers = HashMap::default();
        let mut named = HashMap::default();
        let mut dispatch = HashMap::default();
        let mut constructed = None;
        let source_set = self.input.source_set();
        for node in self.input.judged().1.iter().copied() {
            let Some((value_method, span)) =
                crate::check::value_methods::function_span(self.checker, source, node)
            else {
                continue;
            };
            let key = crate::site::InstanceSpan::authored(span.start, span.end);
            if crate::check::method_fields::is_arrow(
                source,
                &self.checked.project_calls.method_fields,
                node,
            ) {
                continue;
            }
            match node.kind() {
                kind if value_method
                    || matches!(
                        kind,
                        Kind::ArrowFunction | Kind::FunctionExpression | Kind::FunctionDeclaration
                    ) =>
                {
                    let tags = &self.project.function_tags;
                    if (node.name().is_some() && !value_method && !tags.locals.contains(&node))
                        || !super::function_tags::plain_function(node)
                    {
                        continue;
                    }
                    let expected = tags.value_replace_callbacks.get(&span.start).copied();
                    let own = expected.unwrap_or_else(|| self.checker.type_at(node));
                    let context = if expected.is_some() || node.kind() == Kind::FunctionDeclaration
                    {
                        None
                    } else {
                        super::super::held_as::function_holder(self.checker, node)
                            .map(|holder| holder.ty)
                    };
                    let found = tags
                        .view_of(own)
                        .or_else(|| context.and_then(|context| tags.view_of(context)))
                        .or_else(|| {
                            super::super::function_tags::union_member(
                                self.checker,
                                own,
                                node.parameters().len(),
                                context?,
                                &tags.views,
                            )
                            .map(|index| (index, false))
                        });
                    let Some(signature) = found.and_then(|(index, _)| by_signature.get(&index))
                    else {
                        continue;
                    };
                    let limit = closures[*signature].signature.parameters.len();
                    if !super::function_tags::forwarded_parameters(node, limit) {
                        continue;
                    }
                    let Some(plan) = self.held_captures(node, span, assigned) else {
                        continue;
                    };
                    intersect_entry(
                        homes,
                        self.checker,
                        &mut closures[*signature],
                        FunctionViewSource::Node(node),
                    );
                    if let Some(read) = plan.static_read {
                        static_reads.push((*signature, read));
                    }
                    if tags.locals.contains(&node) {
                        self.checked
                            .function_tags
                            .local_values
                            .insert(key, ValueType::view(closures[*signature].view));
                    }
                    self.publish_late_held_cells(plan.late_held_cells);
                    functions.insert(
                        key,
                        ClosureFunction {
                            signature: *signature,
                            captures: plan.captures,
                            owner: plan.owner,
                            owner_printable: plan.owner_printable,
                            resolver: None,
                        },
                    );
                }
                Kind::CallExpression => {
                    let call = node.as_call_expression();
                    let (callee, count) = self.project.function_tags.invocation(node);
                    if super::super::method_fields::is_callee(
                        source,
                        &self.checked.project_calls.method_fields,
                        self.checker,
                        callee,
                    ) {
                        continue;
                    }
                    self.held_view_value(node, assigned, &by_signature);
                    if super::super::method_values::is_declared_callee(
                        self.checker,
                        callee,
                        |declaration| source_set.contains(&declaration),
                    ) {
                        continue;
                    }
                    let tags = &self.project.function_tags;
                    // The common assignment-result carrier is a known present value. Keep
                    // existing optional-call admission rather than deriving it from a store.
                    let ty = if node.question_dot_token().is_none() {
                        super::function_tags::assignment_callable_callee(self.checker, tags, callee)
                            .0
                    } else {
                        self.checker.type_at(callee)
                    };
                    let Some((index, _)) = tags.view_of(ty) else {
                        continue;
                    };
                    let Some(signature) = by_signature.get(&index).copied() else {
                        continue;
                    };
                    let arguments = call.arguments().nodes();
                    if count > closures[signature].signature.parameters.len()
                        || arguments
                            .iter()
                            .any(|argument| argument.kind() == Kind::SpreadElement)
                    {
                        continue;
                    }
                    if node.question_dot_token().is_some() {
                        let ty = self.checker.type_at(callee);
                        let Ok(ty) = stored_type(
                            self.checker,
                            ty,
                            Position::Signature,
                            self.host.core.udon_int,
                            self.host.core.array_targets,
                            &self.project.source_shapes,
                            &self.project.records,
                        ) else {
                            continue;
                        };
                        optional_receivers.insert(key, ty);
                    }
                    calls.insert(key, signature);
                }
                Kind::Identifier => {
                    if let Some(value) = self.named_function(node, &by_signature, &closures) {
                        named.insert(key, value);
                    } else if let Some(value) =
                        self.resolver_value(node, span, &by_signature, &closures)
                    {
                        functions.insert(key, value);
                    }
                }
                Kind::PropertyAccessExpression => {
                    if let Some((value, tests)) = self.placing(node, |this| {
                        this.named_method(node, &by_signature, &closures, &mut constructed)
                    }) {
                        named.insert(key, value);
                        if !tests.is_empty() {
                            dispatch.insert(key, tests);
                        }
                    }
                }
                _ => {}
            }
        }
        let cells: HashSet<_> = functions
            .values()
            .flat_map(|function| &function.captures)
            .filter(|capture| capture.cell)
            .map(|capture| capture.declaration.offset)
            .collect();
        if !cells.is_empty() {
            for &node in &self.input.nodes {
                if node.kind() == Kind::ShorthandPropertyAssignment
                    && let Some(declaration) = node
                        .name()
                        .and_then(|name| super::use_symbol(self.checker, name))
                        .and_then(|symbol| symbol.value_declaration())
                    && let Some(start) = declaration.name().and_then(|name| offset_of(name, source))
                    && cells.contains(&start)
                {
                    self.metadata_error.get_or_insert_with(|| {
                        crate::files::at_node(
                            typeudon_hir::Unsupported::reject(
                                "a shorthand property cannot expose the cell of a function capture",
                            ),
                            node,
                        )
                    });
                }
            }
        }
        self.checked.function_tags.closure_supers = self
            .project
            .function_tags
            .supers
            .iter()
            .filter_map(|(narrow, wide)| {
                Some((*by_signature.get(narrow)?, *by_signature.get(wide)?))
            })
            .collect();
        // A static method's lexical receiver would become the generated
        // closure object in printable TypeScript. Neither thisArg nor a class
        // name can supply the actual class through which the method ran.
        Self::refuse_lexical_static_receivers(
            &self.checked.function_tags,
            &calls,
            static_reads,
            self.metadata_error,
        );
        self.require_owner_capture_projection(&functions, &closures);
        self.checked.function_tags.closure_named = named;
        self.checked.function_tags.closure_dispatch = dispatch;
        self.checked.function_tags.closures = closures;
        self.checked.function_tags.closure_functions = functions;
        self.checked.function_tags.closure_calls = calls;
        self.checked.function_tags.closure_optional_receivers = optional_receivers;
    }

    fn refuse_lexical_static_receivers(
        facts: &FunctionTagFacts,
        calls: &HashMap<crate::site::InstanceSpan, usize>,
        static_reads: Vec<(usize, P<Node>)>,
        metadata_error: &mut Option<anyhow::Error>,
    ) {
        if static_reads.is_empty() {
            return;
        }
        let invoked: HashSet<_> = facts
            .operations
            .keys()
            .filter_map(|span| {
                calls
                    .get(&crate::site::InstanceSpan::authored(span.start, span.end))
                    .copied()
            })
            .collect();
        for (signature, read) in static_reads {
            if invoked.contains(&signature)
                || facts
                    .supers_of(signature)
                    .iter()
                    .any(|wide| invoked.contains(wide))
            {
                metadata_error.get_or_insert_with(|| crate::files::at_node(
                    typeudon_hir::Unsupported::reject("a held function operation cannot carry a lexical static class receiver"),
                    read,
                ));
            }
        }
    }

    pub(super) fn check_resolver_signature(held: &MethodSignature, rejected: bool) -> Option<()> {
        if held.return_kind != ReturnKind::Void
            || held.parameters.len() > 1
            || !rejected
                && held
                    .parameters
                    .iter()
                    .any(|parameter| crate::hir::may_be_thenable(parameter.ty))
        {
            return None;
        }
        Some(())
    }

    /// The `FunctionTagFacts::closure_functions` entry of `node`, when it reads a resolving
    /// function as a value: an object that calls the resolver. A read this declines leaves the
    /// executor refused (`promise_executor_calls`).
    fn resolver_value(
        &mut self,
        node: P<Node>,
        span: SourceSpan,
        by_signature: &HashMap<usize, usize>,
        closures: &[ClosureSignature],
    ) -> Option<ClosureFunction> {
        let declaration = super::use_symbol(self.checker, node)?.value_declaration()?;
        let promise = self.host.core.promise_symbol;
        let (executor, rejected) = resolver_parameter(self.checker, declaration, promise)?;
        if !reads_as_value(node) || !one_object_suffices(self.checker, node, executor) {
            return None;
        }
        let context = self
            .checker
            .get_contextual_type_exported(node, tsrs_checker::ContextFlags::None)?;
        let index = self.project.function_tags.view_of(context)?.0;
        let signature = *by_signature.get(&index)?;
        let held = &closures[signature].signature;
        Self::check_resolver_signature(held, rejected)?;
        let name = declaration.name()?.global_pos()?;
        let declared = tsrs_scanner::skip_trivia(self.input.text, name);
        Some(ClosureFunction {
            signature,
            captures: vec![ClosureCapture {
                body_guarded: false,
                declaration: crate::site::InstancePosition::authored(declared),
                cell: false,
                deferred: false,
                ty: ValueType::builtin(crate::hir::BuiltinKind::Promise),
                printable: None,
                reads: vec![crate::site::InstanceSpan::authored(span.start, span.end)],
            }],
            owner: None,
            owner_printable: None,
            resolver: Some(rejected),
        })
    }

    /// The `FunctionTagFacts::closure_named` entry of `node`, when it holds a module function
    /// as a value.
    fn named_function(
        &mut self,
        node: P<Node>,
        by_signature: &HashMap<usize, usize>,
        closures: &[ClosureSignature],
    ) -> Option<ClosureNamed> {
        let source = self.input.text;
        let declaration =
            read_symbol(self.checker, node).and_then(|symbol| symbol.value_declaration())?;
        // Why only a function the module declares itself, without a modifier, and a
        // read that is no call: the object forwards to the function by the name the
        // module binds, and a call of it is a call of the function.
        if declaration.kind() != Kind::FunctionDeclaration
            || declaration
                .parent()
                .is_none_or(|parent| parent.kind() != Kind::SourceFile)
            || !declaration.modifier_flags().is_empty()
            || declaration.body().is_none()
            || !self.input.source_set().contains(&declaration)
            || !super::function_tags::plain_function(declaration)
            || declaration.name() == Some(node)
            || node.parent().is_some_and(|parent| {
                parent.kind() == Kind::CallExpression
                    && parent.as_call_expression().expression() == node
            })
        {
            return None;
        }
        let tags = &self.project.function_tags;
        let context = read_context(self.checker, node).filter(|&context| {
            !super::super::method_values::names_no_function(self.checker, context)
        });
        let held = match context {
            Some(context) => tags.view_of(context).map(|(index, _)| index).or_else(|| {
                let own = self.checker.type_at(node);
                super::super::function_tags::union_member(
                    self.checker,
                    own,
                    declaration.parameters().len(),
                    context,
                    &tags.views,
                )
            }),
            // With nothing expected of it the value has the function's own type.
            None => tags
                .view_of(self.checker.type_at(node))
                .map(|(index, _)| index),
        };
        let signature = held.and_then(|index| by_signature.get(&index).copied())?;
        let limit = closures[signature].signature.parameters.len();
        if !super::function_tags::forwarded_parameters(declaration, limit) {
            return None;
        }
        let name = declaration.name()?.global_pos()?;
        Some(ClosureNamed {
            computed_receiver: false,
            signature,
            function: crate::site::InstancePosition::authored(tsrs_scanner::skip_trivia(
                source, name,
            )),
            parameters: declaration.parameters().len(),
            method: None,
            is_static: false,
        })
    }

    /// The `FunctionTagFacts::closure_named` entry of `node`, when it holds a method as a value,
    /// and its `closure_dispatch` tests. A method that cannot be held that way is reported.
    fn named_method(
        &mut self,
        node: P<Node>,
        by_signature: &HashMap<usize, usize>,
        closures: &[ClosureSignature],
        constructed: &mut Option<Constructions>,
    ) -> Option<(ClosureNamed, Vec<ClosureDispatch>)> {
        let source_set = self.input.source_set();
        let behaviour = super::super::method_values::behaviour_base(&self.host.host.trusted);
        let symbol = super::super::method_values::method_read(
            self.checker,
            node,
            |declaration| source_set.contains(&declaration),
            behaviour,
        )?;
        let is_static = symbol
            .declarations()
            .iter()
            .any(|declaration| declaration.modifier_flags().contains(ModifierFlags::Static));
        let receiver = self.receiver_type(node);
        let of_behaviour = !is_static
            && behaviour.is_some_and(|base| {
                symbol.declarations()[0].parent().is_some_and(|owner| {
                    owner.kind() == Kind::ClassDeclaration
                        && super::super::inheritance::is_or_extends(self.checker, owner, base)
                })
            });
        if of_behaviour {
            return match self.behaviour_value(node, symbol, by_signature, closures) {
                Ok(named) => named.map(|named| (named, Vec::new())),
                Err(reason) => {
                    self.metadata_error
                        .get_or_insert_with(|| typeudon_hir::Unsupported::reject(reason));
                    None
                }
            };
        }
        let found = if is_static {
            self.static_value(node, symbol).map(|value| vec![value])
        } else {
            let constructed = constructed.get_or_insert_with(|| {
                // Why the unpruned list: a `new` in the body of a generic declaration builds too.
                Constructions::collect(self.checker, &self.input.source_nodes)
            });
            self.method_values(receiver, symbol, constructed)
        };
        let found = match found {
            Ok(found) => found,
            Err(reason) => {
                self.metadata_error
                    .get_or_insert_with(|| typeudon_hir::Unsupported::reject(reason));
                return None;
            }
        };
        let signature = self.held_signature(node, by_signature)?;
        let limit = closures[signature].signature.parameters.len();
        let object = node.as_property_access_expression().expression();
        let computed_receiver = !matches!(object.kind(), Kind::Identifier | Kind::ThisKeyword);
        if computed_receiver {
            self.record_ordered_operands(object);
        }
        let mut values = Vec::new();
        for value in found {
            let name = value.method.name()?.global_pos()?;
            if !super::function_tags::forwarded_parameters(value.method, limit) {
                self.metadata_error.get_or_insert_with(|| {
                    typeudon_hir::Unsupported::reject(
                        "a method with a rest parameter, or with more parameters than the type it is held as, cannot be held as a value",
                    )
                });
                return None;
            }
            let named = ClosureNamed {
                computed_receiver,
                signature,
                function: crate::site::InstancePosition::authored(tsrs_scanner::skip_trivia(
                    self.input.text,
                    name,
                )),
                parameters: value.method.parameters().len(),
                method: Some(value.built),
                is_static,
            };
            values.push((value.class, named));
        }
        // The last one is what is left when no test before it holds.
        let (_, last) = values.pop()?;
        if values.is_empty() {
            return Some((last, Vec::new()));
        }
        let mut tests = Vec::new();
        for (class, named) in values {
            let name = class.name()?.global_pos()?;
            tests.push(ClosureDispatch {
                class: crate::site::InstancePosition::authored(tsrs_scanner::skip_trivia(
                    self.input.text,
                    name,
                )),
                shapes: self.shapes_of(class)?,
                named,
            });
        }
        Some((last, tests))
    }

    /// The signature the method read `node` is held as.
    fn held_signature(
        &mut self,
        node: P<Node>,
        by_signature: &HashMap<usize, usize>,
    ) -> Option<usize> {
        let tags = &self.project.function_tags;
        // Why the read's own signature before its context: the value is the method's actual
        // callable signature; a wider expected signature is reached by view coercion and the
        // forwarding relation the signature flow records, not by naming the read another signature.
        let held = tags.view_of(self.checker.type_at(node)).or_else(|| {
            self.checker
                .get_contextual_type_exported(node, tsrs_checker::ContextFlags::None)
                .and_then(|context| tags.view_of(context))
        });
        held.and_then(|(index, _)| by_signature.get(&index))
            .copied()
    }

    /// The method of the behaviour that the read `node` of `this` gives. The behaviour is one
    /// object, so a method that reads no `this` is one function, called as a module function
    /// is. A class below may declare the method again: every read names the one declared
    /// furthest up, so that the value is one object, and the lowering runs the program's own.
    fn behaviour_value(
        &mut self,
        node: P<Node>,
        symbol: P<tsrs_ast::Symbol>,
        by_signature: &HashMap<usize, usize>,
        closures: &[ClosureSignature],
    ) -> Result<Option<ClosureNamed>, &'static str> {
        const REPLACED: &str = "a behaviour method is held as a value only where each class that declares it again declares a method with a body and as many parameters";
        let [read] = symbol.declarations()[..] else {
            return Err("a behaviour method with overloads cannot be held as a value");
        };
        let (Some(class), Some(name)) = (read.parent(), read.name()) else {
            return Err("a behaviour method outside a class cannot be held");
        };
        if read.body().is_none() || name.kind() != Kind::Identifier {
            return Err("only a public behaviour method with a body can be held as a value");
        }
        let mut method = read;
        for above in super::super::inheritance::chain(self.checker, class)
            .into_iter()
            .skip(1)
        {
            let inherited = self.input.source_nodes.iter().copied().find(|member| {
                member.parent() == Some(above)
                    && member.kind() == Kind::MethodDeclaration
                    && !member.modifier_flags().contains(ModifierFlags::Static)
                    && member.body().is_some()
                    && member.name().is_some_and(|own| {
                        own.kind() == Kind::Identifier && own.text() == name.text()
                    })
            });
            method = inherited.unwrap_or(method);
        }
        let Some(root) = method.parent() else {
            return Err(REPLACED);
        };
        for other in self.declarations_below(root, name.text()) {
            if other.kind() != Kind::MethodDeclaration
                || other.body().is_none()
                || other.parameters().len() != method.parameters().len()
            {
                return Err(REPLACED);
            }
            Self::check_held_method(other)?;
        }
        Self::check_held_method(method)?;
        let Some(signature) = self.held_signature(node, by_signature) else {
            return Ok(None);
        };
        let limit = closures[signature].signature.parameters.len();
        if !std::iter::once(method)
            .chain(self.declarations_below(root, name.text()))
            .all(|method| super::function_tags::forwarded_parameters(method, limit))
        {
            return Err(
                "a method with a rest parameter, or with more parameters than the type it is held as, cannot be held as a value",
            );
        }
        let Some(start) = method.name().and_then(|name| name.global_pos()) else {
            return Ok(None);
        };
        Ok(Some(ClosureNamed {
            computed_receiver: false,
            signature,
            function: crate::site::InstancePosition::authored(tsrs_scanner::skip_trivia(
                self.input.text,
                start,
            )),
            parameters: method.parameters().len(),
            method: None,
            is_static: false,
        }))
    }

    /// The instance members that the classes below `class` declare under `name`. A computed
    /// name is taken to be it.
    fn declarations_below(&mut self, class: P<Node>, name: &str) -> Vec<P<Node>> {
        let mut found = Vec::new();
        for &member in &self.input.source_nodes {
            if !matches!(
                member.kind(),
                Kind::MethodDeclaration
                    | Kind::PropertyDeclaration
                    | Kind::GetAccessor
                    | Kind::SetAccessor
            ) || member.modifier_flags().contains(ModifierFlags::Static)
            {
                continue;
            }
            let named = member
                .name()
                .is_some_and(|own| own.kind() == Kind::ComputedPropertyName || own.text() == name);
            if named
                && member.parent().is_some_and(|owner| {
                    owner != class
                        && owner.kind() == Kind::ClassDeclaration
                        && super::super::inheritance::is_or_extends(self.checker, owner, class)
                })
            {
                found.push(member);
            }
        }
        found
    }

    /// The static method that the read `node` of `symbol` gives. Why only a class by name: a
    /// class below may replace the method, and `this` or another value may be that class.
    fn static_value(
        &mut self,
        node: P<Node>,
        symbol: P<tsrs_ast::Symbol>,
    ) -> Result<MethodValue, &'static str> {
        let access = node.as_property_access_expression();
        let named = access.expression().kind() == Kind::Identifier
            && self
                .checker
                .symbol_at(access.expression())
                .and_then(|class| class.value_declaration())
                .is_some_and(|class| class.kind() == Kind::ClassDeclaration);
        let [method] = symbol.declarations()[..] else {
            return Err("a static method with overloads cannot be held as a value");
        };
        if !named || method.body().is_none() {
            return Err(
                "a static method is held as a value only where it is read from its class by name",
            );
        }
        Self::check_held_method(method)?;
        let class = method
            .parent()
            .ok_or("a static method outside a class cannot be held")?;
        let built = self
            .project
            .source_shapes
            .iter()
            .find(|(declared, ..)| *declared == class)
            .map(|(_, _, shape)| *shape)
            .ok_or("only a static method of an ordinary class can be held as a value")?;
        Ok(MethodValue {
            method,
            class,
            built,
        })
    }

    /// Refuses a method that no function value stands for.
    fn check_held_method(method: P<Node>) -> Result<(), &'static str> {
        if super::super::method_values::reads_receiver(method) {
            return Err(
                "a method that reads `this` or `super` cannot be held as a value: without its receiver it would see `undefined`",
            );
        }
        if method.modifier_flags().intersects(ModifierFlags::Async)
            || !super::function_tags::plain_function(method)
            || !method.type_parameters().is_empty()
        {
            return Err("an async, generator or generic method cannot be held as a value");
        }
        if method
            .parent()
            .is_some_and(|class| !class.type_parameters().is_empty())
        {
            return Err("a method of a generic class cannot be held as a value");
        }
        Ok(())
    }

    /// The type of the receiver of the method read `node`; of `this`, the class around it.
    fn receiver_type(&mut self, node: P<Node>) -> P<Type> {
        let access = node.as_property_access_expression();
        let mut receiver = self.checker.type_at(access.expression());
        if access.expression().kind() == Kind::ThisKeyword {
            let mut owner = node.parent();
            while let Some(current) = owner {
                if current.kind() == Kind::ClassDeclaration {
                    if let Some(class) =
                        current.name().and_then(|name| self.checker.symbol_at(name))
                    {
                        receiver = self.checker.get_declared_type_of_symbol_exported(class);
                    }
                    break;
                }
                owner = current.parent();
            }
        }
        self.checker.get_non_nullable_type(receiver)
    }

    /// The shapes that `instanceof class` accepts: those of the class and of the classes below
    /// it. Why not only the ones a view of the receiver lists: a generic body, registered later,
    /// adds the classes it builds.
    fn shapes_of(&mut self, class: P<Node>) -> Option<Vec<ShapeId>> {
        let records = &self.project.records;
        let symbol = class.name().and_then(|name| self.checker.symbol_at(name))?;
        let instance = self.checker.get_declared_type_of_symbol_exported(symbol);
        Some(match records.class_shape(instance) {
            Some(shape) => {
                let mut shapes = vec![shape];
                shapes.extend(records.subclass_shapes(self.checker, shape, |_| true));
                shapes
            }
            None => records.shapes_below(self.checker, class, |_| true),
        })
    }

    /// The methods that a read of `symbol` from a `receiver` may give, the ones of the deepest
    /// classes first. The receiver is not held, so a test of its class chooses between them.
    fn method_values(
        &mut self,
        receiver: P<Type>,
        symbol: P<tsrs_ast::Symbol>,
        constructed: &Constructions,
    ) -> Result<Vec<MethodValue>, &'static str> {
        const BY_CLASS: &str = "a method read as a value through a type that classes implement with a member that is no method cannot be held";
        let nominal = self.nominal_receiver(receiver);
        let name = symbol.name();
        // Each method with a class that is built and has it, and whether some object has it: a
        // base that nothing builds is left out of the program, and its methods are those of the
        // classes below it.
        let mut found: Vec<(P<Node>, Option<ShapeId>, bool)> = Vec::new();
        let source_set = self.input.source_set();
        for &(declared, class, shape) in &self.project.source_shapes {
            if !self.checker.is_type_assignable_to_exported(class, receiver)
                || nominal.is_some_and(|base| {
                    !super::super::inheritance::may_be_a(self.checker, declared, base)
                })
            {
                continue;
            }
            let Some(method) = self
                .checker
                .get_property_of_type_exported(class, name)
                .and_then(|member| member.value_declaration())
            else {
                return Err(BY_CLASS);
            };
            if method.kind() != Kind::MethodDeclaration
                || method.modifier_flags().contains(ModifierFlags::Static)
            {
                return Err(BY_CLASS);
            }
            // No object has an abstract method as its own: a class below overrides it.
            if method.body().is_none() {
                continue;
            }
            let named = constructed.builds(declared);
            let built = (named && declared.type_parameters().is_empty()).then_some(shape);
            // Unity makes a behaviour, which no `new` names.
            let exists = named
                || !constructed.complete
                || !super::super::method_values::is_plain_class(self.checker, declared, &|class| {
                    source_set.contains(&class)
                });
            match found.iter_mut().find(|(other, ..)| *other == method) {
                Some((_, known, some)) => {
                    *known = known.or(built);
                    *some |= exists;
                }
                None => found.push((method, built, exists)),
            }
        }
        // Why not every method: a test of the class of an object that nothing makes is a test
        // of nothing. A read that only such methods reach is refused below.
        if found.iter().any(|(_, _, exists)| *exists) {
            found.retain(|(_, _, exists)| *exists);
        }
        if found.is_empty() {
            return Err("only a method of a class that is not a behaviour can be held as a value");
        }
        let mut values = Vec::new();
        for (method, built, _) in found {
            Self::check_held_method(method)?;
            let Some(class) = method.parent() else {
                return Err(BY_CLASS);
            };
            let built = built.ok_or(
                "a method is held as a value only where each class that may give it, other than a behaviour, is built",
            )?;
            values.push(MethodValue {
                method,
                class,
                built,
            });
        }
        let mut deepest_first: Vec<(usize, MethodValue)> = values
            .into_iter()
            .map(|value| {
                (
                    super::super::inheritance::chain(self.checker, value.class).len(),
                    value,
                )
            })
            .collect();
        deepest_first.sort_by_key(|(depth, _)| std::cmp::Reverse(*depth));
        Ok(deepest_first.into_iter().map(|(_, value)| value).collect())
    }

    /// The class whose heritage holds every value of the class type `receiver`: a class that
    /// only has the same shape is refused where it would be passed as one.
    ///
    /// Why not beside a type predicate: TypeScript does not check its body, so it can type an
    /// `unknown` value of any class as this one.
    fn nominal_receiver(&mut self, receiver: P<Type>) -> Option<P<Node>> {
        if self
            .input
            .nodes
            .iter()
            .any(|node| node.kind() == Kind::TypePredicate)
        {
            return None;
        }
        receiver
            .symbol()
            .and_then(|symbol| symbol.value_declaration())
            .filter(|declaration| declaration.kind() == Kind::ClassDeclaration)
    }

    /// The `FunctionTagFacts::callback_values` entry of `call`, for a value held as an object.
    fn held_view_value(
        &mut self,
        call: P<Node>,
        assigned: &HashSet<P<Node>>,
        by_signature: &HashMap<usize, usize>,
    ) {
        if call.question_dot_token().is_none()
            && let Some((ty, value_span)) =
                super::function_tags::held_argument(self.checker, self.input.text, assigned, call)
            && let Some((index, false)) = self.project.function_tags.view_of(ty)
            && let Some(&signature) = by_signature.get(&index)
        {
            self.checked
                .function_tags
                .callback_values
                .insert(value_span, (signature, true));
        }
    }

    /// Whether `node` names a local function it calls that is a function of the module, whose
    /// reads then join the walk of `nodes`; `bodies` are the spans already walked.
    fn follow_call(
        &mut self,
        node: P<Node>,
        assigned: &HashSet<P<Node>>,
        bodies: &mut Vec<(u32, u32)>,
        nodes: &mut Vec<P<Node>>,
    ) -> bool {
        if node.kind() != Kind::Identifier {
            return false;
        }
        let Some((callee, start, end)) = self.called_local_function(node, assigned) else {
            return false;
        };
        if !bodies.iter().any(|(from, to)| *from <= start && end <= *to) {
            bodies.push((start, end));
            callee.for_each_child(&mut |child| {
                crate::check::collect_nodes(child, nodes);
                false
            });
        }
        true
    }

    /// The local function `name` calls, with its span, when it is one that no signature holds as
    /// a value, so that it becomes a function of the module.
    fn called_local_function(
        &mut self,
        name: P<Node>,
        assigned: &HashSet<P<Node>>,
    ) -> Option<(P<Node>, u32, u32)> {
        let parent = name.parent()?;
        if parent.kind() != Kind::CallExpression || parent.expression() != Some(name) {
            return None;
        }
        let symbol = super::use_symbol(self.checker, name)?;
        let declaration = symbol.value_declaration()?;
        // Why not a binding whose type a capture can carry: it is captured as the value it holds.
        if declaration.kind() == Kind::VariableDeclaration {
            let ty = crate::check::element_types::symbol_type(self.checker, symbol);
            if self.capture_type(declaration, ty).is_some() {
                return None;
            }
        }
        let function = match declaration.kind() {
            Kind::FunctionDeclaration
                if direct_declaration(declaration, &self.project.function_tags.locals) =>
            {
                declaration
            }
            Kind::VariableDeclaration
                if enclosing_function(declaration).is_some()
                    && !assigned.contains(&declaration) =>
            {
                self.project
                    .function_tags
                    .named_function(declaration)
                    .filter(|function| {
                        !self.held_as_value(*function) && !captures_owner(*function)
                    })?
            }
            _ => return None,
        };
        let start = tsrs_scanner::skip_trivia(self.input.text, function.global_pos()?);
        Some((function, start, function.global_end()?))
    }

    /// Capture receipt for a held allocation, in order of first use. A held
    /// function cannot consume a direct-only late cell placement.
    fn held_captures(
        &mut self,
        function: P<Node>,
        span: SourceSpan,
        assigned: &HashSet<P<Node>>,
    ) -> Option<CapturePlan> {
        let plan = self.placing(function, |this| {
            this.function_captures(function, span, assigned, true, None)
        })?;
        (!plan.late_direct_cell).then_some(plan)
    }

    /// A local arrow may name the implicit object of an ordinary enclosing callback.
    /// Recording that reference does not establish any supplied slot or capture declaration.
    pub(super) fn local_captures(
        &mut self,
        function: P<Node>,
        span: SourceSpan,
        assigned: &HashSet<P<Node>>,
    ) -> Option<(CapturePlan, Option<ArgumentCaptures>)> {
        let mut arguments = ArgumentCaptures::of_arrow(function, self.input.text);
        let plan = self.placing(function, |this| {
            this.function_captures(function, span, assigned, false, arguments.as_mut())
        })?;
        Some((plan, arguments.filter(|a| !a.reads.is_empty())))
    }

    /// Registers lexical receiver reads separately from ordinary variable captures.
    /// Error-member receivers are captured as the shared synthetic receiver parameter.
    fn record_receiver_capture(
        &mut self,
        node: P<Node>,
        function: P<Node>,
        owner: &mut Option<ClosureOwner>,
        owner_type: &mut Option<P<Type>>,
        static_read: &mut Option<P<Node>>,
        captures: &mut Vec<(P<Node>, ClosureCapture)>,
    ) -> Option<()> {
        let source = self.input.text;
        if function.kind() != Kind::ArrowFunction && !crate::check::method_fields::is_slot(function)
        {
            return None;
        }
        match this_owner(node, function) {
            ThisOwner::Inside => {}
            ThisOwner::Static => *static_read = Some(node),
            ThisOwner::Outside(class) => {
                // The `this` of an Error subclass member is the receiver parameter
                // of the function the member becomes, a variable like any other.
                if let Some(declaration) =
                    error_member_receiver(source, &self.checked.project_calls, node)
                {
                    let read = crate::site::InstanceSpan::authored(
                        super::views::offset(node, source).ok()?,
                        node.global_end()?,
                    );
                    let declaration = crate::site::InstancePosition::authored(declaration.0);
                    let ty = crate::hir::ValueType::builtin(crate::hir::BuiltinKind::Error);
                    self.checked
                        .function_tags
                        .receiver_captures
                        .entry(read)
                        .or_insert_with(|| {
                            type_projection::ReceiverCapture::checked(
                                self.checker,
                                source,
                                class,
                                declaration,
                                ty,
                            )
                        });
                    if let Some((_, known)) = captures
                        .iter_mut()
                        .find(|(_, known)| known.declaration == declaration)
                    {
                        known.reads.push(read);
                    } else {
                        captures.push((
                            node,
                            ClosureCapture {
                                body_guarded: false,
                                declaration,
                                cell: false,
                                deferred: false,
                                ty,
                                printable: None,
                                reads: vec![read],
                            },
                        ));
                    }
                    return Some(());
                }
                let site = crate::site::Site::<crate::site::Expr>::of_tsrs_expr(source, node)?;
                let checked_owner = self.checked.nominal_behaviours.owner_value(site);
                let (capture, source_type) = if let Some(external) = checked_owner {
                    let shape = ShapeId(crate::site::checker_offset(tsrs_scanner::skip_trivia(
                        source,
                        class.name()?.global_pos()?,
                    )));
                    (
                        ClosureOwner {
                            shape,
                            carrier: crate::hir::ValueType::native(
                                crate::hir::NativeKind::External(external),
                            ),
                            source: Some(site),
                        },
                        None,
                    )
                } else {
                    let (_, ty, shape) = *self
                        .project
                        .source_shapes
                        .iter()
                        .find(|(declared, _, _)| *declared == class)?;
                    let carrier = crate::hir::ValueType::object(shape);
                    (
                        ClosureOwner {
                            shape,
                            carrier,
                            source: None,
                        },
                        Some(ty),
                    )
                };
                if owner.is_some_and(|known| {
                    known.shape != capture.shape || known.carrier != capture.carrier
                }) {
                    return None;
                }
                if owner.is_none() {
                    *owner_type = source_type;
                } else if *owner_type != source_type {
                    *owner_type = None;
                }
                owner.get_or_insert(capture);
            }
            ThisOwner::Unsupported => return None,
        }
        Some(())
    }

    fn bound_receiver(
        &mut self,
        declaration: P<Node>,
        source_type: P<Type>,
        ty: ValueType,
    ) -> Option<PrintableType> {
        let factories = &self.checked.generated.bound_factories;
        if factories.is_empty()
            || !factories.contains(enclosing_function(declaration)?.name()?.text())
        {
            return None;
        }
        PrintableType::checked_root_class(
            self.checker,
            self.input.text,
            source_type,
            ty,
            &self.project.source_shapes,
        )
    }

    /// Issue the ordinary root owner type once, after all receiver reads
    /// have agreed on the actual source type and carrier.
    fn printable_owner(
        &mut self,
        owner: Option<ClosureOwner>,
        source_type: Option<P<Type>>,
    ) -> Option<PrintableType> {
        PrintableType::checked_root_class(
            self.checker,
            self.input.text,
            source_type?,
            owner?.carrier,
            &self.project.source_shapes,
        )
    }

    fn function_captures(
        &mut self,
        function: P<Node>,
        span: SourceSpan,
        assigned: &HashSet<P<Node>>,
        literals: bool,
        mut arguments: Option<&mut ArgumentCaptures>,
    ) -> Option<CapturePlan> {
        let source = self.input.text;
        let mut owner = None;
        let mut owner_type = None;
        let mut static_read = None;
        let mut late_direct_cell = false;
        let mut late_held_cells = Vec::new();
        let mut held_owner = None;
        let mut captures: Vec<(P<Node>, ClosureCapture)> = Vec::new();
        let mut reads: HashMap<P<Node>, (P<Type>, Option<PrintableType>)> = HashMap::default();
        // Why the subtree and not a scan of every node of the program: the scan made each closure
        // cost the size of the program.
        let mut subtree = Vec::new();
        function.for_each_child(&mut |child| {
            crate::check::collect_nodes(child, &mut subtree);
            false
        });
        // The functions whose reads are this function's: itself, and the local functions it
        // calls, which are functions of the module that take what they read from their caller.
        let mut bodies = vec![(span.start, span.end)];
        let mut next = 0;
        while let Some(node) = subtree.get(next).copied() {
            next += 1;
            if node.global_pos().is_none() || node.global_end().is_none() {
                continue;
            }
            if literals && self.follow_call(node, assigned, &mut bodies, &mut subtree) {
                continue;
            }
            match node.kind() {
                Kind::SuperKeyword => return None,
                Kind::ThisKeyword => {
                    self.record_receiver_capture(
                        node,
                        function,
                        &mut owner,
                        &mut owner_type,
                        &mut static_read,
                        &mut captures,
                    )?;
                }
                Kind::Identifier => {
                    // A query observes the declared type, not the value at creation or
                    // invocation. The selected moved function must independently preserve
                    // its exact type through the shared lexical query proof.
                    if tsrs_ast::is_part_of_type_query(node) {
                        continue;
                    }
                    // A property name is no read of a variable: a parameter property shares its
                    // name with the member it declares.
                    if node.parent().is_some_and(|parent| {
                        parent.kind() == Kind::PropertyAccessExpression
                            && parent.as_property_access_expression().name() == node
                    }) {
                        continue;
                    }
                    let Some(symbol) = super::use_symbol(self.checker, node) else {
                        continue;
                    };
                    if self.checker.is_arguments_symbol(symbol) {
                        arguments.as_deref_mut()?.record(node, source)?;
                        continue;
                    }
                    let Some(declaration) = symbol.value_declaration() else {
                        continue;
                    };
                    if !matches!(
                        declaration.kind(),
                        Kind::VariableDeclaration | Kind::Parameter | Kind::BindingElement
                    ) && !self.project.function_tags.locals.contains(&declaration)
                    {
                        continue;
                    }
                    // Why not a capture when the function is lifted: a local function that is
                    // only called is a function of the module, not a value to hold.
                    if !literals
                        && !assigned.contains(&declaration)
                        && self
                            .project
                            .function_tags
                            .named_function(declaration)
                            .is_some_and(|function| !self.held_as_value(function))
                    {
                        continue;
                    }
                    let Some(declared) = declaration.global_pos() else {
                        continue;
                    };
                    let declared = tsrs_scanner::skip_trivia(source, declared);
                    if bodies
                        .iter()
                        .any(|(start, end)| declared >= *start && declared < *end)
                    {
                        continue;
                    }
                    // A variable of the module is a module binding, not a capture.
                    if module_owned_declaration(declaration) {
                        continue;
                    }
                    // Why only after the declaration: a function made before it reads the constant
                    // in its temporal dead zone, which the literal would hide.
                    if literals
                        && literal_constant(self.checker, declaration)
                        && declaration
                            .global_end()
                            .is_some_and(|end| end <= span.start)
                    {
                        continue;
                    }
                    let (deferred, cell, early_holder) = self.capture_placement(
                        declaration,
                        (function, node, span.start),
                        literals,
                        assigned,
                        &mut late_direct_cell,
                        &mut held_owner,
                    )?;
                    // A non-null assertion on a captured variable is no
                    // guard. Its value can be absent when the closure runs.
                    if literals
                        && node
                            .parent()
                            .is_some_and(|parent| parent.kind() == Kind::NonNullExpression)
                    {
                        let ty = self.checker.type_at(node);
                        let tags = &self.project.function_tags;
                        if tags
                            .view_of(ty)
                            .or_else(|| tags.of(ty))
                            .is_some_and(|(_, absent)| absent)
                        {
                            self.metadata_error.get_or_insert_with(|| {
                                typeudon_hir::Unsupported::reject(
                                    "a captured function must be present at the call",
                                )
                            });
                            return None;
                        }
                    }
                    let source_type =
                        crate::check::element_types::symbol_type(self.checker, symbol);
                    // Why widened for a lifted function: it takes the constant as a parameter,
                    // which holds any value of the primitive, where a literal type has no
                    // representation of its own.
                    let declared_type = if !literals && literal_constant(self.checker, declaration)
                    {
                        self.checker.get_widened_type_exported(source_type)
                    } else {
                        source_type
                    };
                    // Why the type of the reads for a lifted function: what a guard before the
                    // function narrows holds of the parameter, which has the value the guard saw.
                    // Disagreeing reads require a separate exact declared-domain entry
                    // proof. A narrowing of `null` is not kept: the
                    // call that passes the variable does not carry it, so the parameter keeps the
                    // declared type there.
                    let declared_ty = self.capture_type(declaration, declared_type)?;
                    if early_holder.is_some() {
                        self.require_late_cell_type(source_type, declared_ty)?;
                    }
                    if deferred && declared < span.end && deferred_element(declared_ty).is_none() {
                        self.metadata_error.get_or_insert_with(|| {
                            typeudon_hir::Unsupported::reject(
                                "a delayed capture needs a non-null record or function representation",
                            )
                        });
                        return None;
                    }
                    let ty = if literals || cell {
                        declared_ty
                    } else {
                        self.capture_read_type(
                            function,
                            symbol,
                            node,
                            declared_ty,
                            &mut reads,
                            assigned,
                        )?
                    };
                    let read = crate::site::InstanceSpan::authored(
                        super::views::offset(node, source).ok()?,
                        node.global_end()?,
                    );
                    let source_projection = if !deferred && (cell || declared_ty == ty) {
                        self.capture_source_projection(
                            declaration,
                            node,
                            source_type,
                            ty,
                            cell,
                            literals,
                        )
                    } else {
                        None
                    };
                    // One capture per variable, whatever the number of reads.
                    if let Some((_, known)) =
                        captures.iter_mut().find(|(known, _)| *known == declaration)
                    {
                        if let Some((_, Some(projection))) = reads.get(&declaration) {
                            known.body_guarded = true;
                            known.ty = declared_ty;
                            known.printable = Some(projection.clone());
                        } else {
                            self.retain_capture_projection(
                                known,
                                source_projection,
                                cell,
                                (function, node, ty),
                                assigned,
                            );
                        }
                        known.reads.push(read);
                        continue;
                    }
                    let printable = match source_projection {
                        Some(projection) => self.print_capture_source(
                            projection,
                            declaration,
                            source_type,
                            ty,
                            assigned,
                        ),
                        None => None,
                    }
                    .or_else(|| {
                        if literals && !cell && !deferred && declared_ty == ty {
                            return self.bound_receiver(declaration, source_type, ty);
                        }
                        if source_projection.is_some() && cell {
                            return None;
                        }
                        self.capture_entry_printable(
                            function,
                            node,
                            (source_type, reads.get(&declaration).map(|(read, _)| *read)),
                            ty,
                            !cell && !deferred && !literals && declared_ty == ty,
                            assigned,
                        )
                    });
                    let name = declaration.name()?.global_pos()?;
                    let binding = crate::site::InstancePosition::authored(
                        tsrs_scanner::skip_trivia(source, name),
                    );
                    if let Some(holder) = early_holder {
                        late_held_cells.push((binding, holder));
                    }
                    captures.push((
                        declaration,
                        ClosureCapture {
                            body_guarded: false,
                            declaration: binding,
                            cell,
                            deferred,
                            ty,
                            printable,
                            reads: vec![read],
                        },
                    ));
                }
                _ => {}
            }
        }
        let owner_printable = self.printable_owner(owner, owner_type);
        Some(CapturePlan {
            captures: captures.into_iter().map(|(_, capture)| capture).collect(),
            owner,
            owner_printable,
            static_read,
            late_direct_cell,
            late_held_cells,
        })
    }

    /// Records the assigned locals that `handler` captures. A handler runs after the code around
    /// it, so it shares their location instead of taking their values.
    pub(super) fn handler_cells(&mut self, handler: P<Node>, assigned: &HashSet<P<Node>>) {
        let source = self.input.text;
        let (Some(start), Some(end)) = (handler.global_pos(), handler.global_end()) else {
            return;
        };
        let start = tsrs_scanner::skip_trivia(source, start);
        let mut nodes = Vec::new();
        crate::check::collect_nodes(handler, &mut nodes);
        for node in nodes {
            if node.kind() != Kind::Identifier {
                continue;
            }
            let Some(symbol) = super::use_symbol(self.checker, node) else {
                continue;
            };
            let Some(declaration) = symbol.value_declaration() else {
                continue;
            };
            if module_owned_declaration(declaration)
                || !matches!(
                    declaration.kind(),
                    Kind::VariableDeclaration | Kind::Parameter | Kind::BindingElement
                )
            {
                continue;
            }
            let Some(name) = declaration.name().and_then(|name| name.global_pos()) else {
                continue;
            };
            let declared = tsrs_scanner::skip_trivia(source, name);
            if (start..end).contains(&declared) {
                continue;
            }
            // A binding that no cell or iteration copy can stand for is left to the refusal of a
            // mutable capture.
            let cell = if assigned.contains(&declaration) {
                self.needs_cell(declaration, start)
            } else {
                // A `let` that nothing assigns holds its value from its declaration on.
                declaration
                    .global_end()
                    .filter(|end| *end <= start || declaration.kind() == Kind::Parameter)
                    .map(|_| false)
            };
            let Some(cell) = cell else {
                if assigned.contains(&declaration) {
                    self.unshared_captures.insert(SourceOffset(declared));
                }
                continue;
            };
            if cell {
                let declared_type = crate::check::element_types::symbol_type(self.checker, symbol);
                let Some(ty) = self.capture_type(declaration, declared_type) else {
                    continue;
                };
                self.checked
                    .function_tags
                    .handler_cells
                    .insert(SourceOffset(declared), ty);
            }
            let span = SourceSpan { start, end };
            let names = self
                .checked
                .function_tags
                .handler_snapshots
                .entry(span)
                .or_default();
            if let Some(name) = declaration.name().map(|name| name.text().to_string())
                && !names.contains(&name)
            {
                names.push(name);
            }
        }
    }

    /// Refuses a handler that cannot share a binding which another capture gave a cell. Why not
    /// left to lowering: the binding is then the cell, which looks immutable, and the handler
    /// would read a copy made before the cell. Why after every registration: any of them can
    /// give the cell.
    pub(in crate::check) fn refuse_unshared_captures(&mut self) {
        let shared = self
            .checked
            .function_tags
            .cell_declarations()
            .any(|declaration| self.unshared_captures.contains(&declaration));
        if shared {
            self.metadata_error.get_or_insert_with(|| {
                typeudon_hir::Unsupported::reject(
                    "Promise handlers currently capture only immutable scalar bindings",
                )
            });
        }
    }

    /// A field read supplying an unannotated scalar capture is admitted
    /// only with a fixed receiver and a declared field representation.
    fn unstable_field(&mut self, initializer: P<Node>, assigned: &HashSet<P<Node>>) -> bool {
        let mut values = vec![initializer];
        while let Some(node) = values.pop() {
            match node.kind() {
                Kind::PropertyAccessExpression => {
                    let access = node.as_property_access_expression();
                    let Some(field) = self
                        .checker
                        .symbol_at(access.name())
                        .and_then(|symbol| symbol.value_declaration())
                    else {
                        continue;
                    };
                    if field.kind() != Kind::PropertyDeclaration {
                        continue;
                    }
                    let receiver = access.expression();
                    if receiver.kind() == Kind::Identifier
                        && self
                            .checker
                            .symbol_at(receiver)
                            .and_then(|symbol| symbol.value_declaration())
                            .is_some_and(|decl| assigned.contains(&decl))
                    {
                        return true;
                    }
                    let ty = self.checker.type_at(access.name());
                    let present = self.checker.get_non_nullable_type(ty);
                    if present.flags().intersects(
                        TypeFlags::NumberLike | TypeFlags::StringLike | TypeFlags::BooleanLike,
                    ) && (field.type_node().is_none()
                        || field.question_token().is_some()
                        || ty != present)
                    {
                        return true;
                    }
                }
                // A comparison or negation produces its own boolean. In a
                // conditional, only the arms can supply the captured value.
                Kind::ConditionalExpression => {
                    let branch = node.as_conditional_expression();
                    values.extend([branch.when_true(), branch.when_false()]);
                }
                Kind::BinaryExpression => {
                    let binary = node.as_binary_expression();
                    let op = binary.operator_token().kind();
                    if !matches!(
                        tsrs_ast::get_binary_operator_precedence(op),
                        tsrs_ast::OperatorPrecedence::Relational
                            | tsrs_ast::OperatorPrecedence::Equality
                    ) {
                        values.extend([binary.left(), binary.right()]);
                    }
                }
                Kind::PrefixUnaryExpression
                    if node.as_prefix_unary_expression().operator() == Kind::ExclamationToken => {}
                Kind::ParenthesizedExpression | Kind::PrefixUnaryExpression => {
                    node.for_each_child(&mut |child| {
                        values.push(child);
                        false
                    });
                }
                _ => {}
            }
        }
        false
    }

    /// Select the ordinary cell storage location, or the late placement
    /// receipt consumed only by a direct function's actual invocation proof.
    fn capture_cell(
        &mut self,
        declaration: P<Node>,
        function: P<Node>,
        at: u32,
        literals: bool,
        late_direct_cell: &mut bool,
    ) -> Option<bool> {
        if let Some(cell) = self.needs_cell(declaration, at) {
            return Some(cell);
        }
        if !literals && Self::late_direct_cell(declaration, function) {
            *late_direct_cell = true;
            return Some(true);
        }
        if literals {
            self.metadata_error.get_or_insert_with(|| {
                let reason = if declaration
                    .parent()
                    .is_some_and(|parent| parent.kind() == Kind::CatchClause)
                {
                    "a mutable catch binding has no supported representation in a closure"
                } else {
                    "a captured write needs a local or parameter initialized before the function is created"
                };
                typeudon_hir::Unsupported::reject(reason)
            });
        }
        None
    }

    /// A local cell can be made at its ordinary declaration even when the
    /// direct function is authored earlier. Prove only the storage placement
    /// here; the current call census owns invocation readiness.
    fn late_direct_cell(declaration: P<Node>, function: P<Node>) -> bool {
        (|| {
            if Self::declaration_holder(declaration)? != declaration
                || !tsrs_ast::is_var_let(declaration)
                || declaration.name()?.kind() != Kind::Identifier
                || declaration.initializer().is_none()
                || module_owned_declaration(declaration)
            {
                return None;
            }
            let statement = crate::check::value_flow::order::declaration_statement(declaration)?;
            let block = statement.parent()?;
            if block.kind() != Kind::Block {
                return None;
            }
            let earlier = crate::check::value_flow::order::direct_member(function)?;
            let mut order = crate::check::value_flow::order::Order::default();
            order.block(block);
            order.precedes(earlier, statement)?.then_some(())
        })()
        .is_some()
    }

    fn publish_late_held_cells(
        &mut self,
        cells: Vec<(crate::site::InstancePosition, crate::site::InstancePosition)>,
    ) {
        for (binding, holder) in cells {
            self.checked
                .function_tags
                .late_held_cells
                .entry(binding)
                .or_default()
                .push(holder);
        }
    }

    fn require_late_cell_type(&mut self, source: P<Type>, carrier: ValueType) -> Option<()> {
        if PrintableType::checked(self.checker, source)
            .and_then(|projection| projection.full_scalar_domain())
            == Some(carrier)
        {
            return Some(());
        }
        self.metadata_error.get_or_insert_with(|| {
            typeudon_hir::Unsupported::reject(
                "a late captured cell has no checked unobserved initializer representation",
            )
        });
        None
    }

    /// Share the ordinary held/direct capture placement decision. A held
    /// owner census is asked once even when the body reads multiple cells.
    fn capture_placement(
        &mut self,
        declaration: P<Node>,
        (function, node, at): (P<Node>, P<Node>, u32),
        literals: bool,
        assigned: &HashSet<P<Node>>,
        late_direct_cell: &mut bool,
        held_owner: &mut Option<Option<crate::site::InstancePosition>>,
    ) -> Option<(bool, bool, Option<crate::site::InstancePosition>)> {
        let deferred = literals
            && declaration.kind() == Kind::VariableDeclaration
            && declaration.global_end()? > at;
        let is_assigned = assigned.contains(&declaration);
        let early_holder =
            if deferred && is_assigned && Self::late_direct_cell(declaration, function) {
                *held_owner.get_or_insert_with(|| self.late_held_cell_owner(function))
            } else {
                None
            };
        let deferred = deferred && early_holder.is_none();
        if literals && declaration.kind() == Kind::VariableDeclaration {
            self.require_held_capture_ready(declaration, function, node, deferred, assigned)?;
        }
        let cell = if early_holder.is_some() {
            true
        } else if is_assigned {
            self.capture_cell(declaration, function, at, literals, late_direct_cell)?
        } else {
            false
        };
        Some((deferred, cell, early_holder))
    }

    /// Provisional earlier ordinary cell placement: both the declaration and
    /// the closed record allocation must be actual members of one scope. The
    /// normalizer still proves every current binding access before committing.
    fn late_held_cell_owner(&mut self, function: P<Node>) -> Option<crate::site::InstancePosition> {
        if crate::check::source::is_in_generic(function) {
            return None;
        }
        let (literal, holder) = Self::record_callable_holder(function)?;
        // The ordinary placement proof does not own a suspended execution's
        // activation or lifetime. Check the allocation's actual source owner.
        let owner = crate::check::value_flow::running_code(literal)?;
        if !tsrs_ast::is_function_like_declaration(owner)
            || !super::function_tags::plain_function(owner)
            || crate::check::value_flow::is_generator(owner)
        {
            return None;
        }
        let mut functions = self.calls.record_callable_entrances(
            self.checker,
            self.input.judged().1,
            literal,
            holder,
        )?;
        self.publish_record_callable_entries(function, functions.remove(&function)?)?;
        let at = holder.name()?.global_pos()?;
        Some(crate::site::InstancePosition::authored(
            tsrs_scanner::skip_trivia(self.input.text, at),
        ))
    }

    /// A mutable capture needs the location of the binding. A parameter
    /// cell only exists at body entry, and a local cell after the initializer.
    /// Keep the refusal for references evaluated before those points.
    fn needs_cell(&mut self, declaration: P<Node>, at: u32) -> Option<bool> {
        use crate::check::mutable_captures::{self, Placement};
        let holder = Self::declaration_holder(declaration)?;
        match mutable_captures::placement(self.checker, declaration, holder, at)? {
            Placement::Parameter | Placement::IterationPattern => Some(true),
            Placement::ParameterEntry { owner, .. } => {
                crate::check::held_generators::copied_parameter_cell(self, owner).then_some(true)
            }
            Placement::InitializedLocal { statement } => {
                // In a for header whose writes are all in the update, a function made
                // in the initializer can take a snapshot. Otherwise each iteration
                // receives its own cell before the next update.
                if statement.kind() == Kind::ForStatement
                    && let Some(update) = statement.as_for_statement().incrementor()
                    && !(update.global_pos()?..update.global_end()?).contains(&at)
                    && mutable_captures::written_by_header_only(
                        self.checker,
                        self.input.text,
                        declaration,
                        holder,
                    )
                {
                    return Some(false);
                }
                Some(true)
            }
        }
    }

    /// The variable declaration that binds `declaration`, climbing out of a pattern.
    fn declaration_holder(mut declaration: P<Node>) -> Option<P<Node>> {
        while declaration.kind() == Kind::BindingElement {
            declaration = declaration.parent()?.parent()?;
        }
        Some(declaration)
    }

    /// Determine one actual reader's representation and retain its checked body
    /// guard domain when different occurrences disagree.
    fn capture_read_type(
        &mut self,
        function: P<Node>,
        symbol: P<Symbol>,
        node: P<Node>,
        declared_ty: ValueType,
        reads: &mut HashMap<P<Node>, (P<Type>, Option<PrintableType>)>,
        assigned: &HashSet<P<Node>>,
    ) -> Option<ValueType> {
        let declaration = symbol.value_declaration()?;
        Some({
            let read = self.checker.type_at(node);
            let state = reads.entry(declaration).or_insert((read, None));
            if state.0 != read || state.1.is_some() {
                state.1 = Some(self.body_guarded_projection(
                    function,
                    symbol,
                    node,
                    declared_ty,
                    state,
                    assigned,
                )?);
                declared_ty
            } else if literal_constant(self.checker, declaration) {
                declared_ty
            } else {
                let widened = self.checker.get_widened_type_exported(read);
                let read_ty = self.capture_type(declaration, widened)?;
                if declared_ty.null && !declared_ty.undefined {
                    declared_ty
                } else {
                    read_ty
                }
            }
        })
    }

    /// A direct immutable capture may carry the whole declared union only
    /// when the actual narrowing is established afresh in the receiving body.
    fn body_guarded_projection(
        &mut self,
        function: P<Node>,
        symbol: P<Symbol>,
        node: P<Node>,
        declared_ty: ValueType,
        state: &(P<Type>, Option<PrintableType>),
        assigned: &HashSet<P<Node>>,
    ) -> Option<PrintableType> {
        let declaration = symbol.value_declaration()?;
        let source_type = crate::check::element_types::symbol_type(self.checker, symbol);
        let (first, prior) = (state.0, state.1.as_ref());
        if first != source_type
            || assigned.contains(&declaration)
            || declared_ty.undefined
            || !(if declared_ty.null {
                declared_ty.ordinary_capture_payload()
            } else {
                matches!(declared_ty.payload, Some(crate::hir::PayloadKind::Mixed(_)))
            })
        {
            return None;
        }
        let projection = match prior {
            Some(projection) => projection.clone(),
            None => {
                let projection =
                    PrintableType::same_capture(self.checker, source_type, first, declared_ty)?;
                if !matches!(&projection, PrintableType::Union(_))
                    || !projection.scalar_domain(declared_ty.null)
                {
                    return None;
                }
                projection
            }
        };
        self.with_capture_flow(assigned, |checker, authority| {
            super::capture_projection::body_guarded_read(
                checker,
                function,
                symbol,
                node,
                source_type,
                &projection,
                authority,
            )
        })?;
        Some(projection)
    }

    /// A nullable direct reader can carry its exact full or reduced source
    /// domain when the checked source entry proof agrees. Otherwise retain
    /// the existing equal-read projection and nonnullable initializer policy.
    fn capture_entry_printable(
        &mut self,
        function: P<Node>,
        node: P<Node>,
        (source_type, read): (P<Type>, Option<P<Type>>),
        ty: ValueType,
        direct: bool,
        assigned: &HashSet<P<Node>>,
    ) -> Option<PrintableType> {
        if direct
            && ty.nullable()
            && let Some(entry) = self.direct_entry_reader_projection(function, node, ty, assigned)
        {
            return Some(entry);
        }
        let enum_entry = if direct
            && !ty.nullable()
            && source_type.flags().intersects(TypeFlags::EnumLiteral)
            && read.is_some_and(|read| {
                read.flags().intersects(TypeFlags::EnumLiteral)
                    && self.checker.is_type_identical_to(source_type, read)
            }) {
            PrintableType::checked_root_enum(
                self.checker,
                self.input.text,
                source_type,
                ty,
                |node| self.input.source_set().contains(&node),
            )
        } else {
            None
        };
        read.and_then(|read| PrintableType::same_capture(self.checker, source_type, read, ty))
            .or(enum_entry)
            .or_else(|| {
                (direct && !ty.nullable())
                    .then(|| self.direct_entry_reader_projection(function, node, ty, assigned))
                    .flatten()
            })
    }

    fn direct_entry_reader_projection(
        &mut self,
        function: P<Node>,
        node: P<Node>,
        ty: ValueType,
        assigned: &HashSet<P<Node>>,
    ) -> Option<PrintableType> {
        let source = self.input.text;
        self.with_capture_flow(assigned, |checker, authority| {
            super::capture_projection::direct_entry_reader(
                checker, source, function, node, ty, authority,
            )
        })
    }

    fn with_capture_flow<T>(
        &mut self,
        assigned: &HashSet<P<Node>>,
        f: impl FnOnce(&mut Checker, &super::capture_projection::FlowAuthority<'_>) -> Option<T>,
    ) -> Option<T> {
        let code = &self.code;
        let library = &self.host.library;
        let array_targets = self.host.core.array_targets;
        let inert =
            |checker: &mut Checker, node| code.runs_none(checker, node, array_targets, library);
        f(
            self.checker,
            &super::capture_projection::FlowAuthority {
                assigned,
                inert: &inert,
            },
        )
    }

    /// A held capture takes its actual value at allocation. Keep the
    /// existing delayed and inferred-field readiness boundary together.
    fn require_held_capture_ready(
        &mut self,
        declaration: P<Node>,
        function: P<Node>,
        node: P<Node>,
        deferred: bool,
        assigned: &HashSet<P<Node>>,
    ) -> Option<()> {
        if deferred
            && (assigned.contains(&declaration)
                || (!owns_delayed_capture(self.checker, declaration, function)
                    && self.delayed_scalar(function, node, declaration).is_none()))
        {
            self.metadata_error.get_or_insert_with(|| {
                crate::files::at_node(
                    typeudon_hir::Unsupported::reject(
                        "a captured binding is not initialized when its function is created",
                    ),
                    declaration,
                )
            });
            return None;
        }
        if declaration.type_node().is_none()
            && tsrs_ast::is_var_const(declaration)
            && let Some(initializer) = declaration.initializer()
            && self.unstable_field(initializer, assigned)
        {
            self.metadata_error.get_or_insert_with(|| { crate::files::at_node(typeudon_hir::Unsupported::reject("a function capture from a field needs a stable receiver and a written scalar type"), declaration) });
            return None;
        }
        Some(())
    }

    /// Every additional actual reader of one capture must agree with the
    /// source projection that requires a complete read receipt.
    fn retain_capture_projection(
        &mut self,
        known: &mut ClosureCapture,
        source: Option<CaptureSourceProjection>,
        cell: bool,
        (function, node, ty): (P<Node>, P<Node>, ValueType),
        assigned: &HashSet<P<Node>>,
    ) {
        let disagrees = (cell && source.is_none())
            || (matches!(known.printable, Some(PrintableType::FixedTuple { .. }))
                && !matches!(source, Some(CaptureSourceProjection::FixedTuple)))
            || (matches!(known.printable, Some(PrintableType::DirectEntry(_)))
                && self.direct_entry_reader_projection(function, node, ty, assigned)
                    != known.printable);
        if disagrees {
            known.printable = None;
        }
    }

    /// Direct parameters and cell initializers transport the declared value.
    /// A narrowed read or physical carrier alone cannot establish the source
    /// array target or record field layout.
    fn capture_source_projection(
        &mut self,
        declaration: P<Node>,
        read: P<Node>,
        source_type: P<Type>,
        ty: ValueType,
        cell: bool,
        held: bool,
    ) -> Option<CaptureSourceProjection> {
        let brand = super::super::types::registered_brand(
            source_type,
            self.host.core.udon_int,
            &self.project.records,
        );
        let read_type = self.checker.type_at(read);
        // Distinct checker allocations of the same enum-member literal type
        // carry the same member symbol and value; compare their checked type
        // identity instead of their temporary type-object address.
        let read_is_source = read_type == source_type
            || source_type.flags().intersects(TypeFlags::EnumLiteral)
                && read_type.flags().intersects(TypeFlags::EnumLiteral)
                && self.checker.is_type_identical_to(read_type, source_type);
        if (brand.is_some() || !cell && held)
            && matches!(ty.payload, Some(crate::hir::PayloadKind::Scalar(_)))
            && declaration.type_node().is_none_or(|annotation| {
                let written = self.checker.get_type_from_type_node_exported(annotation);
                written == source_type
                    || declaration.kind() == Kind::Parameter
                        && declaration.question_token().is_some()
                        && nullability::states_undefined(source_type)
                        && self.checker.get_non_nullable_type(source_type) == written
            })
            && read_is_source
        {
            return Some(CaptureSourceProjection::DeclaredScalar(brand));
        }
        if ty.nullable() {
            return None;
        }
        let candidate = if !cell
            && super::super::arrays::is_fixed_tuple(source_type)
            && declaration.type_node().is_none_or(|annotation| {
                self.checker.get_type_from_type_node_exported(annotation) == source_type
            }) {
            CaptureSourceProjection::FixedTuple
        } else if cell
            && declaration.kind() == Kind::VariableDeclaration
            && declaration.type_node().is_none()
            && declaration
                .initializer()
                .is_some_and(|init| init.kind() == Kind::ObjectLiteralExpression)
        {
            CaptureSourceProjection::InferredCellRecord
        } else if matches!(ty.payload, Some(crate::hir::PayloadKind::View(_)))
            && self.project.records.view_type(source_type) == Some(ty)
            && declaration.type_node().is_none_or(|annotation| {
                self.checker.get_type_from_type_node_exported(annotation) == source_type
            })
        {
            CaptureSourceProjection::RootInterface
        } else {
            // The ordinary-array source receipt was issued for direct entries
            // and actual cells. Leave independent held-array entry proof to
            // its existing owner; the root-interface proof above is itself
            // complete for either entry because its actual declaration stays.
            if held && !cell {
                return None;
            }
            let targets = self.host.core.array_targets;
            if !declaration.type_node().is_none_or(|annotation| {
                self.checker.get_type_from_type_node_exported(annotation) == source_type
            }) {
                return None;
            }
            match ty.payload {
                Some(crate::hir::PayloadKind::Array(_))
                    if targets.reference_readonly(source_type).is_some() => {}
                Some(crate::hir::PayloadKind::Object(_)) => {}
                _ => return None,
            }
            CaptureSourceProjection::RegisteredStorage
        };
        read_is_source.then_some(candidate)
    }

    fn print_capture_source(
        &mut self,
        projection: CaptureSourceProjection,
        declaration: P<Node>,
        source_type: P<Type>,
        ty: ValueType,
        assigned: &HashSet<P<Node>>,
    ) -> Option<PrintableType> {
        if let CaptureSourceProjection::DeclaredScalar(brand) = projection {
            return PrintableType::checked(self.checker, source_type)
                .filter(|projection| projection.compatible_with(ty))
                .or_else(|| {
                    let annotation =
                        super::super::lexical_type_homes::initialized_scalar_annotation(
                            self.checker,
                            declaration,
                            source_type,
                            assigned,
                            |node| self.input.source_set().contains(&node),
                        )?;
                    PrintableType::checked_root_scalar(
                        self.checker,
                        self.input.text,
                        annotation,
                        source_type,
                        brand?,
                        ty,
                        |node| self.input.source_set().contains(&node),
                    )
                })
                .or_else(|| {
                    PrintableType::checked_root_enum(
                        self.checker,
                        self.input.text,
                        source_type,
                        ty,
                        |node| self.input.source_set().contains(&node),
                    )
                });
        }
        if matches!(projection, CaptureSourceProjection::FixedTuple) {
            return PrintableType::checked_fixed_tuple(self.checker, source_type, ty);
        }
        // A view is shared by multiple shapes. Preserve the existing
        // inferred-cell record projection when its checked type agrees.
        if matches!(projection, CaptureSourceProjection::InferredCellRecord)
            && let Some(projection) =
                PrintableType::checked(self.checker, source_type).filter(|projection| {
                    matches!(projection, PrintableType::Record(_))
                        && (projection.compatible_with(ty)
                            || self.project.records.view_type(source_type) == Some(ty))
                })
        {
            return Some(projection);
        }
        if matches!(projection, CaptureSourceProjection::RootInterface) {
            return PrintableType::checked_root_interface(
                self.checker,
                self.input.text,
                source_type,
                &self.project.records,
                ty,
                |declaration| self.input.source_set().contains(&declaration),
            );
        }
        if matches!(projection, CaptureSourceProjection::RegisteredStorage)
            && let Some(root) = PrintableType::checked_root_class(
                self.checker,
                self.input.text,
                source_type,
                ty,
                &self.project.source_shapes,
            )
        {
            return Some(root);
        }
        PrintableType::checked_with_arrays(self.checker, source_type, self.host.core.array_targets)?
            .authenticate_storage(
                self.checker,
                source_type,
                &self.project.records,
                self.host.core.udon_int,
                ty,
            )
    }

    /// The type a captured variable declared at `declaration` is held as, as a local of its
    /// type is — or, for a proven `ArrayLike<number>` parameter, as the class its callers
    /// pass, which its type does not name.
    fn capture_type(&mut self, declaration: P<Node>, ty: P<Type>) -> Option<ValueType> {
        // A resolving function of a Promise executor is held as the cell it settles.
        if resolver_parameter(self.checker, declaration, self.host.core.promise_symbol).is_some() {
            return Some(ValueType::builtin(crate::hir::BuiltinKind::Promise));
        }
        if let Some(proven) = self.project.records.array_like_declaration(declaration) {
            return Some(proven);
        }
        stored_type(
            self.checker,
            ty,
            Position::Local,
            self.host.core.udon_int,
            self.host.core.array_targets,
            &self.project.source_shapes,
            &self.project.records,
        )
        .ok()
    }
}

#[derive(Clone, Copy)]
enum CaptureSourceProjection {
    DeclaredScalar(Option<ScalarKind>),
    InferredCellRecord,
    FixedTuple,
    RegisteredStorage,
    RootInterface,
}

/// The element of the private array that holds a delayed capture.
pub fn deferred_element(ty: crate::hir::ValueType) -> Option<crate::hir::ArrayElementKind> {
    use crate::hir::{ArrayElementKind, PayloadKind};
    if ty.nullable() {
        return None;
    }
    match ty.payload {
        Some(PayloadKind::Object(shape)) => Some(ArrayElementKind::Object(shape)),
        Some(PayloadKind::View(view)) => Some(ArrayElementKind::View(view)),
        _ => (ty == ValueType::plain(ScalarKind::Number))
            .then_some(ArrayElementKind::Scalar(ScalarKind::Number)),
    }
}
