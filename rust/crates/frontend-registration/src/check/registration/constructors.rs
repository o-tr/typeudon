use super::*;
use crate::check::source::authored_class_identifier;
use crate::files::GlobalPosition as _;
use crate::hir::{FunctionId, ThenableDispatch, ViewMember, ViewTarget};
use crate::wrappers;

struct SelectedThen {
    declaration: P<Node>,
    owner: ShapeId,
    at: SourceOffset,
    resolvers: usize,
}

struct ResolvingEntry {
    at: SourceOffset,
    calls: Vec<(SourceSpan, bool)>,
    held: ValueType,
    empty_fulfillment: bool,
}

/// Selected checked source-entry evidence; publication is a separate consumer.
pub(in crate::check) struct ThenablePlan {
    target: ThenableTarget,
    entries: Vec<ResolvingEntry>,
    retained_shapes: Vec<ShapeId>,
}

pub(in crate::check) enum PreparedThenable {
    Selected(ThenablePlan),
    Published(ThenableTarget),
}

impl Registration<'_> {
    /// Resolve the actual default-library constructor and each reference to its executor's
    /// resolving parameters. Their spelling and the spelling of any shadowing local are irrelevant.
    fn register_promise_executor(&mut self, node: P<Node>) -> bool {
        let Some(callee) = node.expression() else {
            return false;
        };
        if self.host.core.promise_symbol.is_none()
            || self.checker.symbol_at(callee) != self.host.core.promise_symbol
            || !self
                .checker
                .get_resolved_signature_exported(node)
                .declaration()
                .is_some_and(|signature| {
                    signature.kind() == Kind::ConstructSignature
                        && signature.parent().is_some_and(|owner| {
                            self.host.library.promise_declarations.contains(&owner)
                        })
                })
        {
            return false;
        }
        let Some(start) = node.global_pos() else {
            return false;
        };
        let offset = SourceOffset(tsrs_scanner::skip_trivia(self.input.text, start));
        let Some(site) = crate::site::Site::of_tsrs_node(self.input.text, node) else {
            return false;
        };
        let calls = self.promise_executor_calls(node);
        if calls.is_some() {
            if let Some(end) = node.global_end() {
                self.checked.erased.spilled_operands.insert(
                    SourceSpan {
                        start: offset.0,
                        end,
                    },
                    ValueType::builtin(crate::hir::BuiltinKind::Promise),
                );
            }
            // The ordered-expression normalization may need to retain earlier operands before
            // running this executor, including where it is not the first argument.
            operand_types::record_operands(
                self.checker,
                node,
                self.host.core.udon_int,
                self.host.core.array_targets,
                &self.project.source_shapes,
                &self.project.records,
                self.input.text,
                self.checked,
            );
        }
        self.checked
            .host_calls
            .promise_executors
            .insert(site, calls);
        true
    }

    /// `new Date().getTime()`, `new Date().valueOf()` and `+new Date()` of the library's `Date` are
    /// the time `Date.now()` returns; the fact is keyed by where the expression starts, which is
    /// where the normalization gives the `now` property it writes in their place (the lowering reads those from the normalization's own record).
    fn register_new_date_now(&mut self, node: P<Node>) {
        let new = node.as_new_expression();
        if new.type_arguments().is_some()
            || new
                .arguments()
                .is_some_and(|arguments| !arguments.nodes().is_empty())
            || self.host.core.date_symbol.is_none()
        {
            return;
        }
        let Some(callee) = node.expression() else {
            return;
        };
        if callee.kind() != Kind::Identifier
            || self.checker.symbol_at(callee) != self.host.core.date_symbol
        {
            return;
        }
        let Some(parent) = node.parent() else {
            return;
        };
        let source = self.input.text;
        let whole = match parent.kind() {
            Kind::PropertyAccessExpression
                if parent.expression() == Some(node)
                    && super::super::called_body::declared_symbol(self.checker, parent)
                        .is_some_and(|symbol| {
                            self.host.library.declares_date_value(symbol.declarations())
                        })
                    && parent.parent().is_some_and(|call| {
                        call.kind() == Kind::CallExpression
                            && call.expression() == Some(parent)
                            && call.as_call_expression().type_arguments().is_none()
                            && call.as_call_expression().arguments().nodes().is_empty()
                    }) =>
            {
                parent.parent().map(|call| (call, false))
            }
            Kind::PrefixUnaryExpression
                if parent.as_prefix_unary_expression().operator() == Kind::PlusToken =>
            {
                Some((parent, true))
            }
            _ => None,
        };
        let Some((whole, plus)) = whole else {
            return;
        };
        if plus {
            if let Some(site) = crate::site::Site::of_tsrs_unary(source, whole) {
                self.checked.host_calls.date_now_plus.insert(site);
            }
        } else if let Some(site) = crate::site::Site::of_tsrs_call(source, whole) {
            self.checked.host_calls.date_now_time_calls.insert(site);
        }
    }

    fn promise_executor_calls(&mut self, node: P<Node>) -> Option<Vec<ResolverCall>> {
        let arguments = node.as_new_expression().arguments()?;
        let [executor] = arguments.nodes() else {
            return None;
        };
        let mut executor = *executor;
        executor = wrappers::skip_outer_expressions(executor, wrappers::PARENTHESES);
        let ordinary = executor.kind() == Kind::FunctionExpression;
        if !matches!(
            executor.kind(),
            Kind::ArrowFunction | Kind::FunctionExpression
        ) || executor.modifier_flags().contains(ModifierFlags::Async)
            || ordinary && executor.name().is_some()
        {
            return None;
        }
        let mut parameters = Vec::new();
        for (index, parameter) in executor.parameters().iter().enumerate() {
            let name = parameter.name()?;
            if index >= 2 || name.kind() != Kind::Identifier {
                return None;
            }
            parameters.push((self.checker.symbol_at(name)?, name, index == 1));
        }
        let mut nodes = Vec::new();
        collect_nodes(executor, &mut nodes);
        let mut calls = Vec::new();
        for reference in nodes {
            // An ordinary function has its own this/arguments/new.target, unlike an
            // arrow. Inlining it is sound only when it does not read those bindings.
            if ordinary
                && (matches!(
                    reference.kind(),
                    Kind::ThisKeyword | Kind::SuperKeyword | Kind::MetaProperty
                ) || reference.kind() == Kind::Identifier && reference.text() == "arguments")
            {
                return None;
            }
            // A class member that names a resolver would need it as a value of the class.
            if matches!(
                reference.kind(),
                Kind::ClassExpression
                    | Kind::ClassDeclaration
                    | Kind::MethodDeclaration
                    | Kind::GetAccessor
                    | Kind::SetAccessor
                    | Kind::Constructor
            ) {
                return None;
            }
            if reference.kind() != Kind::Identifier {
                continue;
            }
            let Some(symbol) = use_symbol(self.checker, reference) else {
                continue;
            };
            let Some((_, declaration, rejected)) = parameters
                .iter()
                .find(|(candidate, _, _)| *candidate == symbol)
            else {
                continue;
            };
            if reference == *declaration || reference.parent()?.kind() == Kind::VoidExpression {
                continue;
            }
            // A value use is admitted where the registration of function values gave it an
            // object.
            if super::closure_views::reads_as_value(reference) {
                let (_, held) = crate::check::value_methods::function_span(
                    self.checker,
                    self.input.text,
                    reference,
                )?;
                if self
                    .checked
                    .function_tags
                    .closure_functions
                    .contains_key(&crate::site::InstanceSpan::authored(held.start, held.end))
                {
                    if !rejected {
                        // A resolving function passed around adopts nothing it is given.
                        let constructed = self.checker.type_at(node);
                        for element in self.promise_elements(constructed) {
                            self.refuse_skipped_then(element);
                        }
                        self.record_resolved_type(node, reference);
                    }
                    continue;
                }
                return None;
            }
            let call = direct_resolver_call(reference)?;
            let later = crate::check::value_flow::enclosing_function(call) != Some(executor);
            // Why a call in a closure adopts nothing: it may run after the executor has handed
            // out its Promise, which an adoption replaces.
            if !rejected
                && let [argument] = call.arguments()
                && let ty = self.checker.type_at(*argument)
                && self.may_have_then(ty)
                && (later || !self.register_adoption(node, call, *argument, ty))
            {
                self.metadata_error.get_or_insert_with(|| {
                    typeudon_hir::Unsupported::reject(
                        "Promise executor resolve is supported only for a value that cannot be a thenable: a primitive or an object type with no `then`",
                    )
                });
            }
            if !rejected {
                self.record_resolved_type(node, call);
            }
            calls.push(ResolverCall {
                offset: crate::site::InstancePosition::of_checker(tsrs_scanner::skip_trivia(
                    self.input.text,
                    call.global_pos()?,
                )),
                rejected: *rejected,
                later,
            });
        }
        Some(calls)
    }

    /// Records the value type of the Promise of `node` for `site`, a resolving call or a read of
    /// its resolving function as a value.
    /// Why not the argument's type: the cell's readers read the constructed Promise's value
    /// type, whose representation may differ (a union holds its values tagged).
    fn record_resolved_type(&mut self, node: P<Node>, site: P<Node>) {
        let constructed = self.checker.type_at(node);
        if let Some(value) = self.settled_cell_type(constructed)
            && let Some(start) = site.global_pos()
        {
            let offset = crate::site::InstancePosition::authored(tsrs_scanner::skip_trivia(
                self.input.text,
                start,
            ));
            self.checked
                .host_calls
                .executor_resolves
                .insert(offset, value);
        }
    }

    /// Records what the resolving call `call` of the executor of `node` adopts, when its argument
    /// is a Promise that settles with the constructed Promise's value type, or a thenable whose
    /// selected method can receive the adoption job.
    fn register_adoption(
        &mut self,
        node: P<Node>,
        call: P<Node>,
        object: P<Node>,
        argument: P<Type>,
    ) -> bool {
        let promise = ValueType::builtin(crate::hir::BuiltinKind::Promise);
        let adoption = if self.project.records.builtin_type(self.checker, argument) == Some(promise)
        {
            let constructed = self.checker.type_at(node);
            let settled = self.settled_cell_type(argument);
            // The reader of the constructed Promise reads the adopted value as its own.
            settled
                .filter(|_| self.settled_cell_type(constructed) == settled)
                .map(Adoption::Promise)
        } else {
            self.thenable_method(argument, object, node)
                .map(Adoption::Thenable)
        };
        let (Some(adoption), Some(start)) = (adoption, call.global_pos()) else {
            return false;
        };
        let offset = crate::site::InstancePosition::authored(tsrs_scanner::skip_trivia(
            self.input.text,
            start,
        ));
        self.checked
            .host_calls
            .executor_adoptions
            .insert(offset, adoption);
        true
    }

    /// One selected synchronous method on a completed or otherwise proved receiver.
    pub(super) fn thenable_method(
        &mut self,
        ty: P<Type>,
        object: P<Node>,
        destination: P<Node>,
    ) -> Option<ThenableTarget> {
        let plan = self.thenable_plan(ty, object, destination)?;
        Some(self.publish_thenable_plan(&plan))
    }

    /// Select the actual receiver and original method entry before rewriting
    /// any callable-use metadata. Both nominal and complete view routes use
    /// the same checked plan and publish only after the whole plan succeeds.
    pub(super) fn thenable_plan(
        &mut self,
        ty: P<Type>,
        object: P<Node>,
        destination: P<Node>,
    ) -> Option<ThenablePlan> {
        self.thenable_method_with(
            ty,
            Some(object),
            |this, class, _| this.thenable_receiver(class, object),
            |this| this.settled_cell_type_at(destination),
        )
        .or_else(|| self.thenable_view_methods(ty, object, destination))
    }

    pub(super) fn publish_thenable_plan(&mut self, plan: &ThenablePlan) -> ThenableTarget {
        for entry in &plan.entries {
            self.record_thenable_resolver_entry(entry);
        }
        self.checked
            .object_facts
            .retained_object_shapes
            .extend(plan.retained_shapes.iter().copied());
        plan.target
    }

    /// A complete, still observed array component reaches this implicit read.
    /// Its present values must select one nominal implementation. The generated
    /// walk binds that same nonoptional carrier, so the ordinary implicit-read
    /// presence proof must also establish that no visit lacks an element.
    pub(super) fn thenable_array_element(
        &mut self,
        iterable: P<Node>,
        iterable_type: P<Type>,
        awaited: P<Type>,
        shape: ShapeId,
    ) -> Option<ThenableTarget> {
        let item = arrays::array_item_type(self.checker, iterable_type)?;
        let value = self.cell_value_type(awaited)?;
        if !value.is_primitive() || value.undefined {
            return None;
        }
        let plan = self.thenable_method_with(
            item,
            None,
            |this, class, selected| {
                if selected != shape {
                    return None;
                }
                let (_, elements) = this.held_records.connected_array_elements(
                    this.checker,
                    &this.input.source_nodes,
                    iterable,
                    None,
                )?;
                (!elements.is_empty()
                    && elements.iter().all(|(_, origin)| {
                        *origin == crate::check::value_flow::Object::Instance(class)
                    }))
                .then_some(true)
            },
            |_| Some(value),
        )?;
        let target = self.publish_thenable_plan(&plan);
        (matches!(target.dispatch, ThenableDispatch::Object { shape: actual, .. } if actual == shape)
            && target.resolvers != 0).then_some(target)
    }

    /// Select the actual same nominal method for every entrance. The entrance
    /// owns the receiver census and the cell representation, not the method.
    fn thenable_method_with(
        &mut self,
        ty: P<Type>,
        view_source: Option<P<Node>>,
        receiver: impl FnOnce(&mut Self, P<Node>, ShapeId) -> Option<bool>,
        held: impl FnOnce(&mut Self) -> Option<ValueType>,
    ) -> Option<ThenablePlan> {
        let [ty] = nullability::beside_undefined(ty)[..] else {
            return None;
        };
        if !ty.flags().contains(TypeFlags::Object) {
            return None;
        }
        let nominal = self
            .project
            .source_shapes
            .iter()
            .find(|(_, expected, _)| *expected == ty);
        // A declared base class may be represented by its class view. Resolve
        // the same completed receiver and actual implementation as any view,
        // rather than naming the declaration's method merely by nominal type.
        let through_view = nominal.is_none()
            || self
                .project
                .records
                .view_types
                .get(&ty)
                .is_some_and(|view| self.checked.view_facts.class_views.contains_key(view));
        let (class, actual, shape) = if through_view {
            let view = self.project.records.view_types.get(&ty)?;
            let layouts = self.checked.view_facts.views.get(view)?;
            let class = self.calls.completed_instance(
                self.checker,
                &self.input.source_nodes,
                view_source?,
            )?;
            *self
                .project
                .source_shapes
                .iter()
                .find(|(candidate, _, shape)| {
                    *candidate == class && layouts.implementations.contains_key(shape)
                })?
        } else {
            *nominal?
        };
        let SelectedThen {
            declaration,
            owner,
            at,
            resolvers,
        } = self.selected_then(class, actual, shape)?;
        let extends = &self.checked.object_facts;
        let has_descendants = extends.class_extends.values().any(|base| *base == shape)
            || extends.static_extends.values().any(|base| *base == shape);
        // A declared base is not an exact receiver merely because it names a
        // method. Reuse the completed-instance census for its actual entrance.
        let exact_receiver = through_view
            || (has_descendants
                && resolvers != 0
                && self.calls.completed_instance(
                    self.checker,
                    &self.input.source_nodes,
                    view_source?,
                ) == Some(class));
        if has_descendants && (!exact_receiver || resolvers == 0) {
            return None;
        }
        if exact_receiver
            && self.calls.held_members(
                self.checker,
                &self.input.source_nodes,
                view_source?,
                declaration,
            )? != [declaration]
        {
            return None;
        }
        let mut entries = Vec::new();
        let empty_fulfillment = if resolvers != 0 {
            // Inherited copies share the selected declaration's checked call sites.
            // The HIR entry census authenticates this source body before inheritance
            // makes its copies, so an ordinary entrance to any copy still refuses.
            if !declaration.type_parameters().is_empty() {
                return None;
            }
            let present = receiver(self, class, shape)?;
            let held = held(self)?;
            let entry = self.thenable_resolver_entry(ty, held, declaration, at, present)?;
            let empty = entry.empty_fulfillment;
            entries.push(entry);
            empty
        } else {
            false
        };
        // The adopting function names `then`, so the class has a layout even when nothing
        // constructs it: the value may still be an absent element.
        Some(ThenablePlan {
            target: ThenableTarget {
                through_view,
                resolvers,
                dispatch: ThenableDispatch::Object {
                    shape,
                    method: FunctionId(crate::check::shape_member(owner, at.0)),
                },
                empty_fulfillment,
            },
            entries,
            retained_shapes: vec![shape],
        })
    }

    /// The same checked synchronous nominal method contract for each entrance.
    fn selected_then(
        &mut self,
        class: P<Node>,
        actual: P<Type>,
        shape: ShapeId,
    ) -> Option<SelectedThen> {
        let symbol = self.checker.get_property_of_type_exported(actual, "then")?;
        let [declaration] = symbol.declarations() else {
            return None;
        };
        let declaration = *declaration;
        if declaration.kind() != Kind::MethodDeclaration
            || !class.type_parameters().is_empty()
            || !declaration.parent()?.type_parameters().is_empty()
            || declaration.modifier_flags().contains(ModifierFlags::Static)
            || tsrs_ast::get_function_flags(Some(declaration)) != tsrs_ast::FunctionFlags::Normal
            || !function_tags::plain_parameters(declaration, 2, false, false)
        {
            return None;
        }
        // The ordinary selected member authority names an inherited method in the copy of
        // its declaring owner, while the call keeps the actual receiver shape.
        let owner = self.project.member_shape(class, shape, declaration)?;
        let mut nodes = Vec::new();
        collect_nodes(declaration, &mut nodes);
        if nodes.iter().any(|node| {
            node.kind() == Kind::Identifier
                && use_symbol(self.checker, *node)
                    .is_some_and(|symbol| self.checker.is_arguments_symbol(symbol))
        }) {
            return None;
        }
        let name = declaration.name()?;
        let start = tsrs_scanner::skip_trivia(self.input.text, name.global_pos()?);
        let resolvers = declaration.parameters().len();
        Some(SelectedThen {
            declaration,
            owner,
            at: SourceOffset(start),
            resolvers,
        })
    }

    /// A class-view method dispatches over the complete actual receiver domain.
    /// Every implementation names the checked original method; copies of one
    /// resolving declaration share its source entry proof. Mixed callable
    /// entrances still require a different carrier.
    fn thenable_view_methods(
        &mut self,
        ty: P<Type>,
        object: P<Node>,
        destination: P<Node>,
    ) -> Option<ThenablePlan> {
        let [ty] = nullability::beside_undefined(ty)[..] else {
            return None;
        };
        let view = *self.project.records.view_types.get(&ty)?;
        let property = self.checker.get_property_of_type_exported(ty, "then")?;
        let class_view = self.checked.view_facts.class_views.get(&view)?;
        let member = class_view
            .members
            .iter()
            .find(|member| member.name == property.name() && !member.optional)?
            .id;
        let layout = self.checked.view_facts.views.get(&view)?;
        let ViewMember::Method {
            parameters,
            rest: false,
            function_value: false,
            present: None,
            ..
        } = layout.members.get(&member)?
        else {
            return None;
        };
        let resolvers = parameters.len();
        if !(1..=2).contains(&resolvers) {
            return None;
        }
        let classes =
            self.calls
                .completed_instances(self.checker, &self.input.source_nodes, object)?;
        if classes.len() < 2 {
            return None;
        }
        let targets = layout
            .implementations
            .iter()
            .map(|(&shape, members)| {
                let ViewTarget::Method(method) = members.get(&member)? else {
                    return None;
                };
                Some((shape, *method))
            })
            .collect::<Option<HashMap<_, _>>>()?;
        let held = self.settled_cell_type_at(destination)?;
        let mut entries = Vec::new();
        let mut declarations = HashSet::default();
        let mut selected_shapes = HashSet::default();
        let mut empty = None;
        // Use the checked class table's order, not a hash traversal.
        for &(class, actual, shape) in &self.project.source_shapes {
            if !classes.contains(&class) {
                continue;
            }
            let method = *targets.get(&shape)?;
            let selected = self.selected_then(class, actual, shape)?;
            if selected.resolvers != resolvers
                || !selected.declaration.type_parameters().is_empty()
                || method != FunctionId(crate::check::shape_member(selected.owner, selected.at.0))
                || !selected_shapes.insert(shape)
            {
                return None;
            }
            if !declarations.insert(selected.declaration) {
                continue;
            }
            let entry =
                self.thenable_resolver_entry(ty, held, selected.declaration, selected.at, true)?;
            if *empty.get_or_insert(entry.empty_fulfillment) != entry.empty_fulfillment {
                return None;
            }
            entries.push(entry);
        }
        if selected_shapes.len() != classes.len() {
            return None;
        }
        let actual_members = self.calls.held_members(
            self.checker,
            &self.input.source_nodes,
            object,
            *declarations.iter().next()?,
        )?;
        if actual_members.into_iter().collect::<HashSet<_>>() != declarations {
            return None;
        }
        let empty_fulfillment = empty?;
        let helper = self
            .checked
            .view_facts
            .selected_method(view, member, &selected_shapes)?;
        Some(ThenablePlan {
            target: ThenableTarget {
                through_view: false,
                dispatch: ThenableDispatch::View { view, helper },
                resolvers,
                empty_fulfillment,
            },
            entries,
            retained_shapes: selected_shapes.into_iter().collect(),
        })
    }

    /// Whether the selected actual receiver is present. The common held-object
    /// graph proves every present origin but does not prove presence itself:
    /// a missing element must still be carried by the destination cell.
    fn thenable_receiver(&mut self, class: P<Node>, object: P<Node>) -> Option<bool> {
        let constructions = self.constructions.get_or_init(|| {
            crate::check::constructions::Constructions::collect(
                self.checker,
                &self.input.source_nodes,
            )
        });
        let sites = constructions.sites(class);
        let mut origin = wrappers::skip_outer_expressions(object, wrappers::PARENTHESES);
        let mut seen = HashSet::default();
        loop {
            if sites.contains(&origin) {
                return Some(true);
            }
            if !seen.insert(origin) {
                return None;
            }
            let Some((_, init)) = crate::check::held_literal::constant_at(self.checker, origin)
            else {
                break;
            };
            origin = wrappers::skip_outer_expressions(init, wrappers::PARENTHESES);
        }
        let origins = self
            .held_records
            .of(self.checker, &self.input.source_nodes, object)?;
        origins
            .iter()
            .all(|origin| *origin == crate::check::value_flow::Object::Instance(class))
            .then_some(false)
    }

    /// Direct resolving parameters can hold the cell itself, just like those of a
    /// synchronous executor. A value use needs an allocated callable identity. The
    /// lifting pass checks that no ordinary invocation can enter this body.
    fn thenable_resolver_entry(
        &mut self,
        source: P<Type>,
        held: ValueType,
        method: P<Node>,
        at: SourceOffset,
        present: bool,
    ) -> Option<ResolvingEntry> {
        let promised = self.checker.get_promised_type_of_promise(source)?;
        let value = self.cell_value_type(promised)?;
        // TypeScript infers Promise<unknown> from a parameterless resolving
        // callback. Its actual calls must settle with undefined; use the
        // cell's existing unknown-value representation, not the source type.
        if !present
            && (value.null
                || !typeudon_hir::flow::ordinary_entry_carrier(value)
                || matches!(value.payload, Some(PayloadKind::Mixed(_))))
        {
            return None;
        }
        let expected = ValueType {
            undefined: value.undefined || !present,
            ..value
        };
        let empty_value = expected == ValueType::UNDEFINED && held == ValueType::UNKNOWN;
        if !value.is_primitive() || held != expected && !empty_value {
            return None;
        }
        let mut calls = Vec::new();
        for (index, parameter) in method.parameters().iter().enumerate() {
            let name = parameter.name()?;
            let ty = self.checker.type_at(name);
            let (signature, rest) = function_type_signature(
                self.checker,
                ty,
                self.host.core.udon_int,
                self.host.core.array_targets,
                &self.project.source_shapes,
                &self.project.records,
            )
            .ok()?;
            let rejected = index == 1;
            Self::check_resolver_signature(&signature, rejected)?;
            // A resolver with no formal value parameter settles with undefined.
            // Its cell must be read in that same representation.
            let accepted = signature
                .parameters
                .first()
                .map_or(ValueType::UNDEFINED, |parameter| parameter.ty);
            if rest
                || signature.never
                || !rejected
                    && (accepted != value || empty_value && !signature.parameters.is_empty())
            {
                return None;
            }
            let uses = self
                .local_uses
                .parameter_uses(self.checker, *parameter)
                .unwrap_or_default()
                .to_vec();
            for reference in uses {
                let call = direct_resolver_call(reference)?;
                if crate::check::value_flow::enclosing_function(call) != Some(method) {
                    return None;
                }
                if !rejected {
                    match call.arguments() {
                        [] if value.undefined => {}
                        [argument] if !signature.parameters.is_empty() => {
                            let actual = self.checker.type_at(*argument);
                            if self.may_skip_then(actual) {
                                return None;
                            }
                        }
                        _ => return None,
                    }
                }
                let (_, span) = crate::check::value_methods::function_span(
                    self.checker,
                    self.input.text,
                    call,
                )?;
                calls.push((span, rejected));
            }
        }
        let signature = self.checked.project_calls.method_signatures.get(&at)?;
        if signature.parameters.len() != method.parameters().len() {
            return None;
        }
        Some(ResolvingEntry {
            at,
            calls,
            held: if empty_value { held } else { value },
            empty_fulfillment: empty_value,
        })
    }

    fn record_thenable_resolver_entry(&mut self, entry: &ResolvingEntry) {
        let ResolvingEntry {
            at, calls, held, ..
        } = entry;
        self.checked
            .project_calls
            .unreferenced_methods
            .remove(&crate::hir::FunctionId(at.0));
        for &(span, rejected) in calls {
            let offset = crate::site::InstancePosition::of_checker(span.start);
            self.checked.function_tags.calls.remove(&span);
            self.checked
                .function_tags
                .closure_calls
                .remove(&crate::site::InstanceSpan::authored(span.start, span.end));
            let host = &mut self.checked.host_calls;
            host.thenable_resolver_calls.insert(
                offset,
                ResolverCall {
                    offset,
                    rejected,
                    later: true,
                },
            );
            if !rejected {
                host.executor_resolves.insert(offset, *held);
            }
        }
    }

    pub(super) fn register_new(&mut self, node: P<Node>) {
        if self.register_promise_executor(node) {
            return;
        }
        let contextual_array_length_signatures =
            &self.host.library.contextual_array_length_signatures;
        let native_types = &self.host.native.native_types;
        let native_constructors = &self.host.native.native_constructors;
        let host_symbols = &self.host.host.trusted;
        let records = &self.project.records;
        let source_shapes = &self.project.source_shapes;
        let udon_int = self.host.core.udon_int;
        let array_constructor_symbol = self.host.core.array_constructor_symbol;
        let array_targets = self.host.core.array_targets;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        if node.kind() == Kind::NewExpression {
            if node.as_new_expression().type_arguments().is_none()
                && allocations::resolves_array_constructor(
                    checker,
                    node,
                    array_constructor_symbol,
                    contextual_array_length_signatures,
                )
                && let Some(binding) = node.parent()
                && matches!(
                    binding.kind(),
                    Kind::VariableDeclaration | Kind::PropertyDeclaration
                )
                && binding.initializer() == Some(node)
                && binding.type_node().is_some()
                && let Some(name) = binding
                    .name()
                    .filter(|name| name.kind() == Kind::Identifier)
                && let Some(symbol) = checker.symbol_at(name)
                && symbol.declarations() == [binding]
                // Why a class property is admitted beside a local: both are a declaration whose
                // annotation is the contextual type, so the call allocates the annotated array.
                // A module variable stays out: it has no function around it to run the length check.
                && (binding.kind() == Kind::PropertyDeclaration || {
                    let mut ancestor = binding.parent();
                    let mut local = false;
                    while let Some(parent) = ancestor {
                        if matches!(
                            parent.kind(),
                            Kind::FunctionDeclaration | Kind::MethodDeclaration | Kind::Constructor
                        ) {
                            local = true;
                            break;
                        }
                        if matches!(parent.kind(), Kind::SourceFile | Kind::ClassDeclaration) {
                            break;
                        }
                        ancestor = parent.parent();
                    }
                    local
                })
                && let Some(context) =
                    checker.get_contextual_type_exported(node, ContextFlags::None)
            {
                let declared = super::super::element_types::symbol_type(checker, symbol);
                if declared == context
                    && let Ok(kind) = array_kind(
                        checker,
                        declared,
                        array_targets,
                        udon_int,
                        source_shapes,
                        records,
                    )
                    && let Some(site) = crate::site::Site::of_tsrs_expr(source, node)
                {
                    checked.arrays.array_constructors.insert(site, kind);
                }
            }
            if let Some(types) = node.as_new_expression().type_arguments() {
                self.register_array_length(node, types);
            } else if allocations::resolves_array_constructor(
                self.checker,
                node,
                self.host.core.array_constructor_symbol,
                &self.host.library.contextual_array_length_signatures,
            ) {
                self.register_filled_allocation(node);
            }
            self.register_new_date_now(node);
            let checker = &mut *self.checker;
            let checked = &mut *self.checked;
            let project_class = node
                .expression()
                .and_then(|callee| authored_class_identifier(checker, callee));
            if let Some((symbol, class)) = project_class
                && let Some((_, expected, shape)) =
                    source_shapes.iter().find(|(owner, expected, _)| {
                        *owner == class && checker.type_at(node) == *expected
                    })
                && checker.type_at(node) == *expected
                && {
                    let signature = checker.get_resolved_signature_exported(node);
                    if let Some(declaration) = signature.declaration() {
                        declaration == class
                            || (declaration.kind() == Kind::Constructor
                                && declaration.parent() == Some(class))
                    } else {
                        // tsrs synthesizes a declaration-less default signature for a base class.
                        // Authenticate it against this exact class's constructor type, not absence alone.
                        let class_node = class.as_class_declaration();
                        let constructor_type =
                            super::super::element_types::symbol_type(checker, symbol);
                        // A class that extends a project class has the default signature of
                        // its own construction: the class table carries the base.
                        (self
                            .project
                            .class_bases
                            .iter()
                            .any(|(owner, _)| *owner == class)
                            || crate::check::inheritance::extends_clause(class).is_none())
                            && !class_node
                                .members()
                                .nodes()
                                .iter()
                                .any(|member| member.kind() == Kind::Constructor)
                            && signature.parameters().is_empty()
                            && (checker
                                .get_signatures_of_type_exported(
                                    constructor_type,
                                    tsrs_checker::SignatureKind::Construct,
                                )
                                .contains(&signature)
                                || !class.type_parameters().is_empty())
                            && checker.get_return_type_of_signature_exported(signature) == *expected
                    }
                }
                && let Some(start) = node.global_pos()
            {
                checked.object_facts.object_new_shapes.insert(
                    InstancePosition::authored(tsrs_scanner::skip_trivia(source, start)),
                    *shape,
                );
                let parent = wrappers::outer(node, wrappers::PARENTHESES).parent();
                if parent.is_none_or(|parent| parent.kind() != Kind::ExpressionStatement) {
                    checked.object_facts.retained_object_shapes.insert(*shape);
                }
            }

            if let Some(callee) = node.expression()
                && callee.kind() == Kind::Identifier
                && let Some(mut symbol) = checker.symbol_at(callee)
            {
                if symbol.flags().contains(SymbolFlags::Alias) {
                    symbol = checker.get_aliased_symbol(symbol);
                }
                let signature = checker.get_resolved_signature_exported(node);
                if let Some(declaration) = signature.declaration()
                    && let Some((_, class, kind, capability)) = native_constructors
                        .iter()
                        .find(|(seed, _, _, _)| *seed == declaration)
                    && constructs(symbol.declarations(), *class, host_symbols)
                    && let Some(site) = crate::site::Site::of_tsrs_expr(source, node)
                {
                    let result_type = checker.type_at(node);
                    if native_kind(checker, result_type, native_types) == Some(*kind) {
                        checked
                            .host_calls
                            .native_constructors
                            .insert(site, *capability);
                    }
                }
            }

            if let Some((_, class)) = project_class
                && let Some(declaration) =
                    checker.get_resolved_signature_exported(node).declaration()
                && declaration.kind() == Kind::Constructor
                && declaration.parent() == Some(class)
                && let Some(site) = crate::site::Site::of_tsrs_node(source, node)
                && let Some(declaration_start) = declaration.global_pos()
            {
                let shape = source_shapes
                    .iter()
                    .find(|(owner, expected, _)| {
                        *owner == class && checker.type_at(node) == *expected
                    })
                    .map(|(_, _, shape)| *shape);
                let constructor = crate::site::checker_offset(tsrs_scanner::skip_trivia(
                    source,
                    declaration_start,
                ));
                let constructor = shape.map_or(constructor, |shape| {
                    crate::check::shape_member(shape, constructor)
                });
                checked
                    .project_calls
                    .constructor_calls
                    .insert(site, crate::hir::FunctionId(constructor));
            }

            // A class with no constructor of its own below a base that has one is built by the
            // constructor the normalization generates for it, which takes the base's parameters.
            if let Some((_, class)) = project_class
                && let Some((_, _, shape)) = source_shapes.iter().find(|(owner, expected, _)| {
                    *owner == class && checker.type_at(node) == *expected
                })
                && checked
                    .object_facts
                    .inherited_constructors
                    .contains_key(shape)
                && checker
                    .get_resolved_signature_exported(node)
                    .declaration()
                    .is_some_and(|declaration| declaration.kind() == Kind::Constructor)
                && let Some(site) = crate::site::Site::of_tsrs_node(source, node)
            {
                checked
                    .project_calls
                    .constructor_calls
                    .insert(site, crate::hir::FunctionId(shape.0));
            }
        }
    }
    /// `new Array<T>(n)` or `Array<T>(n)`, which ECMAScript evaluates alike: the array of `n` holes
    /// of the element kind its one type argument names.
    pub(super) fn register_array_length(&mut self, node: P<Node>, types: P<tsrs_ast::NodeList>) {
        let records = &self.project.records;
        let source_shapes = &self.project.source_shapes;
        let udon_int = self.host.core.udon_int;
        let array_targets = self.host.core.array_targets;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        if allocations::resolves_array_length_or_empty(checker, node, self.host)
            && let [argument] = types.nodes()
        {
            let result_type = checker.type_at(node);
            let argument_type = checker.type_at(*argument);
            if let (Ok(result), Ok(element)) = (
                array_kind(
                    checker,
                    result_type,
                    array_targets,
                    udon_int,
                    source_shapes,
                    records,
                ),
                array_element_kind(
                    checker,
                    argument_type,
                    array_targets,
                    udon_int,
                    source_shapes,
                    records,
                ),
            ) && result == element
                && let Some(site) = crate::site::Site::of_tsrs_expr(source, node)
            {
                checked.arrays.array_constructors.insert(site, result);
            }
        }
    }
    /// `new Array(n).fill(v)` bound to `const a: T[]`: the allocation takes the annotation's element
    /// kind, as `new Array<T>(n)` does. Why the text is not rewritten to carry `<T>`: the checker
    /// would then see a program the author did not write.
    fn register_filled_allocation(&mut self, node: P<Node>) {
        let checker = &mut *self.checker;
        if let Some(declared) =
            allocations::filled_annotation(checker, self.host.library.array_fill, node)
            && let Ok(kind) = array_kind(
                checker,
                declared,
                self.host.core.array_targets,
                self.host.core.udon_int,
                &self.project.source_shapes,
                &self.project.records,
            )
            && let Some(site) = crate::site::Site::of_tsrs_expr(self.input.text, node)
        {
            self.checked.arrays.array_constructors.insert(site, kind);
        }
    }
    /// `Array(n)` without a type argument. Why not read the element kind from the context:
    /// TypeScript resolves the call to the `any[]` overload before it looks at the context, and
    /// `fill`, `map` and the other methods then see an `any[]` receiver.
    pub(super) fn register_untyped_array_call(&mut self, node: P<Node>, callee: P<Node>) {
        if is_untyped_array_call(
            &mut *self.checker,
            self.host.core.array_constructor_symbol,
            &self.host.library.array_untyped_call_signatures,
            node,
            callee,
        ) && let Some(site) = crate::site::Site::of_tsrs_expr(self.input.text, node)
        {
            self.register_filled_allocation(node);
            if !self.checked.arrays.array_constructors.contains_key(&site) {
                self.checked.arrays.untyped_array_calls.insert(site);
            }
        }
    }
    /// A method called on an untyped `Array(n)` whose result is an array that no element kind
    /// names, as `Array(3).map(() => null)` makes a `null[]`. Why not leave it to the refusal of
    /// the `Array(n)` call: a type argument would not cure it, so the result's own reason is the
    /// one to give, as it is for a binding of that result.
    pub(super) fn register_untyped_array_chain(&mut self, node: P<Node>, callee: P<Node>) {
        let Some(member) = self.member(callee) else {
            return;
        };
        let array_targets = self.host.core.array_targets;
        let checker = &mut *self.checker;
        // Why not `filter`: a narrowed result that no element kind names (`null[]` for
        // `x => x === null`) is stored as the receiver's array, so a type argument does cure it.
        let resolved = checker.get_resolved_signature_exported(node).declaration();
        if self.host.library.is_array_filter(resolved) {
            return;
        }
        if !has_untyped_array_call(
            checker,
            self.host.core.array_constructor_symbol,
            &self.host.library.array_untyped_call_signatures,
            member.expression(),
        ) {
            return;
        }
        let result = checker.type_at(node);
        if !arrays::is_canonical(result, array_targets)
            || super::expressions::names_any(checker, result, array_targets)
        {
            return;
        }
        if let Err(error) = array_kind(
            checker,
            result,
            array_targets,
            self.host.core.udon_int,
            &self.project.source_shapes,
            &self.project.records,
        ) && let (Some(start), Some(end)) = (node.global_pos(), node.global_end())
        {
            let start = tsrs_scanner::skip_trivia(self.input.text, start);
            self.metadata_error.get_or_insert_with(|| {
                crate::hir::in_construct(error, "call", crate::hir::Origin { start, end })
            });
        }
    }
}

/// Whether a call is `Array(n)` of the library's length signature without a type argument.
/// Why only the library's length signature: `Array(3, 4)` resolves to the items overload and makes
/// `[3, 4]`, and a signature a project merges into `ArrayConstructor` has its own result, so
/// advising a type argument for a length would change the program.
/// Whether a callee declared by `callee` constructs through the signatures `owner` holds: the
/// class itself, or `DataToken`'s constructor value and its trusted construct signatures.
fn constructs(callee: &[P<Node>], owner: P<Node>, trusted: &[(P<Node>, HostSymbol)]) -> bool {
    let is = |node: &P<Node>, wanted: HostSymbol| {
        trusted
            .iter()
            .any(|(seed, symbol)| seed == node && *symbol == wanted)
    };
    callee == [owner]
        || (is(&owner, HostSymbol::DataTokenMembers)
            && callee.iter().all(|node| is(node, HostSymbol::DataToken)))
}

pub(super) fn is_untyped_array_call(
    checker: &mut Checker,
    array_constructor_symbol: Option<P<tsrs_ast::Symbol>>,
    untyped_signatures: &[P<Node>],
    node: P<Node>,
    callee: P<Node>,
) -> bool {
    array_constructor_symbol.is_some()
        && checker.symbol_at(callee) == array_constructor_symbol
        && checker
            .get_resolved_signature_exported(node)
            .declaration()
            .is_some_and(|declaration| untyped_signatures.contains(&declaration))
}

/// Whether an initializer is, or is a chain of member accesses and calls on, an untyped
/// `Array(n)` call: the binding then takes `any[]`, and the call is the reason to name.
pub(super) fn has_untyped_array_call(
    checker: &mut Checker,
    array_constructor_symbol: Option<P<tsrs_ast::Symbol>>,
    untyped_signatures: &[P<Node>],
    initializer: P<Node>,
) -> bool {
    let mut current = initializer;
    loop {
        match current.kind() {
            Kind::ParenthesizedExpression
            | Kind::PropertyAccessExpression
            | Kind::ElementAccessExpression
            | Kind::NonNullExpression
            | Kind::SatisfiesExpression => {
                let Some(inner) = current.expression() else {
                    return false;
                };
                current = inner;
            }
            Kind::CallExpression => {
                let callee = current.as_call_expression().expression();
                if callee.kind() == Kind::Identifier
                    && is_untyped_array_call(
                        checker,
                        array_constructor_symbol,
                        untyped_signatures,
                        current,
                        callee,
                    )
                {
                    return true;
                }
                current = callee;
            }
            _ => return false,
        }
    }
}

fn direct_resolver_call(reference: P<Node>) -> Option<P<Node>> {
    let call = reference.parent()?;
    if call.kind() != Kind::CallExpression
        || call.as_call_expression().expression() != reference
        || call.question_dot_token().is_some()
        || call.arguments().len() > 1
        || call
            .arguments()
            .iter()
            .any(|arg| arg.kind() == Kind::SpreadElement)
    {
        return None;
    }
    Some(call)
}
