//! Register source identities in the original ordered passes. Helpers share
//! authenticated catalogs, never an alternate traversal or acceptance policy.
use super::*;
use super::{host_registry::HostRegistry, project_types::ProjectTypes, source::SourceInventory};
use crate::wrappers;
pub(crate) use typeudon_frontend_check::check::registration::{
    MemberAccess, SymbolAt, SymbolMemo, in_optional_chain,
};
mod array_storage;
mod behaviour_fields;
mod bindings;
use bindings::ProjectNodes;
mod bit_converter;
mod byte_arrays;
mod callable_arrays;
mod calls;
mod capture_projection;
pub(crate) use typeudon_frontend_check::check::registration::closed_results;
mod closure_storage;
pub(super) use calls::{collect_static_this, use_symbol};
pub(super) mod closure_views;
mod constructors;
mod declarations;
mod delayed;
mod expressions;
pub use closure_views::deferred_element;
pub(super) mod fields;
pub(super) mod function_tags;
mod host_methods;
pub(crate) use typeudon_frontend_check::check::registration::flow_conditions;
mod invoked_functions;
mod local_functions;
mod promise_destination;
mod record_storage;
mod string_ops;
mod thenables;
mod view_writes;

/// A checked actual retained member call whose preliminary literal shape
/// has not yet been finalized by allocation registration.
pub(super) struct PendingRetainedCall {
    pub site: crate::site::Site<crate::site::MemberName>,
    pub literal: crate::site::Site<crate::site::Expr>,
    pub authored: SourceOffset,
    pub target: ObjectMethodTarget,
    pub existing_layout: bool,
    pub storage: [Option<crate::site::Site<crate::site::Ident>>; 2],
}

pub(super) struct Registration<'a> {
    pub program: &'a tsrs_compiler::Program,
    pub invocation_names: super::shared_writes::flow::whole::Names,
    pub held_records: value_flow::HeldObjects,
    pub pending_array_storage: Vec<array_storage::Pending>,
    pub pending_callable_arrays: Vec<callable_arrays::Candidate>,
    pub pending_record_aliases: HashMap<P<Node>, P<Node>>,
    pub closed_index_records: HashMap<P<Node>, ShapeId>,
    pub pending_retained_calls: Vec<PendingRetainedCall>,
    /// The literals whose `toJSON` a `JSON.stringify` calls, with the layout it calls them for.
    pub pending_to_json_literals: Vec<(ShapeId, P<Node>)>,
    /// The first value written by a `JSON.stringify` that calls what a `toJSON` property holds.
    pub pending_held_to_json: Option<P<Node>>,
    /// Tagged signatures whose dispatch a `JSON.stringify` writer calls.
    pub pending_json_dispatches: Vec<SourceOffset>,
    pub checker: &'a mut Checker,
    pub input: &'a SourceInventory<'a>,
    pub local_uses: source::LocalBindingUses<'a>,
    pub host: &'a HostRegistry,
    pub project: &'a ProjectTypes,
    pub returns: &'a return_carriers::ReturnCarriers<'a>,
    pub checked: &'a mut CheckedSource,
    pub metadata_error: &'a mut Option<anyhow::Error>,
    /// The assigned bindings that some Promise handler captures where no cell can stand for them.
    pub unshared_captures: std::collections::HashSet<SourceOffset>,
    /// The (written, declared) type pairs already compared for a widened Promise.
    pub promise_flows: std::collections::HashMap<(P<Type>, P<Type>), bool>,
    /// The types of the program's objects that have a `then`.
    pub thenables: Vec<P<Type>>,
    /// What those can be held as.
    pub(super) holders_of_thenables: crate::check::shared_writes::Holders,
    /// The actual explicit adoption source-entry plans, prepared once before
    /// callable views. Publication remains at the existing authored consumer.
    pub(super) thenable_plans: HashMap<P<Node>, Option<constructors::PreparedThenable>>,
    /// The same strict source twin used by shared write checks, queried lazily for scalar cell presence.
    pub strict_presence: std::cell::OnceCell<Option<super::shared_writes::flow::Unchecked>>,
    pub constructions: std::cell::OnceCell<super::constructions::Constructions>,
    /// What the expressions already asked about are held as.
    pub holders: super::held_as::Holders,
    pub environment: &'a super::InstanceEnvironment,
    /// The classes another class extends, found on the first call that passes a record.
    pub extended: std::cell::OnceCell<Option<Vec<P<Node>>>>,
    /// What can run when an expression is evaluated.
    pub code: std::rc::Rc<super::code_free::ProjectCode>,
    pub calls: super::called_body::CalledBodies,
    /// What a question about the keys of an object is asked of.
    pub listings: super::class_keys::KeyListings,
    /// The exact ancestor walks already completed for the new sequence
    /// operand census during this registration, not cached type results.
    pub sequence_operand_frontier: super::operand_types::OrderedOperandFrontier,
    /// Complete source type-only identity proofs, local to this checker registration.
    pub type_home_identities: HashMap<P<tsrs_ast::Symbol>, Option<SourceOffset>>,
    /// A proposed class of the lexical catch, not the proof of its actual reaching throws.
    pub caught_conversion_candidates:
        std::cell::OnceCell<super::conversion_members::CaughtCandidates>,
}
/// The actual ordinary module function's checked declaration signature.
fn ordinary_function_signature<'a>(
    checked: &'a CheckedSource,
    source: &str,
    function: P<Node>,
) -> Option<&'a crate::check::MethodSignature> {
    if function.kind() != Kind::FunctionDeclaration {
        return None;
    }
    let start = function.name()?.global_pos()?;
    let at = SourceOffset(tsrs_scanner::skip_trivia(source, start));
    checked.project_calls.function_signatures.get(&at)
}

struct ResolvedMemberCall {
    node: P<Node>,
    callee: P<Node>,
    member: MemberAccess,
    signature: P<tsrs_checker::Signature>,
    receiver_type: P<Type>,
}
impl ResolvedMemberCall {
    /// Count the arguments the member will see after tuple expansion. A
    /// spread without a checked width stays written for lowering to diagnose.
    fn expanded_arity(&self, source: &str, calls: &HostCalls) -> usize {
        self.node
            .arguments()
            .iter()
            .map(|&argument| {
                if tsrs_ast::is_spread_element(argument)
                    && let Some(operand) = argument.expression()
                    && let Some(site) = crate::site::Site::of_tsrs_expr(source, operand)
                    && let Some(&width) = calls.call_tuple_spreads.get(&site)
                {
                    width
                } else {
                    1
                }
            })
            .sum()
    }

    /// The selected declaration of a member of an authenticated singleton host receiver.
    /// Import aliases are authenticated by the host declaration catalog, not by spelling.
    fn authenticated_host_singleton_declaration(
        &self,
        checker: &mut Checker,
        host: &super::host_registry::HostDeclarations,
        expected: &[HostSymbol],
    ) -> Option<P<Node>> {
        let receiver = self.member.checked_identifier_receiver(checker)?;
        if !host.has_singleton_identity(checker, receiver, expected) {
            return None;
        }
        let declaration = self.signature.declaration()?;
        (self.member.single_declaration(checker)? == declaration).then_some(declaration)
    }

    /// A direct namespace member call also authenticates its selected signature declaration.
    fn authenticated_namespace_declaration(
        &self,
        checker: &mut Checker,
        expected: Option<P<tsrs_ast::Symbol>>,
    ) -> Option<P<Node>> {
        let declaration = self
            .member
            .authenticated_namespace_member(checker, expected)?;
        (self.signature.declaration() == Some(declaration)).then_some(declaration)
    }
}

impl Registration<'_> {
    pub(super) fn member(&self, node: P<Node>) -> Option<MemberAccess> {
        MemberAccess::of(
            node,
            self.input.text,
            &self.checked.literal_keys.computed_members,
        )
    }
    /// Resolves the constant keys of element accesses once, so every registration sees the same
    /// member name the post-check normalization writes.
    fn collect_literal_key_facts(&mut self) {
        let source = self.input.text;
        let count = self.input.registered_nodes.len();
        for index in 0..count {
            let node = self.input.registered_nodes[index];
            match node.kind() {
                Kind::Identifier => {
                    let Some(symbol) = self.checker.symbol_at(node) else {
                        continue;
                    };
                    let conversion = if self.host.core.string_symbol == Some(symbol) {
                        Some(crate::check::CallbackConversion::String)
                    } else if self.host.core.number_symbol == Some(symbol) {
                        Some(crate::check::CallbackConversion::Number)
                    } else if self.host.core.boolean_symbol == Some(symbol) {
                        Some(crate::check::CallbackConversion::Boolean)
                    } else {
                        None
                    };
                    if let Some(conversion) = conversion
                        && let Some(site) = crate::site::Site::of_tsrs_ident(source, node)
                    {
                        self.checked
                            .literal_keys
                            .global_conversions
                            .insert(site, conversion);
                    }
                }
                Kind::PropertyAccessExpression | Kind::ElementAccessExpression => {
                    let Some(member) = self.member(node) else {
                        continue;
                    };
                    if let Some((_, intrinsic)) =
                        member.authenticated_math(&mut *self.checker, self.host)
                        && intrinsic.fixed_arity() == Some(1)
                        && {
                            let effect = typeudon_externs::host_effects::host_row(
                                &typeudon_hir::HostCall::Math(intrinsic),
                            )
                            .effect;
                            effect.pure() && !effect.varies
                        }
                        && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
                    {
                        self.checked
                            .literal_keys
                            .unary_math_callbacks
                            .insert(site, intrinsic);
                    }
                }
                _ => {}
            }
        }
        // Record the checked types inside function expressions that read their own bindings, so
        // the post-check rewrite can retype the expressions it changes without another check.
        let mut callback_types = Vec::new();
        for index in 0..count {
            let node = self.input.registered_nodes[index];
            if node.kind() != Kind::FunctionExpression
                || !literal_keys::reads_own_bindings(&mut *self.checker, node)
            {
                continue;
            }
            let mut inner = Vec::new();
            collect_nodes(node, &mut inner);
            for child in inner {
                if !literal_keys::is_expression_node(child.kind()) {
                    continue;
                }
                let Some(site) =
                    crate::site::Site::<crate::site::Expr>::of_tsrs_expr(source, child)
                else {
                    continue;
                };
                let ty = self.checker.type_at(child);
                let Ok(value) = stored_type(
                    &mut *self.checker,
                    ty,
                    Position::Local,
                    self.host.core.udon_int,
                    self.host.core.array_targets,
                    &self.project.source_shapes,
                    &self.project.records,
                ) else {
                    continue;
                };
                let ordinary_assertion = tsrs_ast::is_assertion_expression(child)
                    && child.type_node().is_some_and(|target| {
                        let target = self.checker.type_at(target);
                        crate::unsafe_assertions::ordinary_primitive_target(target)
                    });
                callback_types.push((site, value, ordinary_assertion));
            }
        }
        if !callback_types.is_empty() {
            let checked = &mut *self.checked;
            crate::shared_parse::with(source, |syntax| {
                let Some(syntax) = syntax else {
                    return;
                };
                let mut wanted = [false; crate::site::KINDS];
                wanted[<crate::site::Expr as crate::site::SiteKind>::INDEX] = true;
                let index = crate::site::SiteIndex::of(&syntax.program, wanted);
                for (site, value, ordinary_assertion) in callback_types {
                    if index.contains(&crate::site::SiteRef::of(&site)) {
                        checked
                            .literal_keys
                            .callback_expression_types
                            .insert(site, value);
                        if ordinary_assertion {
                            checked
                                .literal_keys
                                .callback_ordinary_assertions
                                .insert(site);
                        }
                    }
                }
            });
        }
    }
    /// How each call of the library's `Object.assign` writes. The call is admitted where
    /// `member_write` names every write and `assigned_property` proves what each one does;
    /// any other call is refused.
    pub fn register_object_assigns(&mut self) {
        for &node in &self.input.nodes {
            if node.kind() != Kind::CallExpression {
                continue;
            }
            let Some(file) = tsrs_ast::get_source_file_of_node(node) else {
                continue;
            };
            let assigns = self
                .checker
                .get_resolved_signature_exported(node)
                .declaration()
                .is_some_and(|declaration| {
                    super::member_writes::declares_assign(declaration, file.as_node())
                });
            if !assigns {
                continue;
            }
            let admitted = crate::site::Site::of_tsrs_expr(self.input.text, node)
                .zip(self.object_assign(node));
            match admitted {
                Some((site, assign)) => {
                    self.checked
                        .object_facts
                        .object_assigns
                        .insert(site, assign);
                }
                None => {
                    self.placing(node, |this| {
                        this.metadata_error.get_or_insert_with(|| {
                        typeudon_hir::Unsupported::reject(
                            "this `Object.assign` is not supported: it takes a record of a `type` or `interface`, or an instance of a class that no class extends, and object literals that write its required, writable data properties or properties with a setter that its own class declares; otherwise assign each property (`target.key = value;`) and use `target` where the result was used",
                        )
                        });
                    });
                }
            }
        }
    }
    fn object_assign(&mut self, call: P<Node>) -> Option<ObjectAssign> {
        let Some(super::member_writes::MemberWrite::Assign { target, properties }) =
            super::member_writes::member_write(self.checker, call)
        else {
            return None;
        };
        let ty = self.assign_target_type(target)?;
        let mut layout = None;
        let properties = properties
            .iter()
            .map(|(name, value)| {
                if value.kind() == Kind::MethodDeclaration {
                    return None;
                }
                let (shape, property) = super::member_writes::assigned_property(
                    self.checker,
                    self.project,
                    self.input,
                    self.host,
                    ty,
                    name,
                )?;
                layout = Some(shape);
                Some(property)
            })
            .collect::<Option<Vec<_>>>()?;
        let shape = match layout {
            Some(shape) => shape,
            // Nothing is written: the target only has to have a layout.
            None => self
                .project
                .records
                .shape(self.checker, ty, self.host.core.udon_int)?,
        };
        Some(ObjectAssign { shape, properties })
    }
    /// The type whose layout `target` holds. `this` stands for its class only where no class
    /// extends it: the write is made by a function of its own, which no per-subclass copy of the
    /// method reaches.
    fn assign_target_type(&mut self, target: P<Node>) -> Option<P<Type>> {
        let ty = self.checker.type_at(target);
        let class = super::types::without_polymorphic_this(self.checker, ty);
        if class == ty {
            return Some(ty);
        }
        let declaration = class.symbol()?.value_declaration()?;
        let extended = self
            .extended
            .get_or_init(|| super::inheritance::extended_classes(self.checker, &self.input.nodes))
            .as_ref()?;
        (!extended.contains(&declaration)).then_some(class)
    }
    pub fn declarations(&mut self) -> Result<()> {
        self.register_methods();
        self.register_constructors();
        self.register_super_constructors();
        self.register_helpers()?;
        self.register_functions();
        self.register_error_members();
        self.register_fields();
        self.register_enums();
        self.register_type_homes();
        self.register_catch_bindings();
        self.register_dictionary_iterations();
        Ok(())
    }
    pub fn nodes(&mut self) {
        self.collect_literal_key_facts();
        record_storage::prepare_closed_indexes(self);
        let _memo = SymbolMemo::begin();
        let mut promise_origins = HashMap::default();
        let project = ProjectNodes::new(if !self.checked.generated.record_behaviour_bindings {
            HashSet::default()
        } else {
            self.input.source_set().clone()
        });
        for index in 0..self.input.registered_nodes.len() {
            let node = self.input.registered_nodes[index];
            // The nodes of a snapshot iterator have no value representation.
            if self.checked.set_iterators.skip.contains(&node) {
                continue;
            }
            self.placing(node, |this| {
                this.register_node(node, &project, &mut promise_origins);
            });
        }
        self.register_regexp_matches();
        self.register_tuple_conversions();
        capture_projection::register_allocations(self);
        closure_storage::register(self);
        record_storage::register(self);
        record_storage::register_public_method_record_returns(self);
        record_storage::register_parameter_record_projections(self);
        self.finish_retained_object_calls();
        self.finish_to_json_literals();
        self.refuse_unstored_literal_methods();
        self.register_fresh_record_calls();
        record_storage::authenticate_public_method_record_returns(self);
        view_writes::register(self);
        super::literal_reads::record_fresh_record_reads(self);
    }
    /// Runs `walk` for `node`: a refusal it records that names no construct is placed there.
    pub(super) fn placing<T>(&mut self, node: P<Node>, walk: impl FnOnce(&mut Self) -> T) -> T {
        let recorded = self.metadata_error.is_some();
        let result = walk(self);
        if !recorded && let Some(error) = self.metadata_error.take() {
            *self.metadata_error = Some(crate::files::at_node(error, node));
        }
        result
    }
    fn register_node(
        &mut self,
        node: P<Node>,
        project: &ProjectNodes,
        promise_origins: &mut HashMap<P<Node>, bool>,
    ) {
        self.register_optional_receiver(node);
        self.register_awaited_cell(node);
        self.reject_awaited_unknown(node);
        self.reject_awaited_element(node);
        self.reject_widened_promise(node);
        self.reject_unadopted_value(node);
        self.reject_read_void(node);
        self.reject_never_array_element(node);
        self.register_never_call(node);
        self.register_returned_cell(node);
        self.register_bindings(node, project);
        self.register_property(node);
        self.register_library_array_type_reference(node);
        self.register_regexp_metadata_read(node);
        self.register_regexp_value_construction(node);
        self.register_regexp_value_member(node);
        self.register_operand_types(node);
        self.register_condition_type(node);
        self.register_callback_operands(node);
        self.register_tuple_element(node);
        self.register_integer_key_access(node);
        self.register_union_key_read(node);
        self.register_branded_literals(node);
        self.register_branded_update(node);
        if self.register_binding(node) {
            return;
        }
        self.register_record_literals(node);
        self.register_opaque_narrowing(node);
        self.register_array_literal(node);
        self.register_array_text(node);
        self.register_identifier(node);
        self.register_member_identity(node);
        self.register_behaviour_field(node);
        let spills_fixed_tuple = self.register_call_tuple_spreads(node);
        if node.kind() == Kind::NewExpression {
            self.register_new(node);
            return;
        }
        if node.kind() == Kind::TaggedTemplateExpression {
            // Only the project functions the tag can be: the host's calls take arguments the
            // template does not have.
            let tag = node.as_tagged_template_expression().tag;
            let signature = self.checker.get_resolved_signature_exported(node);
            if tag.kind() == Kind::Identifier {
                self.record_function_call(node);
            }
            if let Some(member) = self.member(tag) {
                let receiver_type = member.receiver_type(self.checker, false);
                let call = ResolvedMemberCall {
                    node,
                    callee: tag,
                    member,
                    signature,
                    receiver_type,
                };
                self.register_object_calls(&call);
                self.register_static_call(&call);
            }
            self.register_this_call(node, tag);
            return;
        }
        if node.kind() != Kind::CallExpression {
            return;
        }
        self.register_async_call(node);
        let callee = node.as_call_expression().expression();
        // An ordinary grouped method reference preserves the receiver. Ask the same
        // declaration/shape owner as a bare dot call, without admitting host or optional
        // calls through this route. Grouping an optional chain can change its null behavior.
        if callee.kind() == Kind::ParenthesizedExpression
            && !in_optional_chain(node)
            && let inner = wrappers::skip_outer_expressions(callee, wrappers::TYPED)
            && inner.kind() == Kind::PropertyAccessExpression
            && !in_optional_chain(inner)
        {
            let signature = self.checker.get_resolved_signature_exported(node);
            if let Some(member) = self.member(inner) {
                let receiver_type = member.receiver_type(self.checker, false);
                self.register_object_calls(&ResolvedMemberCall {
                    node,
                    callee: inner,
                    member,
                    signature,
                    receiver_type,
                });
            }
        }
        if callee.kind() == Kind::Identifier {
            if let Some(types) = node.as_call_expression().type_arguments() {
                self.register_array_length(node, types);
            } else {
                self.register_untyped_array_call(node, callee);
            }
            self.register_identifier_call(node, callee);
            // `String(array)` converts its argument as a template does.
            if let [argument] = node.arguments()
                && let Some(site) = crate::site::Site::of_tsrs_call(self.input.text, node)
                && self.checked.host_calls.string_calls.contains(&site)
            {
                self.register_array_text_operand(*argument);
            }
            return;
        }
        if let Some(member) = self.member(callee) {
            let signature = self.checker.get_resolved_signature_exported(node);
            self.register_array_from(node, callee, signature);
            self.register_array_of(node, callee, signature);
            self.register_array_is_array(node, callee, signature);
            self.register_untyped_array_chain(node, callee);
            let receiver_type = member.receiver_type(self.checker, in_optional_chain(callee));
            let call = ResolvedMemberCall {
                node,
                callee,
                member,
                signature,
                receiver_type,
            };
            // A function-valued property can change while arguments run. The signature alone
            // cannot distinguish that property from the method it was assigned.
            if spills_fixed_tuple
                && !signature.has_rest_parameter()
                && let Some(declaration) = signature.declaration()
                && tsrs_ast::is_method_signature_declaration(declaration)
                && library_identity::is_default_library_declaration(self.program, declaration)
                && call.member.single_declaration(self.checker) == Some(declaration)
                && let Some(site) = crate::site::Site::of_tsrs_call(self.input.text, node)
            {
                self.checked
                    .host_calls
                    .fixed_library_spread_calls
                    .insert(site);
            }
            self.register_promise_then(&call, promise_origins);
            self.register_promise_reject(&call);
            self.register_promise_static(&call);
            self.register_object_calls(&call);
            self.register_regexp_library_call(&call);
            self.register_regexp_exec_call(&call);
            self.register_regexp_string_search_call(&call);
            self.register_regexp_string_replace_call(&call);
            self.register_regexp_string_replace_all_call(&call);
            self.register_regexp_string_split_call(&call);
            self.register_regexp_string_match_call(&call);
            self.register_regexp_string_match_all_call(&call);
            self.register_behaviour_call(&call);
            self.register_behaviour_lookup(&call);
            self.register_system_array_call(&call);
            self.register_byte_array_call(&call);
            self.register_log_call(&call);
            self.register_udon_array_empty_call(&call);
            self.register_bit_converter_call(&call);
            self.register_string_op_call(&call);
            self.register_min_int64_call(&call);
            self.register_numeric_calls(&call);
            self.register_collection_calls(&call);
            self.register_string_calls(&call);
        }
        self.register_this_call(node, callee);
    }
    pub fn contextual_literals(&mut self) {
        self.register_contextual_literals();
        for index in 0..self.input.registered_nodes.len() {
            let node = self.input.registered_nodes[index];
            self.register_array_store_literals(node);
        }
        array_storage::check_callback_returns(self);
        array_storage::select_payloadless_callback_layouts(self);
    }
}

impl Registration<'_> {
    /// Register the checked callable, key/layout and retained source flow facts
    /// in their dependency order, before the final observation proofs.
    pub(super) fn register_source_flow(&mut self) -> anyhow::Result<()> {
        (
            self.checked.project_calls.generator_calls,
            self.checked.project_calls.generator_receivers,
            self.checked.project_calls.generator_default_entries,
        ) = super::held_generators::targets(
            self.checker,
            &self.input.source_nodes,
            &mut self.calls,
            self.input.text,
        );
        self.function_tags()?;
        self.class_keys();
        self.invoked_functions();
        self.collect_thenables();
        self.prepare_thenable_resolves();
        self.closure_views();
        self.local_functions();
        self.nodes();
        self.record_enum_reverse_operand_effects();
        self.contextual_literals();
        self.refuse_unshared_captures();
        Ok(())
    }
}
