//! An actual record's complete allocation component. The same source type
//! can be used by another component whose optional slots have a different
//! physical contract; only the holder paths of this allocation are receipts.
use super::*;
use crate::check::member_writes::plain_properties;
use crate::check::shared_writes::flow::whole::is_primitive_at;

pub struct RecordComponent {
    pub literal: P<Node>,
    pub holders: Vec<(Holder, Vec<Step>)>,
    pub views: Vec<P<Type>>,
    pub members: Vec<String>,
    observations: Vec<P<Node>>,
    /// Exact direct stores from the same complete allocation walk.
    pub stores: Vec<whole::StoredWrite>,
}
impl RecordComponent {
    pub fn accesses(&self) -> impl Iterator<Item = P<Node>> + '_ {
        self.observations
            .iter()
            .copied()
            .chain(self.stores.iter().filter_map(|store| store.target))
    }
}

/// One complete selected local member storage origin. The literal's actual
/// producer, not the receiver's declared callable type, owns the value.
pub struct SelectedRecordMember {
    pub root: RecordRoot,
    pub receiver: P<Node>,
    pub producer: P<Node>,
    pub aliases: Vec<RecordAlias>,
    pub parameters: Vec<P<Node>>,
    /// Complete unchanged local allocation, including actual omission.
    pub complete_immutable: bool,
    /// Every observation in the complete holder census is a selected member.
    pub closed_member_observations: bool,
    pub returns: Vec<RecordReturn>,
}

pub(in crate::check) struct RecordStore {
    pub target: P<Node>,
    pub receiver: P<Node>,
    pub producer: P<Node>,
    pub previous: P<Node>,
    pub replacement: Option<P<Node>>,
}

/// The allocation is the authority; a lexical binding is optional.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum RecordRoot {
    Binding(P<Node>),
    Allocation(P<Node>),
}
impl RecordRoot {
    pub(in crate::check) fn node(self) -> P<Node> {
        match self {
            Self::Binding(node) | Self::Allocation(node) => node,
        }
    }
    pub fn binding(self) -> Option<P<Node>> {
        match self {
            Self::Binding(node) => Some(node),
            Self::Allocation(_) => None,
        }
    }
    pub(in crate::check) fn allocation(self) -> Option<P<Node>> {
        match self {
            Self::Binding(node) => node.initializer().map(tsrs_ast::skip_parentheses),
            Self::Allocation(node) => Some(node),
        }
    }
}

/// A retained direct alias edge of the same complete allocation.
#[derive(Clone, Copy)]
pub struct RecordAlias {
    pub declaration: P<Node>,
    pub source: RecordRoot,
    pub read: P<Node>,
    pub returned: Option<P<Node>>,
}

/// Complete direct ordinary result transport of the same local allocation.
#[derive(Clone)]
pub struct RecordReturn {
    pub function: P<Node>,
    pub source: RecordRoot,
    pub values: Vec<P<Node>>,
    pub calls: HashSet<P<Node>>,
    /// Actual returned-call edges, not a declared result type.
    pub forwarded: HashMap<P<Node>, P<Node>>,
}

#[derive(Clone, Copy)]
enum ReturnedRecordInput {
    Source(RecordRoot),
    Call(P<Node>),
}

enum ReturnWork {
    Enter(P<Node>),
    Exit(P<Node>, Vec<(P<Node>, ReturnedRecordInput)>),
}

#[derive(Clone)]
pub struct RecordAliasComponent {
    root: RecordRoot,
    closed_member_observations: bool,
    aliases: Vec<RecordAlias>,
    parameters: Vec<P<Node>>,
    returns: Vec<RecordReturn>,
}

impl ReturnInventory {
    /// A direct selection on a newly returned literal has no intervening
    /// holder. A returned binding instead needs the complete alias census.
    pub fn fresh_record_field(
        &self,
        checker: &mut Checker,
        body: P<Node>,
        name: &str,
    ) -> Option<(P<Node>, P<Node>)> {
        let [site] = self.sites(checker, body)?.try_into().ok()?;
        let literal = tsrs_ast::skip_parentheses(site.expression()?);
        if literal.kind() != Kind::ObjectLiteralExpression {
            return None;
        }
        let mut fields = whole::plain_container_properties(checker, literal)?
            .into_iter()
            .filter_map(|(key, value)| (key == name).then_some(value));
        let value = fields.next()?;
        fields
            .next()
            .is_none()
            .then_some((literal, tsrs_ast::skip_parentheses(value)))
    }
}

impl HeldObjects {
    /// Bind both directions before caching any allocation. A formal's own
    /// selected call can precede or follow its caller in source order.
    pub(in crate::check) fn bind_record_method(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        method: P<Node>,
    ) {
        if self.names.bound_method_calls(method).is_none() {
            self.names.bind_method(checker, nodes, method, |_| true);
        }
    }

    /// The plain data field of a class receiver, including a behaviour class, resolved through
    /// the existing field write inventory rather than the behaviour receiver walk.
    fn record_field_objects(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        receiver: P<Node>,
    ) -> Option<HashSet<Object>> {
        if receiver.kind() != Kind::PropertyAccessExpression
            || receiver.question_dot_token().is_some()
        {
            return None;
        }
        let member = receiver.as_property_access_expression();
        if member.name.kind() != Kind::Identifier {
            return None;
        }
        let symbol = checker.get_symbol_at_location_exported(member.name)?;
        let [declaration] = symbol.declarations() else {
            return None;
        };
        let declaration = *declaration;
        if declaration.kind() != Kind::PropertyDeclaration
            || tsrs_ast::has_static_modifier(declaration)
            || !self.declared.contains(&declaration)
            || self.written(checker, nodes).writes_unnamed()
        {
            return None;
        }
        let parts = self.field_parts(checker, nodes, declaration);
        if parts.unknown {
            return None;
        }
        self.resolve(checker, nodes, parts.places.clone(), true);
        let objects = self.joined(&parts);
        objects.filter(|objects| !objects.is_empty())
    }

    /// Every runtime object `receiver` can hold is a plain record allocation that
    /// already has each of `members` as an own property and no delete removes one.
    pub fn record_members_present(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        receiver: P<Node>,
        members: &[String],
    ) -> bool {
        let objects = match self.of(checker, nodes, receiver) {
            Some(objects) if !objects.is_empty() => objects,
            _ => match self.record_field_objects(checker, nodes, receiver) {
                Some(objects) => objects,
                None => return false,
            },
        };
        objects.iter().all(|object| {
            let Object::Literal(literal) = *object else {
                return false;
            };
            let Some(properties) = plain_properties(literal) else {
                return false;
            };
            if !members
                .iter()
                .all(|member| properties.iter().any(|(name, _)| name == member))
            {
                return false;
            }
            if !self.presence_proofs.contains_key(&literal) {
                let proof = whole::follow_presence(checker, nodes, &mut self.names, literal);
                self.presence_proofs.insert(literal, proof);
            }
            self.presence_proofs[&literal]
                .as_ref()
                .is_some_and(|allocation| allocation.keeps_members_present(members))
        })
    }

    /// The exact data producer of a member read through an initialized immutable
    /// binding. Unlike a local storage projection, this query does not change
    /// its holder's representation; a private module allocation is also sound
    /// when the same whole-program backward origin and forward write/escape
    /// census reaches this exact observation.
    pub(in crate::check) fn immutable_record_member(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        access: P<Node>,
    ) -> Option<P<Node>> {
        let Step::Member(name) = accessed_part(checker, access)? else {
            return None;
        };
        if crate::check::registration::in_optional_chain(access) {
            return None;
        }
        let receiver = tsrs_ast::skip_parentheses(access.expression()?);
        crate::check::held_literal::constant_at(checker, receiver)?;
        let mut origins = self.of(checker, nodes, receiver)?.into_iter();
        let Object::Literal(literal) = origins.next()? else {
            return None;
        };
        if origins.next().is_some() {
            return None;
        }
        let allocation = self.allocation(checker, nodes, literal)?;
        if !allocation.observations.contains(&access)
            || !allocation.keeps_members_present(std::slice::from_ref(&name))
        {
            return None;
        }
        self.unchanged_member_input(checker, nodes, literal, &name)
    }

    fn unchanged_member_input(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        literal: P<Node>,
        name: &str,
    ) -> Option<P<Node>> {
        let writes = self.known_stores(checker, nodes, literal)?;
        if writes.names.contains(name) {
            return None;
        }
        let [producer] = self
            .member_inputs(checker, nodes, literal, name)?
            .try_into()
            .ok()?;
        Some(producer)
    }

    /// An initialized stable local record holding its own selected member.
    /// Reuse the allocation's closed store inventory: a replaced/deleted
    /// field or an unknown holder cannot turn its declared type into a value.
    pub fn selected_record_member(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        access: P<Node>,
    ) -> Option<SelectedRecordMember> {
        self.selected_record_member_with_optional(checker, nodes, access, false)
    }

    /// A selected callable member may itself be optional. Its actual
    /// initialized local allocation and producer still have to agree.
    pub fn selected_callable_record_member(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        access: P<Node>,
    ) -> Option<SelectedRecordMember> {
        self.selected_record_member_with_optional(checker, nodes, access, true)
            .filter(|selected| selected.parameters.is_empty() && selected.returns.is_empty())
    }

    fn selected_record_member_with_optional(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        access: P<Node>,
        optional_member: bool,
    ) -> Option<SelectedRecordMember> {
        let Step::Member(name) = accessed_part(checker, access)? else {
            return None;
        };
        if access.question_dot_token().is_some()
            || (!optional_member && crate::check::registration::in_optional_chain(access))
        {
            return None;
        }
        let receiver = tsrs_ast::skip_parentheses(access.expression()?);
        let symbol = whole::stable_read_binding(checker, nodes, &mut self.names, receiver)?;
        let declaration = symbol.value_declaration()?;
        if crate::check::module_evaluation::module_owned_declaration(declaration)
            || optional_member && declaration.kind() != Kind::VariableDeclaration
        {
            return None;
        }
        let ty = element_types::type_at(checker, receiver);
        let property = checker.get_property_of_type_exported(ty, &name)?;
        if !optional_member && property.flags().intersects(SymbolFlags::Optional) {
            return None;
        }
        let direct = declaration
            .initializer()
            .map(tsrs_ast::skip_parentheses)
            .filter(|init| init.kind() == Kind::ObjectLiteralExpression);
        let literal = if let Some(initializer) = direct {
            initializer
        } else {
            let mut origins = self.of(checker, nodes, receiver)?.into_iter();
            let Object::Literal(literal) = origins.next()? else {
                return None;
            };
            if origins.next().is_some() {
                return None;
            }
            literal
        };
        let optional_component = if optional_member {
            self.callable_record_holders(checker, nodes, literal, declaration, ty)
        } else {
            None
        };
        let proved_optional = optional_component.is_some();
        let component = optional_component
            .or_else(|| self.record_aliases(checker, nodes, literal))
            .or_else(|| {
                (direct.is_some() && declaration.kind() == Kind::VariableDeclaration)
                    .then(|| self.stable_record_holders(checker, nodes, literal, Some(declaration)))
                    .flatten()
            });
        let root = if direct.is_some() {
            if declaration.kind() != Kind::VariableDeclaration {
                return None;
            }
            RecordRoot::Binding(declaration)
        } else {
            let component = component.as_ref()?;
            if !component.parameters.contains(&declaration)
                && !component
                    .aliases
                    .iter()
                    .any(|alias| alias.declaration == declaration)
            {
                return None;
            }
            component.root
        };
        let (aliases, parameters, returns, closed_member_observations) = component
            .filter(|component| component.root == root)
            .map(|component| {
                (
                    component.aliases,
                    component.parameters,
                    component.returns,
                    component.closed_member_observations,
                )
            })
            .unwrap_or_default();
        let producer = if proved_optional {
            // The same complete holder inventory proved no write to any
            // slot. The actual literal property is the only possible input.
            plain_properties(literal)?
                .into_iter()
                .find_map(|(key, value)| (key == name).then_some(value))?
        } else {
            self.unchanged_member_input(checker, nodes, literal, &name)?
        };
        Some(SelectedRecordMember {
            root,
            receiver: declaration,
            producer,
            aliases,
            parameters,
            complete_immutable: proved_optional,
            closed_member_observations,
            returns,
        })
    }

    /// Order actual standalone stores in the same statement list as
    /// the read. A lexical replacement leaves aliases of the old object
    /// untouched. Never use this answer as a stable allocation proof.
    pub(in crate::check) fn ordered_record_member(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        access: P<Node>,
    ) -> Option<(SelectedRecordMember, Vec<RecordStore>)> {
        use super::super::order::{Order, declaration_statement, direct_member};
        if !tsrs_ast::is_property_access_expression(access)
            || crate::check::registration::in_optional_chain(access)
        {
            return None;
        }
        let Step::Member(name) = accessed_part(checker, access)? else {
            return None;
        };
        let read = tsrs_ast::skip_parentheses(access.expression()?);
        if !tsrs_ast::is_identifier(read) {
            return None;
        }
        let ty = element_types::type_at(checker, read);
        if checker
            .get_property_of_type_exported(ty, &name)?
            .flags()
            .intersects(SymbolFlags::Optional)
        {
            return None;
        }
        self.read(checker, nodes);
        let receiver = self.declaration(named(checker, read)?)?;
        let mut root = receiver;
        let literal = loop {
            // A member receiver can also name a class, namespace or
            // function. Only a local variable has an eligible initializer.
            if !tsrs_ast::is_variable_declaration(root)
                || crate::check::module_evaluation::module_owned_declaration(root)
            {
                return None;
            }
            let init = tsrs_ast::skip_parentheses(root.initializer()?);
            if tsrs_ast::is_object_literal_expression(init) {
                break init;
            }
            root = whole::stable_read_binding(checker, nodes, &mut self.names, init)?
                .value_declaration()?;
        };
        root.type_node()?;
        let start = declaration_statement(root)?;
        let block = start.parent()?;
        if !tsrs_ast::is_block(block) {
            return None;
        }
        let proof = whole::follow_ordered_record(checker, nodes, &mut self.names, literal, &name)?;
        let stores = &proof.writes.stored;
        let mut entries = Vec::new();
        let mut rebound = None;
        let mut replacements = HashSet::default();
        let bindings: Vec<_> = proof
            .holders()
            .filter_map(|(holder, _)| match holder {
                Holder::Binding(symbol) => Some(symbol),
                Holder::Expression(_) => None,
            })
            .collect();
        for symbol in bindings {
            let Some(writes) = self.writes.as_ref()?.get(&symbol).cloned() else {
                continue;
            };
            let declaration = self.declaration(symbol)?;
            if rebound.replace(declaration).is_some() || !stores.is_empty() {
                return None;
            }
            for write in writes {
                let Written::Value(rhs) = write else {
                    return None;
                };
                let target = super::super::assignment_or_update_target(rhs.parent()?)?;
                if named(checker, target)? != symbol {
                    return None;
                }
                let replacement = tsrs_ast::skip_parentheses(rhs);
                if !tsrs_ast::is_object_literal_expression(replacement)
                    || !self
                        .known_stores(checker, nodes, replacement)?
                        .names
                        .is_empty()
                {
                    return None;
                }
                let proof = self.allocation(checker, nodes, replacement)?;
                if !proof.within_execution(super::super::running_code(literal)?)
                    || proof.holders().any(|(holder, path)| {
                        !path.is_empty() || matches!(holder,Holder::Binding(other) if other!=symbol)
                    })
                {
                    return None;
                }
                replacements.insert(Object::Literal(replacement));
                let producer = plain_properties(replacement)?
                    .into_iter()
                    .rev()
                    .find(|(key, _)| key == &name)?
                    .1;
                entries.push((target, declaration, producer, Some(replacement)));
            }
            replacements.insert(Object::Literal(literal));
            if self.incoming(checker, nodes, Place::Binding(symbol))? != &replacements {
                return None;
            }
        }
        for store in stores {
            if store.part != Step::Member(name.clone()) {
                return None;
            }
            let target = store.target?;
            if !tsrs_ast::is_property_access_expression(target) {
                return None;
            }
            let id = tsrs_ast::skip_parentheses(target.expression()?);
            let declaration = whole::stable_read_binding(checker, nodes, &mut self.names, id)?
                .value_declaration()?;
            entries.push((target, declaration, store.value, None));
        }
        if entries.is_empty() {
            return None;
        }
        let component =
            self.local_record_holders(checker, nodes, literal, None, rebound, Some(&proof))?;
        if component.root != RecordRoot::Binding(root)
            || !(receiver == root || component.aliases.iter().any(|a| a.declaration == receiver))
        {
            return None;
        }
        let mut order = Order::default();
        order.block(block);
        let observed = direct_member(access)?;
        if !order.precedes(start, observed)? {
            return None;
        }
        let mut statements = HashMap::default();
        for (target, decl, producer, replacement) in entries {
            let write = write_of(target)?;
            let statement = write.node.parent()?;
            if !write.is_direct()
                || write.reads
                || !tsrs_ast::is_expression_statement(statement)
                || !order.precedes(declaration_statement(decl)?, statement)?
                || statement == observed
                || statements
                    .insert(statement, (target, decl, producer, replacement))
                    .is_some()
            {
                return None;
            }
        }
        let mut current = plain_properties(literal)?
            .into_iter()
            .rev()
            .find(|(key, _)| key == &name)?
            .1;
        let mut producer = current;
        let mut ordered = Vec::new();
        for statement in order.sequence(block, statements.keys().copied())? {
            let (target, decl, next, replacement) = statements[&statement];
            ordered.push(RecordStore {
                target,
                receiver: decl,
                producer: next,
                previous: current,
                replacement,
            });
            current = next;
            if order.precedes(statement, observed)? && rebound.is_none_or(|r| r == receiver) {
                producer = current;
            }
        }
        Some((
            SelectedRecordMember {
                root: RecordRoot::Binding(root),
                receiver,
                producer,
                aliases: component.aliases,
                parameters: component.parameters,
                returns: component.returns,
                complete_immutable: false,
                closed_member_observations: false,
            },
            ordered,
        ))
    }

    /// A complete immutable local carrier may observe an actually omitted
    /// optional member. This is the same omission authority used by numeric
    /// slots, with a complete holder census instead of a sole holder.
    fn callable_record_holders(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        literal: P<Node>,
        declaration: P<Node>,
        ty: P<Type>,
    ) -> Option<RecordAliasComponent> {
        self.read(checker, nodes);
        if !is_plain_container(checker, literal) {
            return None;
        }
        let present: HashSet<_> = plain_properties(literal)?
            .into_iter()
            .map(|(name, _)| name)
            .collect();
        let omitted: HashSet<_> = checker
            .get_properties_of_type_exported(ty)
            .iter()
            .filter(|property| {
                property.flags().intersects(SymbolFlags::Optional)
                    && !present.contains(property.name())
                    && !crate::check::records::OBJECT_PROTOTYPE_MEMBERS.contains(&property.name())
            })
            .map(|property| property.name().to_owned())
            .collect();
        let owner = super::super::running_code(literal)?;
        let allocation = self.allocation(checker, nodes, literal)?;
        if omitted.is_empty()
            || !allocation.within_execution(owner)
            || !allocation.unchanged_except_omitted_calls(|name| omitted.contains(name))
        {
            return None;
        }
        self.stable_record_holders(checker, nodes, literal, None)
            .or_else(|| self.stable_record_holders(checker, nodes, literal, Some(declaration)))
            .filter(|component| component.parameters.is_empty() && component.returns.is_empty())
    }

    /// The exact local names of this allocation. All actual holder origins
    /// must agree before a stable lexical alias can stand for the root.
    fn record_aliases(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        literal: P<Node>,
    ) -> Option<RecordAliasComponent> {
        if let Some(cached) = self.record_aliases.get(&literal) {
            return cached.clone();
        }
        let result = self.record_alias_component(checker, nodes, literal);
        self.record_aliases.insert(literal, result.clone());
        result
    }

    /// A single stable holder is the degenerate alias component. The
    /// initializer owns every slot only while the entire allocation is closed.
    pub fn stable_record_observations(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        literal: P<Node>,
        declaration: P<Node>,
        omitted: impl Fn(&str) -> bool,
    ) -> Option<&HashSet<P<Node>>> {
        self.read(checker, nodes);
        if !is_plain_container(checker, literal)
            || !self
                .allocation(checker, nodes, literal)?
                .unchanged_except_omitted_calls(omitted)
        {
            return None;
        }
        self.stable_record_holders(checker, nodes, literal, Some(declaration))?;
        Some(&self.allocation(checker, nodes, literal)?.observations)
    }

    /// The actual direct invocation entrances of own function values in a
    /// closed unchanged ordinary local allocation. An empty list proves no
    /// execution; an omitted function has an escape or an unproved read.
    pub(in crate::check) fn record_callable_entrances(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        literal: P<Node>,
        declaration: P<Node>,
    ) -> Option<HashMap<P<Node>, Vec<P<Node>>>> {
        self.read(checker, nodes);
        let owner = super::super::running_code(literal)?;
        if !is_plain_container(checker, literal) {
            return None;
        }
        let proof = self.allocation(checker, nodes, literal)?;
        if !proof.within_execution(owner) || !proof.unchanged_except_omitted_calls(|_| false) {
            return None;
        }
        let observations = proof.observations.clone();
        let component = self
            .record_aliases(checker, nodes, literal)
            .or_else(|| self.stable_record_holders(checker, nodes, literal, Some(declaration)))?;
        if component.root.binding() != Some(declaration)
            || !component.parameters.is_empty()
            || !component.returns.is_empty()
            || !component.closed_member_observations
        {
            return None;
        }
        let properties = plain_properties(literal)?;
        let mut seen = HashSet::default();
        if properties.iter().any(|(name, _)| !seen.insert(name)) {
            return None;
        }
        let mut functions: HashMap<_, _> = properties
            .into_iter()
            .filter_map(|(name, value)| {
                let value = tsrs_ast::skip_parentheses(value);
                (crate::check::value_methods::is_function_expression(checker, value)
                    && value.kind() != Kind::MethodDeclaration
                    && crate::check::registration::function_tags::plain_function(value))
                .then_some((name, (value, Vec::new())))
            })
            .collect();
        for access in observations {
            let Step::Member(name) = accessed_part(checker, access)? else {
                return None;
            };
            let Some((function, calls)) = functions.get_mut(&name) else {
                continue;
            };
            let valid = match super::super::sink(access) {
                super::super::Sink::Callee(call)
                    if call.kind() == Kind::CallExpression
                        && !crate::check::registration::in_optional_chain(call)
                        && call.expression().map(tsrs_ast::skip_parentheses) == Some(access) =>
                {
                    self.selected_record_member(checker, nodes, access)
                        .filter(|selected| {
                            selected.root.binding() == Some(declaration)
                                && tsrs_ast::skip_parentheses(selected.producer) == *function
                        })
                        .map(|_| call)
                }
                _ => None,
            };
            if let Some(call) = valid {
                calls.push(call);
            } else {
                functions.remove(&name);
            }
        }
        Some(functions.into_values().collect())
    }

    fn record_alias_component(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        literal: P<Node>,
    ) -> Option<RecordAliasComponent> {
        self.read(checker, nodes);
        let writes = self.known_stores(checker, nodes, literal)?;
        if !writes.names.is_empty() || !writes.stored.is_empty() {
            return None;
        }
        self.stable_record_holders(checker, nodes, literal, None)
    }

    fn stable_record_holders(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        literal: P<Node>,
        sole_holder: Option<P<Node>>,
    ) -> Option<RecordAliasComponent> {
        self.local_record_holders(checker, nodes, literal, sole_holder, None, None)
    }

    fn local_record_holders(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        literal: P<Node>,
        sole_holder: Option<P<Node>>,
        rebound: Option<P<Node>>,
        ordered: Option<&whole::Allocation>,
    ) -> Option<RecordAliasComponent> {
        let owner = super::super::running_code(literal)?;
        let proof = match ordered {
            Some(proof) => proof,
            None => self.allocation(checker, nodes, literal)?,
        };
        let same_execution = proof.within_execution(owner);
        if (sole_holder.is_some() || ordered.is_some()) && !same_execution {
            return None;
        }
        let observations = proof.observations.clone();
        let holders: Vec<_> = proof
            .holders()
            .map(|(holder, path)| (holder, path.to_vec()))
            .collect();
        if holders.iter().any(|(_, path)| !path.is_empty()) {
            return None;
        }
        let mut parameters = Vec::new();
        let mut bindings = HashSet::default();
        for (holder, _) in &holders {
            let Holder::Binding(symbol) = holder else {
                continue;
            };
            let declaration = symbol.value_declaration()?;
            if ordered.is_some() && !tsrs_ast::is_variable_declaration(declaration) {
                return None;
            }
            // A holder without a lexical initializer must be authenticated
            // by the complete ordinary argument census below.
            if declaration.initializer().is_none() && sole_holder.is_none() {
                parameters.push(declaration);
                continue;
            }
            if declaration.kind() != Kind::VariableDeclaration
                || declaration.name()?.kind() != Kind::Identifier
                || crate::check::module_evaluation::module_owned_declaration(declaration)
            {
                return None;
            }
            bindings.insert(declaration);
        }
        if let Some(holder) = sole_holder {
            if bindings.len() != 1 || !bindings.contains(&holder) {
                return None;
            }
        } else if ordered.is_none()
            && (bindings.is_empty()
                || bindings.len() + parameters.len() < 2
                    && bindings.iter().any(|declaration| {
                        declaration.initializer().map(tsrs_ast::skip_parentheses) == Some(literal)
                    }))
        {
            return None;
        }
        let views = if let Some(rebound) = rebound {
            // The binding census already checked all incoming literals of
            // the replaced name. Every other binding still has one origin.
            for (holder, _) in &holders {
                if let Holder::Binding(symbol) = *holder
                    && symbol.value_declaration() != Some(rebound)
                {
                    let objects = self.incoming(checker, nodes, Place::Binding(symbol))?;
                    if objects.len() != 1 || !objects.contains(&Object::Literal(literal)) {
                        return None;
                    }
                }
            }
            whole::holder_views(checker, nodes, &mut self.names, &holders)?
        } else {
            self.same_record_holders(checker, nodes, literal, &holders)?
        };
        if !parameters.is_empty() {
            if bindings
                .iter()
                .any(|&declaration| super::super::running_code(declaration) != Some(owner))
            {
                return None;
            }
            // Only an authenticated ordinary parameter may cross the caller's
            // execution boundary. Captures and forwarded holders are not aliases.
            let belongs = |node| {
                let execution = super::super::running_code(node);
                execution == Some(owner)
                    || parameters
                        .iter()
                        .any(|parameter| parameter.parent() == execution)
            };
            if holders
                .iter()
                .any(|(holder, _)| matches!(holder, Holder::Expression(node) if !belongs(*node)))
                || observations.iter().any(|&site| !belongs(site))
            {
                return None;
            }
            for &parameter in &parameters {
                if parameter.type_node().is_none()
                    || !whole::parameter_has_no_observable_writes(
                        checker,
                        nodes,
                        &mut self.names,
                        parameter,
                    )
                {
                    return None;
                }
                let arguments =
                    whole::incoming_record_arguments(checker, nodes, &mut self.names, parameter)?;
                if arguments.is_empty() {
                    return None;
                }
                for argument in arguments {
                    let source = whole::stable_read_binding(
                        checker,
                        nodes,
                        &mut self.names,
                        tsrs_ast::skip_parentheses(argument),
                    )?
                    .value_declaration()?;
                    if !bindings.contains(&source) {
                        return None;
                    }
                }
            }
            {
                // A narrowed view can omit a slot, and an optional view can
                // add one. Neither proves the same complete physical record.
                let own = plain_properties(literal)?;
                for view in views {
                    let fields = checker.get_properties_of_type_exported(view);
                    if fields.len() != own.len()
                        || fields.iter().any(|field| {
                            field.flags().intersects(SymbolFlags::Optional)
                                || !own.iter().any(|(name, _)| name == field.name())
                        })
                    {
                        return None;
                    }
                }
            }
        }
        let mut call_owners: HashMap<P<Node>, HashSet<P<Node>>> = HashMap::default();
        if bindings.iter().any(|declaration| {
            declaration
                .initializer()
                .map(tsrs_ast::skip_parentheses)
                .is_some_and(|init| init.kind() == Kind::CallExpression)
        }) {
            for (holder, _) in &holders {
                if let Holder::Expression(call) = *holder
                    && call.kind() == Kind::CallExpression
                    && let Some(function) =
                        checker.get_resolved_signature_exported(call).declaration()
                {
                    call_owners.entry(function).or_default().insert(call);
                }
            }
        }
        let mut root = None;
        let mut pending = Vec::new();
        let mut returns: HashMap<P<Node>, RecordReturn> = HashMap::default();
        for &declaration in &bindings {
            let read = tsrs_ast::skip_parentheses(declaration.initializer()?);
            if read == literal {
                if root.replace(RecordRoot::Binding(declaration)).is_some() {
                    return None;
                }
                continue;
            }
            let returned = if read.kind() == Kind::CallExpression {
                // The actual combined parameter/return entrance is not yet a closed receipt.
                if ordered.is_some() || !parameters.is_empty() {
                    return None;
                }
                let function = checker
                    .get_resolved_signature_exported(read)
                    .declaration()?;
                if !(function.kind() == Kind::FunctionDeclaration
                    || crate::check::nominal_behaviours::public_instance_method(checker, function))
                    || crate::check::source::is_in_generic(function)
                {
                    return None;
                }
                if !returns.contains_key(&function) {
                    self.returned_record(
                        checker,
                        function,
                        literal,
                        &bindings,
                        &call_owners,
                        &mut returns,
                    )?;
                }
                let result = &returns[&function];
                if !result.calls.contains(&read) {
                    return None;
                }
                Some(function)
            } else {
                None
            };
            pending.push((declaration, read, returned));
        }
        // A sibling alias may precede the function returning its source.
        // Finish the return census before judging any captured use.
        let mut return_reads: HashSet<_> = returns
            .values()
            .flat_map(|result| result.values.iter().copied())
            .collect();
        if !same_execution
            && parameters.is_empty()
            && !Self::closed_return_execution(
                checker,
                owner,
                &bindings,
                &holders,
                &observations,
                &returns,
                &return_reads,
            )
        {
            return None;
        }
        // Whole-value observations cannot be justified by selected-member
        // storage. They must keep the ordinary local-only alias proof.
        let closed_member_observations = observations.iter().all(|&site| {
            matches!(
                super::super::accessed_names(checker, site),
                super::super::Accessed::Members(_)
            )
        });
        if !closed_member_observations {
            return_reads.clear();
        }
        let mut aliases = Vec::with_capacity(pending.len());
        for (declaration, read, returned) in pending {
            let source = if let Some(function) = returned {
                returns[&function].source
            } else {
                let source = whole::stable_read_with_returns(
                    checker,
                    nodes,
                    &mut self.names,
                    read,
                    &return_reads,
                )?
                .value_declaration()?;
                RecordRoot::Binding(source)
            };
            if source
                .binding()
                .is_some_and(|binding| !bindings.contains(&binding))
            {
                return None;
            }
            aliases.push(RecordAlias {
                declaration,
                source,
                read,
                returned,
            });
        }
        Some(RecordAliasComponent {
            closed_member_observations,
            root: root.or_else(|| {
                (!returns.is_empty()
                    && parameters.is_empty()
                    && returns
                        .values()
                        .all(|result| result.source == RecordRoot::Allocation(literal)))
                .then_some(RecordRoot::Allocation(literal))
            })?,
            aliases,
            parameters,
            returns: returns.into_values().collect(),
        })
    }

    /// Check each incoming value against the same actual owner. The ordinary
    /// receiver walk itself supplies the method's bound `this` occurrences.
    pub fn completion_holders(
        checker: &mut Checker,
        nodes: &[P<Node>],
        literal: P<Node>,
        proof: &whole::Allocation,
    ) -> Option<Vec<(Holder, P<Type>)>> {
        if proof.completions.is_empty() {
            return None;
        }
        let mut held = Self {
            completions: proof.completions.clone(),
            ..Self::default()
        };
        held.read(checker, nodes);
        let mut holders = Vec::new();
        for (holder, path) in proof.holders() {
            if !path.is_empty() {
                return None;
            }
            if let Holder::Expression(node) = holder
                && this_binding::literal_method_owner(node) == Some(literal)
            {
                continue;
            }
            holders.push((holder, Vec::new()));
        }
        let views = held.same_record_holders(checker, nodes, literal, &holders)?;
        Some(
            holders
                .into_iter()
                .map(|(holder, _)| holder)
                .zip(views)
                .collect(),
        )
    }

    /// Solve the actual result graph over the existing allocation call census.
    /// A forwarded call is a dependency on that exact callee's complete
    /// result receipt; it is never the callee's declared return type.
    fn returned_record(
        &self,
        checker: &mut Checker,
        function: P<Node>,
        literal: P<Node>,
        bindings: &HashSet<P<Node>>,
        call_owners: &HashMap<P<Node>, HashSet<P<Node>>>,
        returns: &mut HashMap<P<Node>, RecordReturn>,
    ) -> Option<()> {
        let mut active = HashSet::default();
        let mut pending = vec![ReturnWork::Enter(function)];
        while let Some(work) = pending.pop() {
            let (function, inputs) = match work {
                ReturnWork::Enter(function) => (function, None),
                ReturnWork::Exit(function, inputs) => (function, Some(inputs)),
            };
            if returns.contains_key(&function) {
                continue;
            }
            if let Some(inputs) = inputs {
                let mut source = None;
                let mut values = Vec::new();
                let mut forwarded = HashMap::default();
                for (value, input) in inputs {
                    let actual = match input {
                        ReturnedRecordInput::Source(root) => root,
                        ReturnedRecordInput::Call(callee) => {
                            let result = returns.get(&callee)?;
                            if !result.calls.contains(&value) {
                                return None;
                            }
                            forwarded.insert(value, callee);
                            result.source
                        }
                    };
                    if actual.binding().is_some_and(|binding| {
                        !bindings.contains(&binding) || !tsrs_ast::is_var_const(binding)
                    }) || source.replace(actual).is_some_and(|old| old != actual)
                    {
                        return None;
                    }
                    values.push(value);
                }
                returns.insert(
                    function,
                    RecordReturn {
                        function,
                        source: source?,
                        values,
                        calls: call_owners.get(&function)?.clone(),
                        forwarded,
                    },
                );
                active.remove(&function);
                continue;
            }
            if !(function.kind() == Kind::FunctionDeclaration
                || crate::check::nominal_behaviours::public_instance_method(checker, function))
                || crate::check::source::is_in_generic(function)
                || call_owners.get(&function)?.is_empty()
                || !active.insert(function)
            {
                return None;
            }
            let inputs = self.returned_record_inputs(checker, function, literal, call_owners)?;
            let dependencies: Vec<_> = inputs
                .iter()
                .filter_map(|(_, input)| match input {
                    ReturnedRecordInput::Call(callee) => Some(ReturnWork::Enter(*callee)),
                    ReturnedRecordInput::Source(_) => None,
                })
                .collect();
            pending.push(ReturnWork::Exit(function, inputs));
            pending.extend(dependencies);
        }
        Some(())
    }

    fn returned_record_inputs(
        &self,
        checker: &mut Checker,
        function: P<Node>,
        literal: P<Node>,
        call_owners: &HashMap<P<Node>, HashSet<P<Node>>>,
    ) -> Option<Vec<(P<Node>, ReturnedRecordInput)>> {
        self.returns
            .sites(checker, function)?
            .into_iter()
            .map(|site| {
                let value = tsrs_ast::skip_parentheses(site.expression()?);
                let input = if value.kind() == Kind::Identifier {
                    ReturnedRecordInput::Source(RecordRoot::Binding(
                        named(checker, value)?.value_declaration()?,
                    ))
                } else if value == literal {
                    ReturnedRecordInput::Source(RecordRoot::Allocation(literal))
                } else if value.kind() == Kind::CallExpression {
                    let callee = checker
                        .get_resolved_signature_exported(value)
                        .declaration()?;
                    if !call_owners.get(&callee)?.contains(&value) {
                        return None;
                    }
                    ReturnedRecordInput::Call(callee)
                } else {
                    return None;
                };
                Some((value, input))
            })
            .collect()
    }

    fn closed_return_execution(
        checker: &mut Checker,
        owner: P<Node>,
        bindings: &HashSet<P<Node>>,
        holders: &[(Holder, Vec<Step>)],
        observations: &HashSet<P<Node>>,
        returns: &HashMap<P<Node>, RecordReturn>,
        return_reads: &HashSet<P<Node>>,
    ) -> bool {
        // The full forward walk has already followed the exact closed calls.
        // No other cross-execution holder may borrow that proof.
        let return_calls: HashSet<_> = returns
            .values()
            .flat_map(|result| result.calls.iter().copied())
            .collect();
        let local = |checker: &mut Checker, read: P<Node>| {
            read.kind() == Kind::Identifier
                && named(checker, read)
                    .and_then(|symbol| symbol.value_declaration())
                    .is_some_and(|declaration| {
                        bindings.contains(&declaration)
                            && super::super::running_code(declaration)
                                == super::super::running_code(read)
                    })
        };
        !returns.is_empty()
            && holders.iter().all(|(holder, _)| match *holder {
                Holder::Binding(_) => true,
                Holder::Expression(expression) => {
                    super::super::running_code(expression) == Some(owner)
                        || return_reads.contains(&expression)
                        || return_calls.contains(&expression)
                        || local(checker, expression)
                }
            })
            && observations.iter().all(|&site| {
                super::super::running_code(site) == Some(owner)
                    // Only an actual selected member read has this receiver.
                    // Whole destructuring and spread are not selected
                    // accesses, and some observation nodes have no expression.
                    || !matches!(super::super::accessed_names(checker, site), super::super::Accessed::Any)
                        && site
                        .expression()
                        .map(tsrs_ast::skip_parentheses)
                        .is_some_and(|read| local(checker, read))
            })
    }

    /// A complete ordinary data allocation whose values are all primitive and
    /// whose holders leave it unchanged through this use. A bounded walk must
    /// not populate the cache of whole-lifetime proofs.
    pub(in crate::check) fn unchanged_primitive_record(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        literal: P<Node>,
        end: P<Node>,
    ) -> bool {
        whole::plain_container_properties(checker, literal).is_some_and(|properties| {
            properties
                .iter()
                .all(|&(_, value)| is_primitive_at(checker, value))
        }) && whole::follow(checker, nodes, &mut self.names, literal, Some(end))
            .is_some_and(|proof| proof.unchanged_except_omitted_calls(|_| false))
    }

    /// The same one allocation at every holder's value position. Projection
    /// through an array is the existing actual-content read, including the
    /// callback return places and all known writes, not its declared element type.
    pub fn record_component(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        literal: P<Node>,
    ) -> Option<RecordComponent> {
        let properties = plain_properties(literal)?;
        if !properties
            .iter()
            .all(|(_, value)| is_primitive_at(checker, *value))
        {
            return None;
        }
        self.read(checker, nodes);
        let proof = self.allocation(checker, nodes, literal)?;
        if proof.writes.any {
            return None;
        }
        let stores = proof.direct_stores()?.to_vec();
        if stores.iter().any(|store| store.target.is_none()) {
            return None;
        }
        let observations = proof.observations.iter().copied().collect();
        let holders: Vec<_> = proof
            .holders()
            .map(|(holder, path)| (holder, path.to_vec()))
            .collect();
        let views = self.same_record_holders(checker, nodes, literal, &holders)?;
        Some(RecordComponent {
            literal,
            holders,
            views,
            members: properties.into_iter().map(|(name, _)| name).collect(),
            observations,
            stores,
        })
    }

    /// Every value end followed from this allocation has exactly its actual
    /// origin, not merely a type accepting that layout.
    fn same_record_holders(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        literal: P<Node>,
        holders: &[(Holder, Vec<Step>)],
    ) -> Option<Vec<P<Type>>> {
        let exact = |objects: &HashSet<Object>| {
            objects.len() == 1 && objects.contains(&Object::Literal(literal))
        };
        for (holder, path) in holders {
            let place = match *holder {
                Holder::Binding(symbol) => Place::Binding(symbol),
                Holder::Expression(node) => Place::Value(node),
            };
            let incoming = self.incoming(checker, nodes, place)?.clone();
            let objects = match path.as_slice() {
                [] => incoming,
                [Step::Element] => {
                    let contents = self.contents(checker, nodes, incoming, None, true);
                    self.resolve(checker, nodes, contents.places.clone(), true);
                    self.joined(&contents)?
                }
                _ => return None,
            };
            if !exact(&objects) {
                return None;
            }
        }
        whole::holder_views(checker, nodes, &mut self.names, holders)
    }
}
