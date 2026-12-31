//! Which objects of this program an expression can hold: [`origin`] followed back through the
//! bindings that hand the value on, every write of them included, through the arguments and
//! results of the functions called by name and of the methods called on instances whose classes
//! are known, and out of the array and object literals whose
//! holders are all followed, with what those holders store in them ([`whole`]).

use super::{Accessed, Origin, Sink, Written, accessed_part, origin, sink, write_of};
use crate::check::called_body::function_of_name;
use crate::check::member_writes::{MemberWrite, WrittenNames, member_write, plain_properties};
use crate::check::shared_writes::flow::library::{CallbackResultHolders, CollectionCall, Method};
use crate::check::shared_writes::flow::whole::{self, Names, Writes, is_plain_container};
use crate::check::shared_writes::flow::{Holder, Step, member_name};
use crate::check::this_binding::{self, This};
use crate::check::{
    ArrayElementKind, Checker, HashMap, HashSet, Kind, Node, P, PayloadKind, Position, ShapeId,
    Type, ValueType, element_types,
};
use tsrs_ast::{NodeFlags, Symbol, SymbolFlags};

/// Actual return sites, including an explicit value-less return. The same
/// lexical census owns ordinary held results and checked owner result proofs.
pub(in crate::check) fn returned_expression(node: P<Node>) -> Option<(P<Node>, Option<P<Node>>)> {
    match node.kind() {
        Kind::ReturnStatement => {
            super::enclosing_function(node).map(|function| (function, node.expression()))
        }
        Kind::ArrowFunction => node
            .body()
            .filter(|body| body.kind() != Kind::Block)
            .map(|body| (node, Some(body))),
        _ => None,
    }
}

#[derive(Default)]
pub struct ReturnInventory {
    by_owner: HashMap<P<Node>, Vec<(P<Node>, bool)>>,
}
impl ReturnInventory {
    pub(in crate::check) fn new(nodes: &[P<Node>]) -> Self {
        let mut by_owner: HashMap<_, Vec<_>> = HashMap::default();
        for &node in nodes {
            if let Some((owner, value)) = returned_expression(node) {
                by_owner
                    .entry(owner)
                    .or_default()
                    .push((node, value.is_some()));
            }
        }
        Self { by_owner }
    }
    fn written_values(&self, function: P<Node>) -> Vec<Written> {
        self.by_owner
            .get(&function)
            .into_iter()
            .flatten()
            .filter_map(|&(site, _)| returned_expression(site)?.1.map(Written::Value))
            .collect()
    }
    pub fn sites(&self, checker: &mut Checker, function: P<Node>) -> Option<Vec<P<Node>>> {
        if function.body().is_none()
            || crate::check::function_timing::suspends(function)
            || checker.function_has_implicit_return(function)
        {
            return None;
        }
        let sites = self.by_owner.get(&function)?;
        sites
            .iter()
            .map(|&(site, value)| value.then_some(site))
            .collect()
    }
}

pub mod record_storage;
pub use record_storage::RecordComponent;
pub use record_storage::RecordRoot;
pub use record_storage::SelectedRecordMember;
/// An object of this program that an expression can hold.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Object {
    /// An instance that `new` made of this class itself, and of none below it.
    Instance(P<Node>),
    /// The class itself.
    Class(P<Node>),
    /// The object that this object literal made.
    Literal(P<Node>),
    /// The array that this array literal made.
    Array(P<Node>),
    /// The fresh ordinary array that an exact callback result role produced.
    CallbackArray(P<Node>),
    /// The empty `Map` of the default library that this `new` made.
    Map(P<Node>),
    /// The function that this function declaration, function expression or arrow function makes:
    /// the node whose body a call of it runs.
    Function(P<Node>),
}

/// A container origin must be the allocation made in this execution;
/// an element's own origin can be elsewhere.
fn owned_array_allocations(objects: &HashSet<Object>, owner: P<Node>) -> bool {
    !objects.is_empty() && objects.iter().all(|object| {
        matches!(*object, Object::Array(site) if super::running_code(site) == Some(owner))
    })
}

/// The objects an expression can hold; `None` where it may hold anything.
pub type Objects = Option<HashSet<Object>>;

/// A place whose objects an expression holds.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Place {
    Binding(P<Symbol>),
    /// What a function returns.
    Result(P<Node>),
    /// The value of an expression that a read takes a part of.
    Value(P<Node>),
    /// What a field of an instance is given, by the field's declaration. Why its own place: its
    /// writes are then read once, however many reads reach it.
    Field(P<Node>),
    /// What is taken out of a container.
    Read(Read),
}

/// A node that takes a part out of a container.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Read {
    /// A property access.
    Member(P<Node>),
    /// An element access.
    Element(P<Node>),
    /// A `for`-`of` statement, which takes out an element each turn.
    Each(P<Node>),
    /// A call of a property, which answers what the methods it reaches return, one value of a
    /// `Map` it is called on, or the element it takes out of an array.
    Call(P<Node>),
    /// A binding element, which takes a part out of what its pattern destructures.
    Bound(P<Node>),
    /// A call that hands each element of its array to the callback it spells.
    Visit(P<Node>),
    /// The elements of the actual arrays returned by an ordinary flatMap callback.
    FlattenedReturn(P<Node>),
}

impl Read {
    /// The place that holds the container.
    fn container(self) -> Option<Place> {
        match self {
            Self::Member(access) | Self::Element(access) => access.expression().map(Place::Value),
            Self::Each(statement) => Some(Place::Value(
                statement.as_for_in_or_of_statement().expression(),
            )),
            Self::Call(call) | Self::Visit(call) => tsrs_ast::skip_parentheses(call.expression()?)
                .expression()
                .map(Place::Value),
            Self::Bound(element) => destructured(element.parent()?.parent()?),
            Self::FlattenedReturn(callback) => Some(Place::Result(callback)),
        }
    }
}

/// The place whose objects the pattern of `holder`, a declaration or a binding element, takes apart.
fn destructured(holder: P<Node>) -> Option<Place> {
    if holder.kind() == Kind::BindingElement {
        Some(Place::Read(Read::Bound(holder)))
    } else if holder.kind() == Kind::VariableDeclaration {
        taken_by_loop(holder)?.or_else(|| holder.initializer().map(Place::Value))
    } else {
        None
    }
}

/// The loop that stores what it takes out of a container into the variable `declaration`; `None`
/// where something else than a `for`-`of` or an initializer fills it.
fn taken_by_loop(declaration: P<Node>) -> Option<Option<Place>> {
    // Why: a `for`-`in` loop and a `catch` store what no initializer spells.
    let list = declaration
        .parent()
        .filter(|list| list.kind() == Kind::VariableDeclarationList)?;
    let holder = list.parent()?;
    if holder.kind() == Kind::ForOfStatement
        && holder
            .as_for_in_or_of_statement()
            .await_modifier()
            .is_none()
    {
        Some(Some(Place::Read(Read::Each(holder))))
    } else {
        (holder.kind() == Kind::VariableStatement || holder.kind() == Kind::ForStatement)
            .then_some(None)
    }
}

/// What an expression holds by itself, and the places whose objects it holds too.
#[derive(Default)]
struct Parts {
    objects: HashSet<Object>,
    places: Vec<Place>,
    unknown: bool,
}

#[derive(Default)]
pub struct HeldObjects {
    /// What the program stores into each name after its declaration; read once.
    writes: Option<HashMap<P<Symbol>, Vec<Written>>>,
    declared: HashSet<P<Node>>,
    /// What each function returns; read with the writes.
    returns: ReturnInventory,
    /// Selected completion edges from this allocation's forward walk only.
    completions: HashMap<P<Node>, P<Node>>,
    /// Each place asked about, solved once.
    places: HashMap<Place, Objects>,
    pub names: Names,
    signatures: HashMap<P<Node>, ValueType>,
    field_storage: HashMap<P<Symbol>, ValueType>,
    /// What the program stores under each member name, on whatever object; read with the writes.
    fields: HashMap<String, Vec<Written>>,
    /// The member names the program writes; read once.
    written: Option<WrittenNames>,
    /// Each literal asked about, walked once; `None` where it is shared.
    proofs: HashMap<P<Node>, Option<whole::Allocation>>,
    /// Presence-only allocation walks, kept apart from the full write/escape answer.
    presence_proofs: HashMap<P<Node>, Option<whole::Allocation>>,
    record_aliases: HashMap<P<Node>, Option<record_storage::RecordAliasComponent>>,
    retained_methods: HashMap<P<Node>, Option<whole::RetainedMethods>>,
    /// Independent destination certificates must never share the spelled cache.
    destination_proofs: Option<Box<HeldObjects>>,
}

/// Each stored expression paired with every allocation that can reach it.
pub type ArrayElementOrigins = Vec<(P<Node>, Object)>;

/// A complete walk retains the operations of each allocation separately.
/// A transfer-bounded walk describes only the source side of the handoff.
#[derive(Default)]
pub struct ArrayComponent {
    pub sites: HashMap<P<Node>, Writes>,
    pub observations: HashSet<P<Node>>,
    pub holders: HashSet<Holder>,
    pub members: HashMap<(Holder, Vec<String>), HashSet<Object>>,
    pub results: HashSet<(P<Node>, Vec<String>)>,
    pub signatures: HashMap<P<Node>, ValueType>,
    signature_routes: HashMap<P<Node>, P<Node>>,
    signature_calls: HashSet<P<Node>>,
    field_has_stores: bool,
    pub fields: HashMap<P<Symbol>, ValueType>,
}

pub struct ArrayLayoutDomain<'a> {
    pub records: &'a crate::check::records::Records,
    pub tuple_view: Option<ShapeId>,
}

pub enum TupleLifetime {
    Local,
    Module(HashSet<P<Node>>),
}

pub struct TupleDemand {
    pub reference: P<Node>,
    pub destination: P<Node>,
    pub source: P<Type>,
    pub target: P<Type>,
}

pub struct DirectTuple {
    pub keep_array: bool,
    pub record_field: Option<P<Node>>,
    pub literals: Vec<P<Node>>,
    pub locals: Vec<P<Node>>,
    pub record_locals: Vec<P<Node>>,
    pub positions: Vec<P<Node>>,
    pub record_keys: Vec<P<Node>>,
    pub signature_views: Vec<P<Node>>,
}

impl ArrayComponent {
    /// The direct lexical local names of a closed array component. Nested
    /// member, parameter, field and result transport are separate boundaries.
    pub fn local_bindings(&self) -> Option<Vec<P<Node>>> {
        if !self.members.is_empty()
            || !self.results.is_empty()
            || !self.fields.is_empty()
            || !self.signatures.is_empty()
        {
            return None;
        }
        self.holders
            .iter()
            .filter_map(|holder| match holder {
                Holder::Binding(symbol) => Some(symbol.value_declaration().filter(|node| {
                    node.kind() == Kind::VariableDeclaration
                        && (tsrs_ast::is_var_const(*node) || tsrs_ast::is_var_let(*node))
                })),
                Holder::Expression(_) => None,
            })
            .collect()
    }

    /// All receiver observations of the same closed array storage.
    pub fn observations(&self) -> impl Iterator<Item = P<Node>> + '_ {
        self.observations.iter().copied()
    }

    pub fn allocations(&self) -> impl Iterator<Item = P<Node>> + '_ {
        self.sites.keys().copied()
    }

    /// The complete incoming sites and the direct stores the same allocation
    /// walk could list. Each site must answer before a common layout is chosen.
    pub(in crate::check) fn direct_store_sites(
        &self,
    ) -> impl Iterator<Item = Option<(P<Node>, &[whole::StoredWrite])>> {
        self.sites
            .iter()
            .map(|(&site, writes)| Some((site, writes.direct_stores()?)))
    }

    /// A returned container is owned by this execution only when every
    /// allocation and actual holder lives there. An element may itself
    /// originate outside; that is a separate identity question. A container
    /// passed to another execution needs its own boundary-storage proof.
    pub fn within_execution(&self, owner: P<Node>) -> bool {
        if self
            .sites
            .keys()
            .any(|&site| super::running_code(site) != Some(owner))
            || !self.results.is_empty()
            || !self.fields.is_empty()
            || !self.signatures.is_empty()
            || self
                .observations
                .iter()
                .any(|&site| super::running_code(site) != Some(owner))
        {
            return false;
        }
        self.holders
            .iter()
            .copied()
            .chain(self.members.keys().map(|(holder, _)| *holder))
            .all(|holder| whole::holder_execution(holder) == Some(owner))
    }

    /// An array payload shared by allocations, bindings, fields, signatures and reads. Every
    /// receiver of a followed array operation must itself have this payload.
    /// A target beyond the handoff can differ only when the source is never observed again.
    pub fn array_layout(
        &self,
        checker: &mut Checker,
        mut allocated: impl FnMut(&mut Checker, P<Node>) -> Option<ArrayElementKind>,
        mut local: impl FnMut(&mut Checker, P<Symbol>) -> Option<ValueType>,
        mut record: impl FnMut(&mut Checker, P<Node>) -> Option<ValueType>,
        domain: ArrayLayoutDomain<'_>,
        mut storage: impl FnMut(&mut Checker, P<Type>, Position) -> Option<ValueType>,
    ) -> Option<ArrayElementKind> {
        // A contextual literal may be allocated with a different layout than its
        // inferred type suggests. Read the allocation decision itself.
        let mut layout = None;
        for &site in self.sites.keys() {
            let element = allocated(checker, site)?;
            if layout
                .replace(element)
                .is_some_and(|other| other != element)
            {
                return None;
            }
        }
        let layout = layout?;
        let require = |mut value: ValueType, path: &[String], local_view: bool| {
            if !path.is_empty() && (value.null || value.undefined) {
                return None;
            }
            for key in path {
                let PayloadKind::Object(shape) = value.payload? else {
                    return None;
                };
                let field = domain.records.shapes.get(&shape)?.field_named(key)?;
                if field.may_be_absent() || field.ty.null || field.ty.undefined {
                    return None;
                }
                value = field.ty;
            }
            (value.payload == Some(PayloadKind::Array(layout))
                || local_view
                    && path.is_empty()
                    && !value.nullable()
                    && domain
                        .tuple_view
                        .is_some_and(|shape| value == ValueType::object(shape)))
            .then_some(())
        };
        let direct = self.holders.iter().map(|&holder| (holder, &[][..]));
        let nested = self
            .members
            .keys()
            .map(|(holder, path)| (*holder, path.as_slice()));
        for (holder, path) in direct.chain(nested) {
            let value = match holder {
                Holder::Expression(node) if path.is_empty() && self.sites.contains_key(&node) => {
                    continue;
                }
                Holder::Expression(node) if node.kind() == Kind::ObjectLiteralExpression => {
                    record(checker, node)?
                }
                Holder::Expression(node) => {
                    let ty = element_types::type_at(checker, node);
                    storage(checker, ty, Position::Local)?
                }
                Holder::Binding(symbol)
                    if tsrs_ast::is_parameter_declaration(symbol.value_declaration()?) =>
                {
                    if let Some(&value) = self.signatures.get(&symbol.value_declaration()?) {
                        require(value, path, true)?;
                    }
                    let ty = element_types::symbol_type(checker, symbol);
                    storage(checker, ty, Position::Signature)?
                }
                Holder::Binding(symbol)
                    if symbol.value_declaration()?.kind() == Kind::PropertyDeclaration =>
                {
                    *self.fields.get(&symbol)?
                }
                // A const with a union annotation can use its initializer's carrier.
                Holder::Binding(symbol) => local(checker, symbol)?,
            };
            let local_view = match holder {
                Holder::Binding(symbol) => symbol.value_declaration().is_some_and(|node| {
                    node.kind() == Kind::VariableDeclaration || self.signatures.contains_key(&node)
                }),
                Holder::Expression(_) => true,
            };
            require(value, path, local_view)?;
        }
        for &(function, ref path) in &self.results {
            let closed_signature = self.signatures.contains_key(&function);
            if let Some(&value) = self.signatures.get(&function) {
                require(value, path, true)?;
            }
            let ty = element_types::return_type(function).unwrap_or_else(|| {
                let signature = checker.get_signature_from_declaration_exported(function);
                checker.get_return_type_of_signature_exported(signature)
            });
            require(
                storage(checker, ty, Position::Signature)?,
                path,
                closed_signature,
            )?;
        }
        Some(layout)
    }

    /// A class field initializer can run repeatedly. Its receivers must all
    /// project the same declaration and observe one module allocation.
    pub fn field_tuple(
        &self,
        checker: &mut Checker,
        complete: &Self,
        reference: P<Node>,
        destination: P<Node>,
        target: P<Type>,
    ) -> Option<DirectTuple> {
        let owner = super::running_code(reference)?;
        let literal = *self.sites.keys().next()?;
        let allocation_owner = super::running_code(literal)?;
        if destination.kind() != Kind::PropertyDeclaration
            || owner != destination
            || !self.members.is_empty()
            || complete.members.is_empty()
            || !self.fields.is_empty()
            || !self.results.is_empty()
            || allocation_owner.kind() != Kind::SourceFile
        {
            return None;
        }
        for (holder, path) in complete.members.keys() {
            let [key] = path.as_slice() else {
                return None;
            };
            let ty = match *holder {
                Holder::Binding(binding) => element_types::symbol_type(checker, binding),
                Holder::Expression(node) => element_types::type_at(checker, node),
            };
            let member = checker.get_property_of_type_exported(ty, key)?;
            if member.declarations() != [destination] {
                return None;
            }
        }
        if self.sites.len() != 1
            || complete.sites.len() != 1
            || !complete.sites.contains_key(&literal)
            || self.results != complete.results
            || self.fields != complete.fields
            || !self.holders.is_subset(&complete.holders)
        {
            return None;
        }
        let source = element_types::type_at(checker, reference);
        let mut locals = Vec::new();
        let mut positions = Vec::new();
        let mut record_keys = Vec::new();
        let mut record_locals = Vec::new();
        for &holder in &complete.holders {
            let before = self.holders.contains(&holder);
            let node = match holder {
                Holder::Binding(binding) => {
                    let declaration = binding.value_declaration()?;
                    if declaration.kind() != Kind::VariableDeclaration
                        || !tsrs_ast::is_var_const(declaration)
                        || super::running_code(declaration)? != allocation_owner
                        || (!before && super::running_code(declaration)? != owner)
                    {
                        return None;
                    }
                    if before {
                        if element_types::symbol_type(checker, binding) != source {
                            return None;
                        }
                        locals.push(declaration.name()?);
                    } else {
                        if element_types::symbol_type(checker, binding) != target {
                            return None;
                        }
                        record_locals.push(declaration.name()?);
                    }
                    continue;
                }
                Holder::Expression(node) => node,
            };
            if node == literal || node == reference {
                continue;
            }
            let ty = element_types::type_at(checker, node);
            let wrapper = crate::wrappers::is_outer_expression(node, crate::wrappers::ANY);
            let expected = if before { source } else { target };
            let handoff = wrapper
                && crate::wrappers::skip_outer_expressions(node, crate::wrappers::ANY) == reference;
            let held = !before && matches!(origin(node), Origin::Held);
            if (!wrapper && node.kind() != Kind::Identifier && !held)
                || (ty != expected && !(handoff && ty == source))
            {
                return None;
            }
            match sink(node) {
                Sink::Compared => {}
                Sink::Through(parent)
                    if crate::wrappers::is_outer_expression(parent, crate::wrappers::ANY) => {}
                // A pattern projects positions without adding a whole-object binding.
                Sink::Initializes(declaration)
                    if before
                        || (declaration.kind() == Kind::VariableDeclaration
                            && declaration.name()?.kind() == Kind::Identifier) => {}
                Sink::Element(access) if access.question_dot_token().is_none() => {
                    let key = access.as_element_access_expression().argument_expression();
                    if key.kind() != Kind::NumericLiteral {
                        return None;
                    }
                    if before {
                        positions.push(key);
                    } else {
                        record_keys.push(key);
                    }
                }
                Sink::Member(access) if !before => {
                    let name = access.as_property_access_expression().name();
                    record_keys.push(name);
                }
                _ => return None,
            }
        }
        Some(DirectTuple {
            keep_array: false,
            record_field: Some(destination.name()?),
            literals: vec![literal],
            locals,
            positions,
            record_keys,
            record_locals,
            signature_views: Vec::new(),
        })
    }

    /// Whether this exact source occurrence belongs to the complete allocation
    /// component, independent of which read started the walk.
    pub fn contains_reference(&self, node: P<Node>) -> bool {
        self.holders.contains(&Holder::Expression(node))
    }
    pub fn references(&self) -> impl Iterator<Item = P<Node>> + '_ {
        self.holders.iter().filter_map(|holder| match *holder {
            Holder::Expression(node) => Some(node),
            Holder::Binding(_) => None,
        })
    }

    /// A module initializer and every holder and observer must belong to
    /// one closed lifetime. A retained field or signature has its own proof.
    pub fn module_lifetime(
        &self,
        checker: &mut Checker,
        census: &mut crate::check::module_evaluation::Observers<'_>,
    ) -> Option<TupleLifetime> {
        let Some(site) = self
            .allocations()
            .find(|&site| super::running_code(site).is_some_and(tsrs_ast::is_source_file))
        else {
            return Some(TupleLifetime::Local);
        };
        let writes = self.sites.get(&site)?;
        if self.sites.len() != 1
            || !known_container_stores(writes, false)
            || writes.deleted_any
            || !writes.deleted.is_empty()
            || !self.members.is_empty()
            || !self.fields.is_empty()
            || !self.signatures.is_empty()
            || !self.signature_routes.is_empty()
            || !self.results.is_empty()
        {
            return None;
        }
        let file = super::running_code(site)?;
        let mut executions = HashSet::default();
        let mut bound = false;
        for &holder in &self.holders {
            let owner = whole::holder_execution(holder)?;
            executions.insert(owner);
            if let Holder::Binding(symbol) = holder
                && owner == file
            {
                let declaration =
                    census.binding(checker, symbol, |use_| self.contains_reference(use_))?;
                bound |= crate::wrappers::skip_outer_expressions(
                    declaration.initializer()?,
                    crate::wrappers::ANY,
                ) == site;
            }
        }
        if !bound {
            return None;
        }
        for access in self.observations() {
            executions.insert(super::running_code(access)?);
        }
        census.close(checker, file, &executions)?;
        Some(TupleLifetime::Module(executions))
    }

    /// The destination already identified during the complete allocation walk.
    pub fn tuple_destination(&self, node: P<Node>) -> Option<P<Node>> {
        match sink(node) {
            Sink::Initializes(declaration) => Some(declaration),
            Sink::Argument(_) | Sink::Returned(Some(_)) => {
                self.signature_routes.get(&node).copied()
            }
            _ => None,
        }
    }

    /// All known conversion demands share the same logical source/target domain.
    /// Classify actual holders by their domain, never by their position before
    /// or after a chosen conversion use. Signatures and held paths retain the
    /// existing checked array physical layout; pure local components can select
    /// the record at every allocation.
    pub fn preselected_tuple(
        &self,
        checker: &mut Checker,
        demands: &[TupleDemand],
        lifetime: TupleLifetime,
    ) -> Option<DirectTuple> {
        let closed_signatures = !self.signature_routes.is_empty();
        let mut owners = match lifetime {
            TupleLifetime::Local => {
                let owner = super::running_code(demands.first()?.reference)?;
                if !tsrs_ast::is_function_like_declaration(owner) {
                    return None;
                }
                HashSet::from_iter([owner])
            }
            TupleLifetime::Module(owners) => owners,
        };
        if closed_signatures {
            for demand in demands {
                owners.insert(super::running_code(demand.reference)?);
            }
            for &call in &self.signature_calls {
                owners.insert(super::running_code(call)?);
            }
            for &signature in self.signatures.keys() {
                let execution = if signature.kind() == Kind::Parameter {
                    signature.parent()?
                } else {
                    signature
                };
                owners.insert(execution);
            }
        }
        let within =
            |node| super::running_code(node).is_some_and(|execution| owners.contains(&execution));
        let sources: HashSet<_> = demands.iter().map(|demand| demand.source).collect();
        let targets: HashSet<_> = demands.iter().map(|demand| demand.target).collect();
        if sources.is_empty()
            || !sources.is_disjoint(&targets)
            || demands.iter().any(|demand| {
                !within(demand.reference)
                    || !self.contains_reference(demand.reference)
                    || !(demand.destination.kind() == Kind::VariableDeclaration
                        || self.signatures.contains_key(&demand.destination))
            })
        {
            return None;
        }
        let keep_array = !self.members.is_empty()
            || !self.results.is_empty()
            || !self.fields.is_empty()
            || !self.signatures.is_empty();
        let literals: Vec<_> = self.allocations().collect();
        // A closed signature relates every incoming allocation and return.
        // Without complete route evidence retain the one-site held boundary.
        if literals.is_empty()
            || keep_array && literals.len() != 1 && (!closed_signatures || self.field_has_stores)
            || literals.iter().any(|literal| {
                literal.kind() != Kind::ArrayLiteralExpression || (!keep_array && !within(*literal))
            })
        {
            return None;
        }
        let mut plan = DirectTuple {
            keep_array,
            record_field: None,
            literals,
            locals: Vec::new(),
            record_locals: Vec::new(),
            positions: Vec::new(),
            record_keys: Vec::new(),
            signature_views: Vec::new(),
        };
        let mut destinations = HashSet::default();
        for &holder in &self.holders {
            match holder {
                Holder::Binding(binding) => {
                    let declaration = binding.value_declaration()?;
                    let ty = element_types::symbol_type(checker, binding);
                    if self.fields.contains_key(&binding) {
                        if !keep_array || !sources.contains(&ty) {
                            return None;
                        }
                        continue;
                    }
                    if self.signatures.contains_key(&declaration) {
                        if !keep_array {
                            return None;
                        }
                        if targets.contains(&ty) {
                            destinations.insert(declaration);
                            plan.signature_views.push(declaration);
                        } else if !sources.contains(&ty) {
                            return None;
                        }
                        continue;
                    }
                    if declaration.kind() != Kind::VariableDeclaration
                        || !tsrs_ast::is_var_const(declaration)
                    {
                        return None;
                    }
                    if sources.contains(&ty) {
                        if !keep_array && !within(declaration) {
                            return None;
                        }
                        plan.locals.push(declaration.name()?);
                    } else if targets.contains(&ty) && within(declaration) {
                        destinations.insert(declaration);
                        plan.record_locals.push(declaration.name()?);
                    } else {
                        return None;
                    }
                }
                Holder::Expression(node) => {
                    if self.sites.contains_key(&node) {
                        continue;
                    }
                    let ty = element_types::type_at(checker, node);
                    let source = sources.contains(&ty);
                    if !source && !targets.contains(&ty) || !(source && keep_array) && !within(node)
                    {
                        return None;
                    }
                    let flow = super::answered_operands(node).is_some();
                    if node.kind() != Kind::Identifier
                        && !flow
                        && !(source && keep_array && matches!(origin(node), Origin::Held))
                        && !self.signature_calls.contains(&node)
                    {
                        return None;
                    }
                    match sink(node) {
                        Sink::Compared => {}
                        Sink::Property { .. } | Sink::Returned(Some(_)) if source && keep_array => {
                        }
                        Sink::Argument(_) | Sink::Returned(Some(_))
                            if self.signature_routes.contains_key(&node) => {}
                        Sink::Through(parent)
                            if super::answered_operands(parent).is_some_and(|operands| {
                                operands.iter().any(|(operand, _)| *operand == node)
                            }) => {}
                        Sink::Initializes(declaration)
                            if source
                                || declaration.kind() == Kind::VariableDeclaration
                                    && declaration.name()?.kind() == Kind::Identifier => {}
                        Sink::Element(access) if access.question_dot_token().is_none() => {
                            let key = access.as_element_access_expression().argument_expression();
                            if key.kind() != Kind::NumericLiteral {
                                return None;
                            }
                            if source {
                                plan.positions.push(key);
                            } else {
                                plan.record_keys.push(key);
                            }
                        }
                        Sink::Member(access) if !source => {
                            if keep_array && write_of(access).is_some() {
                                return None;
                            }
                            plan.record_keys
                                .push(access.as_property_access_expression().name());
                        }
                        _ => return None,
                    }
                }
            }
        }
        for &(function, ref path) in &self.results {
            if !path.is_empty() || !self.signatures.contains_key(&function) {
                continue;
            }
            let ty = element_types::return_type(function).unwrap_or_else(|| {
                let signature = checker.get_signature_from_declaration_exported(function);
                checker.get_return_type_of_signature_exported(signature)
            });
            if targets.contains(&ty) {
                destinations.insert(function);
                plan.signature_views.push(function);
            }
        }
        demands
            .iter()
            .all(|demand| destinations.contains(&demand.destination))
            .then_some(plan)
    }

    /// One syntactic use in a loop or a nested function can take the same object repeatedly.
    pub fn transferred(&self, binding: P<Symbol>, reference: P<Node>) -> Option<P<Node>> {
        let declaration = binding.value_declaration()?;
        if declaration.kind() != Kind::VariableDeclaration
            || !declaration.parent()?.flags().contains(NodeFlags::Const)
            || !runs_once_after(reference, declaration)
        {
            return None;
        }
        let literal = declaration.initializer()?;
        (self.sites.len() == 1
            && self.sites.contains_key(&literal)
            && self.members.is_empty()
            && self.results.is_empty()
            && self.holders
                == [
                    Holder::Expression(literal),
                    Holder::Binding(binding),
                    Holder::Expression(reference),
                ]
                .into_iter()
                .collect())
        .then_some(literal)
    }
}

impl HeldObjects {
    /// Reuse the actual closed ordinary result invocation census already
    /// authenticated by the source registration. No separate result authority.
    pub(in crate::check) fn with_result_names(names: Names) -> Self {
        Self {
            names,
            ..Self::default()
        }
    }

    /// Receiver/holder proofs used to establish a closed invocation census
    /// have an independent cache and cannot consume that census in reverse.
    pub(in crate::check) fn for_invocation_proof() -> Self {
        Self {
            names: Names::for_invocation_proof(),
            ..Self::default()
        }
    }

    pub(in crate::check) fn boxed_invocation_proof() -> Box<Self> {
        Box::new(Self::for_invocation_proof())
    }

    pub fn with_behaviour_storage(
        checker: &mut Checker,
        nodes: &[P<Node>],
        source: &str,
        facts: &crate::check::ObjectFacts,
        fields: &[(P<Node>, u32)],
        calls: &crate::check::ProjectCalls,
    ) -> Self {
        use crate::check::SourceOffset;
        use crate::files::GlobalPosition as _;
        let mut objects = Self::default();
        let root = |checker: &mut Checker, member: P<Node>| -> Option<()> {
            let class = member
                .parent()
                .filter(|node| node.kind() == Kind::ClassDeclaration)?;
            let start = class.name()?.global_pos()?;
            let identity = SourceOffset(tsrs_scanner::skip_trivia(source, start));
            (facts
                .written_behaviours
                .get(&identity)
                .is_some_and(|written| written.decorated && written.based)
                && class.decorators().len() == 1
                && crate::check::inheritance::below(checker, nodes, class).is_empty())
            .then_some(())
        };
        for &(field, offset) in fields {
            if let Some(&storage) = facts.field_types.get(&SourceOffset(offset))
                && match storage.payload {
                    Some(PayloadKind::Array(_)) => true,
                    Some(PayloadKind::Object(shape)) => {
                        !facts.source_object_shapes.contains(&shape)
                    }
                    _ => false,
                }
                && root(checker, field).is_some()
                && let Some(symbol) = objects.names.bind_field(checker, nodes, field)
            {
                objects.field_storage.insert(symbol, storage);
            }
        }
        for &method in nodes {
            if method.kind() != Kind::MethodDeclaration {
                continue;
            }
            let Some(start) = method.name().and_then(|name| name.global_pos()) else {
                continue;
            };
            let offset = tsrs_scanner::skip_trivia(source, start);
            if let Some(signature) = calls.method_signatures.get(&SourceOffset(offset))
                && (matches!(
                    signature.return_kind,
                    crate::check::ReturnKind::Value(value)
                        if matches!(value.payload, Some(PayloadKind::Array(_) | PayloadKind::Object(_)))
                ) || signature.parameters.iter().any(|slot| {
                    matches!(
                        slot.ty.payload,
                        Some(PayloadKind::Array(_) | PayloadKind::Object(_))
                    )
                }))
                && signature.parameters.len() == method.parameters().len()
                && root(checker, method).is_some()
                && objects
                    .names
                    .bind_method(checker, nodes, method, |call| {
                        crate::site::Site::of_tsrs_call(source, call)
                            .and_then(|site| calls.method_calls.get(&site))
                            == Some(&crate::hir::FunctionId(offset))
                    })
                    .is_some()
            {
                if let crate::check::ReturnKind::Value(value) = signature.return_kind
                    && matches!(
                        value.payload,
                        Some(PayloadKind::Array(_) | PayloadKind::Object(_))
                    )
                {
                    objects.signatures.insert(method, value);
                }
                for (&parameter, slot) in method.parameters().iter().zip(&signature.parameters) {
                    objects.signatures.insert(parameter, slot.ty);
                }
            }
        }
        objects
    }

    /// The objects `expression` can hold, its value being neither `null` nor `undefined`; `nodes`
    /// are those of the whole program.
    pub fn of(&mut self, checker: &mut Checker, nodes: &[P<Node>], expression: P<Node>) -> Objects {
        self.answer(checker, nodes, expression, true)
    }

    fn answer(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        expression: P<Node>,
        proofs: bool,
    ) -> Objects {
        self.read(checker, nodes);
        let root = self.parts(checker, nodes, &[Written::Value(expression)]);
        self.resolve(checker, nodes, root.places.clone(), proofs);
        self.joined(&root)
    }

    fn resolve(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        mut pending: Vec<Place>,
        proofs: bool,
    ) {
        let mut unsolved = HashMap::default();
        // Why in rounds: what a read takes out is known only once its container is, and the
        // container can hang on what is read. Each round only adds to what the reads hold.
        loop {
            self.collect(checker, nodes, &mut unsolved, &mut pending);
            self.solve(&unsolved);
            let reads: Vec<_> = unsolved
                .keys()
                .filter_map(|&place| match place {
                    Place::Read(read) => Some(read),
                    Place::Binding(_) | Place::Result(_) | Place::Value(_) | Place::Field(_) => {
                        None
                    }
                })
                .collect();
            let mut grown = false;
            for read in reads {
                let parts = self.taken(checker, nodes, read, proofs);
                if parts.size() != unsolved[&Place::Read(read)].size() {
                    grown = true;
                    pending.extend_from_slice(&parts.places);
                    unsolved.insert(Place::Read(read), parts);
                }
            }
            if !grown {
                break;
            }
        }
    }

    pub(in crate::check) fn bind_scalar_tuple_reads(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        library: &crate::check::host_registry::LibraryDeclarations,
    ) {
        self.names.bind_scalar_tuple_reads(checker, nodes, library);
    }

    pub fn connected_arrays(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        reference: P<Node>,
        end: Option<P<Node>>,
    ) -> Option<ArrayComponent> {
        self.read(checker, nodes);
        let mut pending: Vec<_> = self
            .incoming(checker, nodes, Place::Value(reference))?
            .iter()
            .copied()
            .collect();
        let mut component = ArrayComponent::default();
        while let Some(object) = pending.pop() {
            let site = match object {
                Object::Array(site) => site,
                Object::Literal(_)
                | Object::CallbackArray(_)
                | Object::Class(_)
                | Object::Instance(_)
                | Object::Map(_)
                | Object::Function(_) => return None,
            };
            if component.sites.contains_key(&site) {
                continue;
            }
            // A walk cut short at a transfer cannot answer a whole-object write query.
            let allocation = whole::follow(checker, nodes, &mut self.names, site, end)?;
            component.observations.extend(&allocation.observations);
            for (holder, path) in allocation.holders() {
                let keys = path
                    .iter()
                    .map(|step| match step {
                        Step::Member(key) => Some(key.clone()),
                        _ => None,
                    })
                    .collect::<Option<Vec<_>>>()?;
                let place = match holder {
                    Holder::Binding(symbol) => {
                        if let Some(&storage) = self.field_storage.get(&symbol) {
                            if !matches!(
                                (storage.payload?, path),
                                (PayloadKind::Array(_), []) | (PayloadKind::Object(_), [_, ..])
                            ) {
                                return None;
                            }
                            if component.fields.insert(symbol, storage).is_none()
                                && !component.field_has_stores
                            {
                                component.field_has_stores = self
                                    .names
                                    .field_uses(symbol)?
                                    .iter()
                                    .any(|&access| write_of(access).is_some());
                            }
                        }
                        if let Some(parameter) = symbol.value_declaration()
                            && let Some(&storage) = self.signatures.get(&parameter)
                        {
                            component.signatures.insert(parameter, storage);
                        }
                        Place::Binding(symbol)
                    }
                    Holder::Expression(node) => {
                        if path.is_empty() && Some(node) != end {
                            match sink(node) {
                                Sink::Argument(call) => {
                                    if let Some(parameter) =
                                        self.names.method_target(call).and_then(|method| {
                                            method
                                                .parameters()
                                                .get(whole::position_of(call, node)?)
                                                .copied()
                                        })
                                        && self.signatures.contains_key(&parameter)
                                    {
                                        component.signature_routes.insert(node, parameter);
                                    }
                                }
                                Sink::Returned(Some(function))
                                    if self.signatures.contains_key(&function) =>
                                {
                                    component.signature_routes.insert(node, function);
                                }
                                _ => {}
                            }
                            if let Some(method) = self.names.method_target(node)
                                && self.signatures.contains_key(&method)
                            {
                                component.signature_calls.insert(node);
                            }
                        }
                        if Some(node) != end
                            && let Sink::Returned(Some(function)) = sink(node)
                            && component.results.insert((function, keys.clone()))
                        {
                            if let Some(&value) = self.signatures.get(&function) {
                                component.signatures.insert(function, value);
                            }
                            // A call may discard the result. The signature still joins
                            // every return at this path, independently of sibling fields.
                            pending.extend(self.incoming_member(
                                checker,
                                nodes,
                                Place::Result(function),
                                &keys,
                            )?);
                        }
                        Place::Value(node)
                    }
                };
                if !path.is_empty() {
                    let incoming = match component.members.entry((holder, keys)) {
                        std::collections::hash_map::Entry::Occupied(entry) => entry.into_mut(),
                        std::collections::hash_map::Entry::Vacant(entry) => {
                            let inputs =
                                self.incoming_member(checker, nodes, place, &entry.key().1)?;
                            pending.extend(&inputs);
                            entry.insert(inputs)
                        }
                    };
                    if !incoming.contains(&object) {
                        return None;
                    }
                    continue;
                }
                let incoming = self.incoming(checker, nodes, place)?;
                if !incoming.contains(&object) {
                    return None;
                }
                if component.holders.insert(holder) {
                    pending.extend(incoming);
                }
            }
            component.sites.insert(site, allocation.writes);
        }
        component
            .holders
            .contains(&Holder::Expression(reference))
            .then_some(component)
    }

    /// The actual elements written into a closed, bounded array component.
    /// The transfer ends at the consumer; it cannot publish a whole-object
    /// answer about the destination. Holes are not stored values.
    pub fn array_component_with_elements(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        reference: P<Node>,
    ) -> Option<(ArrayComponent, HashSet<Object>)> {
        let (component, inputs) =
            self.connected_array_elements(checker, nodes, reference, Some(reference))?;
        Some((
            component,
            inputs.into_iter().map(|(_, origin)| origin).collect(),
        ))
    }

    /// With no transfer boundary, include stores through every destination alias.
    pub fn connected_array_elements(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        reference: P<Node>,
        end: Option<P<Node>>,
    ) -> Option<(ArrayComponent, ArrayElementOrigins)> {
        let component = self.connected_arrays(checker, nodes, reference, end)?;
        let mut inputs = Vec::new();
        for (&literal, writes) in &component.sites {
            inputs.extend(literal_array_elements(literal));
            inputs.extend(stored_array_elements(writes)?);
        }
        let mut elements = Vec::new();
        let mut seen = HashSet::default();
        for input in inputs {
            let Written::Value(input) = input else {
                return None;
            };
            if !seen.insert(input) {
                continue;
            }
            let origins = self.of(checker, nodes, input)?;
            if origins.is_empty() {
                return None;
            }
            elements.extend(origins.into_iter().map(|origin| (input, origin)));
        }
        Some((component, elements))
    }

    /// Even a binding never read can join distinct containers at the same member.
    fn incoming_member(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        place: Place,
        path: &[String],
    ) -> Objects {
        // An intermediate record can itself be replaced without the leaf ever being read.
        let mut current = self.incoming(checker, nodes, place)?.clone();
        for key in path {
            let mut next = HashSet::default();
            for container in current {
                if let Object::Instance(class) = container {
                    let declaration = self.field(checker, nodes, class, key)?;
                    next.extend(self.incoming(checker, nodes, Place::Field(declaration))?);
                    continue;
                }
                let Object::Literal(literal) = container else {
                    return None;
                };
                for input in self.member_inputs(checker, nodes, literal, key)? {
                    let objects = self.incoming(checker, nodes, Place::Value(input))?;
                    if objects.is_empty() {
                        return None;
                    }
                    next.extend(objects);
                }
            }
            current = next;
        }
        Some(current)
    }

    /// The container from which this binding reads, including a nested pattern.
    pub(in crate::check) fn binding_container(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        element: P<Node>,
    ) -> Objects {
        self.read(checker, nodes);
        self.incoming(checker, nodes, Read::Bound(element).container()?)
            .cloned()
    }

    fn incoming(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        place: Place,
    ) -> Option<&HashSet<Object>> {
        if !self.places.contains_key(&place) {
            self.resolve(checker, nodes, vec![place], true);
        }
        self.places.get(&place)?.as_ref()
    }

    /// [`Self::of`] from what the program spells alone, a part read out of a literal container
    /// being unknown. Why: a proof that asks it would otherwise need the proof of that container,
    /// which can be itself. An instance asked this is asked nothing else, as `places` keeps the
    /// answers.
    pub(in crate::check) fn spelled(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        expression: P<Node>,
    ) -> Objects {
        self.answer(checker, nodes, expression, false)
    }

    /// A callback-created array is a destination only after the ordinary
    /// backward origin proof authenticates the call and the receiver, and the
    /// entire result has listed stores. Nested allocation walks use spelled
    /// destinations alone: no result certificate can assume itself, directly
    /// or through an alias or another call.
    pub(in crate::check) fn callback_destinations(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        receiver: P<Node>,
    ) -> Objects {
        let proofs = self.destination_proofs.get_or_insert_with(|| {
            Box::new(Self {
                names: Names::for_destination_proof(),
                ..Self::default()
            })
        });
        let objects = proofs.of(checker, nodes, receiver)?;
        if objects.is_empty() {
            return None;
        }
        for object in &objects {
            let Object::CallbackArray(site) = *object else {
                return None;
            };
            proofs.known_stores(checker, nodes, site)?;
        }
        Some(objects)
    }

    /// The returned expression spells only arrays allocated in this execution.
    /// This does not publish a complete holder/layout answer: the caller still
    /// follows actual stores and the checked registration closes the component.
    pub(in crate::check) fn spelled_owned_array(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        expression: P<Node>,
        owner: P<Node>,
    ) -> bool {
        self.spelled(checker, nodes, expression)
            .is_some_and(|objects| owned_array_allocations(&objects, owner))
    }

    /// Reads what each pending place, and each it names, spells by itself.
    fn collect(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        unsolved: &mut HashMap<Place, Parts>,
        pending: &mut Vec<Place>,
    ) {
        while let Some(place) = pending.pop() {
            if self.places.contains_key(&place) || unsolved.contains_key(&place) {
                continue;
            }
            let parts = match place {
                Place::Binding(binding) => match self.definitions(checker, nodes, binding) {
                    Some((definitions, taken)) => {
                        let mut parts = self.parts(checker, nodes, &definitions);
                        parts.places.extend(taken);
                        parts
                    }
                    None => Parts::unknown(),
                },
                Place::Result(function) => {
                    let returned = self.returns.written_values(function);
                    self.parts(checker, nodes, &returned)
                }
                Place::Value(value) => self.parts(checker, nodes, &[Written::Value(value)]),
                Place::Field(declaration) => self.field_parts(checker, nodes, declaration),
                // Filled by the rounds, once the container is known.
                Place::Read(read) => {
                    let container = read.container();
                    pending.extend(container);
                    Parts {
                        unknown: container.is_none(),
                        ..Parts::default()
                    }
                }
            };
            pending.extend_from_slice(&parts.places);
            unsolved.insert(place, parts);
        }
    }

    /// What `read` takes out of the containers its [`Place::Value`] is now known to hold.
    fn taken(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        read: Read,
        proofs: bool,
    ) -> Parts {
        let Some(containers) = read
            .container()
            .and_then(|container| self.places[&container].clone())
        else {
            return Parts::unknown();
        };
        if let Read::Call(call) = read {
            // Why of arrays alone: a method of the same name of another object runs its own code.
            let arrays = containers
                .iter()
                .all(|object| matches!(object, Object::Array(_) | Object::CallbackArray(_)));
            let found = arrays.then(|| CollectionCall::of(checker, call)).flatten();
            let result = if proofs && !containers.is_empty() {
                found.as_ref().and_then(|found| {
                    whole::callback_result(checker, nodes, &mut self.names, found)
                })
            } else {
                None
            };
            match result {
                Some(
                    CallbackResultHolders::ReceiverElements
                    | CallbackResultHolders::CallbackElements
                    | CallbackResultHolders::FlattenedCallbackElements,
                ) => {
                    // The method can be replaced through any alias of the receiver.
                    // The complete forward proof must succeed even for a callback that ignores its parameter.
                    for &container in &containers {
                        let site = match container {
                            Object::Array(site) | Object::CallbackArray(site) => site,
                            _ => return Parts::unknown(),
                        };
                        if self.known_stores(checker, nodes, site).is_none() {
                            return Parts::unknown();
                        }
                    }
                    return Parts {
                        objects: [Object::CallbackArray(call)].into_iter().collect(),
                        ..Parts::default()
                    };
                }
                // A single result is one possible stored receiver element, not
                // the predicate's return or a new array. Use the common element
                // read below, which authenticates all actual incoming storage and
                // writes. This identifies objects only, not whether one is present.
                Some(CallbackResultHolders::ReceiverElement) => {}
                None if found.is_some_and(|found| found.method == Method::Takes) => {}
                None => return self.answered(checker, nodes, call, &containers, proofs),
            }
        }
        let member = match read {
            Read::Member(access) | Read::Element(access) => match accessed_part(checker, access) {
                Some(Step::Member(name)) => Some(name),
                Some(Step::Element) => None,
                Some(Step::Result | Step::MapValue) | None => return Parts::unknown(),
            },
            Read::Each(_) | Read::Call(_) | Read::Visit(_) | Read::FlattenedReturn(_) => None,
            Read::Bound(element) => match bound_part(element) {
                Some(Step::Member(name)) => Some(name),
                Some(Step::Element) => None,
                Some(Step::Result | Step::MapValue) | None => return Parts::unknown(),
            },
        };
        // A container returned by flatMap must itself be a known allocation
        // owned by the callback. Only its actual stored elements are read.
        if let Read::FlattenedReturn(callback) = read
            && (!owned_array_allocations(&containers, callback)
                || !containers.iter().all(|object| {
                    let Object::Array(literal) = *object else {
                        return false;
                    };
                    self.allocation(checker, nodes, literal)
                        .is_some_and(|proof| proof.within_execution(callback))
                }))
        {
            return Parts::unknown();
        }
        self.contents(checker, nodes, containers, member.as_deref(), proofs)
    }

    /// What the actual containers hold at a named member or element, also
    /// used to project the storage of a holder that is never read in source.
    fn contents(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        containers: HashSet<Object>,
        member: Option<&str>,
        proofs: bool,
    ) -> Parts {
        let mut values = Vec::new();
        let mut origins = Vec::new();
        for container in containers {
            if !proofs
                && matches!(
                    container,
                    Object::Array(_) | Object::CallbackArray(_) | Object::Literal(_)
                )
            {
                return Parts::unknown();
            }
            match (container, member) {
                (Object::Array(literal), None) => {
                    let Some(stored) = self.stored_in(checker, nodes, literal) else {
                        return Parts::unknown();
                    };
                    values.extend(literal_array_elements(literal));
                    values.extend(
                        stored
                            .into_iter()
                            .filter(|(part, _)| *part == Step::Element)
                            .map(|(_, value)| Written::Value(value)),
                    );
                }
                (Object::CallbackArray(call), None) => {
                    let Some(stored) = self.stored_in(checker, nodes, call) else {
                        return Parts::unknown();
                    };
                    let Some(found) = CollectionCall::of(checker, call) else {
                        return Parts::unknown();
                    };
                    match whole::callback_result(checker, nodes, &mut self.names, &found) {
                        Some(CallbackResultHolders::ReceiverElements) => {
                            origins.push(Place::Read(Read::Visit(call)))
                        }
                        Some(CallbackResultHolders::CallbackElements) => {
                            origins.push(Place::Result(found.call.arguments()[0]))
                        }
                        Some(CallbackResultHolders::FlattenedCallbackElements) => origins.push(
                            Place::Read(Read::FlattenedReturn(found.call.arguments()[0])),
                        ),
                        // A single returned element is not an array allocation.
                        Some(CallbackResultHolders::ReceiverElement) | None => {
                            return Parts::unknown();
                        }
                    }
                    values.extend(
                        stored
                            .into_iter()
                            .filter(|(part, _)| *part == Step::Element)
                            .map(|(_, value)| Written::Value(value)),
                    );
                }
                (Object::Literal(literal), Some(member)) => {
                    let Some(inputs) = self.member_inputs(checker, nodes, literal, member) else {
                        return Parts::unknown();
                    };
                    values.extend(inputs.into_iter().map(Written::Value));
                }
                (Object::Instance(class), Some(member)) => {
                    match self.field(checker, nodes, class, member) {
                        Some(declaration) => origins.push(Place::Field(declaration)),
                        None => return Parts::unknown(),
                    }
                }
                _ => return Parts::unknown(),
            }
        }
        let mut parts = self.parts(checker, nodes, &values);
        parts.places.extend(origins);
        parts.distinct()
    }

    /// The field `name` of an instance of `class`. `None` where the name is no plain field, or
    /// the program writes members that it does not name.
    fn field(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        class: P<Node>,
        name: &str,
    ) -> Option<P<Node>> {
        if self.written(checker, nodes).writes_unnamed() {
            return None;
        }
        let ty = checker.get_declared_type_of_symbol_exported(class.symbol()?);
        let property = checker.get_property_of_type_exported(ty, name)?;
        let [declaration] = property.declarations()[..] else {
            return None;
        };
        // Why a field alone: a method or accessor runs code, and a constructor parameter that
        // declares a field is filled by what `new` passes, which is not read here. Why an
        // identifier: a numeric name is also written as an element.
        let plain = declaration.kind() == Kind::PropertyDeclaration
            && declaration
                .name()
                .is_some_and(|name| name.kind() == Kind::Identifier)
            && self.declared.contains(&declaration)
            && !declaration
                .modifier_flags()
                .intersects(tsrs_ast::ModifierFlags::Ambient | tsrs_ast::ModifierFlags::Accessor)
            && class.decorators().is_empty();
        plain.then_some(declaration)
    }

    /// Whether `name` is a plain field of an instance of `class` ([`Self::field`]).
    pub(in crate::check) fn plain_field(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        class: P<Node>,
        name: &str,
    ) -> bool {
        self.read(checker, nodes);
        self.field(checker, nodes, class, name).is_some()
    }

    /// What the field `declaration` can be given: its initializer, and what the program stores
    /// under its name on any object.
    fn field_parts(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        declaration: P<Node>,
    ) -> Parts {
        let Some(name) = declaration.name() else {
            return Parts::unknown();
        };
        let mut stored: Vec<_> = declaration
            .initializer()
            .map(Written::Value)
            .into_iter()
            .collect();
        stored.extend(self.fields.get(name.text()).into_iter().flatten());
        self.parts(checker, nodes, &stored)
    }

    /// What `call`, of a property of one of `objects`, returns.
    ///
    /// Of a `Map`, a method that answers one value answers any that its holders store.
    fn answered(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        call: P<Node>,
        objects: &HashSet<Object>,
        proofs: bool,
    ) -> Parts {
        if objects
            .iter()
            .any(|object| matches!(object, Object::Map(_)))
        {
            return self.taken_from_maps(checker, nodes, call, objects, proofs);
        }
        let methods = call
            .expression()
            .and_then(|callee| self.methods(checker, nodes, objects, callee));
        match methods {
            Some(methods) if methods.iter().all(|&method| returns_value(method)) => Parts {
                places: methods.into_iter().map(Place::Result).collect(),
                ..Parts::default()
            },
            Some(_) | None => Parts::unknown(),
        }
    }

    /// What `call`, of `Map.get` on one of `objects`, answers.
    fn taken_from_maps(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        call: P<Node>,
        objects: &HashSet<Object>,
        proofs: bool,
    ) -> Parts {
        let get =
            CollectionCall::of(checker, call).is_some_and(|found| found.method == Method::Answers);
        if !proofs || !get {
            return Parts::unknown();
        }
        let mut values = Vec::new();
        for &object in objects {
            let Object::Map(made) = object else {
                return Parts::unknown();
            };
            let Some(stored) = self.stored_in(checker, nodes, made) else {
                return Parts::unknown();
            };
            values.extend(stored.into_iter().filter_map(|(part, value)| {
                (part == Step::MapValue).then_some(Written::Value(value))
            }));
        }
        self.parts(checker, nodes, &values)
    }

    /// A retained member is selected from the sole actual literal origin and
    /// its complete receiver-use inventory, not from its contextual signature.
    pub(in crate::check) fn retained_literal_method(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        access: P<Node>,
        receiver: P<Node>,
        name: &str,
    ) -> Option<P<Node>> {
        let mut objects = self.of(checker, nodes, receiver)?.into_iter();
        let Object::Literal(literal) = objects.next()? else {
            return None;
        };
        if objects.next().is_some() {
            return None;
        }
        self.retained_methods
            .entry(literal)
            .or_insert_with(|| whole::retained_methods(checker, nodes, &mut self.names, literal))
            .as_ref()
            .and_then(|methods| methods.at(access, name))
            .or_else(|| self.unwritten_literal_method(checker, nodes, literal, name))
    }

    /// The method `name` of `literal`, where the program writes no member of that name on any
    /// object. The holders of the literal then need no walk.
    fn unwritten_literal_method(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        literal: P<Node>,
        name: &str,
    ) -> Option<P<Node>> {
        if self.written(checker, nodes).may_write(name) {
            return None;
        }
        // Why the last: it is the one the object keeps.
        let (_, method) = plain_properties(literal)?
            .into_iter()
            .rev()
            .find(|(own, _)| own == name)?;
        crate::check::value_methods::receiver_method(literal, method).then_some(method)
    }

    /// The properties that the members `names` of an object made by `literal` can be, or every
    /// property for `None`; `None` where a spread copies them from an object that is not known.
    ///
    /// Why not from the type of the literal: a spread keeps the declarations of the source's
    /// declared type, and those do not say what the source holds.
    pub(in crate::check) fn member_declarations(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        literal: P<Node>,
        names: Option<&[String]>,
    ) -> Option<Vec<P<Node>>> {
        let mut found = Vec::new();
        let mut seen = HashSet::default();
        let mut pending = vec![literal];
        while let Some(literal) = pending.pop() {
            if !seen.insert(literal) {
                continue;
            }
            for &property in literal.properties() {
                if !tsrs_ast::is_spread_assignment(property) {
                    if super::property_named(property, names) {
                        found.push(property);
                    }
                    continue;
                }
                let source = property.expression()?;
                if let Some(sources) = self.of(checker, nodes, source) {
                    // Why only literals: a spread copies no method of a class.
                    pending.extend(sources.into_iter().filter_map(|source| match source {
                        Object::Literal(literal) => Some(literal),
                        Object::Instance(_)
                        | Object::Class(_)
                        | Object::Array(_)
                        | Object::CallbackArray(_)
                        | Object::Map(_)
                        | Object::Function(_) => None,
                    }));
                    continue;
                }
                let ty = crate::check::element_types::type_at(checker, source);
                let ty = checker.get_non_nullable_type(ty);
                if names.is_none_or(|names| {
                    names
                        .iter()
                        .any(|name| checker.get_property_of_type_exported(ty, name).is_some())
                }) {
                    return None;
                }
            }
        }
        Some(found)
    }

    /// An immutable local alias of the same complete ordinary retained
    /// record. This is not the plain-record no-write proof: a method may
    /// change its data while retaining its own checked identity.
    pub(in crate::check) fn retained_literal_alias(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        declaration: P<Node>,
    ) -> Option<P<Node>> {
        if declaration.kind() != Kind::VariableDeclaration || !tsrs_ast::is_var_const(declaration) {
            return None;
        }
        let read = tsrs_ast::skip_parentheses(declaration.initializer()?);
        if read.kind() != Kind::Identifier {
            return None;
        }
        whole::stable_read_binding(checker, nodes, &mut self.names, read)?;
        let mut origins = self.of(checker, nodes, read)?.into_iter();
        let Object::Literal(literal) = origins.next()? else {
            return None;
        };
        if origins.next().is_some()
            || super::running_code(literal) != super::running_code(declaration)
        {
            return None;
        }
        let symbol = checker.get_symbol_at_location_exported(declaration.name()?)?;
        if symbol.value_declaration() != Some(declaration) {
            return None;
        }
        self.retained_methods
            .entry(literal)
            .or_insert_with(|| whole::retained_methods(checker, nodes, &mut self.names, literal))
            .as_ref()?
            .owns_storage_binding(symbol)
            .then_some(literal)
    }

    /// The methods that a call of `callee` runs, where its receiver can hold only what
    /// [`Self::spelled`] lists; `None` for a callee that names no property, which may run anything.
    pub(in crate::check) fn spelled_methods(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        callee: P<Node>,
    ) -> Option<Vec<P<Node>>> {
        // Why before the receiver: `super` and a function, among others, have no part to read.
        let access = property_access(callee)?;
        let objects = self.spelled(checker, nodes, access.expression()?)?;
        self.methods(checker, nodes, &objects, access)
    }

    /// The complete method set of the actual receiver, not its contextual signature.
    pub(in crate::check) fn held_methods(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        callee: P<Node>,
    ) -> Option<Vec<P<Node>>> {
        let access = property_access(callee)?;
        let receiver = access.expression()?;
        let objects = self.of(checker, nodes, receiver)?;
        if objects.is_empty() {
            return None;
        }
        self.methods(checker, nodes, &objects, access).or_else(|| {
            let name = access.as_property_access_expression().name().text();
            self.retained_literal_method(checker, nodes, access, receiver, name)
                .map(|method| vec![method])
        })
    }

    /// The methods that a call of the property `callee` of one of `objects` runs; `None` where
    /// one of them runs anything else there.
    fn methods(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        objects: &HashSet<Object>,
        callee: P<Node>,
    ) -> Option<Vec<P<Node>>> {
        let callee = property_access(callee)?;
        let name = callee.as_property_access_expression().name().text();
        let reached = self.members(checker, nodes, objects, name)?;
        // Why not an accessor: what the call runs is what it answers.
        reached
            .iter()
            .all(|declaration| declaration.kind() == Kind::MethodDeclaration)
            .then_some(reached)
    }

    /// The declarations that the name `name` reaches on `objects`, where each of them has a
    /// method or accessor of a class under it.
    pub(in crate::check) fn members(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        objects: &HashSet<Object>,
        name: &str,
    ) -> Option<Vec<P<Node>>> {
        // Why: a written member holds whatever was stored last, not its class's method.
        if self.written(checker, nodes).may_write(name) {
            return None;
        }
        let mut reached = Vec::new();
        for &object in objects {
            let ty = match object {
                Object::Instance(class) => {
                    checker.get_declared_type_of_symbol_exported(class.symbol()?)
                }
                Object::Class(class) => checker.get_type_of_symbol_exported(class.symbol()?),
                Object::Literal(_)
                | Object::Array(_)
                | Object::CallbackArray(_)
                | Object::Map(_)
                | Object::Function(_) => {
                    return None;
                }
            };
            let property = checker.get_property_of_type_exported(ty, name)?;
            for &declaration in property.declarations() {
                // Why not a field: it holds whatever was stored last.
                if !tsrs_ast::is_function_like(declaration) || declaration.body().is_none() {
                    return None;
                }
                reached.push(declaration);
            }
        }
        Some(reached)
    }

    pub(in crate::check) fn written(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
    ) -> &WrittenNames {
        self.written.get_or_insert_with(|| {
            let mut written = WrittenNames::default();
            for &node in nodes {
                written.record(checker, node);
            }
            written
        })
    }

    /// Both a member read and a storage projection must see the same incoming values.
    fn member_inputs(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        literal: P<Node>,
        member: &str,
    ) -> Option<Vec<P<Node>>> {
        let stored = self.stored_in(checker, nodes, literal)?;
        // Why the last: it is the one the object keeps.
        let (_, initial) = plain_properties(literal)?
            .into_iter()
            .rev()
            .find(|(name, _)| name == member)?;
        let mut inputs = vec![initial];
        inputs.extend(stored.into_iter().filter_map(|(part, value)| {
            matches!(part, Step::Member(name) if name == member).then_some(value)
        }));
        Some(inputs)
    }

    /// What the holders of the container that `literal` makes, a literal or the `new` of a `Map`,
    /// store in it, each under the part it goes to; `None` where they can put in something that this does not list.
    fn stored_in(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        literal: P<Node>,
    ) -> Option<Vec<(Step, P<Node>)>> {
        Some(
            self.known_stores(checker, nodes, literal)?
                .stored
                .iter()
                .map(|write| (write.part.clone(), write.value))
                .collect(),
        )
    }

    /// A complete allocation receipt with a closed storage inventory. A
    /// caller that only needs this fact need not copy the stored values.
    fn known_stores(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        literal: P<Node>,
    ) -> Option<&Writes> {
        let object = literal.kind() == Kind::ObjectLiteralExpression;
        if object && !is_plain_container(checker, literal) {
            return None;
        }
        let writes = &self.allocation(checker, nodes, literal)?.writes;
        known_container_stores(writes, object).then_some(writes)
    }

    /// The writes that the holders of the object `literal` makes do to it; `None` where one of
    /// its holders is not followed.
    pub(super) fn writes_to(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        literal: P<Node>,
    ) -> Option<Writes> {
        self.allocation(checker, nodes, literal)
            .map(|proof| proof.writes.clone())
    }

    /// An initially absent primitive member of a uniquely known literal may
    /// be written only through the exact listed stores, all of whose receivers
    /// still have that literal as their sole incoming allocation.
    pub(super) fn accepts_new_member(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        literal: P<Node>,
        name: &str,
        given: P<Type>,
    ) -> bool {
        let own = element_types::type_at(checker, literal);
        if checker.get_property_of_type_exported(own, name).is_some() {
            return false;
        }
        let Some(proof) = self.allocation(checker, nodes, literal) else {
            return false;
        };
        if proof.writes.any {
            return false;
        }
        let Some(stores) = proof.direct_stores() else {
            return false;
        };
        let stores: Vec<_> = stores
            .iter()
            .filter(|store| matches!(&store.part, Step::Member(member) if member == name))
            .cloned()
            .collect();
        if stores.is_empty() {
            return false;
        }
        let holders: Vec<_> = proof
            .holders()
            .map(|(holder, path)| (holder, path.to_vec()))
            .collect();
        for store in &stores {
            let Some(receiver) = store.target.and_then(|target| target.expression()) else {
                return false;
            };
            if !self.of(checker, nodes, receiver).is_some_and(|objects| {
                objects.len() == 1 && objects.contains(&Object::Literal(literal))
            }) {
                return false;
            }
        }
        whole::accepts_new_member(
            checker,
            nodes,
            &mut self.names,
            &holders,
            &stores,
            name,
            given,
        )
    }

    /// The complete forward walk for this site, shared with the write queries.
    /// As with `of`, a missing answer is unknown, never an empty set of holders.
    pub(in crate::check) fn allocation(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        literal: P<Node>,
    ) -> Option<&whole::Allocation> {
        self.proofs
            .entry(literal)
            .or_insert_with(|| whole::follow(checker, nodes, &mut self.names, literal, None))
            .as_ref()
    }

    fn read(&mut self, checker: &mut Checker, nodes: &[P<Node>]) {
        if self.writes.is_some() {
            return;
        }
        self.declared = nodes.iter().copied().collect();
        self.writes = Some(writes(checker, nodes));
        self.fields = fields(checker, nodes);
        self.returns = ReturnInventory::new(nodes);
    }

    /// Every value stored in `binding`, where the program spells them all, and the loop that
    /// takes them out of a container.
    fn definitions(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        binding: P<Symbol>,
    ) -> Option<(Vec<Written>, Option<Place>)> {
        let declaration = self.declaration(binding)?;
        if declaration.name()?.kind() != Kind::Identifier {
            return None;
        }
        let mut definitions = Vec::new();
        let mut taken = None;
        if let Some(uses) = self.names.field_uses(binding) {
            // A property read can have an instantiated symbol. Use the exact
            // accesses of the declaration rather than the symbol of one read.
            definitions.extend(uses.iter().filter_map(|&access| super::written_by(access)));
            definitions.extend(declaration.initializer().map(Written::Value));
            return Some((definitions, None));
        }
        if declaration.kind() == Kind::Parameter {
            match whole::visited_by(checker, nodes, &mut self.names, declaration) {
                Some(call) => taken = Some(Place::Read(Read::Visit(call))),
                None => {
                    let passed = whole::passed_to(checker, nodes, &mut self.names, declaration)?;
                    definitions.extend(passed.into_iter().map(Written::Value));
                }
            }
        } else if declaration.kind() == Kind::VariableDeclaration {
            taken = taken_by_loop(declaration)?;
        } else if declaration.kind() == Kind::BindingElement {
            // Why: a rest makes a new container, which no literal lists.
            bound_part(declaration)?;
            taken = Some(Place::Read(Read::Bound(declaration)));
        } else {
            return None;
        }
        definitions.extend(declaration.initializer().map(Written::Value));
        definitions.extend(self.writes.as_ref()?.get(&binding).into_iter().flatten());
        Some((definitions, taken))
    }

    /// The one declaration of `binding`, where it is code of this program that only its name
    /// reaches. Why not in a namespace: `N.name = value` writes it through no such name.
    fn declaration(&self, binding: P<Symbol>) -> Option<P<Node>> {
        let [declaration] = binding.declarations()[..] else {
            return None;
        };
        let outside = std::iter::successors(Some(declaration), |node| node.parent()).any(|node| {
            node.flags().intersects(NodeFlags::Ambient) || node.kind() == Kind::ModuleDeclaration
        });
        (self.declared.contains(&declaration) && !outside).then_some(declaration)
    }

    /// The function of this program that a call of the name `binding` runs.
    fn function(&self, binding: P<Symbol>) -> Option<P<Node>> {
        function_of_name(binding).filter(|function| self.declared.contains(function))
    }

    /// The function whose result is the value that a call of the name `binding` returns: one that
    /// answers no promise and no iterator.
    fn called(&self, binding: P<Symbol>) -> Option<P<Node>> {
        self.function(binding)
            .filter(|&function| returns_value(function))
    }

    fn class(&self, checker: &mut Checker, name: P<Node>) -> Option<P<Node>> {
        let declaration = self.declaration(named(checker, name)?)?;
        (declaration.kind() == Kind::ClassDeclaration).then_some(declaration)
    }

    /// The unique class of a value obtained after construction returned. Unlike
    /// `of`, this cannot ignore primitives or count an instance still running its
    /// initializers. Only a completed allocation can end a path through the holders.
    pub(in crate::check) fn completed_instance(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        expression: P<Node>,
    ) -> Option<P<Node>> {
        let mut completed = None;
        self.visit_completed_instances(checker, nodes, expression, |class| {
            // A shared brand does not give sibling layouts one field slot.
            (*completed.get_or_insert(class) == class).then_some(())
        })?;
        completed
    }

    /// All actual classes of a complete receiver domain. No path may end in a primitive,
    /// an uninitialized/changed holder, or an instance whose construction has not returned.
    pub(in crate::check) fn completed_instances(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        expression: P<Node>,
    ) -> Option<HashSet<P<Node>>> {
        let mut completed = HashSet::default();
        self.visit_completed_instances(checker, nodes, expression, |class| {
            completed.insert(class);
            Some(())
        })?;
        (!completed.is_empty()).then_some(completed)
    }

    fn visit_completed_instances(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        expression: P<Node>,
        mut record: impl FnMut(P<Node>) -> Option<()>,
    ) -> Option<()> {
        self.read(checker, nodes);
        let mut pending = vec![expression];
        let mut seen = HashSet::default();
        while let Some(value) = pending.pop() {
            if let Some(operands) = super::answered_operands(value) {
                pending.extend(operands.into_iter().map(|(operand, _)| operand));
            } else if value.kind() == Kind::Identifier {
                let binding = named(checker, value)?;
                let declaration = self.declaration(binding)?;
                if self.writes.as_ref()?.contains_key(&binding) {
                    return None;
                }
                if declaration.kind() == Kind::Parameter {
                    if !crate::check::initialized::parameter_initialized_in_body(declaration, value)
                    {
                        return None;
                    }
                    let arguments = whole::stable_parameter_arguments(
                        checker,
                        nodes,
                        &mut self.names,
                        declaration,
                    )?;
                    if seen.insert(binding) {
                        pending.extend(arguments);
                    }
                } else {
                    let (initialized, initializer) =
                        crate::check::held_literal::constant_at(checker, value)?;
                    if declaration != initialized {
                        return None;
                    }
                    if seen.insert(binding) {
                        pending.push(initializer);
                    }
                }
            } else if value.kind() == Kind::NewExpression {
                for object in self.of(checker, nodes, value)? {
                    let Object::Instance(class) = object else {
                        return None;
                    };
                    record(class)?;
                }
            } else {
                return None;
            }
        }
        Some(())
    }

    fn parts(&mut self, checker: &mut Checker, nodes: &[P<Node>], values: &[Written]) -> Parts {
        let mut parts = Parts::default();
        let mut pending = Vec::new();
        for &value in values {
            match value {
                Written::Value(value) => pending.push(value),
                Written::Unspelled(_) => parts.unknown = true,
            }
        }
        while let Some(node) = pending.pop() {
            match origin(node) {
                Origin::Wraps(inner) => pending.push(inner),
                Origin::Either(one, other) => pending.extend([one, other]),
                Origin::Stored => pending.push(node.as_binary_expression().right()),
                Origin::Primitive => {}
                Origin::Literal if node.kind() == Kind::ObjectLiteralExpression => {
                    parts.objects.insert(Object::Literal(node));
                }
                Origin::Literal if node.kind() == Kind::ArrayLiteralExpression => {
                    parts.objects.insert(Object::Array(node));
                }
                Origin::Each | Origin::Literal => parts.unknown = true,
                // Why every class below: its instances run this code too.
                Origin::Held if node.kind() == Kind::ThisKeyword => {
                    if let Some(literal) = this_binding::literal_method_owner(node) {
                        parts.objects.insert(Object::Literal(literal));
                        continue;
                    }
                    let below = match this_binding::this_at(node) {
                        This::Instance { class, .. } => {
                            whole::made_below(checker, nodes, &mut self.names, class)
                        }
                        This::Class { .. } | This::Neither => None,
                    };
                    match below {
                        Some(classes) => parts
                            .objects
                            .extend(classes.into_iter().map(Object::Instance)),
                        None => parts.unknown = true,
                    }
                }
                Origin::Held if node.kind() == Kind::PropertyAccessExpression => {
                    if let Some(binding) = self.names.field_binding(node) {
                        parts.places.push(Place::Binding(binding));
                    } else {
                        parts.places.push(Place::Read(Read::Member(node)));
                    }
                }
                Origin::Held if node.kind() == Kind::ElementAccessExpression => {
                    parts.places.push(Place::Read(Read::Element(node)));
                }
                Origin::Held
                    if matches!(node.kind(), Kind::ArrowFunction | Kind::FunctionExpression) =>
                {
                    parts.objects.insert(Object::Function(node));
                }
                Origin::Held if node.kind() == Kind::Identifier => {
                    if let Some(class) = self.class(checker, node) {
                        parts.objects.insert(Object::Class(class));
                    } else if let Some(binding) = named(checker, node) {
                        // A declared function's name is its value; a `const` holds its own as
                        // any binding does.
                        let declared = self
                            .function(binding)
                            .filter(|function| binding.declarations().contains(function));
                        match declared {
                            Some(function) => {
                                parts.objects.insert(Object::Function(function));
                            }
                            None if binding.value_declaration().is_some_and(|parameter| {
                                (whole::ordinary_instance_parameter(parameter)
                                    || whole::constructor_parameter(parameter))
                                    && !crate::check::initialized::parameter_initialized_before(
                                        parameter, node,
                                    )
                            }) =>
                            {
                                parts.unknown = true;
                            }
                            None => parts.places.push(Place::Binding(binding)),
                        }
                    } else {
                        parts.unknown = true;
                    }
                }
                // Why the class by name: a value typed `typeof C` may be a class below `C`.
                Origin::Held if is_empty_map(checker, node) => {
                    parts.objects.insert(Object::Map(node));
                }
                Origin::Held if node.kind() == Kind::NewExpression => {
                    let class = node
                        .expression()
                        .map(tsrs_ast::skip_parentheses)
                        .filter(|callee| callee.kind() == Kind::Identifier)
                        .and_then(|callee| self.class(checker, callee));
                    match class {
                        Some(class) => {
                            parts.objects.insert(Object::Instance(class));
                        }
                        None => parts.unknown = true,
                    }
                }
                Origin::Held if self.completions.contains_key(&node) => {
                    parts.places.push(Place::Result(self.completions[&node]));
                }
                Origin::Held if node.kind() == Kind::CallExpression => {
                    let function = node
                        .expression()
                        .map(tsrs_ast::skip_parentheses)
                        .filter(|callee| callee.kind() == Kind::Identifier)
                        .and_then(|callee| named(checker, callee))
                        .and_then(|binding| self.called(binding))
                        .or_else(|| self.names.method_target(node))
                        .or_else(|| {
                            crate::check::nominal_behaviours::resolved_public_method_call(
                                checker, node,
                            )
                        });
                    let property = node
                        .expression()
                        .map(tsrs_ast::skip_parentheses)
                        .is_some_and(|callee| callee.kind() == Kind::PropertyAccessExpression);
                    match function {
                        Some(function) => parts.places.push(Place::Result(function)),
                        None if property => parts.places.push(Place::Read(Read::Call(node))),
                        None => parts.unknown = true,
                    }
                }
                Origin::Held => parts.unknown = true,
            }
        }
        parts.distinct()
    }

    /// The least sets that hold what each place spells and what the places it names hold.
    fn solve(&mut self, unsolved: &HashMap<Place, Parts>) {
        let mut users: HashMap<Place, Vec<Place>> = HashMap::default();
        for (&place, parts) in unsolved {
            for &used in &parts.places {
                users.entry(used).or_default().push(place);
            }
        }
        for &place in unsolved.keys() {
            self.places.insert(place, Some(HashSet::default()));
        }
        let mut pending: Vec<_> = unsolved.keys().copied().collect();
        while let Some(place) = pending.pop() {
            let answer = self.joined(&unsolved[&place]);
            // Why the size alone: an answer only grows.
            let size = |objects: &Objects| objects.as_ref().map(HashSet::len);
            if size(&self.places[&place]) != size(&answer) {
                self.places.insert(place, answer);
                pending.extend(users.get(&place).into_iter().flatten());
            }
        }
    }

    fn joined(&self, parts: &Parts) -> Objects {
        if parts.unknown {
            return None;
        }
        let mut objects = parts.objects.clone();
        for place in &parts.places {
            objects.extend(self.places[place].as_ref()?);
        }
        Some(objects)
    }
}

fn literal_array_elements(literal: P<Node>) -> impl Iterator<Item = Written> {
    literal
        .as_array_literal_expression()
        .elements()
        .nodes()
        .iter()
        .copied()
        .filter(|element| element.kind() != Kind::OmittedExpression)
        .map(Written::Value)
}

// A named member of an array or Map can stand for a method; an element
// of an object is a member under an otherwise unchecked name.
fn known_container_stores(writes: &Writes, object: bool) -> bool {
    !writes.unlisted
        && if object {
            !writes.any
        } else {
            writes.names.is_empty()
        }
}

fn stored_array_elements(writes: &Writes) -> Option<impl Iterator<Item = Written> + '_> {
    known_container_stores(writes, false).then(|| {
        writes
            .stored
            .iter()
            .filter(|write| write.part == Step::Element)
            .map(|write| Written::Value(write.value))
    })
}

impl Parts {
    /// Each place once. Why: every read of a name adds one, and the solving joins them all.
    fn distinct(mut self) -> Self {
        let mut seen = HashSet::default();
        self.places.retain(|&place| seen.insert(place));
        self
    }

    fn unknown() -> Self {
        Self {
            unknown: true,
            ..Self::default()
        }
    }

    /// How much it says; what a read takes out only grows, so an equal size is the same parts.
    fn size(&self) -> (usize, usize, bool) {
        (self.objects.len(), self.places.len(), self.unknown)
    }
}

/// The part of what is destructured that the binding element `element` takes; `None` for a rest
/// and for a key that names no member.
pub(in crate::check) fn bound_part(element: P<Node>) -> Option<Step> {
    let pattern = element.parent()?;
    if element.as_binding_element().dot_dot_dot_token().is_some() {
        return None;
    }
    if tsrs_ast::is_array_binding_pattern(pattern) {
        Some(Step::Element)
    } else {
        member_name(element.property_name_or_name()?).map(Step::Member)
    }
}

/// The property access that `callee` spells.
fn property_access(callee: P<Node>) -> Option<P<Node>> {
    Some(tsrs_ast::skip_parentheses(callee))
        .filter(|callee| callee.kind() == Kind::PropertyAccessExpression)
}

/// Whether `node` is `new Map()`, the default library's, made empty.
fn is_empty_map(checker: &mut Checker, node: P<Node>) -> bool {
    if node.kind() != Kind::NewExpression || !node.arguments().is_empty() {
        return false;
    }
    let map = checker.get_global_symbol_exported("Map", SymbolFlags::Value, None);
    node.expression()
        .map(tsrs_ast::skip_parentheses)
        .filter(|callee| callee.kind() == Kind::Identifier)
        .and_then(|callee| named(checker, callee))
        .is_some_and(|symbol| Some(symbol) == map)
}

/// Whether what a call of `function` returns is its value: it answers no promise and no iterator.
fn returns_value(function: P<Node>) -> bool {
    !function
        .modifier_flags()
        .contains(tsrs_ast::ModifierFlags::Async)
        && !super::is_generator(function)
}

/// What the program stores into each name and property after its declaration.
pub(super) fn writes(checker: &mut Checker, nodes: &[P<Node>]) -> HashMap<P<Symbol>, Vec<Written>> {
    let mut writes: HashMap<_, Vec<_>> = HashMap::default();
    for &node in nodes {
        if !matches!(
            node.kind(),
            Kind::Identifier | Kind::PropertyAccessExpression
        ) {
            continue;
        }
        let Some(write) = write_of(node) else {
            continue;
        };
        let symbol = if node.kind() == Kind::Identifier {
            named(checker, node)
        } else {
            super::super::called_body::possible_symbol(checker, node)
        };
        if let Some(symbol) = symbol {
            writes.entry(symbol).or_default().push(write.stored);
        }
    }
    writes
}

/// What the program stores under each member name, by every way [`member_write`] lists.
fn fields(checker: &mut Checker, nodes: &[P<Node>]) -> HashMap<String, Vec<Written>> {
    let mut fields: HashMap<_, Vec<_>> = HashMap::default();
    for &node in nodes {
        let (names, stored) = match member_write(checker, node) {
            Some(MemberWrite::Name(name)) => (vec![name], write_of(node).map(|write| write.stored)),
            Some(MemberWrite::Keyed(Accessed::Members(names))) => {
                (names, write_of(node).map(|write| write.stored))
            }
            Some(MemberWrite::Assign { properties, .. }) => {
                for (name, value) in properties {
                    fields.entry(name).or_default().push(Written::Value(value));
                }
                continue;
            }
            // A number names no field, and a write that names nothing is asked of
            // [`WrittenNames`].
            Some(
                MemberWrite::Keyed(Accessed::Element(_) | Accessed::Any) | MemberWrite::Unnamed,
            )
            | None => continue,
        };
        for name in names {
            fields.entry(name).or_default().extend(stored);
        }
    }
    fields
}

/// The binding or declaration that the name `node` reads or writes, past an import of it.
pub fn named(checker: &mut Checker, node: P<Node>) -> Option<P<Symbol>> {
    let symbol = crate::check::registration::use_symbol(checker, node)?;
    Some(if symbol.flags().contains(SymbolFlags::Alias) {
        checker.get_aliased_symbol(symbol)
    } else {
        symbol
    })
}

/// The one value producer handed through immutable bindings to this use,
/// where the use cannot repeat for any one evaluation of that producer.
/// This answers only for the incoming value. Other holders and mutations
/// still require the complete forward allocation walk.
pub fn once_per_origin(
    checker: &mut Checker,
    mut value: P<Node>,
    use_site: P<Node>,
) -> Option<P<Node>> {
    let mut seen = HashSet::default();
    loop {
        if let Origin::Wraps(inner) = origin(value) {
            value = inner;
            continue;
        }
        if value.kind() != Kind::Identifier {
            return Some(value);
        }
        let (declaration, init) = crate::check::held_literal::constant_at(checker, value)?;
        if !seen.insert(declaration) || !runs_once_after(use_site, declaration) {
            return None;
        }
        value = init;
    }
}

/// Whether `reference` runs at most once for each run of the block that declares `declaration`:
/// no loop or function lies between the two.
fn runs_once_after(reference: P<Node>, declaration: P<Node>) -> bool {
    let Some(scope) = declaration
        .parent()
        .and_then(|list| list.parent())
        .and_then(|statement| statement.parent())
    else {
        return false;
    };
    let mut current = reference;
    while let Some(parent) = current.parent() {
        if parent == scope {
            return true;
        }
        // Why a field initializer: an instance field runs once per `new`.
        if tsrs_ast::is_iteration_statement(parent, false)
            || tsrs_ast::is_function_like(parent)
            || parent.kind() == Kind::PropertyDeclaration
        {
            return false;
        }
        current = parent;
    }
    false
}
