//! Element types of `unknown[]` declarations and evolving `[]` locals, as checker-backed facts.
//!
//! The lowering needs one concrete element representation for every array. A parameter written
//! `unknown[]` takes the element type its callers pass, and a local initialized with `[]` takes
//! the element type its writes give it. The checker keeps the author's written types; these facts
//! answer the concrete array type for the declarations and expressions derived from them, so the
//! registration and lowering read one element representation without rewriting the source text.
use super::called_body::CalledBodies;
use super::host_registry::HostRegistry;
use super::primitive_aliases::Primitive;
use super::registration::{SymbolAt, use_symbol};
use super::*;
use crate::check::shared_writes::flow::library::{CollectionCall, Method, StoredAs};
use crate::check::{nullability, value_flow};
use crate::files::GlobalPosition as _;
use std::cell::RefCell;
use tsrs_ast::{Kind, ModifierFlags, Node, Symbol, SymbolFlags};
use tsrs_checker::{Checker, ContextFlags, ObjectFlags, Type, TypeFlags};
use tsrs_core::P;

mod mixed;

const ARGUMENT_ELEMENT: &str = "an argument for an `unknown[]` parameter must be an array of one class, interface, string, number or boolean element type";

/// The effective checker types of nodes and declarations whose checker type was completed by an
/// element fact. A query for a node without an entry uses the checker's own answer.
#[derive(Clone, Default)]
pub(super) struct Facts {
    projections: Vec<Projection>,
    partitions: Vec<CallPartition>,
    joins: Vec<mixed::Join>,
    forwarding: Vec<IterableCandidate>,
    node_types: HashMap<P<Node>, P<Type>>,
    declaration_types: HashMap<P<Node>, P<Type>>,
    return_types: HashMap<P<Node>, P<Type>>,
}

impl Facts {
    fn node_type(&self, node: P<Node>) -> Option<P<Type>> {
        self.node_types.get(&node).copied()
    }
    fn declaration(&self, declaration: P<Node>) -> Option<P<Type>> {
        self.declaration_types.get(&declaration).copied()
    }
}

thread_local! {
    static ACTIVE: RefCell<Option<Facts>> = const { RefCell::new(None) };
}

/// The facts are installed for one registration pass. `P<Type>` names the checker's arena, so
/// the guard drops before the program that owns it.
pub struct ActiveGuard;

impl Drop for ActiveGuard {
    fn drop(&mut self) {
        ACTIVE.with(|active| *active.borrow_mut() = None);
    }
}

pub(super) fn install(facts: Facts) -> ActiveGuard {
    ACTIVE.with(|active| *active.borrow_mut() = Some(facts));
    ActiveGuard
}

fn with_facts<R>(f: impl FnOnce(&Facts) -> R) -> Option<R> {
    ACTIVE.with(|active| active.borrow().as_ref().map(f))
}

pub fn node_type(node: P<Node>) -> Option<P<Type>> {
    with_facts(|facts| facts.node_type(node)).flatten()
}

pub(super) fn declaration_type(declaration: P<Node>) -> Option<P<Type>> {
    with_facts(|facts| facts.declaration(declaration)).flatten()
}

/// The checker type of `node`, with an element fact where one was registered for it.
pub fn type_at(checker: &mut Checker, node: P<Node>) -> P<Type> {
    if let Some(ty) = node_type(node) {
        return ty;
    }
    if super::field_stability::proof_in_progress()
        && let Some(ty) = pending_proof_type(checker, node)
    {
        return ty;
    }
    checker.get_type_at_location(node)
}

/// The declared type of `node` when a field-stability proof asks about an expression whose
/// declaration the checker has not typed yet. A pending identifier takes its own declaration's
/// annotation or initializer; a larger expression that contains one uses the recursive declared
/// type of its parts, without starting the checker's flow resolution of the pending declaration.
fn pending_proof_type(checker: &mut Checker, node: P<Node>) -> Option<P<Type>> {
    if let Some(ty) = pending_declaration_node_type(checker, node) {
        return Some(ty);
    }
    if expression_reads_pending_symbol(checker, node) {
        return super::declared_types::declared_value(checker, node);
    }
    None
}

fn expression_reads_pending_symbol(checker: &mut Checker, node: P<Node>) -> bool {
    if tsrs_ast::is_part_of_type_node(node) {
        return false;
    }
    if node.kind() == Kind::Identifier {
        let is_member_name = node.parent().is_some_and(|parent| {
            parent.kind() == Kind::PropertyAccessExpression
                && parent.as_property_access_expression().name() == node
        });
        if !is_member_name && let Some(symbol) = checker.get_symbol_at_location_exported(node) {
            let symbol = canonical_symbol(checker, symbol);
            if symbol
                .flags()
                .intersects(SymbolFlags::Variable | SymbolFlags::Property)
                && checker
                    .cached_type_of_value_symbol_exported(symbol)
                    .is_none()
            {
                return true;
            }
        }
    }
    let mut found = false;
    node.for_each_child(&mut |child| {
        if !found {
            found = expression_reads_pending_symbol(checker, child);
        }
        false
    });
    found
}

/// A value whose declaration the checker has not typed yet gets its type from the declaration's
/// own annotation or initializer, without resolving the symbol. The field-stability proof asks
/// for the type of a later use while the checker is still typing that declaration; resolving its
/// symbol would report a self-reference the declaration does not have. This query is transient:
/// it does not store the answer, so the checker later resolves the declaration as usual.
fn pending_declaration_node_type(checker: &mut Checker, node: P<Node>) -> Option<P<Type>> {
    if node.kind() == Kind::ParenthesizedExpression || node.kind() == Kind::NonNullExpression {
        return node
            .expression()
            .and_then(|inner| pending_declaration_node_type(checker, inner));
    }
    if node.kind() == Kind::Identifier {
        let symbol = checker.get_symbol_at_location_exported(node)?;
        return pending_value_symbol_type(checker, symbol);
    }
    None
}

/// The declaration-derived type of a value symbol whose checker type is not available yet.
pub(super) fn pending_value_symbol_type(
    checker: &mut Checker,
    symbol: P<Symbol>,
) -> Option<P<Type>> {
    let symbol = canonical_symbol(checker, symbol);
    if checker
        .cached_type_of_value_symbol_exported(symbol)
        .is_some()
        || !symbol
            .flags()
            .intersects(SymbolFlags::Variable | SymbolFlags::Property)
    {
        return None;
    }
    let declaration = symbol.value_declaration()?;
    if let Some(type_node) = declaration.type_node() {
        return Some(checker.get_type_from_type_node_exported(type_node));
    }
    if let Some(ty) = checker.declaration_type_for_inverted_query(declaration) {
        return Some(ty);
    }
    let initializer = declaration.initializer()?;
    Some(checker.get_type_of_expression_without_context(initializer))
}

/// The declared type of `symbol`, with an element fact where one was registered for its value
/// declaration.
pub(super) fn symbol_override(symbol: P<Symbol>) -> Option<P<Type>> {
    symbol
        .value_declaration()
        .and_then(declaration_type)
        .or_else(|| {
            symbol
                .declarations()
                .iter()
                .find_map(|declaration| declaration_type(*declaration))
        })
}

/// The declared type of a proof receiver whose declaration the checker has not typed yet.
pub(super) fn proof_receiver_type(checker: &mut Checker, node: P<Node>) -> Option<P<Type>> {
    if super::field_stability::proof_in_progress() && expression_reads_pending_symbol(checker, node)
    {
        return pending_proof_type(checker, node);
    }
    None
}

/// The type of the variable that the name of `{ k }` reads, as narrowed there. Why not `type_at`:
/// the name of a shorthand has the property's type, which forgets the narrowing. Why not
/// `get_flow_type_of_reference`: it takes no flow container, so it carries a narrowing into a
/// function that runs after the variable is assigned again.
pub fn shorthand_value_type(checker: &mut Checker, name: P<Node>) -> P<Type> {
    checker.get_context_free_type_of_expression(name)
}

pub fn symbol_type(checker: &mut Checker, symbol: P<Symbol>) -> P<Type> {
    let found = symbol_override(symbol);
    if let Some(ty) = found {
        return ty;
    }
    if super::field_stability::proof_in_progress()
        && let Some(ty) = pending_value_symbol_type(checker, symbol)
    {
        return ty;
    }
    checker.get_type_of_symbol_exported(symbol)
}

/// The return type of `declaration` when an element fact gave it one.
pub(super) fn return_type(declaration: P<Node>) -> Option<P<Type>> {
    with_facts(|facts| facts.return_types.get(&declaration).copied()).flatten()
}

/// The text of a name that spells one: an identifier or a literal key. A computed name or a
/// binding pattern has none, and asking such a node for its text panics.
pub fn plain_name(name: Option<P<Node>>) -> Option<String> {
    name.filter(|name| {
        matches!(
            name.kind(),
            Kind::Identifier | Kind::StringLiteral | Kind::NoSubstitutionTemplateLiteral
        )
    })
    .map(|name| name.text().to_owned())
}

pub(super) fn canonical_symbol(checker: &mut Checker, symbol: P<Symbol>) -> P<Symbol> {
    if symbol.flags().contains(SymbolFlags::Alias) {
        checker.get_aliased_symbol(symbol)
    } else {
        symbol
    }
}

fn type_arguments(
    checker: &mut Checker,
    ty: P<Type>,
    targets: arrays::Targets,
) -> &'static [P<Type>] {
    if arrays::is_canonical(ty, targets) {
        crate::type_arguments(checker, ty)
    } else {
        &[]
    }
}

fn array_of(checker: &mut Checker, element: P<Type>) -> P<Type> {
    checker.create_array_type(element)
}

fn union_of(checker: &mut Checker, mut members: Vec<P<Type>>) -> Option<P<Type>> {
    members.retain(|member| member.flags() != TypeFlags::Never);
    members.dedup();
    match members.as_slice() {
        [] => None,
        [only] => Some(*only),
        _ => Some(checker.get_union_type_exported(&members)),
    }
}

fn widen_element(checker: &mut Checker, ty: P<Type>) -> P<Type> {
    let flags = ty.flags();
    if flags.intersects(TypeFlags::StringLiteral) {
        return checker.get_string_type();
    }
    if flags.intersects(TypeFlags::NumberLiteral) {
        return checker.get_number_type();
    }
    if flags.intersects(TypeFlags::BooleanLiteral) {
        return checker.get_boolean_type();
    }
    if flags.intersects(TypeFlags::BigIntLiteral) {
        return checker.get_big_int_type();
    }
    if flags == TypeFlags::Union {
        let members: Vec<P<Type>> = ty
            .types()
            .iter()
            .map(|member| widen_element(checker, *member))
            .collect();
        return union_of(checker, members).unwrap_or(ty);
    }
    ty
}

fn array_element_with_unknown(
    checker: &mut Checker,
    ty: P<Type>,
    targets: arrays::Targets,
) -> bool {
    if ty.flags() == TypeFlags::Union {
        return ty
            .types()
            .iter()
            .any(|member| array_element_with_unknown(checker, *member, targets));
    }
    let [element] = type_arguments(checker, ty, targets) else {
        return false;
    };
    element.flags() == TypeFlags::Unknown || array_element_with_unknown(checker, *element, targets)
}

/// The nodes of the program and the owner of which body a call runs, shared by the resolvers of
/// one inference.
struct Calls<'n> {
    nodes: &'n [P<Node>],
    bodies: RefCell<CalledBodies>,
}

struct Resolver<'a, 'h> {
    checker: &'a mut Checker,
    calls: &'a Calls<'a>,
    host: &'h HostRegistry,
    facts: Facts,
    resolved: HashMap<P<Node>, P<Type>>,
    resolving: HashSet<P<Node>>,
    declarations: HashMap<P<Node>, P<Type>>,
    returns: HashMap<P<Node>, P<Type>>,
    derived_returns: HashMap<P<Node>, P<Type>>,
    resolving_returns: HashSet<P<Node>>,
}

impl<'a, 'h> Resolver<'a, 'h> {
    fn new(
        checker: &'a mut Checker,
        calls: &'a Calls<'a>,
        host: &'h HostRegistry,
        initial: Facts,
    ) -> Self {
        Self {
            checker,
            calls,
            host,
            declarations: initial.declaration_types.clone(),
            returns: initial.return_types.clone(),
            facts: initial,
            resolved: HashMap::default(),
            resolving: HashSet::default(),
            derived_returns: HashMap::default(),
            resolving_returns: HashSet::default(),
        }
    }

    fn finish(mut self) -> Facts {
        self.facts.declaration_types = self.declarations;
        self.facts.return_types = self.returns;
        self.facts
    }

    fn raw_type(&mut self, node: P<Node>) -> P<Type> {
        self.checker.get_type_at_location(node)
    }

    fn called_body(&mut self, call: P<Node>) -> Option<P<Node>> {
        let mut bodies = self.calls.bodies.borrow_mut();
        bodies.of(self.checker, self.calls.nodes, call)
    }

    fn accessor_body(&mut self, access: P<Node>, declaration: P<Node>) -> Option<P<Node>> {
        let mut bodies = self.calls.bodies.borrow_mut();
        bodies.named(self.checker, self.calls.nodes, access, declaration)
    }

    fn declaration_of_identifier(&mut self, node: P<Node>) -> Option<P<Node>> {
        use_symbol(self.checker, node).and_then(|symbol| symbol.value_declaration())
    }

    fn declaration_type(&mut self, declaration: P<Node>) -> P<Type> {
        if let Some(ty) = self.declarations.get(&declaration).copied() {
            return ty;
        }
        if let Some(ty) = self.resolved.get(&declaration).copied() {
            return ty;
        }
        let raw = match declaration.kind() {
            Kind::VariableDeclaration | Kind::BindingElement | Kind::Parameter => {
                let name = declaration
                    .name()
                    .filter(|name| name.kind() == Kind::Identifier);
                match name.and_then(|name| self.checker.symbol_at(name)) {
                    Some(symbol) => self.checker.get_type_of_symbol_exported(symbol),
                    None => self.raw_type(declaration),
                }
            }
            Kind::PropertyAssignment => self.raw_type(declaration),
            _ => self.raw_type(declaration),
        };
        if !self.resolving.insert(declaration) {
            return raw;
        }
        let found = match declaration.kind() {
            Kind::VariableDeclaration | Kind::BindingElement => {
                self.variable_declaration_type(declaration).unwrap_or(raw)
            }
            _ => raw,
        };
        self.resolving.remove(&declaration);
        self.resolved.insert(declaration, found);
        if found != raw
            && matches!(
                declaration.kind(),
                Kind::VariableDeclaration | Kind::BindingElement | Kind::Parameter
            )
        {
            self.declarations.insert(declaration, found);
            self.facts.node_types.insert(declaration, found);
        }
        found
    }

    fn variable_declaration_type(&mut self, declaration: P<Node>) -> Option<P<Type>> {
        if declaration.type_node().is_some() {
            return None;
        }
        if let Some(initializer) = declaration.initializer() {
            let raw = self.raw_type(initializer);
            let effective = self.resolve(initializer);
            return (effective != raw).then_some(effective);
        }
        // `for (const x of iterable)`: the loop variable takes the element of the effective
        // iterable type when the iterable itself was completed by an element fact.
        let list = declaration
            .parent()
            .filter(|parent| parent.kind() == Kind::VariableDeclarationList)?;
        let statement = list
            .parent()
            .filter(|parent| parent.kind() == Kind::ForOfStatement)?;
        let iterable_node = statement.as_for_in_or_of_statement().expression();
        let raw = self.raw_type(iterable_node);
        let effective = self.resolve(iterable_node);
        if effective == raw {
            return None;
        }
        self.element_type(effective)
    }

    fn element_type(&mut self, ty: P<Type>) -> Option<P<Type>> {
        let targets = self.host.core.array_targets;
        if ty.flags() == TypeFlags::Union {
            let members: Vec<P<Type>> = ty
                .types()
                .iter()
                .filter_map(|member| self.element_type(*member))
                .collect();
            return union_of(self.checker, members);
        }
        if !arrays::is_canonical(ty, targets) {
            return None;
        }
        arrays::array_item_type(self.checker, ty)
    }

    fn receiver_element(&mut self, receiver: P<Type>) -> Option<P<Type>> {
        let receiver = self.checker.get_non_nullable_type(receiver);
        self.element_type(receiver)
    }

    fn adapt_call_result(&mut self, raw: P<Type>, receiver: Option<P<Type>>) -> Option<P<Type>> {
        let receiver_element = receiver.and_then(|ty| self.receiver_element(ty));
        if raw.flags() == TypeFlags::Union {
            let mut changed = false;
            let members: Vec<P<Type>> = raw
                .types()
                .iter()
                .map(|member| {
                    if let Some(adapted) = self.adapt_call_result(*member, receiver) {
                        changed = true;
                        adapted
                    } else {
                        *member
                    }
                })
                .collect();
            return changed.then(|| self.checker.get_union_type_exported(&members));
        }
        let targets = self.host.core.array_targets;
        if array_element_with_unknown(self.checker, raw, targets) {
            let raw_element = type_arguments(self.checker, raw, targets).first().copied();
            if let Some(element) = receiver_element
                && raw_element.is_none_or(|element| {
                    element
                        .flags()
                        .intersects(TypeFlags::Unknown | TypeFlags::Never)
                })
            {
                return Some(array_of(self.checker, element));
            }
        }
        if raw.flags() == TypeFlags::Unknown
            && let Some(element) = receiver_element
        {
            return union_of(
                self.checker,
                vec![element, self.checker.get_undefined_type()],
            );
        }
        if let Some(element) = receiver_element
            && contains_unknown(self.checker, raw, targets)
        {
            let adapted = substitute_unknown(self.checker, raw, element, targets);
            if adapted != raw {
                return Some(adapted);
            }
        }
        None
    }

    fn set_argument_type(&mut self, argument: P<Node>, ty: P<Type>) {
        self.resolved.insert(argument, ty);
        self.facts.node_types.insert(argument, ty);
        if argument.kind() == Kind::ArrayLiteralExpression {
            self.contextualize_array_elements(argument, ty);
        }
    }

    fn contextualize_array_elements(&mut self, node: P<Node>, ty: P<Type>) {
        let Some(element) = self.element_type(ty) else {
            return;
        };
        for &item in node.as_array_literal_expression().elements().nodes() {
            if matches!(
                item.kind(),
                Kind::ObjectLiteralExpression | Kind::ArrayLiteralExpression
            ) {
                self.set_argument_type(item, element);
            }
        }
    }

    fn contextualize_call_arguments(&mut self, node: P<Node>) {
        if let Some(callee) = node.expression()
            && let Some(found) = CollectionCall::of_access(self.checker, callee)
            && found.method.stores_any()
        {
            let receiver = found.receiver;
            let raw_receiver = self.raw_type(receiver);
            let receiver_ty = self.resolve(receiver);
            if receiver_ty != raw_receiver
                && let Some(element) = self.element_type(receiver_ty)
            {
                for (position, argument) in node.arguments().iter().enumerate() {
                    if found.method.slot(position) == Some(StoredAs::Element)
                        && matches!(
                            argument.kind(),
                            Kind::ObjectLiteralExpression | Kind::ArrayLiteralExpression
                        )
                    {
                        self.set_argument_type(*argument, element);
                    }
                }
            }
        }
        let signature = self.checker.get_resolved_signature_exported(node);
        let parameters = signature.parameters().to_vec();
        let arguments = node.arguments().to_vec();
        for (index, parameter) in parameters.iter().enumerate() {
            let Some(declaration) = parameter.value_declaration() else {
                continue;
            };
            if declaration.kind() != Kind::Parameter {
                continue;
            }
            let Some(override_ty) = self.declarations.get(&declaration).copied() else {
                continue;
            };
            let rest = declaration
                .as_parameter_declaration()
                .dot_dot_dot_token()
                .is_some();
            if rest {
                let Some(element) = self.element_type(override_ty) else {
                    continue;
                };
                for argument in arguments.iter().skip(index) {
                    if argument.kind() != Kind::SpreadElement
                        && matches!(
                            argument.kind(),
                            Kind::ObjectLiteralExpression | Kind::ArrayLiteralExpression
                        )
                    {
                        self.set_argument_type(*argument, element);
                    }
                }
            } else if let Some(argument) = arguments.get(index)
                && argument.kind() != Kind::SpreadElement
                && matches!(
                    argument.kind(),
                    Kind::ObjectLiteralExpression | Kind::ArrayLiteralExpression
                )
            {
                self.set_argument_type(*argument, override_ty);
            }
        }
    }

    fn declaration_return_type(&mut self, declaration: P<Node>) -> Option<P<Type>> {
        if let Some(ty) = self.returns.get(&declaration).copied() {
            return Some(ty);
        }
        if let Some(ty) = self.derived_returns.get(&declaration).copied() {
            return Some(ty);
        }
        if !matches!(
            declaration.kind(),
            Kind::FunctionDeclaration
                | Kind::MethodDeclaration
                | Kind::GetAccessor
                | Kind::FunctionExpression
                | Kind::ArrowFunction
        ) || !declaration.type_parameters().is_empty()
            || declaration.type_node().is_some()
            || declaration.modifier_flags().contains(ModifierFlags::Async)
        {
            return None;
        }
        if !self.resolving_returns.insert(declaration) {
            return None;
        }
        let body = declaration.body();
        let mut return_nodes: Vec<P<Node>> = Vec::new();
        if let Some(body) = body {
            if tsrs_ast::is_arrow_function(declaration) && body.kind() != Kind::Block {
                return_nodes.push(body);
            } else {
                collect_return_expressions(body, &mut return_nodes);
            }
        }
        let mut types = Vec::new();
        let mut changed = false;
        for expression in return_nodes {
            let raw_expression = self.raw_type(expression);
            let ty = self.resolve(expression);
            changed |= ty != raw_expression;
            if !ty.flags().intersects(TypeFlags::Void | TypeFlags::Never) && !types.contains(&ty) {
                types.push(ty);
            }
        }
        self.resolving_returns.remove(&declaration);
        if !changed {
            return None;
        }
        let found = union_of(self.checker, types)?;
        self.derived_returns.insert(declaration, found);
        let raw = match declaration.kind() {
            Kind::FunctionDeclaration | Kind::MethodDeclaration | Kind::GetAccessor => {
                let signature = self
                    .checker
                    .get_signature_from_declaration_exported(declaration);
                self.checker
                    .get_return_type_of_signature_exported(signature)
            }
            Kind::FunctionExpression | Kind::ArrowFunction => {
                let ty = self.checker.get_type_at_location(declaration);
                let signatures = self
                    .checker
                    .get_signatures_of_type_exported(ty, SignatureKind::Call);
                let signature = signatures.first().copied()?;
                self.checker
                    .get_return_type_of_signature_exported(signature)
            }
            _ => return None,
        };
        if found != raw {
            self.returns.insert(declaration, found);
            self.facts.return_types.insert(declaration, found);
        }
        Some(found)
    }

    fn resolve(&mut self, node: P<Node>) -> P<Type> {
        if let Some(ty) = self.resolved.get(&node).copied() {
            return ty;
        }
        if let Some(ty) = self.facts.node_types.get(&node).copied() {
            self.resolved.insert(node, ty);
            return ty;
        }
        if matches!(
            node.kind(),
            Kind::VariableDeclaration | Kind::BindingElement | Kind::Parameter
        ) {
            return self.declaration_type(node);
        }
        if !self.resolving.insert(node) {
            return self.raw_type(node);
        }
        let raw = self.raw_type(node);
        let ty = match node.kind() {
            Kind::Identifier => {
                if let Some(declaration) = self.declaration_of_identifier(node) {
                    let computed = self.declaration_type(declaration);
                    if self.declarations.contains_key(&declaration) {
                        computed
                    } else {
                        raw
                    }
                } else {
                    raw
                }
            }
            Kind::PropertyAccessExpression => {
                let member = node.as_property_access_expression();
                if let Some(declaration) = self
                    .checker
                    .get_symbol_at_location_exported(member.name())
                    .and_then(|symbol| symbol.value_declaration())
                {
                    let computed = self.declaration_type(declaration);
                    if self.declarations.contains_key(&declaration) {
                        computed
                    } else if declaration.kind() == Kind::GetAccessor
                        && let Some(body) = self.accessor_body(node, declaration)
                        && let Some(derived) = self.declaration_return_type(body)
                    {
                        derived
                    } else {
                        raw
                    }
                } else {
                    raw
                }
            }
            Kind::ElementAccessExpression => {
                let receiver = node.as_element_access_expression().expression();
                let receiver_ty = self.resolve(receiver);
                let raw_receiver = self.raw_type(receiver);
                match self.element_type(receiver_ty) {
                    Some(item)
                        if receiver_ty != raw_receiver
                            || raw.flags().intersects(
                                TypeFlags::Unknown | TypeFlags::Any | TypeFlags::Never,
                            ) =>
                    {
                        item
                    }
                    _ => raw,
                }
            }
            Kind::ArrayLiteralExpression => self.array_literal_type(node, raw),
            Kind::CallExpression | Kind::NewExpression => {
                let declaration = self
                    .checker
                    .get_resolved_signature_exported(node)
                    .declaration();
                if declaration.is_some() {
                    self.contextualize_call_arguments(node);
                }
                // Why not another body than the signature's: an overload declares its own type.
                // A signature that has no body names none: its type is that of every
                // implementation of the member, which are kept or dropped together.
                let typed_by = declaration.filter(|&declaration| {
                    declaration.body().is_none() || self.called_body(node) == Some(declaration)
                });
                // Why also where the call may run another body: what a function returns is a
                // fact of its declaration. Not of a class member, whose overrides share its
                // signature and would keep the type this one no longer has.
                let derived = typed_by.or(declaration.filter(|declaration| {
                    !declaration.parent().is_some_and(tsrs_ast::is_class_like)
                }));
                let returned =
                    derived.and_then(|declaration| self.declaration_return_type(declaration));
                if let Some(ty) = returned.filter(|_| typed_by.is_some()) {
                    ty
                } else {
                    let receiver = node
                        .expression()
                        .filter(|callee| callee.kind() == Kind::PropertyAccessExpression)
                        .map(|callee| {
                            let receiver = callee.as_property_access_expression().expression();
                            self.resolve(receiver)
                        });
                    if let Some(adapted) = self.adapt_call_result(raw, receiver) {
                        adapted
                    } else if array_element_with_unknown(
                        self.checker,
                        raw,
                        self.host.core.array_targets,
                    ) && let Some(element) = node
                        .arguments()
                        .iter()
                        .filter_map(|argument| {
                            if argument.kind() == Kind::SpreadElement {
                                argument.expression()
                            } else {
                                Some(*argument)
                            }
                        })
                        .find_map(|argument| {
                            let ty = self.resolve(argument);
                            self.receiver_element(ty)
                        })
                    {
                        array_of(self.checker, element)
                    } else {
                        raw
                    }
                }
            }
            Kind::ParenthesizedExpression => node
                .expression()
                .map(|inner| {
                    let ty = self.resolve(inner);
                    if ty != self.raw_type(inner) { ty } else { raw }
                })
                .unwrap_or(raw),
            Kind::NonNullExpression => node
                .expression()
                .map(|inner| {
                    let ty = self.resolve(inner);
                    if ty != self.raw_type(inner) {
                        self.checker.get_non_nullable_type(ty)
                    } else {
                        raw
                    }
                })
                .unwrap_or(raw),
            Kind::SatisfiesExpression => node.expression().map_or(raw, |inner| self.resolve(inner)),
            Kind::SpreadElement => node.expression().map_or(raw, |inner| self.resolve(inner)),
            Kind::ConditionalExpression => self.conditional_type(node, raw),
            Kind::BinaryExpression => self.binary_type(node, raw),
            Kind::PropertyAssignment => self.declaration_type(node),
            _ => raw,
        };
        self.resolving.remove(&node);
        self.resolved.insert(node, ty);
        if ty != raw {
            self.facts.node_types.insert(node, ty);
        }
        ty
    }

    fn array_literal_type(&mut self, node: P<Node>, raw: P<Type>) -> P<Type> {
        if raw.flags() != TypeFlags::Object
            || !raw.object_flags().intersects(ObjectFlags::Reference)
        {
            return raw;
        }
        let targets = self.host.core.array_targets;
        if !array_element_with_unknown(self.checker, raw, targets) {
            return raw;
        }
        let mut elements: Vec<P<Type>> = Vec::new();
        for &item in node.as_array_literal_expression().elements().nodes() {
            if item.kind() == Kind::SpreadElement {
                let operand = item.expression().unwrap_or(item);
                let ty = self.resolve(operand);
                let ty = self.checker.get_non_nullable_type(ty);
                if ty
                    .flags()
                    .intersects(TypeFlags::String | TypeFlags::StringLiteral)
                {
                    elements.push(self.checker.get_string_type());
                } else if let Some(element) = self.element_type(ty) {
                    elements.push(element);
                }
            } else {
                let ty = self.resolve(item);
                if !ty.flags().intersects(TypeFlags::Never) {
                    elements.push(widen_element(self.checker, ty));
                }
            }
        }
        match union_of(self.checker, elements) {
            Some(element) => {
                let array = array_of(self.checker, element);
                if !contains_unknown(self.checker, array, targets) {
                    array
                } else {
                    raw
                }
            }
            None => raw,
        }
    }

    fn conditional_type(&mut self, node: P<Node>, raw: P<Type>) -> P<Type> {
        let conditional = node.as_conditional_expression();
        let when_true = self.resolve(conditional.when_true());
        let when_false = self.resolve(conditional.when_false());
        let targets = self.host.core.array_targets;
        if !array_element_with_unknown(self.checker, raw, targets)
            && raw.flags() != TypeFlags::Unknown
        {
            return raw;
        }
        let mut members = Vec::new();
        for ty in [when_true, when_false] {
            if !(ty.flags() == TypeFlags::Object
                && ty.object_flags().intersects(ObjectFlags::Reference)
                && array_element_with_unknown(self.checker, ty, targets))
            {
                members.push(ty);
            }
        }
        union_of(self.checker, members).unwrap_or(raw)
    }

    fn binary_type(&mut self, node: P<Node>, raw: P<Type>) -> P<Type> {
        let binary = node.as_binary_expression();
        let operator = binary.operator_token().kind();
        if tsrs_ast::is_assignment_operator(operator) {
            if operator == Kind::EqualsToken {
                let right = self.resolve(binary.right());
                let left = binary.left();
                let left_changed = left.kind() == Kind::Identifier
                    && self
                        .declaration_of_identifier(left)
                        .is_some_and(|declaration| self.declarations.contains_key(&declaration))
                    || left.kind() == Kind::ElementAccessExpression;
                if right != self.raw_type(binary.right()) || left_changed {
                    return right;
                }
            }
            return raw;
        }
        if matches!(
            operator,
            Kind::BarBarToken | Kind::QuestionQuestionToken | Kind::AmpersandAmpersandToken
        ) {
            if !array_element_with_unknown(self.checker, raw, self.host.core.array_targets)
                && raw.flags() != TypeFlags::Unknown
            {
                return raw;
            }
            let left = self.resolve(binary.left());
            let right = self.resolve(binary.right());
            let mut members = Vec::new();
            for ty in [left, right] {
                if !(ty.flags() == TypeFlags::Object
                    && ty.object_flags().intersects(ObjectFlags::Reference)
                    && array_element_with_unknown(self.checker, ty, self.host.core.array_targets))
                {
                    members.push(ty);
                }
            }
            if let Some(ty) = union_of(self.checker, members) {
                return ty;
            }
        }
        raw
    }

    fn materialize(&mut self, nodes: &[P<Node>]) {
        for &node in nodes {
            if tsrs_ast::is_expression_node(node)
                || matches!(
                    node.kind(),
                    Kind::Identifier
                        | Kind::VariableDeclaration
                        | Kind::BindingElement
                        | Kind::Parameter
                        | Kind::PropertyAssignment
                )
            {
                self.resolve(node);
            }
        }
    }
}

pub fn collect_return_expressions(node: P<Node>, out: &mut Vec<P<Node>>) {
    if node.kind() == Kind::ReturnStatement {
        if let Some(expression) = node.expression() {
            out.push(expression);
        }
        return;
    }
    if tsrs_ast::is_function_like_declaration(node) {
        return;
    }
    node.for_each_child(&mut |child| {
        collect_return_expressions(child, out);
        false
    });
}

fn contains_unknown(checker: &mut Checker, ty: P<Type>, targets: arrays::Targets) -> bool {
    if ty.flags() == TypeFlags::Unknown {
        return true;
    }
    if ty.flags() == TypeFlags::Union || ty.flags() == TypeFlags::Intersection {
        return ty
            .types()
            .iter()
            .any(|member| contains_unknown(checker, *member, targets));
    }
    type_arguments(checker, ty, targets)
        .iter()
        .any(|argument| contains_unknown(checker, *argument, targets))
}

fn substitute_unknown(
    checker: &mut Checker,
    ty: P<Type>,
    element: P<Type>,
    targets: arrays::Targets,
) -> P<Type> {
    if ty.flags() == TypeFlags::Unknown {
        return element;
    }
    if ty.flags() == TypeFlags::Union || ty.flags() == TypeFlags::Intersection {
        let members: Vec<P<Type>> = ty
            .types()
            .iter()
            .map(|member| substitute_unknown(checker, *member, element, targets))
            .collect();
        return checker.get_union_type_exported(&members);
    }
    let args: Vec<P<Type>> = type_arguments(checker, ty, targets)
        .iter()
        .map(|argument| substitute_unknown(checker, *argument, element, targets))
        .collect();
    if args.len() == 1 {
        return checker.create_array_type(args[0]);
    }
    ty
}

// ---------------------------------------------------------------------------
// Unknown array element inference

type Slot = (P<Node>, usize);

struct Families(HashMap<P<Node>, P<Node>>);

impl Families {
    fn root(&mut self, node: P<Node>) -> P<Node> {
        let mut root = node;
        while let Some(&parent) = self.0.get(&root) {
            if parent == root {
                break;
            }
            root = parent;
        }
        self.0.insert(node, root);
        root
    }
    fn join(&mut self, a: P<Node>, b: P<Node>) {
        let (a, b) = (self.root(a), self.root(b));
        self.0.insert(a, b);
    }
}

fn unknown_array_element(ty: P<Node>) -> Option<P<Node>> {
    (ty.kind() == Kind::ArrayType)
        .then(|| ty.as_array_type_node().element_type())
        .filter(|element| element.kind() == Kind::UnknownKeyword)
}

type UnknownElements = (Vec<(Option<usize>, P<Node>)>, Option<P<Node>>);

fn unknown_elements(declaration: P<Node>) -> UnknownElements {
    let unknown_of = unknown_array_element;
    let parameters = declaration
        .parameters()
        .iter()
        .enumerate()
        .filter_map(|(index, parameter)| Some((Some(index), unknown_of(parameter.type_node()?)?)));
    let result = declaration
        .type_node()
        .and_then(unknown_of)
        .map(|element| (None, element));
    let found: Vec<_> = parameters.chain(result).collect();
    let scalar = declaration
        .type_node()
        .filter(|ty| ty.kind() == Kind::UnknownKeyword)
        .filter(|_| found.iter().any(|(index, _)| index.is_some()));
    (found, scalar)
}

fn is_static(member: P<Node>) -> bool {
    member.modifier_flags().contains(ModifierFlags::Static)
}

fn build_families(
    checker: &mut Checker,
    nodes: &[P<Node>],
    candidates: &[P<Node>],
    declarations: &HashSet<P<Node>>,
    candidate_names: &HashSet<String>,
) -> Families {
    let mut families = Families(HashMap::default());
    for &node in candidates {
        families.root(node);
    }
    for &node in candidates {
        let Some(owner) = node.parent() else { continue };
        if !matches!(
            owner.kind(),
            Kind::ClassDeclaration | Kind::InterfaceDeclaration
        ) {
            continue;
        }
        let name = plain_name(node.name());
        for base in super::inheritance::heritage_declarations(checker, owner) {
            for &other in candidates {
                if other.parent() == Some(base)
                    && plain_name(other.name()) == name
                    && is_static(other) == is_static(node)
                {
                    families.join(node, other);
                }
            }
        }
    }
    for &node in nodes {
        if node.kind() != Kind::Identifier || !candidate_names.contains(node.text()) {
            continue;
        }
        let Some(symbol) = checker.symbol_at(node) else {
            continue;
        };
        let reached = symbol.declarations();
        for &other in reached.iter().skip(1) {
            if declarations.contains(&other) && declarations.contains(&reached[0]) {
                families.join(reached[0], other);
            }
        }
    }
    families
}

fn element_access_calls(
    checker: &mut Checker,
    nodes: &[P<Node>],
    candidates: &[P<Node>],
    families: &mut Families,
    called: &mut HashSet<P<Node>>,
) {
    for &node in nodes {
        if node.kind() != Kind::ElementAccessExpression {
            continue;
        }
        let key = node.as_element_access_expression().argument_expression();
        if !matches!(
            key.kind(),
            Kind::StringLiteral | Kind::NoSubstitutionTemplateLiteral
        ) {
            continue;
        }
        let bound = checker
            .get_symbol_at_location_exported(key)
            .map(|symbol| symbol.declarations().to_vec())
            .filter(|reached| !reached.is_empty());
        for &declaration in candidates {
            let reaches = match &bound {
                Some(reached) => reached.contains(&declaration),
                None => plain_name(declaration.name()).as_deref() == Some(key.text()),
            };
            if reaches {
                called.insert(families.root(declaration));
            }
        }
    }
}

fn forwarded_slot(
    checker: &mut Checker,
    argument: P<Node>,
    declarations: &HashSet<P<Node>>,
) -> Option<Slot> {
    if argument.kind() != Kind::Identifier {
        return None;
    }
    let symbol = checker.get_symbol_at_location_exported(argument)?;
    let [parameter] = symbol.declarations() else {
        return None;
    };
    let owner = parameter.parent()?;
    if parameter.kind() != Kind::Parameter || !declarations.contains(&owner) {
        return None;
    }
    let index = owner.parameters().iter().position(|p| p == parameter)?;
    parameter
        .type_node()
        .and_then(unknown_array_element)
        .map(|_| (owner, index))
}

fn scalar_type(
    checker: &mut Checker,
    element: P<Type>,
    deferred: &mut bool,
    targets: arrays::Targets,
) -> Result<Option<P<Type>>> {
    if element.flags() == TypeFlags::Never {
        return Ok(None);
    }
    if element.flags() == TypeFlags::Unknown {
        *deferred = true;
        return Ok(None);
    }
    let flags = element.flags();
    if flags.intersects(TypeFlags::String | TypeFlags::StringLiteral) {
        return Ok(Some(checker.get_string_type()));
    }
    if flags.intersects(TypeFlags::Number | TypeFlags::NumberLiteral) {
        return Ok(Some(checker.get_number_type()));
    }
    if flags.intersects(TypeFlags::Boolean | TypeFlags::BooleanLiteral) {
        return Ok(Some(checker.get_boolean_type()));
    }
    if flags == TypeFlags::Object
        && element.object_flags().intersects(ObjectFlags::Reference)
        && let [only] = type_arguments(checker, element, targets)
    {
        let nested = scalar_type(checker, *only, deferred, targets)?;
        return Ok(nested.map(|nested| array_of(checker, nested)));
    }
    if flags == TypeFlags::Object
        && element
            .object_flags()
            .intersects(ObjectFlags::Anonymous | ObjectFlags::ObjectLiteral)
        && checker
            .get_signatures_of_type_exported(element, SignatureKind::Call)
            .is_empty()
        && checker
            .get_signatures_of_type_exported(element, SignatureKind::Construct)
            .is_empty()
        && checker.get_index_infos_of_type_exported(element).is_empty()
        && checker
            .get_properties_of_type_exported(element)
            .iter()
            .all(|property| property.flags().contains(SymbolFlags::Property))
    {
        return Ok(Some(element));
    }
    if flags == TypeFlags::Object
        && let Some(symbol) = element.symbol()
        && let [declaration] = symbol.declarations()
        && matches!(
            declaration.kind(),
            Kind::ClassDeclaration | Kind::InterfaceDeclaration
        )
        && declaration.type_parameters().is_empty()
    {
        return Ok(Some(element));
    }
    typeudon_hir::bail_unsupported!("{ARGUMENT_ELEMENT}");
}

fn argument_element(
    checker: &mut Checker,
    ty: P<Type>,
    rest: bool,
    primary: Option<P<Type>>,
    deferred: &mut bool,
    targets: arrays::Targets,
) -> Result<Option<P<Type>>> {
    let element = if rest {
        ty
    } else {
        let [element] = type_arguments(checker, ty, targets) else {
            typeudon_hir::bail_unsupported!("{ARGUMENT_ELEMENT}");
        };
        *element
    };
    if primary == Some(element) {
        return Ok(primary);
    }
    scalar_type(checker, element, deferred, targets)
}

fn infer_unknown(
    checker: &mut Checker,
    calls: &Calls<'_>,
    inputs: &Inputs<'_>,
    host: &HostRegistry,
) -> Result<Facts> {
    let candidates = &inputs.unknown;
    let nodes = &inputs.references;
    let declarations: HashSet<P<Node>> = candidates.iter().copied().collect();
    let candidate_names: HashSet<String> = candidates
        .iter()
        .filter_map(|&candidate| plain_name(candidate.name()))
        .collect();
    let mut families = build_families(checker, nodes, candidates, &declarations, &candidate_names);
    let mut called: HashSet<P<Node>> = HashSet::default();
    element_access_calls(checker, nodes, candidates, &mut families, &mut called);
    let mut facts = Facts::default();
    let mut last_elements: HashMap<Slot, P<Type>> = HashMap::default();
    let max_rounds = 32;
    let mut converged = false;
    for round in 0..max_rounds {
        let mut elements: HashMap<Slot, P<Type>> = HashMap::default();
        let mut forwards: Vec<(Slot, Slot)> = Vec::new();
        let mut waiting: HashSet<Slot> = HashSet::default();
        let mut round_deferred = false;
        let mut next = Facts::default();
        {
            let mut resolver = Resolver::new(checker, calls, host, facts.clone());
            for &node in nodes {
                let name = match node.kind() {
                    Kind::Identifier if candidate_names.contains(node.text()) => node,
                    _ => continue,
                };
                let Some(symbol) = resolver.checker.symbol_at(name) else {
                    continue;
                };
                let symbol_declarations = symbol.declarations().to_vec();
                if !symbol_declarations
                    .iter()
                    .any(|declaration| declarations.contains(declaration))
                {
                    continue;
                }
                let Some(parent) = name.parent() else {
                    continue;
                };
                if declarations.contains(&parent) {
                    continue;
                }
                let member = name.text().to_owned();
                typeudon_hir::ensure_supported!(
                    symbol_declarations
                        .iter()
                        .all(|declaration| declarations.contains(declaration)),
                    "`{member}` takes an `unknown[]` in one declaration and is reached together with another member of the same name"
                );
                // The member is what a call calls, spelled alone or as `receiver.member`.
                let used = match parent.kind() {
                    Kind::PropertyAccessExpression
                        if parent.as_property_access_expression().name() == name =>
                    {
                        parent
                    }
                    _ => name,
                };
                let call = match value_flow::sink(used) {
                    value_flow::Sink::Callee(call) if call.kind() == Kind::CallExpression => {
                        Some(call)
                    }
                    _ => None,
                };
                let Some(call) = call else {
                    typeudon_hir::bail_unsupported!(
                        "`{member}` takes an `unknown[]` and is used other than as a call, so no call site gives it an element type"
                    );
                };
                let signature_declaration = symbol_declarations[0];
                let family = families.root(signature_declaration);
                called.insert(family);
                let arguments = call.as_call_expression().arguments().nodes();
                for (index, parameter) in signature_declaration.parameters().iter().enumerate() {
                    let is_unknown_array = parameter
                        .type_node()
                        .and_then(unknown_array_element)
                        .is_some();
                    if !is_unknown_array {
                        continue;
                    }
                    let is_rest = |declaration: &P<Node>| {
                        declaration
                            .parameters()
                            .get(index)
                            .is_some_and(|parameter| {
                                parameter
                                    .as_parameter_declaration()
                                    .dot_dot_dot_token()
                                    .is_some()
                            })
                    };
                    let rest = is_rest(&signature_declaration);
                    typeudon_hir::ensure_supported!(
                        symbol_declarations
                            .iter()
                            .all(|declaration| is_rest(declaration) == rest),
                        "`{member}` takes an `unknown[]` as a rest parameter in one declaration and as an array in another"
                    );
                    let passed = if rest {
                        arguments.get(index..).unwrap_or_default()
                    } else {
                        arguments.get(index..=index).unwrap_or_default()
                    };
                    for argument in passed {
                        typeudon_hir::ensure_supported!(
                            argument.kind() != Kind::SpreadElement,
                            "a spread argument for the `unknown[]` parameter of `{member}` has no element type"
                        );
                        if !rest
                            && let Some(forwarded) =
                                forwarded_slot(resolver.checker, *argument, &declarations)
                        {
                            let from = (families.root(forwarded.0), forwarded.1);
                            forwards.push(((family, index), from));
                            continue;
                        }
                        let ty = resolver.resolve(*argument);
                        let mut unresolved = false;
                        let targets = host.core.array_targets;
                        let primary = inputs.primary(resolver.checker, *parameter);
                        let found = argument_element(
                            resolver.checker,
                            ty,
                            rest,
                            primary,
                            &mut unresolved,
                            targets,
                        )?;
                        if unresolved {
                            round_deferred = true;
                            waiting.insert((family, index));
                        }
                        let Some(found) = found else {
                            continue;
                        };
                        match elements.get(&(family, index)) {
                            Some(previous) if *previous != found => {
                                let previous = resolver.checker.type_to_string_exported(*previous);
                                let found = resolver.checker.type_to_string_exported(found);
                                typeudon_hir::bail_unsupported!(
                                    "the calls of `{member}` pass `{previous}[]` and `{found}[]` for its `unknown[]` parameter; one element type is needed"
                                );
                            }
                            Some(_) => {}
                            None => {
                                elements.insert((family, index), found);
                            }
                        }
                    }
                }
            }
            loop {
                let mut changed = false;
                for &(a, b) in &forwards {
                    if waiting.contains(&a) != waiting.contains(&b) {
                        waiting.insert(a);
                        waiting.insert(b);
                        changed = true;
                    }
                    match (elements.get(&a).copied(), elements.get(&b).copied()) {
                        (Some(found), None) => {
                            elements.insert(b, found);
                            changed = true;
                        }
                        (None, Some(found)) => {
                            elements.insert(a, found);
                            changed = true;
                        }
                        (Some(x), Some(y)) if x != y => {
                            let x = resolver.checker.type_to_string_exported(x);
                            let y = resolver.checker.type_to_string_exported(y);
                            typeudon_hir::bail_unsupported!(
                                "an `unknown[]` parameter is passed `{x}[]` by one call and forwarded from one that gets `{y}[]`; one element type is needed"
                            );
                        }
                        _ => {}
                    }
                }
                if !changed {
                    break;
                }
            }
            for &declaration in candidates {
                let family = families.root(declaration);
                if called.contains(&family) {
                    continue;
                }
                for (index, _) in unknown_elements(declaration).0 {
                    if let Some(index) = index {
                        elements
                            .entry((family, index))
                            .or_insert_with(|| resolver.checker.get_number_type());
                    }
                }
            }
            for &declaration in candidates {
                let family = families.root(declaration);
                let found_at_start = unknown_elements(declaration).0;
                let first = found_at_start.iter().find_map(|(index, _)| *index);
                for (index, _) in &found_at_start {
                    let slot = (family, index.or(first).unwrap_or(usize::MAX));
                    let Some(&element) = elements.get(&slot) else {
                        continue;
                    };
                    let Some(index) = index else { continue };
                    let Some(&parameter) = declaration.parameters().get(*index) else {
                        continue;
                    };
                    let array = array_of(resolver.checker, element);
                    next.declaration_types.insert(parameter, array);
                    next.node_types.insert(parameter, array);
                }
                let (found, scalar) = unknown_elements(declaration);
                let is_result_array = found.iter().any(|(index, _)| index.is_none());
                let first = found.iter().find_map(|(index, _)| *index);
                let slot = (family, first.unwrap_or(usize::MAX));
                if let Some(&element) = elements.get(&slot) {
                    if is_result_array {
                        let array = array_of(resolver.checker, element);
                        next.return_types.insert(declaration, array);
                    } else if scalar.is_some() {
                        let value = if !called.contains(&family) {
                            union_of(
                                resolver.checker,
                                vec![element, resolver.checker.get_undefined_type()],
                            )
                            .unwrap_or(element)
                        } else {
                            element
                        };
                        next.return_types.insert(declaration, value);
                    }
                }
            }
        }
        let stable = elements == last_elements;
        facts = next;
        last_elements = elements;
        if !round_deferred && stable {
            converged = true;
            break;
        }
        if round + 1 == max_rounds {
            if round_deferred {
                typeudon_hir::bail_unsupported!("{ARGUMENT_ELEMENT}");
            }
            converged = true;
        }
    }
    if !converged {
        typeudon_hir::bail_unsupported!("{ARGUMENT_ELEMENT}");
    }
    keep_fitting_results(checker, calls, host, candidates, &mut families, &mut facts);
    Ok(facts)
}

/// Takes the element type back from an `unknown` result where a result of the body, or of another
/// member of its family, is known to be no value of that type: it keeps the written type.
/// Repeats because a result can be the result of another helper that loses its type here.
fn keep_fitting_results(
    checker: &mut Checker,
    calls: &Calls<'_>,
    host: &HostRegistry,
    candidates: &[P<Node>],
    families: &mut Families,
    facts: &mut Facts,
) {
    loop {
        let mut misfits: HashSet<P<Node>> = HashSet::default();
        let mut resolver = Resolver::new(checker, calls, host, facts.clone());
        for &declaration in candidates {
            let (Some(_), Some(body), Some(&value)) = (
                unknown_elements(declaration).1,
                declaration.body(),
                facts.return_types.get(&declaration),
            ) else {
                continue;
            };
            let mut returns = Vec::new();
            collect_return_expressions(body, &mut returns);
            if returns.into_iter().any(|expression| {
                let result = resolver.resolve(expression);
                // Why neither `unknown` nor a `null` or `undefined` part is a misfit: the
                // resolver can not tell what an `unknown` result is, and an element read it could
                // prove present still carries `undefined` here. Storage refuses what does not fit.
                if result.flags() == TypeFlags::Unknown {
                    return false;
                }
                let present = resolver.checker.get_non_nullable_type(result);
                !resolver
                    .checker
                    .is_type_assignable_to_exported(present, value)
            }) {
                misfits.insert(families.root(declaration));
            }
        }
        let typed = facts.return_types.len();
        for &declaration in candidates {
            if unknown_elements(declaration).1.is_some()
                && misfits.contains(&families.root(declaration))
            {
                facts.return_types.remove(&declaration);
            }
        }
        if facts.return_types.len() == typed {
            break;
        }
    }
}

// ---------------------------------------------------------------------------
// Evolving empty array inference

pub(super) fn declares_empty_array(node: P<Node>) -> bool {
    if node.kind() != Kind::ArrayLiteralExpression {
        return false;
    }
    node.as_array_literal_expression()
        .elements()
        .nodes()
        .is_empty()
}

fn elements_of(literal: P<Node>) -> Vec<P<Node>> {
    let mut elements = Vec::new();
    literal.for_each_child(&mut |child| {
        elements.push(child);
        false
    });
    elements
}

fn union_members(ty: P<Type>) -> Vec<P<Type>> {
    if ty.flags() == TypeFlags::Union {
        ty.types().to_vec()
    } else {
        vec![ty]
    }
}

/// A homogeneous set of current contributions has the primary's join only
/// when at least one survives. Slicing can remove the only concrete write.
fn evolving_element(
    checker: &mut Checker,
    host: &HostRegistry,
    elements: &[P<Type>],
    primary: Option<P<Type>>,
) -> Option<P<Type>> {
    let elements = elements
        .iter()
        .copied()
        .filter(|ty| !ty.flags().intersects(TypeFlags::Never | TypeFlags::Any));
    if let Some(expected) = primary {
        let mut observed = elements.clone();
        let mut matches = |ty: P<Type>| {
            ty == expected
                || (ty
                    .flags()
                    .intersects(TypeFlags::Literal | TypeFlags::BooleanLiteral)
                    && widen_element(checker, ty) == expected)
        };
        if observed.next().is_some_and(&mut matches) && observed.all(matches) {
            return Some(expected);
        }
    }
    let mut members = Vec::new();
    for element in elements {
        let element = widen_element(checker, element);
        if representable_element(checker, element, 0, host) && !members.contains(&element) {
            members.push(element);
        }
    }
    union_of(checker, members)
}

fn infer_evolving(
    checker: &mut Checker,
    calls: &Calls<'_>,
    inputs: &Inputs<'_>,
    host: &HostRegistry,
    initial: Facts,
) -> Result<Facts> {
    let mut facts = initial;
    if inputs.locals.is_empty() && inputs.objects.is_empty() {
        return Ok(facts);
    }
    // The primary supplies the candidate sites. Resolve each actual reference in
    // this checker's arena once, rather than visiting every unrelated candidate's
    // references for each local. The raw-symbol guard below retains the original
    // lookup semantics (a shorthand name also has a separate value symbol).
    // A candidate may turn out to need no reference lookup at all. The first
    // actual demand uses the original ordered slice; only a second demand can
    // amortize a shared index. Both paths keep the same raw-symbol guard below.
    let references = std::cell::OnceCell::new();
    let asked = std::cell::Cell::new(false);
    let references_for = |checker: &mut Checker, symbol| {
        if !asked.replace(true) {
            return inputs.references.as_slice();
        }
        references
            .get_or_init(|| source::reference_inventory(checker, &inputs.references, |_| {}))
            .get(&symbol)
            .map(Vec::as_slice)
            .unwrap_or_default()
    };
    for &node in &inputs.locals {
        let name = node.name().unwrap();
        let initializer = node.initializer().unwrap();
        let Some(symbol) = checker.get_symbol_at_location_exported(name) else {
            continue;
        };
        let declared = checker.get_type_of_symbol_exported(symbol);
        let [declared_element] = type_arguments(checker, declared, host.core.array_targets) else {
            continue;
        };
        if !declared_element
            .flags()
            .intersects(TypeFlags::Any | TypeFlags::Never)
        {
            continue;
        }
        let mut elements: Vec<P<Type>> = Vec::new();
        // Whether the array is replaced by a value that no expression here spells.
        let mut unknown = false;
        for &reference in references_for(checker, symbol) {
            if reference.kind() != Kind::Identifier
                || reference == name
                || reference.text() != name.text()
                || checker.get_symbol_at_location_exported(reference) != Some(symbol)
            {
                continue;
            }
            if crate::check::is_written(reference) {
                let Some(types) = assigned_types(checker, host, reference) else {
                    unknown = true;
                    break;
                };
                for array in types.into_iter().flat_map(union_members) {
                    if let [element] = type_arguments(checker, array, host.core.array_targets) {
                        elements.push(*element);
                    }
                }
                continue;
            }
            match written_elements(checker, calls, host, reference, &facts) {
                Some(written) => elements.extend(written),
                None => {
                    let ty = checker.get_type_at_location(reference);
                    for array in union_members(ty) {
                        let [element] = type_arguments(checker, array, host.core.array_targets)
                        else {
                            elements.clear();
                            break;
                        };
                        elements.push(*element);
                    }
                }
            }
        }
        let primary = inputs.primary(checker, node);
        let Some(element) =
            evolving_element(checker, host, &elements, primary).filter(|_| !unknown)
        else {
            continue;
        };
        let array = array_of(checker, element);
        facts.declaration_types.insert(node, array);
        facts.node_types.insert(node, array);
        facts.node_types.insert(initializer, array);
    }
    // Empty array fields of object literal locals. The checker identifies the
    // actual property declaration, including reads through inferred aliases.
    // These are carrier demands, not an alias/escape certificate: the shared
    // storage checks still require every actual write and boundary to fit it.
    let mut candidates = Vec::new();
    let mut properties = HashSet::default();
    for &node in &inputs.objects {
        let name = node.name().unwrap();
        let initializer = node.initializer().unwrap();
        let mut fields = Vec::new();
        empty_array_fields(checker, initializer, &mut Vec::new(), &mut fields, host);
        if fields.is_empty() {
            continue;
        }
        let Some(symbol) = checker.get_symbol_at_location_exported(name) else {
            continue;
        };
        let mut expected: Vec<P<Type>> = Vec::new();
        let mut complete = true;
        for &reference in references_for(checker, symbol) {
            if reference.kind() != Kind::Identifier
                || reference == name
                || reference.text() != name.text()
                || checker.get_symbol_at_location_exported(reference) != Some(symbol)
            {
                continue;
            }
            // Reading or writing a member of the local states nothing about the whole of it.
            if matches!(
                value_flow::sink(reference),
                value_flow::Sink::Member(_) | value_flow::Sink::Element(_)
            ) {
                continue;
            }
            if let Some(context) =
                checker.get_contextual_type_exported(reference, ContextFlags::None)
            {
                expected.push(context);
            } else {
                complete = false;
            }
        }
        for (path, literal, property) in fields {
            properties.insert(property);
            let contexts = expected
                .iter()
                .map(|&context| field_type(checker, context, &path, host))
                .collect::<Vec<_>>();
            candidates.push((property, literal, contexts, complete));
        }
    }
    let demands = empty_member_demands(checker, calls.nodes, host, &properties);
    let mut field_facts = Vec::new();
    for (property, literal, contexts, complete) in candidates {
        if let Some(direct) = demands.get(&property) {
            let mut kinds = direct.clone();
            for context in contexts.iter().flatten() {
                if let Some(carrier) = empty_array_demand(checker, *context, host) {
                    kinds.insert(carrier);
                }
            }
            // Every concrete selected view must use the same checked carrier.
            // A non-carrier observation contributes no proof and no type.
            if let [ty] = kinds.into_iter().collect::<Vec<_>>().as_slice() {
                field_facts.push((property, literal, *ty));
            }
        } else if complete && !contexts.is_empty() {
            // Preserve the existing whole-record contextual inference.
            let Some(types) = contexts.into_iter().collect::<Option<HashSet<_>>>() else {
                continue;
            };
            if let [ty] = types.into_iter().collect::<Vec<_>>().as_slice() {
                field_facts.push((property, literal, *ty));
            }
        }
    }
    for (property, literal, ty) in field_facts {
        facts.declaration_types.insert(property, ty);
        facts.node_types.insert(property, ty);
        facts.node_types.insert(literal, ty);
    }
    Ok(facts)
}

/// The type arguments of the default library's `Iterable` interface reference.
fn iterable_arguments(
    checker: &mut Checker,
    host: &HostRegistry,
    ty: P<Type>,
) -> Option<Vec<P<Type>>> {
    let target = host.core.iterable_target?;
    (ty.flags() == TypeFlags::Object
        && ty.object_flags().intersects(ObjectFlags::Reference)
        && ty.target() == Some(target))
    .then(|| crate::type_arguments(checker, ty).to_vec())
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum IterableCarrierKind {
    Array,
    Set,
    Map,
    Text,
}

type IterableCarrier = (IterableCarrierKind, Vec<P<Type>>, P<Type>);

/// The concrete carrier type that may represent an `Iterable<T>` value and its family and type
/// arguments. Only carriers whose iteration is already lowered by the shared source/consumer
/// checks and that are not sparse or unproved are admitted; a generator iterator, a project
/// iterable and an external type stay refused by their existing owners.
fn iterable_carrier(
    checker: &mut Checker,
    host: &HostRegistry,
    ty: P<Type>,
) -> Option<IterableCarrier> {
    if ty.flags() == TypeFlags::Object && ty.object_flags().intersects(ObjectFlags::Reference) {
        let target = ty.target();
        let arguments = crate::type_arguments(checker, ty).to_vec();
        if host.core.array_targets.contains(target) && arguments.len() == 1 {
            return Some((IterableCarrierKind::Array, arguments, ty));
        }
        if target.is_some()
            && (target == host.core.set_target || target == host.core.readonly_set_target)
            && arguments.len() == 1
        {
            return Some((IterableCarrierKind::Set, arguments, ty));
        }
        if target.is_some()
            && (target == host.core.map_target || target == host.core.readonly_map_target)
            && arguments.len() == 2
        {
            return Some((IterableCarrierKind::Map, arguments, ty));
        }
    }
    if ty.flags().intersects(TypeFlags::StringLike) {
        return Some((
            IterableCarrierKind::Text,
            Vec::new(),
            checker.get_string_type(),
        ));
    }
    None
}

#[derive(Clone)]
struct IterableCandidate {
    declaration: P<Node>,
    returns: bool,
    sources: Vec<P<Node>>,
}

struct IterableDeclarations {
    declarations: Vec<(P<Node>, bool)>,
    private_incoming: HashMap<P<Node>, Vec<P<Node>>>,
}

/// Select annotated declarations and retain the complete entrance for a
/// private parameter whose class participates in heritage.
fn iterable_declarations(
    checker: &mut Checker,
    host: &HostRegistry,
    source: &[P<Node>],
) -> IterableDeclarations {
    let related = super::inheritance::in_heritage(checker, source);
    let is_virtual = |declaration: P<Node>| -> bool {
        let Some(parent) = declaration.parent() else {
            return false;
        };
        if !tsrs_ast::is_method_declaration(parent)
            && !tsrs_ast::is_method_signature_declaration(parent)
        {
            return false;
        }
        parent.parent().is_some_and(|owner| {
            tsrs_ast::is_interface_declaration(owner) || related.contains(&owner)
        })
    };
    let annotated = |checker: &mut Checker, node: P<Node>| -> bool {
        node.type_node().is_some_and(|annotation| {
            let ty = checker.get_type_at_location(annotation);
            iterable_arguments(checker, host, ty).is_some()
        })
    };
    let mut declarations: Vec<(P<Node>, bool)> = Vec::new();
    let mut private_incoming = HashMap::default();
    let mut names = super::shared_writes::flow::whole::Names::default();
    for &node in source {
        let returns = if tsrs_ast::is_parameter_declaration(node) {
            let parameter = node.as_parameter_declaration();
            if parameter.dot_dot_dot_token().is_some()
                || tsrs_ast::is_this_parameter(node)
                || node
                    .name()
                    .is_none_or(|name| name.kind() != Kind::Identifier)
                || !annotated(checker, node)
            {
                continue;
            }
            if is_virtual(node) {
                // A class participating in heritage has no general dispatch
                // proof. A complete private callable receipt instead proves
                // the exact member and every actual incoming argument.
                let Some((_, incoming)) =
                    super::shared_writes::flow::whole::closed_callable_arguments(
                        checker, source, &mut names, node,
                    )
                else {
                    continue;
                };
                private_incoming.insert(node, incoming);
            }
            false
        } else if tsrs_ast::is_property_declaration(node) || tsrs_ast::is_variable_declaration(node)
        {
            if node
                .name()
                .is_none_or(|name| name.kind() != Kind::Identifier)
                || !annotated(checker, node)
            {
                continue;
            }
            false
        } else if tsrs_ast::is_function_declaration(node)
            || tsrs_ast::is_method_declaration(node)
            || tsrs_ast::is_function_expression(node)
            || tsrs_ast::is_arrow_function(node)
        {
            if !node.type_parameters().is_empty()
                || value_flow::is_generator(node)
                || node.modifier_flags().contains(ModifierFlags::Async)
                || node.body().is_none()
                || is_virtual(node)
                || !annotated(checker, node)
            {
                continue;
            }
            true
        } else {
            continue;
        };
        declarations.push((node, returns));
    }
    IterableDeclarations {
        declarations,
        private_incoming,
    }
}

/// Resolve a single physical representation for each checked iterable declaration.
/// Different closed calls may specialize independently. A mixed slot needs a tag.
fn infer_iterable_carriers(
    checker: &mut Checker,
    calls: &Calls<'_>,
    host: &HostRegistry,
    source: &[P<Node>],
    facts: &mut Facts,
) -> Result<()> {
    if host.core.iterable_target.is_none() {
        return Ok(());
    }
    let IterableDeclarations {
        declarations,
        private_incoming,
    } = iterable_declarations(checker, host, source);
    if declarations.is_empty() {
        return Ok(());
    }
    let candidate_parameters: HashSet<P<Node>> = declarations
        .iter()
        .filter(|(_, returns)| !*returns)
        .map(|(node, _)| *node)
        .filter(|node| node.kind() == Kind::Parameter)
        .collect();
    let mut incoming_calls = HashMap::default();
    let mut arguments: HashMap<P<Node>, Vec<P<Node>>> = HashMap::default();
    let mut spoiled: HashSet<P<Node>> = HashSet::default();
    for &node in source {
        if !tsrs_ast::is_call_or_new_expression(node) {
            continue;
        }
        let signature = checker.get_resolved_signature_exported(node);
        let Some(declaration) = signature.declaration() else {
            continue;
        };
        let call_arguments = node.arguments();
        let first_spread = call_arguments
            .iter()
            .position(|argument| argument.kind() == Kind::SpreadElement);
        let skipped = declaration
            .parameters()
            .first()
            .is_some_and(|first| tsrs_ast::is_this_parameter(*first));
        for (position, parameter) in declaration
            .parameters()
            .iter()
            .skip(usize::from(skipped))
            .enumerate()
        {
            if !candidate_parameters.contains(parameter) {
                continue;
            }
            if first_spread.is_some_and(|spread| position >= spread) {
                spoiled.insert(*parameter);
                continue;
            }
            match call_arguments.get(position) {
                None => {
                    if parameter.initializer().is_none() {
                        spoiled.insert(*parameter);
                    }
                }
                Some(argument) if argument.kind() == Kind::SpreadElement => {
                    spoiled.insert(*parameter);
                }
                Some(argument) => {
                    incoming_calls.insert(*argument, node);
                    arguments.entry(*parameter).or_default().push(*argument);
                }
            }
        }
    }
    let writes = value_flow::Sources::new(checker, source, &host.library.array_lengths);
    let mut candidates = Vec::with_capacity(declarations.len());
    for (declaration, returns) in declarations {
        let mut list = if returns {
            let Some(body) = declaration.body() else {
                continue;
            };
            let mut returns_list = Vec::new();
            if tsrs_ast::is_arrow_function(declaration) && body.kind() != Kind::Block {
                returns_list.push(body);
            } else {
                collect_return_expressions(body, &mut returns_list);
            }
            returns_list
        } else {
            arguments.remove(&declaration).unwrap_or_default()
        };
        if !returns {
            if let Some(initializer) = declaration.initializer() {
                list.push(initializer);
            }
            if let Some(incoming) = private_incoming.get(&declaration)
                && list.iter().copied().collect::<HashSet<_>>()
                    != incoming.iter().copied().collect::<HashSet<_>>()
            {
                // The carrier's ordinary selected inputs must be the entire
                // closed method entrance, not just a subset of its calls.
                spoiled.insert(declaration);
            }
            for written in writes.writes(declaration) {
                match written {
                    value_flow::Written::Value(expression) => list.push(*expression),
                    value_flow::Written::Unspelled(_) => {
                        spoiled.insert(declaration);
                    }
                }
            }
        }
        if list.is_empty() {
            spoiled.insert(declaration);
        }
        // Parameter partitions specialize a whole call. For storage and results
        // each conditional arm can enter the same slot independently.
        if !candidate_parameters.contains(&declaration) {
            let mut pending = std::mem::take(&mut list);
            pending.reverse();
            while let Some(value) = pending.pop() {
                let inner =
                    crate::wrappers::skip_outer_expressions(value, crate::wrappers::PARENTHESES);
                if let Some((left, right)) = value_flow::conditional_arms(inner) {
                    pending.extend([right, left]);
                } else {
                    list.push(value);
                }
            }
        }
        candidates.push(IterableCandidate {
            declaration,
            returns,
            sources: list,
        });
    }
    let mut declaration_carriers: HashMap<P<Node>, P<Type>> = HashMap::default();
    let mut return_carriers: HashMap<P<Node>, P<Type>> = HashMap::default();
    for _ in 0..=candidates.len() {
        let mut provisional = facts.clone();
        provisional
            .declaration_types
            .extend(declaration_carriers.iter().map(|(node, ty)| (*node, *ty)));
        provisional
            .node_types
            .extend(declaration_carriers.iter().map(|(node, ty)| (*node, *ty)));
        provisional
            .return_types
            .extend(return_carriers.iter().map(|(node, ty)| (*node, *ty)));
        let mut changed = false;
        {
            let mut resolver = Resolver::new(checker, calls, host, provisional);
            for candidate in &candidates {
                let declaration = candidate.declaration;
                if declaration_carriers.contains_key(&declaration)
                    || return_carriers.contains_key(&declaration)
                    || spoiled.contains(&declaration)
                {
                    continue;
                }
                let mut carriers: Vec<IterableCarrier> = Vec::new();
                let mut pending = false;
                let mut incoming = Vec::new();
                let mut inputs = Vec::new();
                for &expression in &candidate.sources {
                    let ty = resolver.resolve(expression);
                    if let Some(found) = iterable_carrier(resolver.checker, host, ty) {
                        inputs.push((expression, found.0));
                        let group = carriers
                            .iter()
                            .position(|(kind, arguments, _)| {
                                *kind == found.0
                                    && arguments.len() == found.1.len()
                                    && arguments.iter().zip(&found.1).all(|(left, right)| {
                                        resolver.checker.is_type_identical_to(*left, *right)
                                    })
                            })
                            .unwrap_or_else(|| {
                                carriers.push(found);
                                carriers.len() - 1
                            });
                        if let Some(&call) = incoming_calls.get(&expression) {
                            incoming.push((call, group));
                        }
                    } else if iterable_arguments(resolver.checker, host, ty).is_some() {
                        pending = true;
                    } else {
                        spoiled.insert(declaration);
                        pending = true;
                        break;
                    }
                }
                if pending {
                    continue;
                }
                if carriers.len() > 1 {
                    if private_incoming.contains_key(&declaration) {
                        // The method has one retained parameter storage, not
                        // the free callable's per-call carrier partition.
                        spoiled.insert(declaration);
                        continue;
                    }
                    if candidate_parameters.contains(&declaration)
                        && incoming.len() == candidate.sources.len()
                    {
                        facts.partitions.push(CallPartition {
                            parameter: declaration,
                            incoming,
                        });
                    } else if !candidate_parameters.contains(&declaration)
                        && let Some(join) =
                            mixed::Join::new(resolver.checker, candidate, &carriers, inputs)
                    {
                        facts.joins.push(join);
                    }
                    spoiled.insert(declaration);
                    continue;
                }
                if let Some((_, _, carrier)) = carriers.pop() {
                    if candidate.returns {
                        return_carriers.insert(declaration, carrier);
                    } else {
                        declaration_carriers.insert(declaration, carrier);
                    }
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    if !facts.joins.is_empty() {
        facts.forwarding = candidates
            .into_iter()
            .filter(|candidate| {
                let d = candidate.declaration;
                !spoiled.contains(&d)
                    && !declaration_carriers.contains_key(&d)
                    && !return_carriers.contains_key(&d)
            })
            .collect();
    }
    for (declaration, ty) in declaration_carriers {
        facts.declaration_types.insert(declaration, ty);
        facts.node_types.insert(declaration, ty);
    }
    for (declaration, ty) in return_carriers {
        facts.return_types.insert(declaration, ty);
    }
    Ok(())
}

/// The types of the arrays a write of `reference` gives it, or `None` where no expression spells
/// them, as in a destructuring pattern.
fn assigned_types(
    checker: &mut Checker,
    host: &HostRegistry,
    reference: P<Node>,
) -> Option<Vec<P<Type>>> {
    if let Some(value) = super::value_flow::write_of(reference).and_then(|write| write.value) {
        return Some(vec![checker.get_type_at_location(value)]);
    }
    // `for (reference of arrays)` gives it each element of what is iterated.
    let head = super::value_flow::write_of(reference)
        .filter(|write| !write.in_pattern && write.node.kind() == Kind::ForOfStatement)?
        .node;
    let iterated = checker.get_type_at_location(head.as_for_in_or_of_statement().expression());
    let mut types = Vec::new();
    for array in union_members(iterated) {
        let [element] = type_arguments(checker, array, host.core.array_targets) else {
            return None;
        };
        types.push(*element);
    }
    Some(types)
}

/// The element types that the use of `reference` writes into its array; `None` where it writes
/// none that is spelled, so that the type of the reference says what the array holds.
fn written_elements(
    checker: &mut Checker,
    calls: &Calls<'_>,
    host: &HostRegistry,
    reference: P<Node>,
    facts: &Facts,
) -> Option<Vec<P<Type>>> {
    let values = match value_flow::sink(value_flow::unwrapped(reference)) {
        value_flow::Sink::Member(access) => {
            let found = CollectionCall::of_access(checker, access)
                .filter(|found| found.method.stores_any())?;
            found
                .stored()
                .into_iter()
                .filter(|&(_, slot)| slot == StoredAs::Element)
                .map(|(argument, _)| argument)
                .collect()
        }
        value_flow::Sink::Element(access) => vec![value_flow::write_of(access)?.value?],
        _ => return None,
    };
    let mut types = Vec::new();
    for value in values {
        let mut resolver = Resolver::new(checker, calls, host, facts.clone());
        if value.kind() == Kind::SpreadElement {
            let spread = resolver.resolve(value.expression()?);
            let [element] = type_arguments(resolver.checker, spread, host.core.array_targets)
            else {
                return Some(Vec::new());
            };
            types.push(*element);
        } else {
            types.push(resolver.resolve(value));
        }
    }
    Some(types)
}

fn representable_element(
    checker: &mut Checker,
    ty: P<Type>,
    depth: usize,
    host: &HostRegistry,
) -> bool {
    if depth > 6 {
        return false;
    }
    if let Some(alias) = ty.alias()
        && alias.type_arguments().is_empty()
    {
        return true;
    }
    let flags = ty.flags();
    if flags.intersects(TypeFlags::TypeParameter) {
        return true;
    }
    if flags.intersects(
        TypeFlags::Boolean
            | TypeFlags::String
            | TypeFlags::Number
            | TypeFlags::BigInt
            | TypeFlags::Null
            | TypeFlags::Undefined
            | TypeFlags::Literal
            | TypeFlags::BooleanLiteral
            | TypeFlags::TemplateLiteral,
    ) {
        return true;
    }
    if flags == TypeFlags::Union {
        return ty
            .types()
            .iter()
            .all(|member| representable_element(checker, *member, depth + 1, host));
    }
    if flags == TypeFlags::Object
        && ty.object_flags().intersects(ObjectFlags::Reference)
        && arrays::is_canonical(ty, host.core.array_targets)
    {
        return match type_arguments(checker, ty, host.core.array_targets) {
            [element] => representable_element(checker, *element, depth + 1, host),
            _ => false,
        };
    }
    if flags == TypeFlags::Object {
        if ty
            .object_flags()
            .intersects(ObjectFlags::Anonymous | ObjectFlags::ObjectLiteral)
        {
            if !checker
                .get_signatures_of_type_exported(ty, SignatureKind::Call)
                .is_empty()
                || !checker
                    .get_signatures_of_type_exported(ty, SignatureKind::Construct)
                    .is_empty()
                || !checker.get_index_infos_of_type_exported(ty).is_empty()
            {
                return false;
            }
            return checker
                .get_properties_of_type_exported(ty)
                .iter()
                .all(|property| {
                    if !property.flags().contains(SymbolFlags::Property) {
                        return false;
                    }
                    let value = checker.get_type_of_symbol_exported(*property);
                    representable_element(checker, value, depth + 1, host)
                });
        }
        if let Some(symbol) = ty.symbol()
            && let [declaration] = symbol.declarations()
            && matches!(
                declaration.kind(),
                Kind::ClassDeclaration | Kind::InterfaceDeclaration
            )
        {
            return declaration.type_parameters().is_empty();
        }
    }
    false
}

/// A concrete array layout demanded by a checked context. The inferred
/// empty array is mutable; its element type determines the payload, not the
/// spelling of a readonly or mutable view.
fn empty_array_demand(checker: &mut Checker, ty: P<Type>, host: &HostRegistry) -> Option<P<Type>> {
    let [element] = type_arguments(checker, ty, host.core.array_targets) else {
        return None;
    };
    let element = *element;
    if element
        .flags()
        .intersects(TypeFlags::Never | TypeFlags::Any | TypeFlags::Unknown)
        || !representable_element(checker, element, 0, host)
    {
        return None;
    }
    Some(array_of(checker, element))
}

/// Direct checked member reads can demand a carrier irrespective of whether
/// their holder is itself passed through a typed whole-record context.
fn empty_member_demands(
    checker: &mut Checker,
    nodes: &[P<Node>],
    host: &HostRegistry,
    properties: &HashSet<P<Node>>,
) -> HashMap<P<Node>, HashSet<P<Type>>> {
    use crate::check::shared_writes::flow::Step;
    let mut demands = HashMap::<P<Node>, HashSet<P<Type>>>::default();
    if properties.is_empty() {
        return demands;
    }
    let names: HashSet<_> = properties
        .iter()
        .filter_map(|p| plain_name(p.name()))
        .collect();
    for &access in nodes {
        // The spelled property name is only a worklist filter. Its actual
        // checked declaration below is the evidence.
        if tsrs_ast::is_property_access_expression(access)
            && !access
                .name()
                .is_some_and(|name| names.contains(name.text()))
        {
            continue;
        }
        if !(tsrs_ast::is_property_access_expression(access)
            || tsrs_ast::is_element_access_expression(access))
            || value_flow::write_of(access).is_some()
            || crate::check::registration::in_optional_chain(access)
        {
            continue;
        }
        let Some(Step::Member(name)) = value_flow::accessed_part(checker, access) else {
            continue;
        };
        if !names.contains(name.as_str()) {
            continue;
        }
        let Some(receiver) = access.expression() else {
            continue;
        };
        let held = checker.get_type_at_location(receiver);
        let Some(member) = checker.get_property_of_type_exported(held, &name) else {
            continue;
        };
        let [property] = member.declarations() else {
            continue;
        };
        if !properties.contains(property) {
            continue;
        }
        let Some(context) = checker.get_contextual_type_exported(access, ContextFlags::None) else {
            continue;
        };
        if let Some(ty) = empty_array_demand(checker, context, host) {
            demands.entry(*property).or_default().insert(ty);
        }
    }
    demands
}

fn empty_array_fields(
    checker: &mut Checker,
    literal: P<Node>,
    path: &mut Vec<String>,
    out: &mut Vec<(Vec<String>, P<Node>, P<Node>)>,
    host: &HostRegistry,
) {
    for property in elements_of(literal) {
        if property.kind() != Kind::PropertyAssignment {
            continue;
        }
        let Some(key) = property.name().filter(|key| key.kind() == Kind::Identifier) else {
            continue;
        };
        let Some(value) = property.initializer() else {
            continue;
        };
        path.push(key.text().to_owned());
        if value.kind() == Kind::ArrayLiteralExpression && elements_of(value).is_empty() {
            let ty = checker.get_type_at_location(value);
            if matches!(type_arguments(checker, ty, host.core.array_targets), [element] if element.flags().intersects(TypeFlags::Never))
            {
                out.push((path.clone(), value, property));
            }
        } else if value.kind() == Kind::ObjectLiteralExpression {
            empty_array_fields(checker, value, path, out, host);
        }
        path.pop();
    }
}

fn field_type(
    checker: &mut Checker,
    context: P<Type>,
    path: &[String],
    host: &HostRegistry,
) -> Option<P<Type>> {
    let mut current = vec![context];
    for key in path {
        let mut next = Vec::new();
        for ty in current {
            for member in union_members(ty) {
                if nullability::is_nullish(member) {
                    continue;
                }
                let property = checker
                    .get_properties_of_type_exported(member)
                    .iter()
                    .copied()
                    .find(|property| property.name() == key)?;
                next.push(checker.get_type_of_symbol_exported(property));
            }
        }
        current = next;
    }
    let mut types = Vec::new();
    for ty in current {
        for member in union_members(ty) {
            if !arrays::is_canonical(member, host.core.array_targets) {
                return None;
            }
        }
        if !types.contains(&ty) {
            types.push(ty);
        }
    }
    let [ty] = types.as_slice() else {
        return None;
    };
    Some(*ty)
}

// ---------------------------------------------------------------------------
// Which units a fact can reach

/// A top-level statement, or one child of a top-level class: a range of the pre-order node list.
struct Unit {
    start: usize,
    end: usize,
    /// The names other units reach a declaration of this one by.
    exported: Vec<String>,
    /// Whether it gives a member a computed name, which a use need not spell:
    /// `[KEY]() {}` is called as `x.g()`, and `[Symbol.iterator]() {}` by a loop.
    computed: bool,
}

/// Splits the pre-order `nodes` of a file into its units.
fn units(nodes: &[P<Node>]) -> Vec<Unit> {
    let mut units: Vec<Unit> = Vec::new();
    for (index, &node) in nodes.iter().enumerate() {
        let starts = node.parent().is_none_or(|parent| {
            parent.kind() == Kind::SourceFile
                || parent.kind() == Kind::ClassDeclaration
                    && parent
                        .parent()
                        .is_some_and(|parent| parent.kind() == Kind::SourceFile)
        });
        if starts || units.is_empty() {
            units.push(Unit {
                start: index,
                end: index,
                exported: Vec::new(),
                computed: false,
            });
        }
        if let Some(unit) = units.last_mut() {
            unit.end = index + 1;
        }
    }
    units
}

/// The text of a node that can spell a declared name.
fn spelled_name(node: P<Node>) -> Option<&'static str> {
    matches!(
        node.kind(),
        Kind::Identifier
            | Kind::PrivateIdentifier
            | Kind::StringLiteral
            | Kind::NoSubstitutionTemplateLiteral
            | Kind::NumericLiteral
    )
    .then(|| node.text())
}

/// Whether `node` is declared where only the function or block around it can name it.
fn is_scoped_local(node: P<Node>) -> bool {
    if !matches!(
        node.kind(),
        Kind::VariableDeclaration
            | Kind::BindingElement
            | Kind::Parameter
            | Kind::FunctionDeclaration
            | Kind::ClassDeclaration
            | Kind::FunctionExpression
            | Kind::ClassExpression
    ) || node
        .parent()
        .is_some_and(|parent| tsrs_ast::is_parameter_property_declaration(node, parent))
    {
        return false;
    }
    let mut ancestor = node.parent();
    while let Some(current) = ancestor {
        if tsrs_ast::is_function_like(Some(current)) {
            return true;
        }
        ancestor = current.parent();
    }
    false
}

/// The nodes of the units a fact can reach, in the order of `nodes`.
///
/// A type differs from the checker's only where an expression names a declaration with a fact, or
/// one whose type is inferred from such an expression. So a unit is reached when it holds a fact
/// or a name a reached unit exports, and every unit is reached from one that declares a computed
/// name. A unit that reads a member by a key it does not spell is reached with any other. Names
/// are compared by text, which reaches too much and never too little. The other units keep the checker's types, as they do in
/// a program without facts, and are not resolved again.
fn reached_nodes(checker: &mut Checker, nodes: &[P<Node>], facts: &Facts) -> Vec<P<Node>> {
    let mut units = units(nodes);
    let mut mentions: HashMap<&str, Vec<usize>> = HashMap::default();
    let mut pending: Vec<usize> = Vec::new();
    let mut reached = vec![false; units.len()];
    let number = checker.get_number_type();
    for (index, unit) in units.iter_mut().enumerate() {
        let mut holds_fact = false;
        for node in &nodes[unit.start..unit.end] {
            holds_fact |= facts.node_types.contains_key(node)
                || facts.declaration_types.contains_key(node)
                || facts.return_types.contains_key(node);
            let key = match node.kind() {
                Kind::ElementAccessExpression => {
                    Some(node.as_element_access_expression().argument_expression())
                }
                Kind::ComputedPropertyName => node.expression(),
                _ => None,
            };
            if let Some(key) = key
                && !reached[index]
                && (key.kind() == Kind::Identifier || spelled_name(key).is_none())
            {
                let ty = checker.get_type_at_location(key);
                if !checker.is_type_assignable_to_exported(ty, number) {
                    reached[index] = true;
                    pending.push(index);
                }
            }
            if let Some(name) = spelled_name(*node) {
                let units = mentions.entry(name).or_default();
                if units.last() != Some(&index) {
                    units.push(index);
                }
            }
        }
        if holds_fact && !reached[index] {
            reached[index] = true;
            pending.push(index);
        }
        // A field without a written type takes the type its constructor or static block assigns.
        let assigns_fields = matches!(
            nodes[unit.start].kind(),
            Kind::Constructor | Kind::ClassStaticBlockDeclaration
        );
        for node in &nodes[unit.start..unit.end] {
            if matches!(
                node.kind(),
                Kind::PropertyAccessExpression | Kind::ClassDeclaration
            ) || is_scoped_local(*node)
            {
                continue;
            }
            let name = if assigns_fields && node.kind() == Kind::BinaryExpression {
                let target = node.as_binary_expression().left();
                match target.kind() {
                    Kind::PropertyAccessExpression => target.name(),
                    Kind::ElementAccessExpression => {
                        let key = target.as_element_access_expression().argument_expression();
                        unit.computed |= key.kind() == Kind::Identifier;
                        Some(key)
                    }
                    _ => None,
                }
            } else {
                node.name()
            };
            let Some(name) = name else { continue };
            match spelled_name(name) {
                Some(name) => unit.exported.push(name.to_owned()),
                // The names of a binding pattern are those of its elements.
                None => {
                    unit.computed |= !matches!(
                        name.kind(),
                        Kind::ObjectBindingPattern | Kind::ArrayBindingPattern
                    );
                }
            }
        }
    }
    while let Some(index) = pending.pop() {
        if units[index].computed {
            return nodes.to_vec();
        }
        for name in &units[index].exported {
            for unit in mentions.remove(name.as_str()).unwrap_or_default() {
                if !reached[unit] {
                    reached[unit] = true;
                    pending.push(unit);
                }
            }
        }
    }
    units
        .iter()
        .zip(&reached)
        .filter(|(_, reached)| **reached)
        .flat_map(|(unit, _)| nodes[unit.start..unit.end].iter().copied())
        .collect()
}

// ---------------------------------------------------------------------------
// Values that may be `undefined`, stored into an `unknown[]`

const STORED_UNDEFINED: &str = "a value that may be `undefined` is stored into an `unknown[]`: the array takes its element type from the arrays it is given, which leaves `undefined` out, so `forEach`, `map` and `reduce` would skip the stored element as a hole; test the value first, or declare the array `(T | undefined)[]`";

/// Whether `array` can be an array of `unknown`, whose element type the facts here choose.
fn holds_unknown(checker: &mut Checker, array: P<Type>, host: &HostRegistry) -> bool {
    let array = checker.get_non_nullable_type(array);
    union_members(array).into_iter().any(|array| {
        matches!(
            type_arguments(checker, array, host.core.array_targets),
            [element] if element.flags() == TypeFlags::Unknown
        )
    })
}

/// The types of what `value` gives an array: of its elements where it is spread or where it is an
/// array that `concat` takes apart, else its own.
fn given_types(
    checker: &mut Checker,
    value: P<Node>,
    apart: bool,
    host: &HostRegistry,
) -> Vec<P<Type>> {
    let ty = checker.get_type_at_location(value);
    let elements: Vec<P<Type>> = union_members(ty)
        .into_iter()
        .flat_map(|array| type_arguments(checker, array, host.core.array_targets))
        .copied()
        .collect();
    if apart && !elements.is_empty() {
        elements
    } else {
        vec![ty]
    }
}

/// Whether one of `values`, put into an array, says that it may be `undefined`.
fn gives_undefined(
    checker: &mut Checker,
    values: impl Iterator<Item = P<Node>>,
    concatenates: bool,
    host: &HostRegistry,
) -> bool {
    for value in values {
        let spread = value.kind() == Kind::SpreadElement;
        let value = if spread {
            value.expression().unwrap_or(value)
        } else {
            value
        };
        // An elision is a hole, which the callback methods are right to skip.
        if value.kind() == Kind::OmittedExpression {
            continue;
        }
        if given_types(checker, value, spread || concatenates, host)
            .into_iter()
            .any(|ty| nullability::says_undefined(checker, ty))
        {
            return true;
        }
    }
    false
}

/// Refuses what puts an `undefined` where the element type chosen for an `unknown[]` has none.
/// Why every store and array of the program and not those of the parameters: aliases, results,
/// closures and callees all hand the same array on as an `unknown[]`.
fn refuse_stored_undefined(
    checker: &mut Checker,
    nodes: &[P<Node>],
    host: &HostRegistry,
) -> Result<()> {
    for &node in nodes {
        let fits = match node.kind() {
            Kind::ElementAccessExpression => {
                let Some(write) = value_flow::write_of(node).filter(|write| !write.deletes) else {
                    continue;
                };
                let Some(receiver) = node.expression() else {
                    continue;
                };
                let receiver = checker.get_type_at_location(receiver);
                if !holds_unknown(checker, receiver, host) {
                    continue;
                }
                match write.stored {
                    value_flow::Written::Value(value) => {
                        let ty = checker.get_type_at_location(value);
                        !nullability::says_undefined(checker, ty)
                    }
                    value_flow::Written::Unspelled(_) => false,
                }
            }
            Kind::PropertyAccessExpression => {
                let Some(found) = CollectionCall::of_access(checker, node)
                    .filter(|found| found.method.stores_any() || found.method == Method::Concats)
                else {
                    continue;
                };
                let receiver = checker.get_type_at_location(found.receiver);
                if !holds_unknown(checker, receiver, host) {
                    continue;
                }
                let method = found.method;
                let arguments = found.call.arguments().to_vec();
                let stored = arguments.into_iter().enumerate().filter(|&(at, argument)| {
                    method == Method::Concats
                        || method.slot(at) == Some(StoredAs::Element)
                        || argument.kind() == Kind::SpreadElement && method.stored_after(at)
                });
                !gives_undefined(
                    checker,
                    stored.map(|(_, argument)| argument),
                    method == Method::Concats,
                    host,
                )
            }
            Kind::ArrayLiteralExpression if value_flow::write_of(node).is_none() => {
                let own = checker.get_type_at_location(node);
                let wanted = checker.get_contextual_type_exported(node, ContextFlags::None);
                if !holds_unknown(checker, own, host)
                    && !wanted.is_some_and(|wanted| holds_unknown(checker, wanted, host))
                {
                    continue;
                }
                !gives_undefined(checker, elements_of(node).into_iter(), false, host)
            }
            _ => continue,
        };
        if !fits {
            typeudon_hir::bail_unsupported!("{STORED_UNDEFINED}");
        }
    }
    Ok(())
}

/// The binding-independent part of an element type: which calls or writes supply it.
/// A primary checker type cannot cross arenas, and even a single write of T to []
/// gives a different type under each binding.
#[derive(Clone, Copy, Debug)]
pub enum Source {
    Unknown,
    Local,
    Object,
    Reference,
}

#[derive(Default)]
struct Inputs<'a> {
    proved: Option<&'a HashMap<(Kind, u32), Primitive>>,
    unknown: Vec<P<Node>>,
    locals: Vec<P<Node>>,
    objects: Vec<P<Node>>,
    references: Vec<P<Node>>,
}

impl Inputs<'_> {
    fn inferred(
        &self,
        checker: &mut Checker,
        targets: arrays::Targets,
        facts: &Facts,
    ) -> HashMap<(Kind, u32), Primitive> {
        let mut proved = HashMap::default();
        let parameters = self
            .unknown
            .iter()
            .flat_map(|owner| owner.parameters().iter().copied());
        for declaration in self.locals.iter().copied().chain(parameters) {
            if let Some(array) = facts.declaration(declaration)
                && targets.reference_readonly(array) == Some(false)
                && let [element] = crate::type_arguments(checker, array)
                && let Some(primitive) = Primitive::of_type(*element)
                && let Some(end) = declaration.global_end()
            {
                proved.insert((declaration.kind(), end), primitive);
            }
        }
        proved
    }

    /// A site locates a proposal, never a proof of the current binding.
    /// Both consumers compare against fresh types in the receiving arena.
    fn primary(&self, checker: &Checker, declaration: P<Node>) -> Option<P<Type>> {
        let proved = self.proved?;
        let key = (declaration.kind(), declaration.global_end()?);
        match proved.get(&key)? {
            Primitive::Number => Some(checker.get_number_type()),
            Primitive::String => Some(checker.get_string_type()),
            Primitive::Boolean => Some(checker.get_boolean_type()),
            // The unknown-parameter judgment does not accept bigint.
            Primitive::BigInt => None,
        }
    }
}

#[derive(Debug, Default)]
pub struct Carried {
    proved: HashMap<(Kind, u32), Primitive>,
    sites: HashMap<(Kind, u32), Source>,
}

impl Carried {
    pub(super) fn from_primary(nodes: &[P<Node>]) -> Self {
        let mut names = HashSet::default();
        let mut unknown = false;
        let mut sites = HashMap::default();
        for &node in nodes {
            let source = match node.kind() {
                Kind::MethodDeclaration | Kind::MethodSignature | Kind::FunctionDeclaration
                    if !unknown_elements(node).0.is_empty() =>
                {
                    unknown = true;
                    Source::Unknown
                }
                Kind::VariableDeclaration
                    if node.type_node().is_none()
                        && node
                            .name()
                            .is_some_and(|name| name.kind() == Kind::Identifier) =>
                {
                    match node.initializer() {
                        Some(init) if declares_empty_array(init) => Source::Local,
                        Some(init) if init.kind() == Kind::ObjectLiteralExpression => {
                            Source::Object
                        }
                        _ => continue,
                    }
                }
                _ => continue,
            };
            if let Some(name) = plain_name(node.name()) {
                sites.insert((node.kind(), node.global_end().unwrap()), source);
                names.insert(name);
            }
        }
        if !names.is_empty() {
            for &node in nodes {
                if node.kind() == Kind::Identifier && names.contains(node.text())
                    || unknown && node.kind() == Kind::ElementAccessExpression
                {
                    sites.insert((node.kind(), node.global_end().unwrap()), Source::Reference);
                }
            }
        }
        Self {
            sites,
            ..Self::default()
        }
    }

    fn bind(&self, nodes: &[P<Node>]) -> Inputs<'_> {
        let mut inputs = Inputs {
            proved: (!self.proved.is_empty()).then_some(&self.proved),
            ..Inputs::default()
        };
        if self.sites.is_empty() {
            return inputs;
        }
        // Slicing blanks declarations but preserves the ends of the nodes it keeps.
        for &node in nodes {
            let Some(end) = node.global_end() else {
                continue;
            };
            match self.sites.get(&(node.kind(), end)) {
                Some(Source::Unknown) => inputs.unknown.push(node),
                Some(Source::Local) => inputs.locals.push(node),
                Some(Source::Object) => inputs.objects.push(node),
                Some(Source::Reference) => inputs.references.push(node),
                None => {}
            }
        }
        inputs
    }
}

pub fn register(
    checker: &mut Checker,
    source: &str,
    input: &source::SourceInventory<'_>,
    host: &HostRegistry,
    checked: &mut CheckedSource,
    instance: bool,
    valid: bool,
) -> Result<(std::sync::Arc<Carried>, ActiveGuard)> {
    // The primary may prune declarations an instance still sees.
    let inherited = checked
        .object_facts
        .record_seed
        .as_ref()
        .filter(|_| instance)
        .and_then(|seed| seed.elements.clone());
    let (elements, facts) = if let Some(elements) = inherited {
        let inputs = elements.bind(&input.source_nodes);
        let facts = collect(checker, &input.source_nodes, host, &inputs)?;
        (elements, facts)
    } else {
        let mut elements = Carried::from_primary(&input.written_nodes);
        let inputs = elements.bind(&input.source_nodes);
        let facts = collect(checker, &input.source_nodes, host, &inputs)?;
        if !instance {
            elements.proved = inputs.inferred(checker, host.core.array_targets, &facts);
        }
        (elements.into(), facts)
    };
    let generated = &checked.generated;
    if !instance && generated.whole_program {
        if valid
            && generated.local_evaluation_initializers.is_empty()
            && let Some(request) = separate_calls(checker, source, &input.written_nodes, &facts)
                .or_else(|| {
                    facts.joins.iter().find_map(|join| {
                        join.project(checker, host, source, &input.written_nodes, &facts)
                    })
                })
        {
            return Err(request.into());
        }
        checked.project_calls.projected_source = specialize(source, &input.written_nodes, &facts)?;
    }
    Ok((elements, install(facts)))
}

fn collect(
    checker: &mut Checker,
    source: &[P<Node>],
    host: &HostRegistry,
    inputs: &Inputs<'_>,
) -> Result<Facts> {
    // An instance may still contain writes in code pruned from the primary.
    refuse_stored_undefined(checker, source, host)?;
    let calls = &Calls {
        nodes: source,
        bodies: RefCell::default(),
    };
    let unknown = infer_unknown(checker, calls, inputs, host)?;
    let mut facts = infer_evolving(checker, calls, inputs, host, unknown)?;
    infer_iterable_carriers(checker, calls, host, source, &mut facts)?;
    project_parameters(checker, calls, host, &mut facts)?;
    if facts.partitions.is_empty()
        && facts.joins.is_empty()
        && facts.projections.is_empty()
        && facts.declaration_types.is_empty()
        && facts.return_types.is_empty()
        && facts.node_types.is_empty()
    {
        return Ok(Facts::default());
    }
    // Why no check that the uses fit the facts: the checker reads the facts' types, and the
    // decisions on writes and storage refuse what does not fit, as they do for a written type.
    let reached = reached_nodes(checker, source, &facts);
    let mut resolver = Resolver::new(checker, calls, host, facts);
    resolver.materialize(&reached);
    Ok(resolver.finish())
}

/// Keep the array and every element in the caller's representation. This
/// changes the parameter's carrier, never the allocation or the alias set.
/// Other stores, including escapes to declared result types, still have to
/// fit that exact carrier.
fn project_parameters(
    checker: &mut Checker,
    calls: &Calls<'_>,
    host: &HostRegistry,
    facts: &mut Facts,
) -> Result<()> {
    let targets = host.core.array_targets;
    let mut candidates = HashMap::default();
    for &parameter in calls.nodes {
        if parameter.kind() != Kind::Parameter
            || parameter.initializer().is_some()
            || parameter
                .as_parameter_declaration()
                .dot_dot_dot_token()
                .is_some()
            || facts.declaration_types.contains_key(&parameter)
        {
            continue;
        }
        let Some(annotation) = parameter.type_node() else {
            continue;
        };
        let ty = checker.get_type_at_location(annotation);
        if targets.is_readonly(ty)
            && let Some(item) = arrays::array_item_type(checker, ty)
            && item.flags() == TypeFlags::Object
            && item.object_flags().contains(ObjectFlags::Anonymous)
        {
            candidates.insert(parameter, item);
        }
    }
    if candidates.is_empty() {
        return Ok(());
    }
    let project = calls.nodes.iter().copied().collect();
    let mut carriers: HashMap<_, Vec<_>> = HashMap::default();
    for &call in calls.nodes {
        if call.kind() != Kind::CallExpression {
            continue;
        }
        let Some(owner) = checker.get_resolved_signature_exported(call).declaration() else {
            continue;
        };
        let args = call.arguments();
        for (index, &parameter) in owner
            .parameters()
            .iter()
            .filter(|p| !tsrs_ast::is_this_parameter(**p))
            .enumerate()
        {
            let Some(&declared) = candidates.get(&parameter) else {
                continue;
            };
            let Some(&argument) = args.get(index) else {
                candidates.remove(&parameter);
                continue;
            };
            let array = checker.get_type_at_location(argument);
            if !args[..=index]
                .iter()
                .any(|a| a.kind() == Kind::SpreadElement)
                && arrays::is_canonical(array, targets)
                && !arrays::is_tuple(array)
                && let Some(item) = arrays::array_item_type(checker, array)
                && (records::projects_class(checker, item, declared, &project)
                    || records::projects_record(checker, item, declared, targets))
                && calls.bodies.borrow_mut().of(checker, calls.nodes, call) == Some(owner)
            {
                carriers.entry(parameter).or_default().push((call, item));
                continue;
            }
            candidates.remove(&parameter);
        }
    }
    if carriers.is_empty() {
        return Ok(());
    }
    let sources = value_flow::Sources::new(checker, calls.nodes, &host.library.array_lengths);
    let uses = source::LocalBindingUses::new(calls.nodes);
    for (parameter, incoming) in carriers {
        let Some(&declared) = candidates.get(&parameter) else {
            continue;
        };
        if !sources.writes(parameter).is_empty() {
            continue;
        }
        let item = incoming[0].1;
        if incoming.iter().all(|&(_, ty)| ty == item) {
            if !records::projects_class(checker, item, declared, &project) {
                continue;
            }
            let array = array_of(checker, item);
            facts.declaration_types.insert(parameter, array);
            facts.node_types.insert(parameter, array);
        } else if incoming
            .iter()
            .any(|&(_, ty)| records::projects_class(checker, ty, declared, &project))
            && incoming
                .iter()
                .any(|&(_, ty)| records::projects_record(checker, ty, declared, targets))
            && reads_projection(checker, &uses, &sources, parameter, declared)?
            && let Some(binding) = projected_binding(checker, calls.nodes, parameter, &incoming)
        {
            facts.projections.push(binding);
        }
    }
    Ok(())
}

/// Follow only local, unchanged aliases of the array and its elements.
/// Reading an actual field leaves further use to that field's own store
/// and alias checks. Keeping the row itself would let its layout escape.
fn reads_projection(
    checker: &mut Checker,
    uses: &source::LocalBindingUses<'_>,
    sources: &value_flow::Sources,
    parameter: P<Node>,
    declared: P<Type>,
) -> Result<bool> {
    use value_flow::{ObjectUse, Sink};
    let mut pending = vec![(parameter, true)];
    let mut seen = HashSet::default();
    while let Some((binding, array)) = pending.pop() {
        if !seen.insert(binding)
            || !binding.name().is_some_and(|n| n.kind() == Kind::Identifier)
            || !sources.writes(binding).is_empty()
        {
            return Ok(false);
        }
        let refs = if binding == parameter {
            uses.parameter_uses(checker, binding)
        } else {
            uses.by_declaration(checker)
                .get(&binding)
                .map(Vec::as_slice)
        };
        for &reference in refs.unwrap_or_default() {
            let mut current = reference;
            let mut container = array;
            loop {
                match value_flow::object_use(current) {
                    ObjectUse::Dropped => break,
                    ObjectUse::Kept(Sink::Initializes(local))
                        if local.kind() == Kind::VariableDeclaration
                            && local.type_node().is_none() =>
                    {
                        pending.push((local, container));
                        break;
                    }
                    ObjectUse::Kept(Sink::Iterated(statement)) if container => {
                        let list = statement.as_for_in_or_of_statement().initializer();
                        if list.kind() != Kind::VariableDeclarationList {
                            return Ok(false);
                        }
                        let [local] = list.as_variable_declaration_list().declarations().nodes()
                        else {
                            return Ok(false);
                        };
                        pending.push((*local, false));
                        break;
                    }
                    ObjectUse::Reads(access) if container => {
                        if !sources.reads_elements(checker, current) {
                            return Ok(false);
                        }
                        if access.kind() != Kind::ElementAccessExpression {
                            break;
                        }
                        container = false;
                        current = access;
                    }
                    ObjectUse::Reads(access) => {
                        let Some(field) = called_body::declared_symbol(checker, access) else {
                            return Ok(false);
                        };
                        if checker.get_property_of_type_exported(declared, field.name())
                            != Some(field)
                        {
                            return Ok(false);
                        }
                        break;
                    }
                    // No single writable element layout can describe these
                    // callers. Diagnose the store before lowering needs a field.
                    ObjectUse::Writes if !container => {
                        typeudon_hir::bail_unsupported!(
                            "cannot write through an element of a readonly array projected across different object layouts"
                        );
                    }
                    _ => return Ok(false),
                }
            }
        }
    }
    Ok(true)
}

#[derive(Clone)]
struct Projection {
    name: P<Node>,
    annotation: P<Node>,
    arguments: Vec<(u32, String)>,
}

/// Only calls to one closed declaration may be separated by element type.
/// The function itself must never be observed as a value, and each caller
/// must supply one carrier independently of every other caller.
fn closed_calls<T>(
    checker: &mut Checker,
    nodes: &[P<Node>],
    parameter: P<Node>,
    incoming: &[(P<Node>, T)],
) -> Option<P<Node>> {
    let function = parameter.parent()?;
    if function.kind() != Kind::FunctionDeclaration
        || function.parent()?.kind() != Kind::SourceFile
        || !function.type_parameters().is_empty()
        || function
            .modifier_flags()
            .intersects(ModifierFlags::Default | ModifierFlags::Async)
        || value_flow::is_generator(function)
    {
        return None;
    }
    let name = function.name()?;
    let symbol = checker.symbol_at(name)?;
    if symbol.declarations() != [function] {
        return None;
    }
    let mut sites = HashSet::default();
    for &(call, _) in incoming {
        let callee = call.expression()?;
        if callee.kind() != Kind::Identifier
            || checker.symbol_at(callee) != Some(symbol)
            || value_flow::enclosing_function(call) == Some(function)
        {
            return None;
        }
        sites.insert(callee);
    }
    let reads = value_flow::constant_reads(checker, nodes, function)?;
    if reads.len() != sites.len() || !reads.iter().all(|node| sites.contains(node)) {
        return None;
    }
    Some(name)
}

fn projected_binding(
    checker: &mut Checker,
    nodes: &[P<Node>],
    parameter: P<Node>,
    incoming: &[(P<Node>, P<Type>)],
) -> Option<Projection> {
    let name = closed_calls(checker, nodes, parameter, incoming)?;
    let function = parameter.parent()?;
    let mut arguments = Vec::new();
    for &(call, item) in incoming {
        let callee = call.expression()?;
        // A written type cannot carry every field of a named record
        // (for example a branded scalar). Let the instance checker resolve
        // the original declaration, only where the same symbol is visible.
        let actual = item
            .alias()
            .and_then(|a| a.symbol())
            .or_else(|| item.symbol())?;
        let [declaration] = actual.declarations() else {
            return None;
        };
        if !actual
            .flags()
            .intersects(SymbolFlags::TypeAlias | SymbolFlags::Class)
            || declaration.parent() != function.parent()
            || !declaration.type_parameters().is_empty()
            || checker.resolve_name_exported(actual.name(), call, SymbolFlags::Type, false)
                != Some(actual)
            || checker.get_declared_type_of_symbol_exported(actual) != item
        {
            return None;
        }
        arguments.push((callee.global_end()?, actual.name().to_owned()));
    }
    Some(Projection {
        name,
        annotation: parameter.type_node()?,
        arguments,
    })
}

#[derive(Clone)]
struct CallPartition {
    parameter: P<Node>,
    incoming: Vec<(P<Node>, usize)>,
}

/// Keep the original annotations and argument expressions. In particular a carrier
/// may only be known from an earlier declaration fact, with no type name in the
/// caller's scope. Rechecking each copy lets the same consumer and alias checks
/// see the actual sources rather than an asserted type or a materialized snapshot.
fn separate_calls(
    checker: &mut Checker,
    source: &str,
    written: &[P<Node>],
    facts: &Facts,
) -> Option<SeparateCalls> {
    if facts.partitions.is_empty() {
        return None;
    }
    let mut names: HashSet<_> = written
        .iter()
        .filter(|n| n.kind() == Kind::Identifier)
        .map(|n| n.text().to_string())
        .collect();
    let mut functions = std::collections::BTreeMap::new();
    for partition in &facts.partitions {
        // Recheck against the written inventory, including generic bodies
        // omitted from the registration of the primary program.
        let name = closed_calls(checker, written, partition.parameter, &partition.incoming)?;
        let (_, calls) = functions
            .entry(name.global_end()?)
            .or_insert_with(|| (name, std::collections::BTreeMap::new()));
        for &(call, group) in &partition.incoming {
            let callee = call.expression()?;
            let (_, key) = calls
                .entry(callee.global_end()?)
                .or_insert_with(|| (callee, Vec::new()));
            key.push(group);
        }
    }
    let start =
        |node: P<Node>| Some(tsrs_scanner::skip_trivia(source, node.global_pos()?) as usize);
    let mut edits = crate::edit_set::EditSet::new();
    let mut copies = 0;
    let mut size = source.len();
    for (end, (name, calls)) in functions {
        let function = name.parent()?;
        let head = start(function)?;
        let tail = function.global_end()? as usize;
        let mut groups = HashMap::default();
        for (stop, (callee, key)) in calls {
            if groups.is_empty() {
                groups.insert(key, None);
                continue;
            }
            if !groups.contains_key(&key) {
                copies += 1;
                let mut fresh = format!("__tu_carrier_{end}_{copies}");
                while !names.insert(fresh.clone()) {
                    fresh.push('_');
                }
                size = size.checked_add(tail - head + fresh.len() + 2)?;
                if copies > crate::site::MAX_INSTANCES || size >= crate::site::MAX_INSTANCE_TEXT {
                    return None;
                }
                let prefix = source.get(head..start(name)?)?;
                let suffix = source.get(end as usize..tail)?;
                edits.insert(tail, format!("\n{prefix}{fresh}{suffix}\n"));
                groups.insert(key.clone(), Some(fresh));
            }
            if let Some(fresh) = groups.get(&key)? {
                edits.replace(start(callee)?..stop as usize, fresh.clone());
            }
        }
    }
    let text = edits.apply(source).ok()?;
    (copies > 0 && text.len() < crate::site::MAX_INSTANCE_TEXT).then_some(SeparateCalls {
        text,
        copies,
        bound_factories: Vec::new(),
        mixed_iterable_carriers: Vec::new(),
    })
}

/// Reuse the generic instance planner for distinct direct calls. The
/// constraint preserves the authored view and the argument evaluation
/// stays in place. The instance checker supplies each real element layout.
fn specialize(source: &str, written: &[P<Node>], facts: &Facts) -> Result<Option<String>> {
    if facts.projections.is_empty() {
        return Ok(None);
    }
    let mut edits = crate::edit_set::EditSet::new();
    let mut names: HashSet<_> = written
        .iter()
        .filter(|n| n.kind() == Kind::Identifier)
        .map(|n| n.text().to_string())
        .collect();
    let mut parameters = std::collections::BTreeMap::<usize, Vec<_>>::new();
    for Projection {
        name,
        annotation,
        arguments,
    } in &facts.projections
    {
        let (Some(end), Some(start), Some(stop)) = (
            name.global_end(),
            annotation.global_pos(),
            annotation.global_end(),
        ) else {
            continue;
        };
        let range = tsrs_scanner::skip_trivia(source, start) as usize..stop as usize;
        parameters
            .entry(end as usize)
            .or_default()
            .push((range, arguments));
    }
    for (end, mut ranges) in parameters {
        ranges.sort_by_key(|(r, _)| r.start);
        let mut sites = std::collections::BTreeMap::<u32, Vec<&str>>::new();
        let mut declarations = Vec::new();
        for (range, arguments) in ranges {
            for (at, actual) in arguments {
                sites.entry(*at).or_default().push(actual);
            }
            let mut name = format!("__tu_element_{}", range.start);
            while !names.insert(name.clone()) {
                name.push('_');
            }
            declarations.push(format!(
                "{name} extends ({})[number]",
                &source[range.clone()]
            ));
            edits.replace(range, format!("readonly {name}[]"));
        }
        for (at, arguments) in sites {
            edits.insert(at as usize, format!("<{}>", arguments.join(", ")));
        }
        edits.insert(end, format!("<{}>", declarations.join(", ")));
    }
    edits.apply(source).map(Some)
}
