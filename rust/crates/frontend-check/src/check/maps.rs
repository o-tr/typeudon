use super::*;
use crate::hir::{MapMember, MapProjection, MapType, MapValueKind};

/// The collection whose lib declarations are gathered.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Collection {
    Map,
    Set,
    WeakMap,
}

impl Collection {
    /// The name of the lib interface and of the global that holds its constructor.
    fn name(self) -> &'static str {
        match self {
            Self::Map => "Map",
            Self::Set => "Set",
            Self::WeakMap => "WeakMap",
        }
    }

    /// The name of the read-only lib interface, where the collection has one.
    fn readonly_name(self) -> Option<&'static str> {
        match self {
            Self::Map => Some("ReadonlyMap"),
            Self::Set => Some("ReadonlySet"),
            Self::WeakMap => None,
        }
    }

    fn constructor_name(self) -> &'static str {
        match self {
            Self::Map => "MapConstructor",
            Self::Set => "SetConstructor",
            Self::WeakMap => "WeakMapConstructor",
        }
    }
}

/// Whether `ty` is the default library's `Map` or `ReadonlyMap`, whose iteration hands out a new
/// pair of a key and a value.
pub(super) fn is_map(checker: &mut Checker, ty: P<Type>) -> bool {
    let Some(symbol) = ty.symbol() else {
        return false;
    };
    [
        Some(Collection::Map.name()),
        Collection::Map.readonly_name(),
    ]
    .into_iter()
    .flatten()
    .any(|name| {
        checker.get_global_symbol_exported(name, tsrs_ast::SymbolFlags::Type, None) == Some(symbol)
    })
}

/// The lib declarations of one collection, `Map` or `Set`. A `Set<T>` is a `Map<T, boolean>` that
/// only ever holds `true`: `add(x)` is `set(x, true)`, so the one representation serves both.
pub struct Declarations {
    collection: Collection,
    constructor_name: &'static str,
    adds: Vec<P<Node>>,
    interfaces: Vec<P<Node>>,
    /// The mutable and read-only interface declarations of this collection. The read-only one is
    /// absent for a `WeakMap`.
    readonly_interfaces: Vec<P<Node>>,
    constructors: Vec<P<Node>>,
    variables: Vec<P<Node>>,
    signatures: Vec<P<Node>>,
    members: Vec<(P<Node>, Option<MapMember>)>,
    projections: Vec<(P<Node>, MapProjection)>,
    for_each: Vec<P<Node>>,
    iterator_next: Vec<P<Node>>,
    iterator_values: Vec<P<Node>>,
    /// The `done` of the library's iterator results: the member of an iterator result that is not
    /// its `value`.
    iterator_dones: Vec<P<Node>>,
    /// Authenticated Map or Set entries declarations.
    entries: Vec<P<Node>>,
}
impl Default for Declarations {
    fn default() -> Self {
        Self::named(Collection::Map)
    }
}
impl Declarations {
    /// Whether `declaration` is the `set` of this collection, or the `add` of a Set.
    pub fn is_insert(&self, declaration: P<Node>) -> bool {
        self.members
            .iter()
            .any(|(member, op)| *member == declaration && *op == Some(MapMember::Set))
    }

    pub fn named(collection: Collection) -> Self {
        Self {
            collection,
            constructor_name: collection.constructor_name(),
            adds: Vec::new(),
            interfaces: Vec::new(),
            readonly_interfaces: Vec::new(),
            constructors: Vec::new(),
            variables: Vec::new(),
            signatures: Vec::new(),
            members: Vec::new(),
            projections: Vec::new(),
            for_each: Vec::new(),
            iterator_next: Vec::new(),
            iterator_values: Vec::new(),
            iterator_dones: Vec::new(),
            entries: Vec::new(),
        }
    }
    /// `Map` and `WeakMap` share `get`/`set`. A `WeakMap` is the same table with the enumerating
    /// members left out of its declaration: ECMAScript lets the collector run arbitrarily late, so
    /// an entry that is never reclaimed is indistinguishable from one the collector has not reached.
    fn is_map_like(&self) -> bool {
        matches!(self.collection, Collection::Map | Collection::WeakMap)
    }
    /// Whether a call of this declaration is `Set.add`, which the lowering gives the implicit
    /// `true` value.
    pub fn is_add(&self, declaration: &P<Node>) -> bool {
        self.adds.contains(declaration)
    }
    /// Whether the declaration is `size`, a read that cannot change the collection.
    pub fn is_size(&self, declaration: &P<Node>) -> bool {
        self.members
            .iter()
            .any(|(member, op)| member == declaration && op.is_none())
    }
    /// Whether the declaration is `has`, a call that cannot change the collection.
    pub fn is_has(&self, declaration: &P<Node>) -> bool {
        self.members
            .iter()
            .any(|(member, op)| member == declaration && *op == Some(MapMember::Has))
    }
    /// Whether the declaration is `get`, a read that cannot change the collection.
    pub fn is_get(&self, declaration: &P<Node>) -> bool {
        self.members
            .iter()
            .any(|(member, op)| member == declaration && *op == Some(MapMember::Get))
    }
    /// Whether the declaration is `delete`, a call that removes an element.
    pub fn is_delete(&self, declaration: &P<Node>) -> bool {
        self.members
            .iter()
            .any(|(member, op)| member == declaration && *op == Some(MapMember::Delete))
    }
    /// Whether the declaration is `clear`, a call that removes every element.
    pub fn is_clear(&self, declaration: &P<Node>) -> bool {
        self.members
            .iter()
            .any(|(member, op)| member == declaration && *op == Some(MapMember::Clear))
    }
    /// The projection of `keys` or `values`, where the declaration makes one.
    pub fn projection(&self, declaration: &P<Node>) -> Option<MapProjection> {
        self.projections
            .iter()
            .find_map(|(member, projection)| (member == declaration).then_some(*projection))
    }
    /// Whether the declaration is `entries`, which reads the collection.
    pub fn is_entries(&self, declaration: &P<Node>) -> bool {
        self.entries.contains(declaration)
    }
    /// The `entries` declarations of the mutable and read-only interfaces.
    pub(super) fn entries_declarations(&self) -> &[P<Node>] {
        &self.entries
    }
    /// Whether the declaration is the `done` of the library's iterator results.
    pub fn is_iterator_done(&self, declaration: &P<Node>) -> bool {
        self.iterator_dones.contains(declaration)
    }
    /// Whether the declaration is the `value` of the library's iterator results.
    pub fn is_iterator_value(&self, declaration: &P<Node>) -> bool {
        self.iterator_values.contains(declaration)
    }
    /// Whether the declaration is the `next` of the library's iterator.
    pub fn is_iterator_next(&self, declaration: &P<Node>) -> bool {
        self.iterator_next.contains(declaration)
    }
    pub fn collect(&mut self, root: P<Node>) {
        root.for_each_child(&mut |node| {
            match node.kind() {
                Kind::InterfaceDeclaration
                    if node.name().is_some_and(|n| {
                        matches!(
                            n.text(),
                            "Iterator" | "IteratorYieldResult" | "IteratorReturnResult"
                        )
                    }) =>
                {
                    let iterator = node.name().unwrap().text() == "Iterator";
                    for member in node.as_interface_declaration().members().nodes() {
                        if iterator
                            && member.kind() == Kind::MethodSignature
                            && member.name().is_some_and(|n| n.text() == "next")
                        {
                            self.iterator_next.push(*member);
                        } else if !iterator
                            && member.kind() == Kind::PropertySignature
                            && member.name().is_some_and(|n| n.text() == "value")
                        {
                            self.iterator_values.push(*member);
                        } else if !iterator && member.kind() == Kind::PropertySignature {
                            self.iterator_dones.push(*member);
                        }
                    }
                }
                Kind::InterfaceDeclaration
                    if node.name().is_some_and(|n| {
                        n.text() == self.collection.name()
                            || self
                                .collection
                                .readonly_name()
                                .is_some_and(|name| n.text() == name)
                    }) =>
                {
                    if self
                        .collection
                        .readonly_name()
                        .is_some_and(|name| node.name().is_some_and(|n| n.text() == name))
                    {
                        self.readonly_interfaces.push(node);
                    } else {
                        self.interfaces.push(node);
                    }
                    for member in node.as_interface_declaration().members().nodes() {
                        // A Set is its map from element to `true`, so `keys()` and `values()` are
                        // both the keys of that map; its `values()` is not the map's `Values`, which
                        // would hand out the stored `true`s.
                        if member.kind() == Kind::MethodSignature
                            && member.name().is_some_and(|n| {
                                n.kind() == Kind::Identifier && n.text() == "entries"
                            })
                        {
                            self.entries.push(*member);
                        }
                        if member.kind() == Kind::MethodSignature {
                            let projection = match member
                                .name()
                                .filter(|n| n.kind() == Kind::Identifier)
                                .map(|n| n.text())
                            {
                                Some("keys") => Some(MapProjection::Keys),
                                Some("values") if self.collection == Collection::Set => {
                                    Some(MapProjection::Keys)
                                }
                                Some("values") => Some(MapProjection::Values),
                                _ => None,
                            };
                            if let Some(projection) = projection {
                                self.projections.push((*member, projection));
                            }
                        }
                        if member.kind() == Kind::MethodSignature
                            && member.name().is_some_and(|n| {
                                n.kind() == Kind::Identifier && n.text() == "forEach"
                            })
                        {
                            self.for_each.push(*member);
                            continue;
                        }
                        let op = match member
                            .name()
                            .filter(|n| n.kind() == Kind::Identifier)
                            .map(|n| n.text())
                        {
                            Some("set") if self.is_map_like() => Some(MapMember::Set),
                            Some("add") if self.collection == Collection::Set => {
                                self.adds.push(*member);
                                Some(MapMember::Set)
                            }
                            Some("get") if self.is_map_like() => Some(MapMember::Get),
                            Some("has") => Some(MapMember::Has),
                            Some("delete") => Some(MapMember::Delete),
                            Some("clear") => Some(MapMember::Clear),
                            Some("size") => None,
                            _ => continue,
                        };
                        self.members.push((*member, op));
                    }
                }
                Kind::InterfaceDeclaration
                    if node
                        .name()
                        .is_some_and(|n| n.text() == self.constructor_name) =>
                {
                    self.constructors.push(node);
                    self.signatures.extend(
                        node.as_interface_declaration()
                            .members()
                            .nodes()
                            .iter()
                            .filter(|n| n.kind() == Kind::ConstructSignature)
                            .copied(),
                    );
                }
                Kind::VariableStatement => {
                    for declaration in node
                        .as_variable_statement()
                        .declaration_list()
                        .as_variable_declaration_list()
                        .declarations()
                        .nodes()
                    {
                        if declaration
                            .name()
                            .is_some_and(|n| n.text() == self.collection.name())
                        {
                            self.variables.push(*declaration);
                        }
                    }
                }
                _ => {}
            }
            false
        });
    }
    fn check_first_key(
        &self,
        checker: &mut Checker,
        keys: P<Node>,
        kind: MapType,
        source: &str,
        checked: &mut CheckedSource,
    ) {
        let Some(terminal) = super::set_iterators::immediate_terminal(checker, self, keys) else {
            return;
        };
        if terminal.read != super::set_iterators::Read::Value {
            return;
        }
        let value_name = terminal.terminal.as_property_access_expression().name();
        if let Some(site) = crate::site::Site::of_tsrs(source, value_name) {
            checked.host_calls.map_first_keys.insert(site, kind);
        }
    }
    pub fn target(&self, checker: &mut Checker) -> Option<P<Type>> {
        self.target_with(checker, |n| {
            self.interfaces.contains(&n) || self.variables.contains(&n)
        })
    }

    /// The mutable and read-only interface targets of this collection.
    pub(super) fn targets(&self, checker: &mut Checker) -> [Option<P<Type>>; 2] {
        self.targets_with(checker, |n| {
            self.interfaces.contains(&n)
                || self.readonly_interfaces.contains(&n)
                || self.variables.contains(&n)
        })
    }

    pub(super) fn targets_with(
        &self,
        checker: &mut Checker,
        trusted: impl Fn(P<Node>) -> bool + Copy,
    ) -> [Option<P<Type>>; 2] {
        [
            self.target_in(checker, &self.interfaces, trusted),
            self.target_in(checker, &self.readonly_interfaces, trusted),
        ]
    }

    pub(super) fn target_with(
        &self,
        checker: &mut Checker,
        trusted: impl Fn(P<Node>) -> bool,
    ) -> Option<P<Type>> {
        self.target_in(checker, &self.interfaces, trusted)
    }

    fn target_in(
        &self,
        checker: &mut Checker,
        interfaces: &[P<Node>],
        trusted: impl Fn(P<Node>) -> bool,
    ) -> Option<P<Type>> {
        let declaration = interfaces.first()?;
        let symbol = checker.get_symbol_at_location_exported(declaration.name()?)?;
        let declarations = symbol.declarations();
        (!declarations.is_empty() && declarations.iter().copied().all(trusted))
            .then(|| checker.get_declared_type_of_symbol_exported(symbol))
    }
    /// The type of a `new` of this collection's own constructor, whatever its arguments.
    pub(super) fn declared_constructor(
        &self,
        checker: &mut Checker,
        node: P<Node>,
    ) -> Option<P<Type>> {
        if node.kind() != Kind::NewExpression {
            return None;
        }
        let callee = node.expression().filter(|n| n.kind() == Kind::Identifier)?;
        let symbol = checker.get_symbol_at_location_exported(callee)?;
        if symbol.declarations().is_empty()
            || !symbol
                .declarations()
                .iter()
                .all(|n| self.variables.contains(n) || self.interfaces.contains(n))
        {
            return None;
        }
        if !self.constructors.iter().all(|n| {
            n.name()
                .and_then(|name| checker.get_symbol_at_location_exported(name))
                .is_some_and(|s| {
                    s.declarations()
                        .iter()
                        .all(|d| self.constructors.contains(d))
                })
        }) {
            return None;
        }
        let signature = checker
            .get_resolved_signature_exported(node)
            .declaration()?;
        if !self.signatures.contains(&signature) {
            return None;
        }
        Some(crate::check::element_types::type_at(checker, node))
    }
    /// Only the collection's own declaration can produce the entries iterator used below.
    fn entries_receiver(&self, checker: &mut Checker, call: P<Node>) -> Option<P<Node>> {
        if call.kind() != Kind::CallExpression {
            return None;
        }
        let callee = call
            .expression()
            .filter(|callee| callee.kind() == Kind::PropertyAccessExpression)?;
        let member = callee.as_property_access_expression();
        let symbol = checker.get_symbol_at_location_exported(member.name())?;
        let [declaration] = symbol.declarations() else {
            return None;
        };
        if !self.entries.contains(declaration)
            || checker.get_resolved_signature_exported(call).declaration() != Some(*declaration)
        {
            return None;
        }
        Some(member.expression())
    }

    /// A collection walked as entries, independently of the consuming operation.
    fn entry_source(
        &self,
        checker: &mut Checker,
        source_expression: P<Node>,
        records: &records::Records,
    ) -> Option<(MapType, bool, bool)> {
        let source_type = crate::check::element_types::type_at(checker, source_expression);
        let direct_map = if self.collection == Collection::Map
            && records.set_type(checker, source_type).is_none()
        {
            records
                .map_type(checker, source_type)
                .map(|kind| (kind, false, false))
        } else {
            None
        };
        let receiver_type = self
            .entries_receiver(checker, source_expression)
            .map(|receiver| crate::check::element_types::type_at(checker, receiver));
        let entries = match (self.collection, receiver_type) {
            (Collection::Map, Some(ty)) => records
                .map_type(checker, ty)
                .map(|kind| (kind, false, true)),
            (Collection::Set, Some(ty)) => {
                records.set_type(checker, ty).map(|kind| (kind, true, true))
            }
            _ => None,
        };
        direct_map.or(entries)
    }

    fn register_entry_source(
        &self,
        checker: &mut Checker,
        expression: P<Node>,
        records: &records::Records,
        source: &str,
        checked: &mut CheckedSource,
    ) {
        let Some(site) = crate::site::Site::of_tsrs_expr(source, expression) else {
            return;
        };
        if let Some((kind, is_set, via_entries)) = self.entry_source(checker, expression, records) {
            checked
                .host_calls
                .map_entry_loops
                .insert(site, (kind, is_set));
            if via_entries {
                checked.host_calls.map_entries_call_loops.insert(site);
            }
        }
    }

    fn check_entry_array(
        &self,
        checker: &mut Checker,
        node: P<Node>,
        records: &records::Records,
        source: &str,
        checked: &mut CheckedSource,
    ) {
        let spread_or_argument = match node.kind() {
            Kind::ArrayLiteralExpression => {
                let elements = node.as_array_literal_expression().elements().nodes();
                match elements {
                    [only] if only.kind() == Kind::SpreadElement => only.expression(),
                    _ => None,
                }
            }
            Kind::CallExpression => {
                let arguments = node.as_call_expression().arguments().nodes();
                match arguments {
                    [only] => Some(*only),
                    _ => None,
                }
            }
            _ => None,
        };
        let Some(source_expression) = spread_or_argument else {
            return;
        };
        let Some((kind, is_set, via_entries)) =
            self.entry_source(checker, source_expression, records)
        else {
            return;
        };
        let result_type = crate::check::element_types::type_at(checker, node);
        let Some(shape) = records.entry_shape(checker, result_type) else {
            return;
        };
        if let Some(site) = crate::site::Site::of_tsrs_expr(source, node) {
            checked
                .host_calls
                .map_entry_arrays
                .insert(site, (kind, shape, is_set, via_entries));
        }
    }
    pub fn check_node(
        &self,
        checker: &mut Checker,
        node: P<Node>,
        records: &records::Records,
        source: &str,
        checked: &mut CheckedSource,
    ) {
        if let Some(ty) = self.declared_constructor(checker, node)
            && let Some(kind) = records
                .map_type(checker, ty)
                .or_else(|| contextual_empty_map(checker, node, records))
            && let Some(offset) = crate::site::Site::of_tsrs_expr(source, node)
        {
            checked.host_calls.map_constructors.insert(offset, kind);
            if self.collection == Collection::Map
                && let [argument] = node.arguments()
            {
                self.register_entry_source(checker, *argument, records, source, checked);
                let ty = crate::check::element_types::type_at(checker, *argument);
                if let Some(pair) = records.entry_element(checker, ty, kind) {
                    checked.host_calls.map_entry_elements.insert(offset, pair);
                }
            }
            if self.collection == Collection::Set {
                checked.host_calls.set_constructors.insert(offset);
            }
        }
        self.check_entry_array(checker, node, records, source, checked);
        // A call's spread is read for a Set or a string: `Math.max(...set)` and `push(...text)`
        // spread the keys or code points as an array literal's spread does.
        let in_array = node
            .parent()
            .is_some_and(|parent| parent.kind() == Kind::ArrayLiteralExpression);
        if node.kind() == Kind::SpreadElement
            && (in_array
                || node
                    .parent()
                    .is_some_and(|parent| parent.kind() == Kind::CallExpression))
            && let Some(argument) = node.expression()
        {
            let ty = crate::check::element_types::type_at(checker, argument);
            if self.collection == Collection::Map
                && in_array
                && let Some(list) = node.parent()
                && let Some(new) = list.parent()
                && tsrs_ast::is_new_expression(new)
                && let Some(at) = crate::site::Site::of_tsrs_expr(source, new)
                && checked.host_calls.map_entry_elements.contains_key(&at)
            {
                self.register_entry_source(checker, argument, records, source, checked);
            }
            if let Some(kind) = records.set_type(checker, ty)
                && let Some(site) = crate::site::Site::of_tsrs_expr(source, argument)
            {
                checked.host_calls.set_spreads.insert(site, kind);
            }
            if ty.flags().intersects(TypeFlags::StringLike)
                && let Some(site) = crate::site::Site::of_tsrs_expr(source, argument)
            {
                checked.host_calls.string_spreads.insert(site);
            }
        }
        if node.kind() == Kind::ForOfStatement {
            let iteration = node.as_for_in_or_of_statement();
            let iterable = iteration.expression();
            let ty = crate::check::element_types::type_at(checker, iterable);
            if entry_pattern(iteration.initializer())
                || entry_record(checker, records, iteration.initializer())
            {
                self.register_entry_source(checker, iterable, records, source, checked);
            }
            if let Some(kind) = records.set_type(checker, ty)
                && let Some(site) = crate::site::Site::of_tsrs_expr(source, iterable)
            {
                checked.host_calls.set_loops.insert(site, kind);
            }
        }
        if node.kind() == Kind::PropertyAccessExpression {
            let member = node.as_property_access_expression();
            let mut ty = crate::check::element_types::type_at(checker, member.expression());
            // `a?.map.get(k)` runs only for a receiver that is neither null nor undefined, so
            // the `undefined` the chain adds to the type of `a?.map` is not the receiver's.
            if super::registration::in_optional_chain(node) {
                ty = checker.get_non_nullable_type(ty);
            }
            let Some(kind) = records.map_type(checker, ty) else {
                return;
            };
            let Some(symbol) = checker.get_symbol_at_location_exported(member.name()) else {
                return;
            };
            let [declaration] = symbol.declarations() else {
                return;
            };
            if let Some((_, projection)) = self.projections.iter().find(|(d, _)| d == declaration)
                && let Some(call) = node
                    .parent()
                    .filter(|p| p.kind() == Kind::CallExpression && p.expression() == Some(node))
                && checker.get_resolved_signature_exported(call).declaration() == Some(*declaration)
                && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
            {
                if *projection == MapProjection::Keys {
                    self.check_first_key(checker, call, kind, source, checked);
                }
                checked
                    .host_calls
                    .map_projections
                    .insert(site, (kind, *projection));
            }
            if self.for_each.contains(declaration)
                && let Some(call) = node
                    .parent()
                    .filter(|p| p.kind() == Kind::CallExpression && p.expression() == Some(node))
                && checker.get_resolved_signature_exported(call).declaration() == Some(*declaration)
                && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
            {
                checked
                    .host_calls
                    .map_for_each_calls
                    .insert(site, (kind, self.collection == Collection::Set));
                return;
            }
            let Some((_, op)) = self.members.iter().find(|(d, _)| d == declaration) else {
                return;
            };
            let Some(start) = crate::site::Site::of_tsrs(source, member.name()) else {
                return;
            };
            if let Some(op) = op {
                if let Some(call) = node
                    .parent()
                    .filter(|p| p.kind() == Kind::CallExpression && p.expression() == Some(node))
                    && checker.get_resolved_signature_exported(call).declaration()
                        == Some(*declaration)
                {
                    checked.host_calls.map_calls.insert(start, (kind, *op));
                    if self.is_add(declaration) {
                        checked.host_calls.set_adds.insert(start);
                    }
                }
            } else {
                checked.host_calls.map_sizes.insert(start, kind);
            }
        }
    }
}

/// The table kind of a key type, and whether `null` is also a key. `undefined` is never a key
/// kind. `null` joins a reference or a number, string or boolean key, each of which leaves a token
/// of another type for it.
fn key_kind(
    checker: &mut Checker,
    ty: P<Type>,
    reference_key: &mut impl FnMut(&mut Checker, P<Type>) -> Option<MapValueKind>,
) -> Option<(MapValueKind, bool)> {
    if !nullability::may_be_absent(ty) {
        let kind = primitive(ty)
            .map(MapValueKind::Scalar)
            .or_else(|| reference_key(checker, ty))?;
        return Some((kind, false));
    }
    if ty.flags() != TypeFlags::Union || nullability::may_be_undefined(ty) {
        return None;
    }
    let present = checker.get_non_nullable_type(ty);
    // Why a branded integer is not here: its nullable form has its own representation, and the
    // table only has a spare token for the three primitives.
    let kind = match primitive(present) {
        Some(scalar) => MapValueKind::Scalar(scalar),
        None => reference_key(checker, present)
            .filter(|kind| !matches!(kind, MapValueKind::Scalar(_)))?,
    };
    Some((kind, true))
}

fn primitive(ty: P<Type>) -> Option<ScalarKind> {
    match ty.flags() {
        TypeFlags::Number => Some(ScalarKind::Number),
        TypeFlags::String => Some(ScalarKind::String),
        _ if ty.flags().intersects(TypeFlags::Boolean) => Some(ScalarKind::Boolean),
        TypeFlags::StringLiteral => Some(ScalarKind::String),
        TypeFlags::NumberLiteral => Some(ScalarKind::Number),
        // Why a literal union shares the lane of its widened kind: the container stores the
        // primitive itself, and the literal contract exists only in the type the caller wrote.
        TypeFlags::Union => {
            let mut kinds = ty.types().iter().map(|member| match member.flags() {
                TypeFlags::StringLiteral => Some(ScalarKind::String),
                TypeFlags::NumberLiteral => Some(ScalarKind::Number),
                _ => None,
            });
            let first = kinds.next()??;
            kinds.all(|kind| kind == Some(first)).then_some(first)
        }
        _ => None,
    }
}

/// `Set<T>` of a widened primitive element, as the map from that element to `true`.
pub(super) fn set_element(
    checker: &mut Checker,
    ty: P<Type>,
    targets: [Option<P<Type>>; 2],
) -> Option<P<Type>> {
    if !targets.iter().any(Option::is_some)
        || ty.flags() != TypeFlags::Object
        || !ty.object_flags().intersects(ObjectFlags::Reference)
        || !targets.contains(&ty.target())
    {
        return None;
    }
    let [element] = crate::type_arguments(checker, ty) else {
        return None;
    };
    Some(*element)
}

pub(super) fn set_type(
    checker: &mut Checker,
    ty: P<Type>,
    targets: [Option<P<Type>>; 2],
    mut reference_key: impl FnMut(&mut Checker, P<Type>) -> Option<MapValueKind>,
) -> Option<MapType> {
    let element = set_element(checker, ty, targets)?;
    let (key, null_key) = key_kind(checker, element, &mut reference_key)?;
    Some(MapType {
        key,
        null_key,
        value: MapValueKind::Scalar(ScalarKind::Boolean),
        null_value: false,
    })
}

pub(super) fn map_type(
    checker: &mut Checker,
    ty: P<Type>,
    targets: [Option<P<Type>>; 2],
    mut reference_key: impl FnMut(&mut Checker, P<Type>) -> Option<MapValueKind>,
    mut reference_value: impl FnMut(&mut Checker, P<Type>) -> Option<MapValueKind>,
) -> Option<MapType> {
    if !targets.iter().any(Option::is_some)
        || ty.flags() != TypeFlags::Object
        || !ty.object_flags().intersects(ObjectFlags::Reference)
        || !targets.contains(&ty.target())
    {
        return None;
    }
    let [key, value] = crate::type_arguments(checker, ty) else {
        return None;
    };
    let (key, null_key) = key_kind(checker, *key, &mut reference_key)?;
    let (value, null_value) = value_kind(checker, *value, &mut reference_value)?;
    Some(MapType {
        key,
        null_key,
        value,
        null_value,
    })
}

/// The value type of an object whose only member is a number index signature
/// (`Record<number, V>`, `{ [key: number]: V }`): it is stored as a `Map<number, V>`. Why only a
/// number key: no number names a member of `Object.prototype`, so a map answers every read the
/// object answers.
pub(super) fn table_value(checker: &mut Checker, ty: P<Type>) -> Option<P<Type>> {
    if !checker.is_number_index_signature_only_type(ty) {
        return None;
    }
    let [index] = checker.get_index_infos_of_type_exported(ty) else {
        return None;
    };
    index.value_type.get()
}

pub(super) fn table_type(
    checker: &mut Checker,
    ty: P<Type>,
    mut reference_value: impl FnMut(&mut Checker, P<Type>) -> Option<MapValueKind>,
) -> Option<MapType> {
    let value = table_value(checker, ty)?;
    let (value, null_value) = value_kind(checker, value, &mut reference_value)?;
    Some(MapType {
        key: MapValueKind::Scalar(ScalarKind::Number),
        null_key: false,
        value,
        null_value,
    })
}

/// A union of primitive kinds (`number | string`), which a value may be and a key may not. Why not
/// a key: the table holds one token type per key, so two kinds of key cannot be one table.
fn mixed_value(ty: P<Type>) -> Option<MapValueKind> {
    match super::types::mixed_kinds(ty, None) {
        Some((kinds, false, false)) => Some(MapValueKind::Mixed(kinds)),
        _ => None,
    }
}

/// The kind of a value type, and whether `null` is also a value. `undefined` is never a value:
/// a read answers it for a missing key, so a stored one could not be told from a miss.
fn value_kind(
    checker: &mut Checker,
    ty: P<Type>,
    reference_value: &mut impl FnMut(&mut Checker, P<Type>) -> Option<MapValueKind>,
) -> Option<(MapValueKind, bool)> {
    if ty.flags() == TypeFlags::Unknown
        || (ty.flags() == TypeFlags::Union
            && super::types::function_or_primitive(checker, ty).is_some())
    {
        return Some((MapValueKind::Unknown, false));
    }
    if !nullability::may_be_absent(ty) {
        let kind = primitive(ty)
            .map(MapValueKind::Scalar)
            .or_else(|| mixed_value(ty))
            .or_else(|| reference_value(checker, ty))?;
        return Some((kind, false));
    }
    if ty.flags() != TypeFlags::Union || nullability::may_be_undefined(ty) {
        return None;
    }
    let present = checker.get_non_nullable_type(ty);
    let kind = primitive(present)
        .map(MapValueKind::Scalar)
        .or_else(|| mixed_value(present))
        .or_else(|| reference_value(checker, present))
        // Why a typed array is not here: its values would imply an array element kind that may be
        // null, which has no typed-array carrier yet; an array has the shared nullable reference
        // carrier.
        .filter(|kind| !matches!(kind, MapValueKind::Unknown | MapValueKind::TypedArray(_)))?;
    Some((kind, true))
}

// A fresh empty allocation can adopt its checked local storage contract. This
// does not convert an existing mutable container or infer an unconstrained Map.
fn contextual_empty_map(
    checker: &mut Checker,
    node: P<Node>,
    records: &records::Records,
) -> Option<MapType> {
    if !node.arguments().is_empty() || node.as_new_expression().type_arguments().is_some() {
        return None;
    }
    let binding = match value_flow::sink(node) {
        value_flow::Sink::Assigned {
            binary,
            target: left,
        } => {
            // Adopt the contract only for the whole value of a plain direct store,
            // not a logical assignment, a modification, or part of a pattern.
            let write = value_flow::write_of(left)?;
            if write.node != binary
                || !write.is_direct()
                || write.reads
                || write.deletes
                || write.value != Some(node)
            {
                return None;
            }
            let access = super::registration::MemberAccess::checked(left, checker)?;
            let class =
                super::called_body::current_class(checker, access.expression(), |_, _| None)?;
            let declaration = access.instance_declaration(checker, class)?;
            if declaration.kind() != Kind::PropertyDeclaration
                || tsrs_ast::has_static_modifier(declaration)
            {
                return None;
            }
            declaration
        }
        value_flow::Sink::Initializes(binding)
            if matches!(
                binding.kind(),
                Kind::VariableDeclaration | Kind::PropertyDeclaration
            ) =>
        {
            binding
        }
        _ => return None,
    };
    binding.type_node()?;
    let name = binding
        .name()
        .filter(|name| name.kind() == Kind::Identifier)?;
    let symbol = checker.get_symbol_at_location_exported(name)?;
    if symbol.declarations() != [binding] {
        return None;
    }
    if binding.kind() == Kind::PropertyDeclaration
        && (binding.modifier_flags().contains(ModifierFlags::Static)
            || !binding
                .parent()
                .is_some_and(|parent| parent.kind() == Kind::ClassDeclaration))
    {
        return None;
    }
    let context = checker.get_contextual_type_exported(node, ContextFlags::None)?;
    let declared = crate::check::element_types::symbol_type(checker, symbol);
    if context != declared {
        return None;
    }
    records.map_type(checker, context)
}

/// Whether the loop variable of a `for...of` is `[key]`, `[key, value]` or `[, value]`: plain
/// names only, with no rest, default or nested pattern.
/// `for (const entry of map)`: the entry is bound whole, as the record of a tuple whose elements
/// differ in type, or as the array of two that a pair of one type is.
fn entry_record(checker: &mut Checker, records: &records::Records, declaration: P<Node>) -> bool {
    if declaration.kind() != Kind::VariableDeclarationList {
        return false;
    }
    let [variable] = declaration
        .as_variable_declaration_list()
        .declarations()
        .nodes()
    else {
        return false;
    };
    variable
        .name()
        .filter(|name| name.kind() == Kind::Identifier)
        .is_some_and(|name| {
            let ty = crate::check::element_types::type_at(checker, name);
            arrays::is_fixed_tuple(ty)
                && (records.tuple_shape(ty).is_some()
                    || arrays::fixed_pair_element(checker, ty).is_some())
        })
}

fn entry_pattern(declaration: P<Node>) -> bool {
    // `for (pair of map)` assigns to an existing target, which is not a declaration list.
    if declaration.kind() != Kind::VariableDeclarationList {
        return false;
    }
    let Some(variable) = declaration
        .as_variable_declaration_list()
        .declarations()
        .nodes()
        .first()
        .copied()
    else {
        return false;
    };
    let Some(pattern) = variable
        .name()
        .filter(|name| name.kind() == Kind::ArrayBindingPattern)
    else {
        return false;
    };
    let elements = pattern.as_binding_pattern().elements().nodes();
    // A hole, as in `[, value]`, is an element with no name.
    let named = |element: &P<Node>| element.name().is_some();
    (1..=2).contains(&elements.len())
        && elements.iter().all(|element| {
            element.kind() == Kind::BindingElement
                && element.as_binding_element().dot_dot_dot_token().is_none()
                && element.initializer().is_none()
                && element
                    .name()
                    .is_none_or(|name| name.kind() == Kind::Identifier)
        })
        && elements.iter().any(named)
}
