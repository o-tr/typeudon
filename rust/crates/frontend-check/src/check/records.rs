use super::exec_slot_zero;
use super::view_types::ViewTypes;
use super::*;
use crate::files::GlobalPosition as _;
use crate::hir::ViewId;
use std::collections::BTreeSet;
use std::rc::Rc;

pub mod layouts;
pub mod literal_unions;
mod order;
mod parameters;
mod recursive;
pub mod spread_choices;
pub mod stored_arms;
pub use stored_arms::StoredArms;
pub(in crate::check) mod width_flows;

/// The members every object inherits from `Object.prototype`.
pub const OBJECT_PROTOTYPE_MEMBERS: [&str; 12] = [
    "constructor",
    "hasOwnProperty",
    "isPrototypeOf",
    "propertyIsEnumerable",
    "toLocaleString",
    "toString",
    "valueOf",
    "__defineGetter__",
    "__defineSetter__",
    "__lookupGetter__",
    "__lookupSetter__",
    "__proto__",
];

#[derive(Clone, Debug)]
pub struct RecordField {
    pub identity: u32,
    pub name: String,
    pub ty: ValueType,
    pub mutable: bool,
    pub optional: bool,
    pub role: FieldRole,
}
impl RecordField {
    /// Tuple positions can be absent on the descriptor without admitting record operations
    /// (such as delete) on a tuple. Those still require a declared optional property.
    pub fn may_be_absent(&self) -> bool {
        self.optional || matches!(self.role, FieldRole::TupleOptional(_))
    }
}
/// What a field stands for when the record is the layout of a tuple whose elements differ in type.
/// Why a role and not the field's name: a record that declares a property called `length` is no
/// tuple, and the layouts of the two must stay apart.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FieldRole {
    /// A property the type declares, or the position of a tuple (named by its index).
    Declared,
    /// The checker position, independent of the field id and the flattened wire slot.
    TupleOptional(usize),
    /// The array holding the trailing elements of a tuple's rest.
    TupleRest,
    /// The number of elements an optional position left present.
    TupleLength,
}
#[derive(Clone, Debug)]
pub struct RecordShape {
    pub fields: Vec<RecordField>,
    /// Whether the objects have keys that no field stands for: the methods and accessors that
    /// stay members of their literal. The fields are then not the keys of the object.
    pub unstored_keys: bool,
}
impl RecordShape {
    /// Own enumerable properties with a statically known slot. The tuple length
    /// is internal to the carrier. A rest array represents a runtime number of
    /// keys, so even its leading positions are not a complete projection.
    pub fn enumerable_fields(&self) -> Option<Vec<&RecordField>> {
        let mut fields = Vec::with_capacity(self.fields.len());
        for field in &self.fields {
            match field.role {
                FieldRole::Declared | FieldRole::TupleOptional(_) => fields.push(field),
                FieldRole::TupleLength => {}
                FieldRole::TupleRest => return None,
            }
        }
        crate::integer_keys::order_keys(&mut fields, |field| &field.name);
        Some(fields)
    }

    /// A store to the sole optional tail always leaves a dense, full prefix, even
    /// when its value is undefined. A later position could create a hole, and
    /// setting length after an earlier one could truncate an already longer tuple.
    pub fn writable_tuple_tail(&self, field: u32) -> Option<(u32, usize)> {
        let [required @ .., tail, length] = self.fields.as_slice() else {
            return None;
        };
        (tail.identity == field
            && tail.mutable
            && tail.role == FieldRole::TupleOptional(required.len())
            && length.role == FieldRole::TupleLength
            && required.iter().all(|item| item.role == FieldRole::Declared))
        .then_some((length.identity, required.len() + 1))
    }

    /// Look up a declared descriptor field; callers supply the checked layout identity.
    pub fn field_named(&self, name: &str) -> Option<&RecordField> {
        self.fields.iter().find(|field| field.name == name)
    }
    pub fn same_fields(&self, other: &Self) -> bool {
        self.fields.len() == other.fields.len()
            && self.fields.iter().zip(&other.fields).all(|(a, b)| {
                a.identity == b.identity
                    && a.name == b.name
                    && a.ty == b.ty
                    && a.mutable == b.mutable
                    && a.optional == b.optional
                    && a.role == b.role
            })
    }
}
/// The layouts that the registration of the whole text gave, which the registration of an
/// instance of a generic function starts from. Why: the instance sees the records of the body
/// as well, and laying them out among the rest would number the layouts after them differently,
/// while the facts merged into the whole text name a layout by its number. A layout owned by an
/// object literal with methods keeps its owner's source offset, so the instance finds the same
/// layout for that literal.
#[derive(Clone, Debug, Default)]
pub struct RecordSeed {
    /// The primary registration's exclusions, by declaration name site in the shared text.
    pub unreached: std::sync::Arc<HashSet<crate::site::Site<crate::site::Ident>>>,
    pub keys: Vec<(Option<u32>, Vec<FieldKey>, ShapeId)>,
    pub shapes: HashMap<ShapeId, RecordShape>,
    pub widened_declared_optional: HashSet<ShapeId>,
    pub replaceable: HashSet<ShapeId>,
    /// What the scan of the whole text found of its discriminated unions.
    pub unions: variants::ScannedUnions,
    /// The places and answers that the layouts and views of the whole text follow from.
    pub decisions: std::sync::Arc<layout_decisions::LayoutDecisions>,
    /// Whether the instance is registered from what it reaches (`instance_slice`).
    pub sliced: bool,
    /// The layouts a flow of the whole text widened.
    pub widened: HashSet<ShapeId>,
    pub union_identities: UnionIdentities,
    /// The class hierarchies that the registration of the whole text admitted.
    pub hierarchy: hierarchy::AdmittedHierarchy,
    /// What the whole text proves of the checked `exec` results (`exec_slot_zero`).
    pub slot_zero: Option<exec_slot_zero::Carried>,
    pub elements: Option<std::sync::Arc<element_types::Carried>>,
    pub array_like: Option<std::sync::Arc<array_like::Carried>>,
    pub set_iterators: std::sync::Arc<set_iterators::Carried>,
    /// What the module's evaluation settled, which no copy evaluates again.
    pub evaluated: Option<std::sync::Arc<super::module_evaluation::Evaluated>>,
    /// The conversions to text that the whole text runs outside its generic copies.
    pub conversions: std::sync::Arc<super::module_evaluation::Conversions>,
    /// The signatures that the whole text registered (`function_tags::Tags::judged`).
    pub signatures: super::function_tags::CarriedSignatures,
    /// The instance that numbers the layouts it adds from its own range of identities.
    pub instance: u32,
}

/// What a union's view holds, told apart without the checker's types or the places the union is
/// met at, which differ from one registration to the next.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum UnionKey {
    /// The layouts and the interface views of a union of objects, each sorted.
    Objects(Vec<ShapeId>, Vec<crate::hir::ViewId>),
    /// The sorted views of a union of interface views alone.
    Views(Vec<crate::hir::ViewId>),
}

/// The identities that the registration of the whole text numbered from its counter for the views
/// of unions, which the registration of a copy gives its views of the same unions.
#[derive(Clone, Debug, Default)]
pub struct UnionIdentities {
    pub(super) views: HashMap<UnionKey, crate::hir::ViewId>,
    /// The members of a union of interface views, by the union's view and the member's name.
    pub(super) members: HashMap<(crate::hir::ViewId, String), crate::hir::ViewMemberId>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FieldKey {
    name: String,
    ty: ValueType,
    mutable: bool,
    optional: bool,
    role: FieldRole,
    // Why the literal of a discriminator is part of the layout: a union reads its discriminator
    // from the layout of the record it holds, so a record type that declares the property as
    // `boolean` must not share, and so alias, the layout of an arm that declares it `true`.
    literal: Option<variants::TagLiteral>,
}

#[derive(Clone)]
struct SourceField {
    name: String,
    ty: P<Type>,
    mutable: bool,
    optional: bool,
    role: FieldRole,
}

/// Structural records are authenticated from source data properties, not class
/// layout guesses. Identical named field contracts share a canonical layout.
#[derive(Clone, Default)]
pub struct CollectionTargets {
    pub class_origins: HashMap<P<Type>, usize>,
    pub structural_arguments: HashSet<P<Node>>,
    /// Own storage declarations resolved by the current checker of a class copy.
    pub instance_storage: Vec<P<Type>>,
    /// The type arguments of the copy that this registration is of.
    pub type_arguments: Vec<P<Type>>,
    pub remote_storage: Vec<P<Type>>,
    pub array: arrays::Targets,
    pub builtin: builtins::Targets,
    pub typed_array: typed_arrays::Targets,
    pub native_array: native_arrays::Targets,
    /// The per-declaration typed array carriers of the proven `ArrayLike<number>` parameters.
    pub array_like: array_like::View,
    pub map: Option<P<Type>>,
    pub readonly_map: Option<P<Type>>,
    pub set: Option<P<Type>>,
    pub readonly_set: Option<P<Type>>,
    pub weak_map: Option<P<Type>>,
    /// The authenticated `entries` declarations of the library's mutable and read-only
    /// `Map` and `Set` interfaces.
    pub collection_entries: Vec<P<Node>>,
    /// The views of the interfaces that classes implement, named before any record is laid out.
    pub interface_views: HashMap<P<Type>, crate::hir::ViewId>,
    pub regexp_match_arrays: Vec<P<Node>>,
    pub regexp_groups_types: Vec<P<Type>>,
    pub regexp_string_iterators: Vec<P<Node>>,
    pub regexp_declarations: Vec<P<Node>>,
    pub regexp_value_shape: Option<ShapeId>,
    /// Unions of records that no node of the source writes, with the identity of the view of each.
    pub unwritten_unions: Vec<(P<Type>, u32)>,
    /// Every node of the text and every one whose types may be records, where `Records::collect`
    /// is given fewer to read.
    pub program: Option<ProgramNodes>,
}

#[derive(Clone)]
pub struct ProgramNodes {
    pub nodes: Rc<HashSet<P<Node>>>,
    pub record_nodes: Rc<HashSet<P<Node>>>,
}

/// A mapped type (`Partial<T>`, `Readonly<T>`, `Pick<T, K>`). Why structural: one reached through a
/// field of a generic record is a type no annotation in the source names.
pub fn is_mapped(ty: P<Type>) -> bool {
    ty.flags() == TypeFlags::Object && ty.object_flags().contains(ObjectFlags::Mapped)
}
/// A generic interface of properties alone, which each instantiation lays out as a record.
/// Why not one with a base: the base's type arguments are not read off the declaration. An
/// interface that a class implements is copied per instance before this check, so none is here.
fn is_data_template(node: P<Node>) -> bool {
    node.kind() == Kind::InterfaceDeclaration
        && !node.type_parameters().is_empty()
        && super::inheritance::clause_entries(node).is_empty()
        && node
            .as_interface_declaration()
            .members()
            .nodes()
            .iter()
            .all(|member| member.kind() == Kind::PropertySignature)
}
// A class with declarations only can describe a structural record. Its runtime
// constructor is not admitted: definite-assignment syntax does not initialize it.
pub(super) fn is_data_class(node: P<Node>) -> bool {
    if node.kind() != Kind::ClassDeclaration
        || !node.type_parameters().is_empty()
        || !(node.modifier_flags() & !ModifierFlags::Export).is_empty()
    {
        return false;
    }
    let class = node.as_class_declaration();
    super::inheritance::clause_entries(node).is_empty()
        && !class.members().nodes().is_empty()
        && class.members().nodes().iter().all(|member| {
            member.kind() == Kind::PropertyDeclaration
                && member.initializer().is_none()
                && member.type_node().is_some()
                && member.question_token().is_none()
                && member
                    .name()
                    .is_some_and(|name| name.kind() == Kind::Identifier)
                && (member.modifier_flags() & !(ModifierFlags::Public | ModifierFlags::Readonly))
                    .is_empty()
        })
}
/// Whether two contracts of a property are the one property of a shared layout: they differ at
/// most in being readonly, and in being optional, which adds `undefined` to the type.
fn same_contract(a: &(String, ValueType, bool, bool), b: &(String, ValueType, bool, bool)) -> bool {
    a.0 == b.0
        && if a.3 == b.3 {
            a.1 == b.1
        } else {
            ValueType {
                undefined: false,
                ..a.1
            } == ValueType {
                undefined: false,
                ..b.1
            }
        }
}
pub struct LocalStoredSlot {
    mapped: Option<BooleanMapping>,
    id: ViewId,
    holder: P<Type>,
    field: P<tsrs_ast::Symbol>,
    held: P<Type>,
}

/// A readonly alias can share storage with its actual source holder. Reserve the
/// source's identity here, then check both bindings after layout interning.
struct BooleanMapping {
    holder: P<Type>,
    property: P<tsrs_ast::Symbol>,
    source: P<Type>,
    pairs: [(P<Type>, P<Type>); 2],
    stored: bool,
}

impl BooleanMapping {
    /// The declared type of the variable `node` and the other type of the variable it is a copy of.
    fn holder(checker: &mut Checker, node: P<Node>) -> Option<(P<Type>, P<Type>)> {
        if node.kind() != Kind::VariableDeclaration {
            return None;
        }
        let init = node
            .initializer()
            .filter(|init| init.kind() == Kind::Identifier)?;
        let declared = crate::check::element_types::type_at(checker, node.type_node()?);
        let copied = crate::check::element_types::type_at(checker, init);
        (declared != copied).then_some((declared, copied))
    }

    fn reserve(
        checker: &mut Checker,
        nodes: &[P<Node>],
        draft: &local_stored_views::Draft,
        unions: &[variants::Discriminated],
    ) -> Option<(ViewId, Self)> {
        if draft.kind != ScalarKind::Boolean {
            return None;
        }
        let slot = draft.slot.as_ref()?;
        let mut holders = nodes.iter().filter_map(|node| {
            Self::holder(checker, *node)
                .filter(|(declared, _)| *declared == slot.holder)
                .map(|(_, copied)| copied)
        });
        let holder = holders.next()?;
        if holders.any(|other| other != holder) {
            return None;
        }
        let property = checker.get_property_of_type_exported(holder, slot.field.name())?;
        let source = crate::check::element_types::symbol_type(checker, property);
        if source.flags() != TypeFlags::Union || slot.held != draft.present {
            return None;
        }
        let [left, right] = source.types() else {
            return None;
        };
        let (broad, singleton) = variants::boolean_members(checker, &draft.arms, &draft.tag)?;
        let narrow = *draft.arms.iter().find(|arm| **arm != broad)?;
        let stored = variants::boolean_members(checker, source.types(), &draft.tag)
            == Some((broad, singleton));
        let id = if stored {
            draft.id
        } else {
            let owner = unions.iter().find(|u| {
                u.types.contains(&source)
                    && u.tag == draft.tag
                    && variants::same_arms(&u.arms, source.types())
            })?;
            ViewId(owner.at)
        };
        // A singleton source also fits the broad Boolean domain. This is
        // only a proposed correspondence. Each pair must later share its
        // canonical shape and field, including the overlapping singleton.
        let mut bind = |from| {
            let ty = checker.get_type_of_property_of_type_exported(from, &draft.tag)?;
            let to = match variants::tag_literal(checker, ty) {
                Some(variants::TagLiteral::Boolean(value)) if value == singleton => narrow,
                Some(variants::TagLiteral::Boolean(_)) => broad,
                None if stored && from == broad => broad,
                _ => return None,
            };
            checker
                .is_type_assignable_to_exported(from, to)
                .then_some((from, to))
        };
        let pairs = [bind(*left)?, bind(*right)?];
        (pairs[0].1 != pairs[1].1).then_some((
            id,
            Self {
                holder,
                property,
                source,
                pairs,
                stored,
            },
        ))
    }
}
type HeaderArmOwners<'a> = HashMap<ShapeId, Vec<&'a variants::Discriminated>>;

fn grouped_array_owner(draft: &local_stored_views::Draft) -> bool {
    // A draft for one local holder has not authorized arrays of the union. A group
    // declared inside a specialized body also needs an instance-scoped owner; its
    // current reservation is an authored offset, so do not use it for a layout here.
    draft.kind == ScalarKind::String
        && (draft.slot.is_none() || draft.stores.is_empty())
        && crate::site::checker_offset(draft.id.0) == draft.id.0
}

/// The smaller view keeps its own header contract. These shared arms have the
/// same checked declarations and singleton tags in the larger stored-tag view.
fn shares_header_subset(
    draft: &local_stored_views::Draft,
    owner: &variants::Discriminated,
) -> bool {
    draft.slot.is_none()
        && draft.stores.is_empty()
        && draft.tag == owner.tag
        && owner.arms.len() < draft.arms.len()
        && owner.arms.iter().all(|arm| draft.arms.contains(arm))
}

pub struct ClosedLocalStoredView {
    pub id: ViewId,
    pub slot: Option<(ShapeId, u32)>,
    pub present: P<Type>,
    pub arms: StoredArms,
    pub kind: ScalarKind,
    pub tag: String,
    /// The exact grouped draft that can own the element carrier of an array field.
    array_field_owner: bool,
}

type ArmsByLiteral = HashMap<variants::TagLiteral, Vec<P<Type>>>;
/// The arms of a union by the literal of each tag that tells them apart.
#[derive(Default)]
pub struct ArmIndex {
    tags: Vec<(String, ArmsByLiteral)>,
}
fn tag_value(checker: &mut Checker, record: P<Type>, tag: &str) -> Option<variants::TagLiteral> {
    checker
        .get_type_of_property_of_type_exported(record, tag)
        .and_then(|property| variants::tag_literal(checker, property))
}
pub struct ShapeMemo {
    /// The generation of the views the answers were given under.
    views: u64,
    answers: HashMap<P<Type>, Option<ShapeId>>,
}
#[derive(Default)]
pub struct Records {
    pub(super) declaration_order: HashMap<ShapeId, usize>,
    /// The first identity after those the records and their fields took. The identities that
    /// later passes make start here, so that none of them names a record.
    pub(super) identity_end: u32,
    pub view_types: ViewTypes,
    /// See `CollectionTargets::unwritten_unions`.
    pub unwritten_unions: Vec<(P<Type>, u32)>,
    /// The members of each registered union of views that are neither `null` nor `undefined`. Why:
    /// the checker makes a type of those members and `undefined` (the result of `Map.get`) that no
    /// union written in the source names, and its value is held as that union's view.
    pub union_members: Vec<(HashSet<P<Type>>, crate::hir::ViewId)>,
    /// First field making a plain record an unsupported interface-view carrier.
    /// The pointer belongs to the current checker arena. It is source property identity,
    /// not an allocation or physical record-field identity.
    pub(super) view_carriers: HashMap<P<Type>, P<tsrs_ast::Symbol>>,
    /// The unions of records told apart by a literal property, which hold a view of their own.
    pub record_unions: HashSet<P<Type>>,
    /// Only exact holder slots see the provisional layout while records are being interned.
    /// In particular this does not publish a view for an arbitrary field of the same type.
    local_stored_slots: Vec<LocalStoredSlot>,
    pub local_stored_views: Vec<ClosedLocalStoredView>,
    local_stored_literals: HashMap<P<Node>, ShapeId>,
    nodes: Rc<HashSet<P<Node>>>,
    /// The source declarations whose types may be records, including generic function bodies.
    record_nodes: Rc<HashSet<P<Node>>>,
    parameter_patterns: HashMap<P<Type>, P<Node>>,
    parameter_sources: HashSet<P<Node>>,
    /// The anonymous types of the rest bindings of object patterns (`const { a, ...rest } = o`).
    rest_types: HashSet<P<Type>>,
    keys: layouts::Layouts,
    known_types: HashMap<P<Type>, ShapeId>,
    classes: Vec<(P<Type>, ShapeId)>,
    array_targets: arrays::Targets,
    builtin_targets: builtins::Targets,
    typed_array_targets: typed_arrays::Targets,
    native_array_targets: native_arrays::Targets,
    map_target: Option<P<Type>>,
    readonly_map_target: Option<P<Type>>,
    set_target: Option<P<Type>>,
    readonly_set_target: Option<P<Type>>,
    weak_map_target: Option<P<Type>>,
    collection_entries: Vec<P<Node>>,
    brands: Vec<(Option<P<Type>>, ScalarKind)>,
    /// Why apart from `brands`: the array element paths test `UdonInt` before any brand, and a
    /// brand entry for it would route those elements through the branded paths instead.
    udon_int: Option<P<Type>>,
    regexp_match_arrays: Vec<P<Node>>,
    regexp_groups_types: Vec<P<Type>>,
    regexp_string_iterators: Vec<P<Node>>,
    regexp_declarations: Vec<P<Node>>,
    regexp_value_shape: Option<ShapeId>,
    pub shapes: HashMap<ShapeId, RecordShape>,
    /// The layouts the registration started from (`seed`).
    seeded: HashSet<ShapeId>,
    /// The layouts that several records share (`merge_width_classes`). Why kept: an object of
    /// one holds properties its static type does not list, so what describes the object by its
    /// type's properties cannot be given to another program, whose layout of the type is its own.
    pub widened: HashSet<ShapeId>,
    /// The shared layouts that list a property its source types declare optional.
    pub widened_declared_optional: HashSet<ShapeId>,
    /// The unions of object literal types a function returns, and their arms.
    literal_unions: Vec<P<Type>>,
    literal_arms: HashSet<P<Type>>,
    literal_union_nodes: HashMap<P<Node>, P<Type>>,
    /// A spread and each allocation selected by its directly evaluated literal union.
    /// The enclosing record's context describes the destination, not these source layouts.
    spread_literal_nodes: HashMap<P<Node>, P<Type>>,
    /// A freshly allocated data source and its spread read share one physical layout.
    pub(super) fresh_spreads: HashMap<P<Node>, ShapeId>,
    /// Conditional spreads over present records of different layouts, by the spread node.
    pub(super) spread_unions: HashMap<P<Node>, spread_choices::SpreadUnion>,
    /// The shared layouts whose objects can be held under a record with more properties than
    /// they have: they are held in a container that is written through a narrower type. Why kept:
    /// a read of a required property through such a record may find the slot `undefined`, so it
    /// is not a present read.
    pub replaceable: HashSet<ShapeId>,
    pub(super) arms: variants::ArmTags,
    /// The discriminating properties of the arms that have each key.
    arm_keys: HashMap<Vec<FieldKey>, HashSet<String>>,
    arm_indexes: std::cell::RefCell<HashMap<P<Type>, Rc<ArmIndex>>>,
    present_types: std::cell::RefCell<HashMap<P<Type>, P<Type>>>,
    /// The discriminating properties the program writes: only these keep the literal of an arm in
    /// its layout, which keeps the arm apart from a record of the same fields that declares the
    /// property as `boolean`. Any other discriminator lets the two share a layout.
    written_tags: HashSet<String>,
    /// The layouts that an arm shares with a record that declares its discriminator as `boolean`,
    /// `string` or `number`.
    pub(super) shared: HashSet<ShapeId>,
    /// What this registration found of the discriminated unions, which an instance starts from.
    pub(super) scanned_unions: variants::ScannedUnions,
    /// `RecordSeed::union_identities`, as far as `views` has given or taken them.
    pub(super) union_identities: UnionIdentities,
    /// See `RecordSeed::decisions`.
    pub(super) decisions: std::sync::Arc<layout_decisions::LayoutDecisions>,
    pub native_types: Vec<(P<Type>, NativeKind)>,
    /// The proven `ArrayLike<number>` parameters and the carrier each stands for, by the
    /// parameter declaration. The one interface every consumer of a parameter, local or
    /// call-result carrier asks, because the written type alone cannot tell two parameters
    /// of that type apart.
    pub array_like_view: array_like::View,
    /// The authenticated host decorator declaration; unlike @UdonSynced alone,
    /// only this decorator grants Inspector-owned storage to a string[] field.
    pub inspector_serialize_field: Vec<P<Node>>,
    /// What `shape` answered for each type since the layouts were fixed.
    shape_memo: std::cell::RefCell<Option<ShapeMemo>>,
}

/// The class declaration of an instance type.
fn class_node(ty: P<Type>) -> Option<P<Node>> {
    ty.symbol()?
        .declarations()
        .iter()
        .copied()
        .find(|declaration| declaration.kind() == Kind::ClassDeclaration)
}

impl Records {
    /// Whether `ty` is the instance type of a project class.
    pub(super) fn holds_class(&self, ty: P<Type>) -> bool {
        self.classes.iter().any(|(class, _)| *class == ty)
    }

    /// The exact checked property selected for a record-view refusal.
    pub(super) fn refused_view_field(&self, owner: P<Type>) -> Option<P<tsrs_ast::Symbol>> {
        self.view_carriers.get(&owner).copied()
    }

    /// The shape of a project class whose instance type is `ty`.
    /// The shapes of the classes that extend the class of `shape`, directly or through others,
    /// by the ancestry of the `extends` clauses, and that pass `among`. A value of the class's
    /// type may hold an instance of one of them, which the shape of the class alone does not
    /// say.
    pub fn subclass_shapes(
        &self,
        checker: &mut Checker,
        shape: ShapeId,
        among: impl Fn(ShapeId) -> bool,
    ) -> Vec<ShapeId> {
        let Some(target) = self.class_type(shape).and_then(class_node) else {
            return Vec::new();
        };
        self.shapes_below(checker, target, |own| own != shape && among(own))
    }

    /// The shapes of the classes that extend `target`, directly or through others.
    pub fn shapes_below(
        &self,
        checker: &mut Checker,
        target: P<Node>,
        among: impl Fn(ShapeId) -> bool,
    ) -> Vec<ShapeId> {
        self.classes
            .iter()
            .filter(|(class, own)| {
                among(*own)
                    && class_node(*class).is_some_and(|class| {
                        super::inheritance::takes_members_of(checker, class, target)
                    })
            })
            .map(|(_, own)| *own)
            .collect()
    }
    /// The field of the layout `shape` that the property `name` is.
    pub fn field(&self, shape: ShapeId, name: &str) -> Option<&RecordField> {
        self.shapes[&shape].field_named(name)
    }
    /// The instance type of the project class of `shape`.
    pub fn class_type(&self, shape: ShapeId) -> Option<P<Type>> {
        self.classes
            .iter()
            .find_map(|(class, own)| (*own == shape).then_some(*class))
    }
    /// The shapes of the project classes that have a property declared by one of `declarations`,
    /// whether it is their own or inherited. Why by declaration and not by the type of the
    /// receiver: a delete through `this`, a base class or a union reaches the same instances.
    pub fn class_shapes_declaring(
        &self,
        checker: &mut Checker,
        name: &str,
        declarations: &[P<Node>],
    ) -> Vec<ShapeId> {
        let mut found = Vec::new();
        for (class, shape) in &self.classes {
            if checker
                .get_properties_of_type_exported(*class)
                .iter()
                .any(|property| {
                    property.name() == name
                        && property
                            .declarations()
                            .iter()
                            .any(|declaration| declarations.contains(declaration))
                })
            {
                found.push(*shape);
            }
        }
        found
    }
    pub fn class_shape(&self, ty: P<Type>) -> Option<ShapeId> {
        self.classes
            .iter()
            .find_map(|(class, shape)| (*class == ty).then_some(*shape))
    }
    /// The shape of a project class or of a record type that the collection resolved.
    pub fn known_shape(&self, ty: P<Type>) -> Option<ShapeId> {
        self.class_shape(ty)
            .or_else(|| self.known_types.get(&ty).copied())
    }
    // Why no error type: a caller only asks whether there is a leaf.
    #[allow(clippy::result_unit_err)]
    pub fn array_leaf(&self, checker: &mut Checker, ty: P<Type>) -> Result<(P<Type>, u32), ()> {
        arrays::element_leaf(checker, ty, self.array_targets).map_err(|_| ())
    }
    /// The view of `ty` when it is one interface: a union has a view of its own, which is not this.
    pub fn interface_view(&self, ty: P<Type>) -> Option<crate::hir::ViewId> {
        if ty.flags() == TypeFlags::Union || self.record_union(ty) {
            return None;
        }
        self.view_types.get(&ty).copied()
    }
    /// Whether `ty` is a union of project classes, records and interfaces that is held as a view.
    pub fn object_union(&self, ty: P<Type>) -> bool {
        ty.flags() == TypeFlags::Union
            && (self.view_types.contains_key(&ty) || self.nullable_union_view(ty).is_some())
            && !self.record_union(ty)
            && ty.types().iter().all(|member| {
                nullability::is_nullish(*member)
                    || self.known_shape(*member).is_some()
                    || self.interface_view(*member).is_some()
            })
    }
    pub fn view_type(&self, ty: P<Type>) -> Option<ValueType> {
        let view = self
            .view_types
            .get(&ty)
            .copied()
            .or_else(|| self.nullable_union_view(ty));
        view.map(|view| Self::nullable_view(view, ty))
    }
    /// The view of a union of views that `ty` adds `null` or `undefined` to without naming it.
    fn nullable_union_view(&self, ty: P<Type>) -> Option<crate::hir::ViewId> {
        if ty.flags() != TypeFlags::Union {
            return None;
        }
        let present: HashSet<P<Type>> = ty
            .types()
            .iter()
            .filter(|t| !nullability::is_nullish(**t))
            .copied()
            .collect();
        self.union_members
            .iter()
            .find_map(|(members, view)| (*members == present).then_some(*view))
            // Why the registered unions too: a union that was named without `null` or `undefined`
            // has no entry above, and the type of `array.pop()` or `map.get(key)` is a new union of
            // the same arms that no declaration names.
            .or_else(|| {
                // The lowest id, so that the choice does not depend on the order of the table.
                self.view_types
                    .named()
                    .filter(|(registered, _)| {
                        registered.flags() == TypeFlags::Union
                            && registered.types().len() == present.len()
                            && registered.types().iter().all(|arm| present.contains(arm))
                    })
                    .map(|(_, view)| *view)
                    .min_by_key(|view| view.0)
            })
            .or_else(|| {
                let present: Vec<P<Type>> = ty
                    .types()
                    .iter()
                    .copied()
                    .filter(|member| present.contains(member))
                    .collect();
                self.view_types.narrowed(&present).copied()
            })
    }
    /// Whether `ty` is a discriminated union of records, or one that narrowing leaves of it.
    pub fn record_union(&self, ty: P<Type>) -> bool {
        self.record_unions.contains(&ty)
            || (ty.flags() == TypeFlags::Union && self.view_types.narrowed(ty.types()).is_some())
    }
    #[allow(clippy::too_many_arguments)]
    pub fn collect(
        checker: &mut Checker,
        nodes: &[P<Node>],
        record_nodes: &[P<Node>],
        source: &str,
        udon_int: Option<P<Type>>,
        brands: &[(Option<P<Type>>, ScalarKind)],
        collections: CollectionTargets,
        classes: &[(P<Node>, P<Type>, ShapeId)],
        local_views: &[local_stored_views::Draft],
        seed: Option<&RecordSeed>,
        instance_classes: &[(P<Type>, ShapeId)],
        instance_interfaces: &[(P<Type>, crate::hir::ViewId)],
        decisions: &mut layout_decisions::LayoutDecisions,
    ) -> Result<Self> {
        // Why the whole collection is repeated: the arms of a union left out are no arms for the
        // comparison that finds the other unions, and which unions are left out is known only
        // once the layouts are. Each pass drops more unions or ends, so this ends.
        let mut dropped: Vec<Vec<P<Type>>> = Vec::new();
        if seed.is_none() {
            for &node in nodes {
                if variants::omits_an_optional_property(checker, node)
                    || BooleanMapping::holder(checker, node).is_some()
                {
                    decisions.keep(node);
                }
            }
        }
        loop {
            let (result, uncounted) = Self::collect_without(
                checker,
                nodes,
                record_nodes,
                source,
                udon_int,
                brands,
                collections.clone(),
                classes,
                &dropped,
                local_views,
                seed,
                instance_classes,
                instance_interfaces,
                decisions,
            )?;
            let before = dropped.len();
            for arms in uncounted {
                if !dropped
                    .iter()
                    .any(|known| variants::same_arms(known, &arms))
                {
                    dropped.push(arms);
                }
            }
            if dropped.len() == before {
                return Ok(result);
            }
        }
    }
    #[allow(clippy::too_many_arguments)]
    fn collect_without(
        checker: &mut Checker,
        nodes: &[P<Node>],
        record_nodes: &[P<Node>],
        source: &str,
        udon_int: Option<P<Type>>,
        brands: &[(Option<P<Type>>, ScalarKind)],
        collections: CollectionTargets,
        classes: &[(P<Node>, P<Type>, ShapeId)],
        dropped: &[Vec<P<Type>>],
        local_views: &[local_stored_views::Draft],
        seed: Option<&RecordSeed>,
        instance_classes: &[(P<Type>, ShapeId)],
        instance_interfaces: &[(P<Type>, crate::hir::ViewId)],
        decisions: &mut layout_decisions::LayoutDecisions,
    ) -> Result<(Self, Vec<Vec<P<Type>>>)> {
        let mut view_types = collections.interface_views;
        view_types.extend(instance_interfaces.iter().copied());
        let mut all_classes: Vec<(P<Type>, ShapeId)> =
            classes.iter().map(|(_, ty, shape)| (*ty, *shape)).collect();
        all_classes.extend(instance_classes.iter().copied());
        let program = collections.program.unwrap_or_else(|| ProgramNodes {
            nodes: Rc::new(nodes.iter().copied().collect()),
            record_nodes: Rc::new(record_nodes.iter().copied().collect()),
        });
        let mut result = Self {
            view_types: ViewTypes::new(view_types),
            nodes: program.nodes,
            record_nodes: program.record_nodes,
            classes: all_classes,
            array_targets: collections.array,
            builtin_targets: collections.builtin,
            typed_array_targets: collections.typed_array,
            native_array_targets: collections.native_array,
            array_like_view: collections.array_like,
            map_target: collections.map,
            readonly_map_target: collections.readonly_map,
            set_target: collections.set,
            readonly_set_target: collections.readonly_set,
            weak_map_target: collections.weak_map,
            collection_entries: collections.collection_entries,
            brands: brands.to_vec(),
            udon_int,
            regexp_match_arrays: collections.regexp_match_arrays.clone(),
            regexp_groups_types: collections.regexp_groups_types.clone(),
            regexp_string_iterators: collections.regexp_string_iterators.clone(),
            regexp_declarations: collections.regexp_declarations.clone(),
            regexp_value_shape: collections.regexp_value_shape,
            unwritten_unions: collections.unwritten_unions,
            ..Self::default()
        };
        let (discriminated, known) = variants::discriminated_unions(
            checker,
            nodes,
            &result.unwritten_unions,
            source,
            dropped,
            decisions,
        );
        let mut reserved = Vec::new();
        for view in local_views {
            let mapping = BooleanMapping::reserve(checker, nodes, view, &discriminated);
            if result.view_types.named().any(|(_, id)| *id == view.id)
                || result.view_types.contains_key(&view.present)
                || discriminated.iter().any(|union| {
                    // A named singleton can belong to both declarations. Only
                    // the mapping to this exact owner can qualify the overlap.
                    let mapped = mapping
                        .as_ref()
                        .is_some_and(|(id, map)| !map.stored && *id == ViewId(union.at));
                    ViewId(union.at) == view.id
                        || union.types.contains(&view.present)
                        || union.narrows(view.present)
                        || (!mapped
                            && view.arms.iter().any(|arm| union.arms.contains(arm))
                            && !shares_header_subset(view, union))
                })
            {
                continue;
            }
            reserved.push(view);
            if let Some(slot) = &view.slot {
                let (id, mapped) = match mapping {
                    Some((id, map)) => (id, Some(map)),
                    None => (view.id, None),
                };
                if let Some(map) = mapped.as_ref().filter(|map| map.stored) {
                    result.local_stored_slots.push(LocalStoredSlot {
                        id,
                        mapped: None,
                        holder: map.holder,
                        field: map.property,
                        held: map.source,
                    });
                }
                result.local_stored_slots.push(LocalStoredSlot {
                    id,
                    mapped,
                    holder: slot.holder,
                    field: slot.field,
                    held: slot.held,
                });
            }
        }
        let local_views = reserved;
        let unions: Vec<(String, Vec<P<Type>>)> = discriminated
            .iter()
            .map(|union| (union.tag.clone(), union.arms.clone()))
            .collect();
        result.arms = known;
        decisions.written = variants::written_names(checker, nodes);
        let carried = seed.map(|seed| &seed.decisions.written);
        result.written_tags = unions
            .iter()
            .map(|(tag, _)| tag)
            .filter(|tag| {
                decisions.written.holds(tag) || carried.is_some_and(|names| names.holds(tag))
            })
            .cloned()
            .collect();
        let mut pending = decisions.first_of_each(nodes, |node| {
            result.collect_parameter_patterns(checker, node)
        });
        // Why the arms are taken from `unions` and not from `arms`: a map keyed by type handles is
        // walked in the order of their addresses, which follows what was compiled earlier in the
        // process, and the order here decides the identity each record is given.
        pending.extend(unions.iter().flat_map(|(_, arms)| arms.iter().copied()));
        pending.extend(
            decisions.first_of_each(nodes, |node| result.collect_rest_types(checker, node)),
        );
        pending.extend(
            decisions.first_of_each(nodes, |node| result.collect_literal_unions(checker, node)),
        );
        pending.extend(
            decisions.first_of_each(nodes, |node| result.collect_mapped_types(checker, node)),
        );
        let mut next = u32::try_from(source.len())?
            .checked_add(1)
            .ok_or_else(|| anyhow::anyhow!("source identity overflow"))?;
        if let Some(seed) = seed {
            next = crate::site::shift_offset(next, seed.instance);
        }
        result.seed(seed);
        pending.extend(collections.remote_storage);
        pending.extend(
            decisions.first_of_each(record_nodes, |node| result.declared_types(checker, node)),
        );
        if seed.is_none() {
            // Read by `mark_replaceable`, which has no call where the whole text widens nothing.
            decisions.first_of_each(nodes, |node| match node {
                [node] if node.kind() == Kind::ArrayType => {
                    vec![crate::check::element_types::type_at(checker, *node)]
                }
                _ => Vec::new(),
            });
        }
        // Reach concrete Map/Set keys and values by the existing record graph
        // before interning, optional-presence tracking and alias invalidation.
        let instance_collections: Vec<_> = collections
            .instance_storage
            .into_iter()
            .filter(|&ty| result.collection_arguments(checker, ty).is_some())
            .collect();
        pending.extend(instance_collections.iter().copied());
        // Why beside the declarations that write them: the checker can give the argument of an alias
        // another type than the node in the alias.
        pending.extend(collections.type_arguments);
        let mut candidates = result.source_graph(checker, pending, &|_| false);
        result.order_types(checker, &mut candidates, &collections.class_origins);
        // Why every union is first taken to count, and the layouts are laid out again without
        // the ones that turn out not to: a union with an arm that has no layout is not a
        // discriminated union here and must not tell other records apart, and whether an arm
        // gets a layout is known only once the records it holds have theirs. Asking it of the
        // records first instead made a record that names a discriminator wait for the union,
        // and an arm that holds such a record wait for the record.
        // Leaving a union out can also give an arm of another union its layout (its field joins
        // an arm of the first union with a record of the same fields), so a union left out whose
        // arms all have a layout once the others settle is taken to count again.
        // Why each union is taken back at most once: counting a union tells records apart and can
        // take the layout from an arm of another union, so taking unions back for as long as
        // their arms have layouts need not end. A union taken back and left out again stays out,
        // and a record beside it is refused rather than given a shared layout.
        let first = next;
        let mut counts: Vec<bool> = unions
            .iter()
            .map(|(_, arms)| !dropped.iter().any(|known| variants::same_arms(known, arms)))
            .collect();
        let mut retaken: Vec<bool> = counts.iter().map(|counts| !counts).collect();
        loop {
            next = first;
            // Why the views of the unions that count are known before any record is laid out: a
            // record that holds the union as a field is laid out with that view.
            result.assign_views(&discriminated, &counts);
            result.intern(
                checker,
                &candidates,
                &unions,
                &counts,
                (&local_views, &discriminated),
                udon_int,
                &mut next,
            )?;
            let laid_out =
                |arms: &[P<Type>]| arms.iter().all(|arm| result.known_types.contains_key(arm));
            let mut changed = false;
            for (counts, (_, arms)) in counts.iter_mut().zip(&unions) {
                if *counts && !laid_out(arms) {
                    *counts = false;
                    changed = true;
                }
            }
            if !changed {
                for ((counts, retaken), (_, arms)) in
                    counts.iter_mut().zip(&mut retaken).zip(&unions)
                {
                    if !*counts && !*retaken && laid_out(arms) {
                        *counts = true;
                        *retaken = true;
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
            result.keys.clear();
            result.known_types.clear();
            result.shapes.clear();
            result.arm_keys.clear();
            result.arm_indexes.get_mut().clear();
            result.shared.clear();
            result.seed(seed);
        }
        result.merge_literal_unions();
        // Only a reserved view with independently identified allocations can
        // distinguish a checked member from a structural supertype beside it.
        // The same physical contract is checked again after width merging.
        let header_owners = std::cell::OnceCell::new();
        let exact: HashSet<_> = local_views
            .iter()
            .filter(|draft| {
                draft.slot.is_none()
                    && !draft.stores.is_empty()
                    && grouped_array_owner(draft)
                    && result
                        .local_view_arms(
                            draft,
                            header_owners.get_or_init(|| result.header_arm_owners(&discriminated)),
                        )
                        .is_some()
            })
            .flat_map(|draft| {
                draft
                    .array_inputs
                    .iter()
                    .map(|&(site, arm)| (site, arm, draft.present))
            })
            .collect();
        let flows: Vec<ShapeId> = result
            .width_pairs(
                checker,
                udon_int,
                record_nodes,
                &collections.structural_arguments,
                &exact,
                decisions,
            )
            .into_iter()
            .flat_map(|(held, declared)| [held, declared])
            .collect();
        if !flows.is_empty() {
            result.merge_width_classes(&flows);
        }
        result.merge_equal_layouts();
        if !flows.is_empty() {
            result.mark_replaceable(checker, nodes, &instance_collections);
        }
        result.collect_spread_choices(checker, nodes, udon_int, &mut next);
        result.identity_end = next;
        result.finish_local_views(&local_views, &discriminated)?;
        result.seed_presence_vetoes(seed);
        result.verify_grouped_array_fields(&local_views, &discriminated)?;
        let uncounted = unions
            .iter()
            .zip(&counts)
            .filter(|(_, counts)| !**counts)
            .map(|((_, arms), _)| arms.clone())
            .collect();
        // Why only from here: while the layouts are being made an answer can change.
        *result.shape_memo.borrow_mut() = Some(ShapeMemo {
            views: result.view_types.generation(),
            answers: HashMap::default(),
        });
        Ok((result, uncounted))
    }
    /// Starts from the layouts of `seed`, whose keys then find their layout by the number they had.
    fn seed(&mut self, seed: Option<&RecordSeed>) {
        let Some(seed) = seed else { return };
        for (owner, key, shape) in &seed.keys {
            self.keys.push((*owner, key.clone(), *shape));
            self.shapes.insert(*shape, seed.shapes[shape].clone());
            self.seeded.insert(*shape);
        }
        self.union_identities.clone_from(&seed.union_identities);
    }
    /// Retain the parent's read vetoes for layouts that kept their seeded identity. The
    /// child no longer sees a width flow when both types already resolve to that identity.
    /// Restore these after computing local layouts so this only affects their read facts.
    fn seed_presence_vetoes(&mut self, seed: Option<&RecordSeed>) {
        let Some(seed) = seed else { return };
        let kept = |shape: &ShapeId| self.seeded.contains(shape) && self.shapes.contains_key(shape);
        self.widened_declared_optional
            .extend(seed.widened_declared_optional.iter().copied().filter(kept));
        self.widened
            .extend(seed.widened.iter().copied().filter(kept));
        self.replaceable
            .extend(seed.replaceable.iter().copied().filter(kept));
    }
    /// The layouts and read vetoes to start the registration of an instance from.
    /// The first identity above those of the layouts and their fields.
    pub(super) fn first_free(&self) -> u32 {
        self.shapes
            .iter()
            .flat_map(|(shape, record)| {
                std::iter::once(shape.0).chain(record.fields.iter().map(|field| field.identity))
            })
            .max()
            .map_or(0, |last| last + 1)
    }
    pub fn seed_of(&self, signatures: super::function_tags::CarriedSignatures) -> RecordSeed {
        RecordSeed {
            unreached: Default::default(),
            keys: self
                .keys
                .iter()
                .filter(|(_, _, shape)| self.shapes.contains_key(shape))
                .map(|(owner, key, shape)| (*owner, key.clone(), *shape))
                .collect(),
            shapes: self.shapes.clone(),
            widened_declared_optional: self.widened_declared_optional.clone(),
            replaceable: self.replaceable.clone(),
            unions: self.scanned_unions.clone(),
            decisions: self.decisions.clone(),
            sliced: false,
            widened: self.widened.clone(),
            union_identities: self.union_identities.clone(),
            hierarchy: hierarchy::AdmittedHierarchy::default(),
            slot_zero: None,
            evaluated: None,
            conversions: Default::default(),
            elements: None,
            array_like: self.array_like_view.carried.clone(),
            set_iterators: Default::default(),
            signatures,
            instance: 0,
        }
    }
    /// The checked discriminator and view contracts of layouts whose objects can
    /// carry a program-local header or valued tag. A record with any term is not a
    /// safe shared-reference carrier across independently compiled programs: its
    /// header numbers are local, and the streaming signature alone cannot bind the
    /// discriminator interpretation. The terms contain no local identity number,
    /// so two programs with the same checked contract spell the same signature.
    pub fn header_terms(&self, facts: &ViewFacts) -> HashMap<ShapeId, Vec<String>> {
        let mut terms: HashMap<ShapeId, Vec<String>> = HashMap::default();
        let mut add = |shape: ShapeId, term: String| {
            let entry = terms.entry(shape).or_default();
            if !entry.contains(&term) {
                entry.push(term);
            }
        };
        for (_, key, shape) in &self.keys {
            for field in key {
                if let Some(literal) = &field.literal {
                    add(
                        *shape,
                        format!(
                            "literal:{}:{}",
                            field.name,
                            variants::encode_tag_literal(literal)
                        ),
                    );
                }
            }
        }
        for (shape, valued) in &facts.valued {
            let name = self
                .shapes
                .get(shape)
                .and_then(|record| {
                    record
                        .fields
                        .iter()
                        .find(|field| field.identity == valued.field)
                })
                .map_or_else(|| "".to_owned(), |field| field.name.clone());
            add(
                *shape,
                format!(
                    "valued:{}:{}",
                    name,
                    variants::encode_tag_literal(&valued.own)
                ),
            );
        }
        for set in &facts.arm_sets {
            for (shape, literal) in &set.arms {
                add(
                    *shape,
                    format!("arm:{}:{}", set.tag, variants::encode_tag_literal(literal)),
                );
            }
        }
        for &shape in facts.arm_headers.keys() {
            add(shape, "header".to_owned());
        }
        for view in facts.views.values() {
            if view.implementations.len() > 1 {
                for shape in view.implementations.keys() {
                    if self.shapes.contains_key(shape) {
                        add(*shape, "view".to_owned());
                    }
                }
            }
        }
        for values in terms.values_mut() {
            values.sort();
        }
        terms
    }
    /// The layouts of tuples whose elements differ in type.
    pub fn tuple_shapes(&self) -> HashSet<ShapeId> {
        self.known_types
            .iter()
            .filter_map(|(ty, shape)| arrays::is_tuple(*ty).then_some(*shape))
            .collect()
    }
    /// Every registered constituent of these physical layouts declares exactly the
    /// same complete data key set. Required and optional forms may share a key;
    /// a strict prefix, unknown shape, method/constructor, or tuple may not.
    ///
    /// Use the original interned key rows, after the existing canonical shape
    /// remaps. The canonical layout alone omits original narrower constituents.
    pub fn complete_record_key_facts(
        &self,
        checker: &mut Checker,
    ) -> (HashSet<ShapeId>, HashSet<(ShapeId, u32)>) {
        let non_records: HashSet<_> = self
            .classes
            .iter()
            .map(|(_, shape)| *shape)
            .chain(
                self.known_types
                    .iter()
                    .filter_map(|(ty, shape)| arrays::is_tuple(*ty).then_some(*shape)),
            )
            .collect();
        let mut layouts = HashMap::default();
        for (&shape, record) in &self.shapes {
            if non_records.contains(&shape)
                || self.shared.contains(&shape)
                || record.fields.iter().any(|field| {
                    field.role != FieldRole::Declared || field.ty.undefined != field.optional
                })
            {
                continue;
            }
            let by_name: HashMap<_, _> = record
                .fields
                .iter()
                .map(|field| (field.name.as_str(), field))
                .collect();
            if by_name.len() == record.fields.len() {
                layouts.insert(shape, by_name);
            }
        }
        let mut represented = HashSet::default();
        for (owner, key, shape) in &self.keys {
            let Some(layout) = layouts.get(shape) else {
                continue;
            };
            let names: HashSet<_> = key.iter().map(|field| field.name.as_str()).collect();
            let exact = owner.is_none()
                && names.len() == key.len()
                && key.len() == layout.len()
                && key.iter().all(|field| {
                    layout.get(field.name.as_str()).is_some_and(|known| {
                        field.role == FieldRole::Declared
                            && field.literal.is_none()
                            && field.mutable == known.mutable
                            && field.ty.payload == known.ty.payload
                            && field.ty.null == known.ty.null
                            && field.ty.undefined == field.optional
                            && (!field.optional || known.optional)
                    })
                });
            if exact {
                represented.insert(*shape);
            } else {
                // A later equal-width row cannot restore a veto from an earlier row.
                layouts.remove(shape);
                represented.remove(shape);
            }
        }
        // Which required fields are ordinary source primitives in every checked
        // constituent of a complete record descriptor. A numeric storage carrier
        // alone is not evidence: held function values can use numeric tags.
        // Reuse the indexed layout from the key proof, rather than scanning a
        // wide record once per property.
        let mut fields_by_shape: HashMap<ShapeId, HashSet<u32>> = HashMap::default();
        for (&ty, &shape) in &self.known_types {
            if !represented.contains(&shape) {
                continue;
            }
            let layout = &layouts[&shape];
            let properties = checker.get_properties_of_type_exported(ty);
            let fields: HashSet<_> = properties
                .iter()
                .filter_map(|symbol| {
                    let field = layout.get(symbol.name())?;
                    if field.may_be_absent() || field.ty.null || field.ty.undefined {
                        return None;
                    }
                    let declared = super::element_types::symbol_type(checker, *symbol);
                    let primitive = super::primitive_aliases::Primitive::of_type(declared)?;
                    use super::primitive_aliases::Primitive;
                    let kind = match primitive {
                        Primitive::Number => ScalarKind::Number,
                        Primitive::String => ScalarKind::String,
                        Primitive::Boolean => ScalarKind::Boolean,
                        Primitive::BigInt => ScalarKind::BigInt,
                    };
                    (field.ty == ValueType::plain(kind)).then_some(field.identity)
                })
                .collect();
            fields_by_shape
                .entry(shape)
                .and_modify(|prior| {
                    prior.retain(|field| fields.contains(field));
                })
                .or_insert(fields);
        }
        let primitive_fields = fields_by_shape
            .into_iter()
            .flat_map(|(shape, fields)| fields.into_iter().map(move |field| (shape, field)))
            .collect();
        (represented, primitive_fields)
    }

    /// The types of the declarations, literals and tuples in `nodes` that records are laid out for.
    fn declared_types(&self, checker: &mut Checker, nodes: &[P<Node>]) -> Vec<P<Type>> {
        let mut types = Vec::new();
        for node in nodes {
            let ty = match node.kind() {
                Kind::TypeLiteral | Kind::ObjectLiteralExpression | Kind::TupleType => {
                    crate::check::element_types::type_at(checker, *node)
                }
                // An instance of a generic interface or type literal that nothing makes a value of
                // has the layout its annotation names, like a declared one.
                Kind::TypeReference => {
                    let ty = checker.get_type_from_type_node_exported(*node);
                    // Why first: only an object type has a target to ask for, and a union has no
                    // symbol.
                    if !ty.symbol().is_some_and(|symbol| {
                        symbol
                            .flags()
                            .intersects(SymbolFlags::Interface | SymbolFlags::TypeLiteral)
                            && !symbol.flags().intersects(SymbolFlags::Class)
                    }) {
                        continue;
                    }
                    // Why the type and not the written arguments: defaults write none.
                    let instance = ty.target().is_some_and(|target| target != ty)
                        || ty
                            .alias()
                            .is_some_and(|alias| !alias.type_arguments().is_empty());
                    if !instance {
                        continue;
                    }
                    ty
                }
                // The entries of a Map as an array (`[...m]`, `Array.from(m)`) are tuples that no
                // annotation names.
                Kind::ArrayLiteralExpression => {
                    let ty = crate::check::element_types::type_at(checker, *node);
                    if !arrays::is_canonical(ty, self.array_targets) {
                        continue;
                    }
                    ty
                }
                Kind::CallExpression => {
                    // Nor is the pair that a held iterator over an array's entries yields.
                    types.extend(self.entries_pair(checker, *node));
                    // Nor the pair that a held iterator over a collection's entries yields.
                    types.extend(self.collection_entries_pair(checker, *node));
                    let ty = crate::check::element_types::type_at(checker, *node);
                    // A generic function's inferred record result has no object literal in the
                    // caller's text, so the call's concrete type is the layout the callers see.
                    let generic_result = ty
                        .flags()
                        .intersects(TypeFlags::Object | TypeFlags::Union | TypeFlags::Intersection)
                        && checker
                            .get_resolved_signature_exported(*node)
                            .declaration()
                            .is_some_and(|declaration| !declaration.type_parameters().is_empty());
                    if !arrays::is_canonical(ty, self.array_targets) && !generic_result {
                        continue;
                    }
                    ty
                }
                // The entry of `for (const entry of map)` is a tuple no annotation names.
                Kind::ForOfStatement => {
                    let variable = node.as_for_in_or_of_statement().initializer();
                    let Some(variable) = (variable.kind() == Kind::VariableDeclarationList)
                        .then(|| {
                            variable
                                .as_variable_declaration_list()
                                .declarations()
                                .nodes()
                                .first()
                                .copied()
                        })
                        .flatten()
                        .and_then(|declaration| declaration.name())
                        .filter(|name| name.kind() == Kind::Identifier)
                    else {
                        continue;
                    };
                    let ty = crate::check::element_types::type_at(checker, variable);
                    if !arrays::is_fixed_tuple(ty) {
                        continue;
                    }
                    ty
                }
                Kind::InterfaceDeclaration | Kind::ClassDeclaration
                    if node.kind() == Kind::InterfaceDeclaration || is_data_class(*node) =>
                {
                    let Some(symbol) = node
                        .name()
                        .and_then(|name| checker.get_symbol_at_location_exported(name))
                    else {
                        continue;
                    };
                    checker.get_declared_type_of_symbol_exported(symbol)
                }
                _ => continue,
            };
            types.push(ty);
            if node.kind() == Kind::ObjectLiteralExpression
                && method_owner(checker, ty).is_none()
                && let Some(context) =
                    checker.get_contextual_type_exported(*node, ContextFlags::None)
            {
                types.push(context);
            }
        }
        types
    }

    /// The pair that the iterator of an array's `entries()` call yields, when its two halves
    /// differ.
    fn entries_pair(&self, checker: &mut Checker, call: P<Node>) -> Option<P<Type>> {
        let callee = call
            .expression()
            .filter(|callee| callee.kind() == Kind::PropertyAccessExpression)?;
        let receiver = crate::check::element_types::type_at(checker, callee.expression()?);
        let signature = checker.get_resolved_signature_exported(call);
        let iteration = super::host_registry::array_iteration(signature.declaration()?)?;
        if iteration != crate::check::ArrayIteration::Entries
            || !arrays::is_canonical(receiver, self.array_targets)
        {
            return None;
        }
        let returned = checker.get_return_type_of_signature_exported(signature);
        let pair = *crate::type_arguments(checker, returned).first()?;
        arrays::is_heterogeneous_tuple(checker, pair).then_some(pair)
    }

    /// The pair that a collection's `entries()` iterator yields, when its two halves differ.
    fn collection_entries_pair(&self, checker: &mut Checker, call: P<Node>) -> Option<P<Type>> {
        if self.collection_entries.is_empty() {
            return None;
        }
        let callee = call
            .expression()
            .filter(|callee| callee.kind() == Kind::PropertyAccessExpression)?;
        let receiver = crate::check::element_types::type_at(checker, callee.expression()?);
        if receiver.flags() != TypeFlags::Object
            || !receiver.object_flags().intersects(ObjectFlags::Reference)
            || self.collection_target(receiver.target()).is_none()
        {
            return None;
        }
        let signature = checker.get_resolved_signature_exported(call);
        if !signature
            .declaration()
            .is_some_and(|declaration| self.collection_entries.contains(&declaration))
        {
            return None;
        }
        let returned = checker.get_return_type_of_signature_exported(signature);
        let pair = *crate::type_arguments(checker, returned).first()?;
        arrays::is_heterogeneous_tuple(checker, pair).then_some(pair)
    }

    /// Gives each type of the unions that count its view, which a record that holds the union as
    /// a field is laid out with.
    fn assign_views(&mut self, discriminated: &[variants::Discriminated], counts: &[bool]) {
        self.record_unions.clear();
        // Why a type claimed by two unions has no view: a union of some arms of two unions
        // would be the view of one of them, and a value of it passed on as the other has
        // none. A value of it is refused where it is stored, and unions that nothing stores
        // a value of this type for still compile.
        let mut claimed: HashMap<P<Type>, u32> = HashMap::default();
        let mut shared: HashSet<P<Type>> = HashSet::default();
        for (union, counts) in discriminated.iter().zip(counts) {
            for ty in union.types.iter().filter(|_| *counts) {
                if claimed
                    .insert(*ty, union.at)
                    .is_some_and(|at| at != union.at)
                {
                    shared.insert(*ty);
                }
            }
        }
        self.view_types.clear_narrowable();
        for (union, counts) in discriminated.iter().zip(counts) {
            for ty in &union.types {
                if !*counts {
                    self.view_types.remove(ty);
                    continue;
                }
                if ty.flags() == TypeFlags::Union {
                    self.view_types.add_written(ty.types());
                }
                if shared.contains(ty) {
                    self.view_types.remove(ty);
                } else {
                    self.view_types.insert(*ty, crate::hir::ViewId(union.at));
                    self.record_unions.insert(*ty);
                }
            }
            // Why only three arms and more: a union of two narrows to one record.
            if *counts && union.arms.len() > 2 {
                self.view_types
                    .add_narrowable(crate::hir::ViewId(union.at), &union.arms);
            }
        }
    }

    /// Lays out the local stored views that no union already covers, and refuses the closed ones
    /// that have no layout.
    fn finish_local_views(
        &mut self,
        local_views: &[&local_stored_views::Draft],
        discriminated: &[variants::Discriminated],
    ) -> Result<()> {
        if local_views.is_empty() {
            return Ok(());
        }
        let header_owners = self.header_arm_owners(discriminated);
        for view in local_views {
            let Some((closed, source)) = self.finish_local_stored_view(view, &header_owners) else {
                // Why a grouped draft is dropped and a closed local one is refused: a holder
                // that has no layout holds no value, and a declaration alone is accepted.
                if view.stores.is_empty() {
                    continue;
                }
                // A provisional field layout is never returned after physical qualification
                // fails. This takes the existing typed refusal path, with no output.
                let Some(slot) = &view.slot else {
                    typeudon_hir::bail_unsupported!(
                        "a record array requires distinct physical layouts for overlapping tag values"
                    );
                };
                let field = slot.field.name();
                typeudon_hir::bail_unsupported!(
                    "record fields of an interface-view type are not supported (field {field:?})"
                );
            };
            let layouts: Option<Vec<_>> = view
                .stores
                .iter()
                .map(|(literal, arm)| Some((*literal, closed.arms.get(*arm)?.shape)))
                .collect();
            let Some(layouts) = layouts else {
                typeudon_hir::bail_unsupported!(
                    "a local stored record view has no physical layout"
                );
            };
            self.local_stored_literals.extend(layouts);
            if let Some(source) = source {
                self.local_stored_views.push(source);
            }
            self.local_stored_views.push(closed);
        }
        Ok(())
    }

    fn verify_grouped_array_fields(
        &self,
        local_views: &[&local_stored_views::Draft],
        discriminated: &[variants::Discriminated],
    ) -> Result<()> {
        if !local_views.iter().any(|draft| grouped_array_owner(draft)) {
            return Ok(());
        }
        // Width and literal merging and the inherited presence vetoes must not
        // leave an interned field with a view that cannot carry its original arms.
        let held: HashSet<_> = self
            .shapes
            .values()
            .flat_map(|shape| &shape.fields)
            .filter_map(|field| match field.ty.payload {
                Some(PayloadKind::Array(ArrayElementKind::View(view))) => Some(view),
                _ => None,
            })
            .collect();
        let owners = std::cell::OnceCell::new();
        for draft in local_views
            .iter()
            .filter(|draft| grouped_array_owner(draft) && held.contains(&draft.id))
        {
            let owners = owners.get_or_init(|| self.header_arm_owners(discriminated));
            typeudon_hir::ensure_supported!(
                self.local_view_arms(draft, owners).is_some_and(|arms| {
                    self.local_stored_views.iter().any(|view| {
                        view.id == draft.id
                            && view.array_field_owner
                            && view.tag == draft.tag
                            && view.arms.matches(&arms)
                    })
                }),
                "a record array's grouped view does not have a closed physical layout"
            );
        }
        Ok(())
    }

    fn header_arm_owners<'a>(
        &self,
        discriminated: &'a [variants::Discriminated],
    ) -> HeaderArmOwners<'a> {
        let mut header_owners = HeaderArmOwners::default();
        for union in discriminated {
            for &arm in &union.arms {
                if let Some(shape) = self.known_shape(arm) {
                    header_owners.entry(shape).or_default().push(union);
                }
            }
        }
        header_owners
    }

    /// The one member of a joined class (by index in `shapes`) whose layout the registration
    /// started from. Why it is kept as the identity of the class: the facts the whole text was
    /// registered with name it, and a layout that gains properties at its end
    /// (`CheckedSource::merge_shapes`) stays the one they name.
    fn only_seeded(&self, shapes: &[ShapeId], members: &[usize]) -> Option<usize> {
        let mut seeded = members
            .iter()
            .copied()
            .filter(|member| self.seeded.contains(&shapes[*member]));
        match (seeded.next(), seeded.next()) {
            (Some(only), None) => Some(only),
            _ => None,
        }
    }
    /// Select the compatible registered layout of a closed actual record
    /// component. A structural type may have a different physical layout at
    /// another allocation. Compare its declared field contract, not the
    /// unrelated fields of that type's currently interned shared shape.
    pub fn component_shape(
        &self,
        checker: &mut Checker,
        udon_int: Option<P<Type>>,
        literal: P<Node>,
        views: &[P<Type>],
        members: &[String],
    ) -> Option<ShapeId> {
        let own = checker.get_type_at_location(literal);
        let mut declared = Vec::<FieldKey>::new();
        let mut candidates = HashSet::default();
        for &view in std::iter::once(&own).chain(views) {
            let ty = checker.get_non_nullable_type(view);
            if !self.is_plain_record(checker, ty, true)
                || self.class_shape(ty).is_some()
                || self.view_type(ty).is_some()
            {
                return None;
            }
            candidates.extend(self.shape(checker, ty, udon_int));
            for key in self.component_key(checker, ty, udon_int)? {
                if declared
                    .iter()
                    .filter(|field| field.name == key.name)
                    .any(|old| {
                        !same_contract(
                            &(old.name.clone(), old.ty, old.mutable, old.optional),
                            &(key.name.clone(), key.ty, key.mutable, key.optional),
                        )
                    })
                {
                    return None;
                }
                if declared.contains(&key) {
                    continue;
                }
                declared.push(key);
            }
        }
        let actual = self.component_key(checker, own, udon_int)?;
        // The authored property census, not a contextual type, establishes
        // which optional fields are present at birth and in what order.
        if members.len() != actual.len()
            || members.iter().collect::<HashSet<_>>().len() != members.len()
            || actual.iter().any(|key| !members.contains(&key.name))
        {
            return None;
        }
        let mut fits = candidates.into_iter().filter(|shape| {
            self.shapes.get(shape).is_some_and(|layout| {
                layout.fields.iter().all(|field| {
                    field.role == FieldRole::Declared
                        && declared.iter().any(|key| key.name == field.name)
                        && (members.contains(&field.name) || field.may_be_absent())
                }) && declared.iter().all(|key| {
                    layout.field_named(&key.name).is_some_and(|field| {
                        same_contract(
                            &(key.name.clone(), key.ty, key.mutable, key.optional),
                            &(field.name.clone(), field.ty, field.mutable, field.optional),
                        ) && (!key.mutable || field.mutable)
                    })
                }) && {
                    let mut at = 0;
                    members.iter().all(|name| {
                        layout.fields[at..]
                            .iter()
                            .position(|field| field.name == *name)
                            .map(|found| at += found + 1)
                            .is_some()
                    })
                }
            })
        });
        match (fits.next(), fits.next()) {
            (Some(shape), None) => Some(shape),
            _ => None,
        }
    }

    /// A finite literal can implement an open string-index view only at its
    /// proven closed holder occurrences; never intern that view as the shape.
    pub fn closed_index_component_shape(
        &self,
        checker: &mut Checker,
        udon_int: Option<P<Type>>,
        literal: P<Node>,
        views: &[P<Type>],
        members: &[String],
    ) -> Option<ShapeId> {
        let own = checker.get_type_at_location(literal);
        let shape = self.shape(checker, own, udon_int)?;
        let layout = self.shapes.get(&shape)?;
        if layout.fields.len() != members.len()
            || !layout.fields.iter().all(|field| {
                members.contains(&field.name)
                    && field.role == FieldRole::Declared
                    && !field.optional
                    && !field.ty.null
                    && !field.ty.undefined
                    && matches!(field.ty.payload, Some(PayloadKind::Scalar(_)))
                    && !OBJECT_PROTOTYPE_MEMBERS.contains(&field.name.as_str())
                    && super::registration::is_record_string_key(&field.name)
            })
        {
            return None;
        }
        let mut indexed = false;
        for &view in views {
            if view.flags() != TypeFlags::Object
                || self.class_shape(view).is_some()
                || self.view_type(view).is_some()
                || !checker
                    .get_signatures_of_type_exported(view, tsrs_checker::SignatureKind::Call)
                    .is_empty()
                || !checker
                    .get_signatures_of_type_exported(view, tsrs_checker::SignatureKind::Construct)
                    .is_empty()
            {
                return None;
            }
            let infos = checker.get_index_infos_of_type_exported(view).to_vec();
            if infos.is_empty() {
                if !self.is_plain_record(checker, view, true) {
                    return None;
                }
            } else {
                let [info] = infos.as_slice() else {
                    return None;
                };
                if info.key_type().flags() != TypeFlags::String
                    || !view.symbol().is_some_and(|symbol| {
                        symbol
                            .flags()
                            .intersects(SymbolFlags::Interface | SymbolFlags::TypeLiteral)
                            && !symbol.declarations().is_empty()
                            && symbol
                                .declarations()
                                .iter()
                                .all(|node| self.record_nodes.contains(node))
                    })
                {
                    return None;
                }
                let kind = super::types::scalar_kind(info.value_type(), udon_int).ok()?;
                if !layout
                    .fields
                    .iter()
                    .all(|field| field.ty.payload == Some(PayloadKind::Scalar(kind)))
                {
                    return None;
                }
                indexed = true;
            }
            for property in checker.get_properties_of_type_exported(view).to_vec() {
                if property
                    .flags()
                    .intersects(SymbolFlags::Optional | SymbolFlags::Method)
                {
                    return None;
                }
                let field = layout.field_named(property.name())?;
                let ty = super::element_types::symbol_type(checker, property);
                let kind = super::types::scalar_kind(ty, udon_int).ok()?;
                if field.ty.payload != Some(PayloadKind::Scalar(kind)) {
                    return None;
                }
            }
        }
        indexed.then_some(shape)
    }

    /// The same declared field key used for ordinary record interning. The
    /// current component proof is for plain primitive fields, not a new
    /// nested object, discriminator, view or class carrier.
    fn component_key(
        &self,
        checker: &mut Checker,
        ty: P<Type>,
        udon_int: Option<P<Type>>,
    ) -> Option<Vec<FieldKey>> {
        let fields = self.source_fields(checker, ty)?;
        let key = self.base_key(
            checker,
            ty,
            &fields,
            udon_int,
            &|ty| self.known_shape(ty),
            &|_| None,
        )?;
        key.iter()
            .all(|field| {
                field.role == FieldRole::Declared
                    && field.literal.is_none()
                    && matches!(
                        field.ty.payload,
                        Some(PayloadKind::Scalar(_) | PayloadKind::Mixed(_))
                    )
            })
            .then_some(key)
    }

    /// Gives the records that are the same record seen through more or fewer properties one
    /// layout, so that a value of the wider type can be held where the narrower one is declared.
    /// A property the narrower type lacks is optional in the shared layout and absent in the
    /// objects built from the narrower type, so the objects still have exactly the properties
    /// their literal wrote. Why not the type of each record as it is: a field is found by its
    /// ordinal in the layout, so two layouts cannot both be read through one type.
    ///
    /// Only plain records are joined: a record that has methods, tells a union's arms apart,
    /// names its properties by index or lists none keeps its layout.
    fn merge_width_classes(&mut self, named: &[ShapeId]) {
        // The records the refusal names, and the records at the same place in a property that
        // both of a pair list with different types, which must be one layout before the records
        // that hold them can be. Why not every record they hold: a layout that has a property
        // only some of its records list is optional there, which an operation of a record
        // without optional properties (a spread) does not accept.
        let mut implicated: HashSet<ShapeId> = HashSet::default();
        let mut seen: HashSet<(ShapeId, ShapeId)> = HashSet::default();
        let mut pending: Vec<(ShapeId, ShapeId)> = named
            .as_chunks::<2>()
            .0
            .iter()
            .map(|[from, to]| (*from, *to))
            .collect();
        while let Some((from, to)) = pending.pop() {
            if !seen.insert((from, to)) {
                continue;
            }
            implicated.insert(from);
            implicated.insert(to);
            // A record named with itself is one an object of an unknown wider record may be
            // assigned to: every record that lists all its properties may be that object.
            if from == to
                && let Some(narrow) = self.shapes.get(&from)
            {
                for (shape, wide) in &self.shapes {
                    if narrow.fields.iter().all(|field| {
                        wide.fields
                            .iter()
                            .any(|other| other.name == field.name && other.ty == field.ty)
                    }) {
                        implicated.insert(*shape);
                    }
                }
                // The records it holds may be replaced through it too.
                let children = std::cell::RefCell::new(Vec::new());
                for field in &narrow.fields {
                    field.ty.map_shapes(&|child| {
                        children.borrow_mut().push((child, child));
                        child
                    });
                }
                pending.extend(children.into_inner());
            }
            let (Some(held), Some(declared)) = (self.shapes.get(&from), self.shapes.get(&to))
            else {
                continue;
            };
            for field in &held.fields {
                let Some(other) = declared
                    .fields
                    .iter()
                    .find(|other| other.name == field.name)
                else {
                    continue;
                };
                if field.ty == other.ty {
                    continue;
                }
                let listed = |ty: ValueType| {
                    let shapes = std::cell::RefCell::new(Vec::new());
                    ty.map_shapes(&|shape| {
                        shapes.borrow_mut().push(shape);
                        shape
                    });
                    shapes.into_inner()
                };
                pending.extend(listed(field.ty).into_iter().zip(listed(other.ty)));
            }
        }
        loop {
            let unions: HashSet<ShapeId> = self
                .record_unions
                .iter()
                .filter_map(|ty| self.known_types.get(ty).copied())
                .collect();
            let eligible: Vec<usize> = (0..self.keys.len())
                .filter(|index| {
                    let (owner, key, shape) = &self.keys[*index];
                    owner.is_none()
                        && !key.is_empty()
                        && !unions.contains(shape)
                        && (named.is_empty() || implicated.contains(shape))
                        && key.iter().all(|field| {
                            field.literal.is_none()
                                && !field.name.starts_with(|c: char| c.is_ascii_digit())
                        })
                })
                .collect();
            let mut shapes: Vec<ShapeId> = Vec::new();
            for index in &eligible {
                let shape = self.keys[*index].2;
                if !shapes.contains(&shape) {
                    shapes.push(shape);
                }
            }
            // The contract of each field of each eligible layout, in its order.
            let contract = |shape: ShapeId| -> Vec<(String, ValueType, bool, bool)> {
                self.shapes[&shape]
                    .fields
                    .iter()
                    .map(|field| (field.name.clone(), field.ty, field.mutable, field.optional))
                    .collect()
            };
            let contracts: Vec<_> = shapes.iter().map(|shape| contract(*shape)).collect();
            let mut class: Vec<usize> = (0..shapes.len()).collect();
            fn root(class: &mut [usize], mut at: usize) -> usize {
                while class[at] != at {
                    class[at] = class[class[at]];
                    at = class[at];
                }
                at
            }
            for (a, narrow) in contracts.iter().enumerate() {
                for (b, wide) in contracts.iter().enumerate() {
                    if a != b
                        && narrow
                            .iter()
                            .all(|field| wide.iter().any(|other| same_contract(field, other)))
                    {
                        let (ra, rb) = (root(&mut class, a), root(&mut class, b));
                        class[ra] = rb;
                    }
                }
            }
            let mut merged_any = false;
            let mut replacement: HashMap<ShapeId, ShapeId> = HashMap::default();
            let mut layouts: HashMap<ShapeId, Vec<RecordField>> = HashMap::default();
            // Why a class is split into groups whose members agree on every property: the
            // contract of an optional property matches each of two required contracts that do
            // not match each other, so the relation that joined the class is not transitive.
            let mut groups: Vec<Vec<usize>> = Vec::new();
            for head in 0..shapes.len() {
                let class_members: Vec<usize> = (0..shapes.len())
                    .filter(|at| root(&mut class, *at) == head)
                    .collect();
                let mut split: Vec<Vec<usize>> = Vec::new();
                for member in class_members {
                    let fits = split.iter_mut().find(|group| {
                        group.iter().all(|other| {
                            let (a, b) =
                                (&self.shapes[&shapes[member]], &self.shapes[&shapes[*other]]);
                            a.fields.iter().all(|field| {
                                b.fields.iter().filter(|o| o.name == field.name).all(|o| {
                                    same_contract(
                                        &(
                                            field.name.clone(),
                                            field.ty,
                                            field.mutable,
                                            field.optional,
                                        ),
                                        &(o.name.clone(), o.ty, o.mutable, o.optional),
                                    )
                                })
                            })
                        })
                    });
                    match fits {
                        Some(group) => group.push(member),
                        None => split.push(vec![member]),
                    }
                }
                groups.extend(split);
            }
            for mut members in groups {
                if members.len() < 2 {
                    continue;
                }
                let kept = self.only_seeded(&shapes, &members);
                if let Some(kept) = kept {
                    members.retain(|member| *member != kept);
                    members.insert(0, kept);
                }
                // The widest member sets the order; another member's missing properties are put
                // after the property before them. A member whose properties are then not in its
                // own order would be written in another order than its literal, so the class is
                // left as it is.
                let widest = *members
                    .iter()
                    .max_by_key(|at| contracts[**at].len())
                    .expect("a class has members");
                let mut order: Vec<String> = contracts[widest]
                    .iter()
                    .map(|field| field.0.clone())
                    .collect();
                let identity = shapes[kept.unwrap_or(widest)];
                for member in &members {
                    let mut after: Option<usize> = None;
                    for field in &contracts[*member] {
                        if let Some(at) = order.iter().position(|name| *name == field.0) {
                            after = Some(at);
                        } else {
                            let at = after.map_or(0, |at| at + 1);
                            order.insert(at, field.0.clone());
                            after = Some(at);
                        }
                    }
                }
                let ordered = members.iter().all(|member| {
                    let mut from = 0;
                    contracts[*member].iter().all(|field| {
                        order[from..]
                            .iter()
                            .position(|name| *name == field.0)
                            .map(|at| from += at + 1)
                            .is_some()
                    })
                });
                if !ordered {
                    continue;
                }
                let agree = order.iter().all(|name| {
                    let mut owners = members.iter().filter_map(|member| {
                        self.shapes[&shapes[*member]]
                            .fields
                            .iter()
                            .find(|field| field.name == *name)
                    });
                    let first = owners.next().expect("an ordered property has an owner");
                    owners.all(|field| {
                        same_contract(
                            &(field.name.clone(), field.ty, field.mutable, field.optional),
                            &(first.name.clone(), first.ty, first.mutable, first.optional),
                        )
                    })
                });
                if !agree {
                    continue;
                }
                let fields: Vec<RecordField> = order
                    .iter()
                    .map(|name| {
                        let owners: Vec<&RecordField> = members
                            .iter()
                            .filter_map(|member| {
                                self.shapes[&shapes[*member]]
                                    .fields
                                    .iter()
                                    .find(|field| field.name == *name)
                            })
                            .collect();
                        let first = owners[0];
                        // A property that only some members list, or that one of them declares
                        // optional, is absent from some objects, so its value may be `undefined`.
                        let optional = owners.iter().any(|field| field.optional)
                            || owners.len() != members.len();
                        RecordField {
                            identity: first.identity,
                            name: name.clone(),
                            ty: ValueType {
                                undefined: first.ty.undefined || optional,
                                ..first.ty
                            },
                            // A property one member may write is written through the layout; the
                            // readonly view of it is checked by the source's own types.
                            mutable: owners.iter().any(|field| field.mutable),
                            optional,
                            role: first.role,
                        }
                    })
                    .collect();
                for member in &members {
                    if shapes[*member] != identity {
                        replacement.insert(shapes[*member], identity);
                    }
                }
                layouts.insert(identity, fields);
                self.widened.insert(identity);
                if members.iter().any(|member| {
                    self.shapes[&shapes[*member]]
                        .fields
                        .iter()
                        .any(|field| field.optional)
                }) {
                    self.widened_declared_optional.insert(identity);
                }
                merged_any = true;
            }
            if !merged_any {
                return;
            }
            self.apply_layouts(&replacement, layouts);
        }
    }
    /// Marks the shared layouts of a record that is held in a container (an array, a map, a set, a
    /// tuple) or in a property of another record. Why: such a container can be viewed through a
    /// narrower record type and written through it, which puts an object built without a property
    /// of the wider record where the wider type is declared, so a read of that property is not
    /// known to be present. Why every such record and not only the
    /// flows found: a container can be viewed through a narrower type by a path no flow names.
    fn mark_replaceable(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        instance_collections: &[P<Type>],
    ) {
        let held_cell = std::cell::RefCell::new(HashSet::<ShapeId>::default());
        for shape in self.shapes.values() {
            for field in &shape.fields {
                field.ty.map_shapes(&|child| {
                    held_cell.borrow_mut().insert(child);
                    child
                });
            }
        }
        let mut held = held_cell.into_inner();
        let mut pending: Vec<P<Type>> = Vec::new();
        for node in nodes {
            if matches!(
                node.kind(),
                Kind::ArrayType
                    | Kind::TypeReference
                    | Kind::TupleType
                    | Kind::ArrayLiteralExpression
                    | Kind::CallExpression
            ) {
                pending.push(crate::check::element_types::type_at(checker, *node));
            }
        }
        // A bound field type can be a different checker handle from the
        // syntax's type reference. Scan exactly the same roots we interned.
        pending.extend(instance_collections.iter().copied());
        let mut seen = HashSet::default();
        let mut cursor = 0;
        while let Some(ty) = pending.get(cursor).copied() {
            cursor += 1;
            if !seen.insert(ty) {
                continue;
            }
            let elements: Vec<P<Type>> = if ty.flags() == TypeFlags::Union {
                ty.types().to_vec()
            } else if let Some(fields) = self.tuple_fields(checker, ty) {
                fields.iter().map(|field| field.ty).collect()
            } else if ty.flags() == TypeFlags::Object
                && ty.object_flags().intersects(ObjectFlags::Reference)
                && ty.target().is_some()
                && (arrays::is_canonical(ty, self.array_targets)
                    || self.collection_target(ty.target()).is_some())
            {
                crate::type_arguments(checker, ty).to_vec()
            } else {
                continue;
            };
            for element in elements {
                if let Some(shape) = self.known_types.get(&element) {
                    held.insert(*shape);
                }
                pending.push(element);
            }
        }
        self.replaceable = self.widened.intersection(&held).copied().collect();
    }
    /// Gives every record whose children have a layout a layout of its own, round by round.
    #[allow(clippy::too_many_arguments)]
    fn intern(
        &mut self,
        checker: &mut Checker,
        candidates: &[(P<Type>, Vec<SourceField>)],
        unions: &[(String, Vec<P<Type>>)],
        counts: &[bool],
        grouped: (&[&local_stored_views::Draft], &[variants::Discriminated]),
        udon_int: Option<P<Type>>,
        next: &mut u32,
    ) -> Result<()> {
        // Why an arm's optional tag is a required field: the literal that builds the arm writes
        // it, and one that omits it has another layout, which the union refuses.
        let mut candidates = candidates.to_vec();
        for (ty, fields) in &mut candidates {
            for ((tag, arms), _) in unions.iter().zip(counts).filter(|(_, counts)| **counts) {
                if arms.contains(ty) {
                    for field in fields.iter_mut().filter(|field| field.name == *tag) {
                        field.optional = false;
                        field.ty = checker.get_non_nullable_type(field.ty);
                    }
                }
            }
        }
        // Why by what the records declare and not in the order they were met: a declaration the
        // program never uses, such as a member of another behaviour, can be the first to name one of
        // these records, and dispatches test layouts in the order of their identities. Why a
        // literal comes before none: see the rounds below.
        candidates.sort_by_cached_key(|(_, fields)| {
            let declared = fields.iter().map(|field| {
                let literal = variants::tag_literal(checker, field.ty);
                let modifiers = (field.mutable, field.optional, field.role);
                (field.name.clone(), literal.is_none(), literal, modifiers)
            });
            declared.collect::<Vec<_>>()
        });
        // Only layouts whose children are already authenticated can be interned.
        // This reaches a fixed point for acyclic records; a group that holds itself is
        // interned as one when nothing else is ready.
        let records: HashSet<P<Type>> = candidates
            .iter()
            .map(|(ty, _)| *ty)
            .filter(|ty| !arrays::is_tuple(*ty))
            .collect();
        loop {
            // Why the fields of a whole round are resolved before any record of it is interned:
            // a record is told apart by the literal of a discriminator only when its other
            // fields are those of an arm. Records of the same fields hold the same layouts and
            // so become ready in the same round, which is when the arm must already be known.
            let header_owners = std::cell::OnceCell::new();
            let array_view = |element: P<Type>| {
                // A successful lookup uses the very draft that ordinary view registration
                // will close. It cannot make a group before the group's arms have layouts.
                let mut matching = grouped.0.iter().copied().filter(|draft| {
                    grouped_array_owner(draft) && variants::same_arms(&draft.arms, element.types())
                });
                let draft = matching.next()?;
                if matching.any(|other| other.id != draft.id) {
                    return None;
                }
                let owners = header_owners.get_or_init(|| self.header_arm_owners(grouped.1));
                self.local_view_arms(draft, owners)?;
                Some(draft.id)
            };
            let mut ready = Vec::new();
            for (ty, fields) in &candidates {
                // Why a record that holds one without a layout is not keyed: its key cannot be
                // built yet, and trying every such record in every round costs the depth of the
                // nesting for each of them.
                if self.known_types.contains_key(ty)
                    || fields
                        .iter()
                        .any(|field| self.awaits_layout(checker, *ty, field, &records))
                {
                    continue;
                }
                if let Some(base) = self.base_key(
                    checker,
                    *ty,
                    fields,
                    udon_int,
                    &|ty| self.reference_shape(ty),
                    &array_view,
                ) {
                    ready.push((*ty, fields, base));
                }
            }
            if ready.is_empty() {
                let group =
                    self.recursive_group(checker, &candidates, udon_int, &array_view, next)?;
                if group.is_empty() {
                    return Ok(());
                }
                let grouped = group.iter().map(|(at, _, base)| (&candidates[*at].0, base));
                self.note_arm_keys(grouped, unions, counts);
                self.intern_group(checker, &candidates, group);
                continue;
            }
            let arms = ready.iter().map(|(ty, _, base)| (ty, base));
            self.note_arm_keys(arms, unions, counts);
            let mut keyed: Vec<_> = ready
                .into_iter()
                .map(|(ty, fields, base)| (ty, self.with_literals(checker, ty, fields, base)))
                .collect();
            // Why the records that keep a literal come first: a record that declares the
            // discriminator as `boolean` takes the layout of the arm with its other fields, and
            // that layout must exist when it is interned.
            keyed.sort_by_key(|(_, key)| !key.iter().any(|field| field.literal.is_some()));
            for (ty, key) in keyed {
                let owner = method_owner_offset(checker, ty);
                if let Some(identity) = self.keys.find(owner, &key) {
                    self.known_types.insert(ty, identity);
                    continue;
                }
                if let Some(identity) = self.arm_layout_of(checker, ty, &key) {
                    self.shared.insert(identity);
                    self.known_types.insert(ty, identity);
                    continue;
                }
                let identity = ShapeId(*next);
                *next = next
                    .checked_add(1)
                    .ok_or_else(|| anyhow::anyhow!("record identity overflow"))?;
                let mut fields = Vec::new();
                for field in &key {
                    fields.push(RecordField {
                        identity: *next,
                        name: field.name.clone(),
                        ty: field.ty,
                        mutable: field.mutable,
                        optional: field.optional,
                        role: field.role,
                    });
                    *next = next
                        .checked_add(1)
                        .ok_or_else(|| anyhow::anyhow!("record field identity overflow"))?;
                }
                self.shapes.insert(
                    identity,
                    RecordShape {
                        fields,
                        unstored_keys: owner.is_some(),
                    },
                );
                self.keys.push((owner, key, identity));
                self.known_types.insert(ty, identity);
            }
        }
    }
    /// Whether `field` holds one of `records` that has no layout yet and that nothing else
    /// stands in for.
    fn awaits_layout(
        &self,
        checker: &mut Checker,
        owner: P<Type>,
        field: &SourceField,
        records: &HashSet<P<Type>>,
    ) -> bool {
        records.contains(&field.ty)
            && self.reference_shape(field.ty).is_none()
            && self
                .field_view_type(field.ty, || checker.get_non_nullable_type(field.ty))
                .is_none()
            && self.local_stored_slot(checker, owner, field).is_none()
    }

    /// Which properties discriminate the records that have the fields of an arm.
    fn note_arm_keys<'a>(
        &mut self,
        records: impl Iterator<Item = (&'a P<Type>, &'a Vec<FieldKey>)>,
        unions: &[(String, Vec<P<Type>>)],
        counts: &[bool],
    ) {
        for (ty, base) in records {
            for ((tag, arms), _) in unions.iter().zip(counts).filter(|(_, counts)| **counts) {
                if arms.contains(ty) {
                    self.arm_keys
                        .entry(base.clone())
                        .or_default()
                        .insert(tag.clone());
                }
            }
        }
    }
    /// The layout of the one arm that has the fields of `key`, for a record that declares the
    /// arm's discriminator as `boolean`, `string` or `number`.
    /// Why only a discriminator that nothing writes: a store through the record would change the
    /// property of an object the union tells by the header of its arm, which does not change.
    /// Why only one arm: the record would have the header of an arm it need not be.
    fn arm_layout_of(
        &self,
        checker: &mut Checker,
        ty: P<Type>,
        key: &[FieldKey],
    ) -> Option<ShapeId> {
        let mut found = None;
        let owner = method_owner_offset(checker, ty);
        for (_, existing, identity) in self.keys.alike(owner, key) {
            let mut widened = false;
            let same = existing.iter().zip(key).all(|(arm, own)| {
                let alike = FieldKey {
                    literal: own.literal.clone(),
                    ..arm.clone()
                };
                let loosened = arm.literal.is_some()
                    && own.literal.is_none()
                    && !self.written_tags.contains(&arm.name);
                widened |= loosened;
                alike == *own && (arm.literal == own.literal || loosened)
            });
            if same && widened {
                if found.is_some_and(|other| other != *identity) {
                    return None;
                }
                found = Some(*identity);
            }
        }
        found
    }
    // Only declarations reached through a selected remote signature can supply
    // data layouts. They are never part of the caller's executable inventory.
    fn data_declaration(&self, node: P<Node>) -> bool {
        self.record_nodes.contains(&node) || in_original_module(node)
    }
    fn source_graph(
        &self,
        checker: &mut Checker,
        mut pending: Vec<P<Type>>,
        known: &dyn Fn(P<Type>) -> bool,
    ) -> Vec<(P<Type>, Vec<SourceField>)> {
        // Literal, contextual and widened types can have distinct identities
        // even when their source declarations coincide. Resolve their children
        // before interning; declaration identity alone cannot select a layout.
        let mut seen = HashSet::default();
        let mut candidates = Vec::new();
        let mut cursor = 0;
        while let Some(ty) = pending.get(cursor).copied() {
            cursor += 1;
            if !seen.insert(ty) || known(ty) || super::expanding_types::contains(ty) {
                continue;
            }
            if ty.flags() == TypeFlags::Union {
                pending.extend_from_slice(ty.types());
            } else if let Some(fields) = self.tuple_fields(checker, ty) {
                pending.extend(fields.iter().map(|field| field.ty));
                candidates.push((ty, fields));
            } else if ty.flags() == TypeFlags::Object
                && ty.object_flags().intersects(ObjectFlags::Reference)
                && ty.target().is_some()
                && (arrays::is_canonical(ty, self.array_targets)
                    || self.collection_target(ty.target()).is_some())
            {
                pending.extend_from_slice(crate::type_arguments(checker, ty));
            } else if let Some(fields) = self.source_fields(checker, ty) {
                pending.extend(fields.iter().map(|field| field.ty));
                candidates.push((ty, fields));
            }
        }
        candidates
    }
    fn local_view_arms(
        &self,
        draft: &local_stored_views::Draft,
        header_owners: &HeaderArmOwners<'_>,
    ) -> Option<StoredArms> {
        let (shapes, views) = super::views::object_union_shapes(self, draft.present)?;
        if !views.is_empty()
            || shapes.iter().any(|shape| {
                !self.shapes.contains_key(shape)
                    || self.shared.contains(shape)
                    || self.widened.contains(shape)
                    || self.replaceable.contains(shape)
                    || header_owners.get(shape).is_some_and(|owners| {
                        owners.iter().any(|owner| {
                            !shares_header_subset(draft, owner)
                                || !owner
                                    .types
                                    .iter()
                                    .any(|ty| self.view_types.get(ty) == Some(&ViewId(owner.at)))
                        })
                    })
            })
        {
            return None;
        }
        StoredArms::bind(self, draft.present, &shapes, &draft.tag, draft.kind)
    }

    fn finish_local_stored_view(
        &self,
        draft: &local_stored_views::Draft,
        header_owners: &HeaderArmOwners<'_>,
    ) -> Option<(ClosedLocalStoredView, Option<ClosedLocalStoredView>)> {
        let mapped = draft
            .slot
            .as_ref()
            .and_then(|s| {
                self.local_stored_slots
                    .iter()
                    .find(|held| held.holder == s.holder && held.field == s.field)
            })
            .and_then(|slot| Some((slot.id, slot.mapped.as_ref()?)));
        let (id, arms, source) = if let Some((id, map)) = mapped {
            let (shapes, views) = super::views::object_union_shapes(self, draft.present)?;
            if !views.is_empty() || (!map.stored && self.view_types.get(&map.source) != Some(&id)) {
                return None;
            }
            let source = StoredArms::bind(self, map.source, &shapes, &draft.tag, draft.kind)?;
            let target = StoredArms::bind(self, draft.present, &shapes, &draft.tag, draft.kind)?;
            for &(from, to) in &map.pairs {
                let (a, b) = (source.get(from)?, target.get(to)?);
                if a.shape != b.shape
                    || a.field != b.field
                    || self.widened.contains(&a.shape)
                    || self.replaceable.contains(&a.shape)
                    || if map.stored {
                        self.shared.contains(&a.shape) || header_owners.contains_key(&a.shape)
                    } else {
                        header_owners
                            .get(&a.shape)?
                            .iter()
                            .any(|owner| ViewId(owner.at) != id)
                    }
                {
                    return None;
                }
            }
            // Keep the two alias bindings in the same physical order even when the
            // source union lists the two checked members in the opposite order.
            let source = if map.stored && map.source != draft.present {
                Some((map.source, source.ordered_like(&target)?))
            } else {
                None
            };
            (id, target, source)
        } else {
            (draft.id, self.local_view_arms(draft, header_owners)?, None)
        };

        let slot = match &draft.slot {
            Some(slot) => {
                let owner = self.known_shape(slot.holder)?;
                if self.replaceable.contains(&owner)
                    || (mapped.is_none() && self.widened.contains(&owner))
                    || self.shared.contains(&owner)
                {
                    return None;
                }
                let layout = self.shapes.get(&owner)?;
                let field = layout
                    .fields
                    .iter()
                    .find(|field| field.name == slot.field.name())?;
                if mapped.is_some_and(|(_, map)| {
                    self.known_shape(map.holder) != Some(owner) || layout.fields.len() != 1
                }) || field.optional
                    || (mapped.is_none() && field.mutable != (draft.kind == ScalarKind::String))
                    || field.ty != Self::nullable_view(id, slot.held)
                {
                    return None;
                }
                Some((owner, field.identity))
            }
            None => None,
        };
        let close = |present, arms| ClosedLocalStoredView {
            id,
            slot,
            present,
            arms,
            tag: draft.tag.clone(),
            kind: draft.kind,
            array_field_owner: grouped_array_owner(draft),
        };
        Some((
            close(draft.present, arms),
            source.map(|(present, arms)| close(present, arms)),
        ))
    }

    /// The only container conversion justified here is the one from the
    /// checked source to its readonly alias with the very same physical slot.
    pub(super) fn readonly_boolean_holder(&self, own: P<Type>, expected: P<Type>) -> bool {
        self.local_stored_slots.iter().any(|slot| {
            slot.holder == expected
                && slot
                    .mapped
                    .as_ref()
                    .is_some_and(|map| !map.stored && map.holder == own)
                && self.holds_closed_local_view(expected, slot.field)
        })
    }

    pub(super) fn holds_closed_local_view(
        &self,
        owner: P<Type>,
        field: P<tsrs_ast::Symbol>,
    ) -> bool {
        self.local_stored_slots.iter().any(|slot| {
            slot.holder == owner
                && slot.field == field
                && self.local_stored_views.iter().any(|view| {
                    view.id == slot.id
                        && (view.kind != ScalarKind::Boolean
                            || (view.present == slot.held
                                && view.slot.is_some_and(|(shape, field_id)| {
                                    self.known_shape(owner) == Some(shape)
                                        && self
                                            .field(shape, field.name())
                                            .is_some_and(|f| f.identity == field_id)
                                })))
                })
        })
    }

    pub fn local_stored_literal(&self, allocation: P<Node>) -> Option<ShapeId> {
        self.local_stored_literals.get(&allocation).copied()
    }

    fn nullable_view(view: ViewId, ty: P<Type>) -> ValueType {
        let mut value = ValueType::view(view);
        if ty.flags() == TypeFlags::Union {
            value.null = nullability::may_be_null(ty);
            value.undefined = nullability::may_be_undefined(ty);
        }
        value
    }

    fn local_stored_slot(
        &self,
        checker: &mut Checker,
        owner: P<Type>,
        field: &SourceField,
    ) -> Option<ValueType> {
        for slot in &self.local_stored_slots {
            if slot.holder == owner
                && slot.held == field.ty
                && slot.field.name() == field.name
                && checker.get_property_of_type_exported(owner, &field.name) == Some(slot.field)
            {
                return Some(Self::nullable_view(slot.id, slot.held));
            }
        }
        None
    }

    /// Arrays held by a record may name an authored grouped view, but only the one that
    /// has closed over its physical arms. The interning walk supplies its current proofs;
    /// later lookups can consult the finalized owner.
    fn grouped_array_field_type(
        &self,
        checker: &mut Checker,
        ty: P<Type>,
        ready: &impl Fn(P<Type>) -> Option<ViewId>,
    ) -> Option<ValueType> {
        if arrays::is_tuple(ty) {
            return None;
        }
        let (element, 0) = self.array_leaf(checker, ty).ok()? else {
            return None;
        };
        if element.flags() != TypeFlags::Union
            || element
                .types()
                .iter()
                .any(|arm| nullability::is_nullish(*arm))
        {
            return None;
        }
        let mut published = self.local_stored_views.iter().filter_map(|view| {
            (view.array_field_owner && variants::same_arms(view.present.types(), element.types()))
                .then_some(view.id)
        });
        let view = if let Some(view) = published.next() {
            if published.any(|other| other != view) {
                return None;
            }
            view
        } else {
            ready(element)?
        };
        Some(ValueType::array(ArrayElementKind::View(view)))
    }

    // Recognize only a checked property whose actual record field was interned with this
    // same carrier. A late view for a type is not by itself a layout proof.
    pub(super) fn holds_grouped_array_view(
        &self,
        checker: &mut Checker,
        owner: P<Type>,
        property: P<tsrs_ast::Symbol>,
        ty: P<Type>,
    ) -> bool {
        self.grouped_array_field_type(checker, ty, &|_| None)
            .zip(self.known_shape(owner))
            .is_some_and(|(ty, shape)| {
                checker.get_property_of_type_exported(owner, property.name()) == Some(property)
                    && self.shapes.get(&shape).is_some_and(|layout| {
                        layout.fields.iter().any(|field| {
                            field.name == property.name()
                                && field.ty == ty
                                && field.role == FieldRole::Declared
                        })
                    })
            })
    }

    fn base_key(
        &self,
        checker: &mut Checker,
        owner: P<Type>,
        fields: &[SourceField],
        udon_int: Option<P<Type>>,
        resolve: &impl Fn(P<Type>) -> Option<ShapeId>,
        array_view: &impl Fn(P<Type>) -> Option<ViewId>,
    ) -> Option<Vec<FieldKey>> {
        fields
            .iter()
            .map(|field| {
                Some(FieldKey {
                    name: field.name.clone(),
                    ty: self
                        .local_stored_slot(checker, owner, field)
                        .or_else(|| {
                            super::types::stored_in(
                                checker,
                                field.ty,
                                super::types::Position::Field,
                                udon_int,
                                self.array_targets,
                                super::types::Layouts::Collecting(resolve),
                                self,
                            )
                            .ok()
                        })
                        .or_else(|| {
                            if field.role != FieldRole::Declared || arrays::is_tuple(owner) {
                                return None;
                            }
                            self.grouped_array_field_type(checker, field.ty, array_view)
                        })?,
                    mutable: field.mutable,
                    optional: field.optional,
                    role: field.role,
                    literal: None,
                })
            })
            .collect()
    }
    // Why only a record with the fields of an arm: no other record can have an arm's layout, and
    // telling apart records that merely have a property of the discriminator's name would refuse
    // stores between them for nothing.
    fn with_literals(
        &self,
        checker: &mut Checker,
        owner: P<Type>,
        fields: &[SourceField],
        key: Vec<FieldKey>,
    ) -> Vec<FieldKey> {
        let expected = self.expected_record(checker, owner);
        let mut literals = Vec::new();
        let tags = self.arm_keys.get(&key);
        for (index, field) in fields.iter().enumerate() {
            if !tags.is_some_and(|tags| tags.contains(&field.name)) {
                continue;
            }
            let declared_plain = expected.is_some_and(|expected| {
                checker
                    .get_type_of_property_of_type_exported(expected, &field.name)
                    .is_some_and(|declared| variants::tag_literal(checker, declared).is_none())
            });
            if !declared_plain {
                literals.push((index, variants::tag_literal(checker, field.ty)));
            }
        }
        let mut key = key;
        for (index, literal) in literals {
            key[index].literal = literal;
        }
        key
    }
    // Why an object literal takes the layout of the record type it is written for: TypeScript
    // keeps `false` as the type of `done: false` wherever a `boolean` is expected, so the type
    // of the literal alone would give a record of `{ done: boolean }` the layout of an arm.
    fn expected_record(&self, checker: &mut Checker, ty: P<Type>) -> Option<P<Type>> {
        let [literal] = ty.symbol()?.declarations() else {
            return None;
        };
        if literal.kind() != Kind::ObjectLiteralExpression {
            return None;
        }
        let expected = checker.get_contextual_type_exported(*literal, ContextFlags::None)?;
        let expected = self.present(checker, expected);
        if expected.flags() != TypeFlags::Union {
            return (expected.flags() == TypeFlags::Object).then_some(expected);
        }
        self.union_arm(checker, ty, expected, false)
    }
    /// The arm of a discriminated union that the object literal `node` is written for, when the
    /// union is the type expected of it.
    /// Why the arm and not the literal's own type: the literal's properties can be narrower than
    /// the arm's (`value: n` for `value: number | undefined`), and a record of those narrower
    /// fields is no arm, so the union could not hold it.
    /// Why not within the operand of `satisfies`: the operand keeps its own type, so what holds a
    /// literal in it (a local, an array of the literal's type, the result of a method without a
    /// declared return type) has the layout of the literal's type. Why any enclosing `satisfies`
    /// and not the expressions that hand its type down: there are many (conditionals, literals,
    /// functions and methods without a declared return type), and a literal that keeps its type
    /// there is refused as a stand-in where it would have been one. The search ends where a
    /// declaration, an assertion or a call states the type expected below it.
    /// Why only a union of arms: a member that is no arm can have the discriminator's value too
    /// (`A | { v: string; done: true }`), and the literal may be written for that member.
    pub fn literal_arm(&self, checker: &mut Checker, node: P<Node>) -> Option<P<Type>> {
        if node.kind() != Kind::ObjectLiteralExpression
            || std::iter::successors(node.parent(), |node| node.parent())
                .take_while(|ancestor| !states_expected_type(*ancestor))
                .any(|ancestor| ancestor.kind() == Kind::SatisfiesExpression)
        {
            return None;
        }
        let expected = checker.get_contextual_type_exported(node, ContextFlags::None)?;
        let expected = self.present(checker, expected);
        if expected.flags() != TypeFlags::Union
            || !expected
                .types()
                .iter()
                .all(|member| self.arms.contains_key(member))
        {
            return None;
        }
        let ty = crate::check::element_types::type_at(checker, node);
        self.union_arm(checker, ty, expected, true)
    }
    // Why the arm of an expected union is looked up by its own discriminator: another union
    // can have an arm of the same fields that another property discriminates, and the
    // literal names a value for both properties.
    // Why the literal must also be assignable to the arm, `fitting`: arms of two unions can each
    // have the value the literal names for their own discriminator, and only one may have the
    // literal's other properties.
    fn union_arm(
        &self,
        checker: &mut Checker,
        ty: P<Type>,
        expected: P<Type>,
        fitting: bool,
    ) -> Option<P<Type>> {
        let index = self.arm_index(checker, expected);
        let mut named: Vec<P<Type>> = Vec::new();
        for (tag, arms) in &index.tags {
            let Some(value) = tag_value(checker, ty, tag) else {
                continue;
            };
            for &arm in arms.get(&value).map_or(&[][..], Vec::as_slice) {
                if !named.contains(&arm) {
                    named.push(arm);
                }
            }
        }
        if fitting {
            named = match union_arms(checker, ty, expected, &named) {
                UnionArms::Alone(fits) => fits,
                UnionArms::Whole | UnionArms::Nowhere => return None,
            };
        }
        match named[..] {
            [arm] => Some(arm),
            _ => None,
        }
    }
    // Why kept: the checker filters a union's members again at each query, and every literal of
    // an arm is expected to have the whole union.
    fn present(&self, checker: &mut Checker, ty: P<Type>) -> P<Type> {
        *self
            .present_types
            .borrow_mut()
            .entry(ty)
            .or_insert_with(|| checker.get_non_nullable_type(ty))
    }
    // Why kept: a literal of each arm asks for the arm it is written for, so walking the arms
    // again at each would grow with the square of their number.
    fn arm_index(&self, checker: &mut Checker, expected: P<Type>) -> Rc<ArmIndex> {
        if let Some(index) = self.arm_indexes.borrow().get(&expected) {
            return index.clone();
        }
        // Why only the tags every arm of `expected` has: a record that is an arm of another union
        // has that union's tag too, and a literal that happens to match it names no arm here.
        let mut shared: Option<BTreeSet<&String>> = None;
        for arm in expected.types() {
            let tags: BTreeSet<&String> = self.arms.get(arm).into_iter().flatten().collect();
            shared = Some(match shared {
                Some(shared) => shared.intersection(&tags).copied().collect(),
                None => tags,
            });
        }
        let mut index = ArmIndex::default();
        for tag in shared.unwrap_or_default() {
            let values: Vec<_> = expected
                .types()
                .iter()
                .map(|arm| (*arm, tag_value(checker, *arm, tag)))
                .collect();
            // Why a literal that differs between the arms: a tag both arms hold with one literal
            // tells them apart no more than any other field.
            if values.iter().all(|(_, value)| *value == values[0].1) {
                continue;
            }
            let mut arms: HashMap<variants::TagLiteral, Vec<P<Type>>> = HashMap::default();
            for (arm, value) in values {
                if let Some(value) = value {
                    arms.entry(value).or_default().push(arm);
                }
            }
            index.tags.push((tag.clone(), arms));
        }
        let index = Rc::new(index);
        self.arm_indexes
            .borrow_mut()
            .insert(expected, index.clone());
        index
    }
    // Why not the identities of the shapes: two arms that differ only in the literal of their
    // discriminator have two identities, and a union of them stays refused as it was.
    pub fn same_fields(&self, a: ShapeId, b: ShapeId) -> bool {
        let fields = |shape: ShapeId| {
            self.shapes[&shape]
                .fields
                .iter()
                .map(|field| (&field.name, field.ty, field.mutable, field.optional))
                .collect::<Vec<_>>()
        };
        fields(a) == fields(b)
    }
    /// A tuple whose elements differ in type: one field per position, named by the index.
    /// Why not an array: the elements of an array share one type, and a field keeps each position's
    /// own type; a tuple whose elements share a type stays the array of that type. A tuple with
    /// optional positions also holds its length (`length`), since a position holding `undefined`
    /// is present and an omitted one is not, which a field of type `T | undefined` cannot tell.
    fn tuple_fields(&self, checker: &mut Checker, ty: P<Type>) -> Option<Vec<SourceField>> {
        let optional = arrays::is_optional_tuple(ty);
        if !optional && !arrays::is_fixed_tuple(ty) {
            return None;
        }
        let elements = crate::type_arguments(checker, ty);
        if elements.is_empty() {
            return None;
        }
        if optional {
            if arrays::variable_tuple_element(checker, ty).is_some() {
                return None;
            }
        } else if arrays::fixed_tuple_element(checker, ty).is_some() {
            return None;
        }
        let mutable = !ty.target()?.as_tuple_type().is_readonly();
        let rest = arrays::is_rest_tuple(ty);
        let positions = elements.len() - usize::from(rest);
        let flags = ty.target()?.as_tuple_type().element_flags();
        let mut fields: Vec<SourceField> = elements[..positions]
            .iter()
            .enumerate()
            .map(|(index, element)| SourceField {
                name: index.to_string(),
                ty: *element,
                mutable,
                optional: false,
                role: if flags[index] == ElementFlags::Optional {
                    FieldRole::TupleOptional(index)
                } else {
                    FieldRole::Declared
                },
            })
            .collect();
        if rest {
            // Why an array of the rest element and not a field per position: the number of
            // trailing elements is a value, and the array holds them in order.
            let element = elements[positions];
            fields.push(SourceField {
                name: "rest".into(),
                ty: checker.create_array_type(element),
                mutable: false,
                optional: false,
                role: FieldRole::TupleRest,
            });
        }
        if optional {
            fields.push(SourceField {
                name: "length".into(),
                ty: checker.get_number_type(),
                mutable: true,
                optional: false,
                role: FieldRole::TupleLength,
            });
        }
        Some(fields)
    }
    pub(super) fn is_plain_record(&self, checker: &mut Checker, ty: P<Type>, member: bool) -> bool {
        let data_class = ty.symbol().is_some_and(|symbol| {
            let declarations = symbol.declarations();
            !declarations.is_empty() && declarations.iter().all(|node| is_data_class(*node))
        });
        let data_template = ty.symbol().is_some_and(|symbol| {
            let declarations = symbol.declarations();
            !declarations.is_empty() && declarations.iter().all(|node| is_data_template(*node))
        });
        if ty.flags() != TypeFlags::Object
            || ty.object_flags().contains(ObjectFlags::Mapped)
            || (!data_class && !data_template && ty.object_flags().contains(ObjectFlags::Reference))
        {
            return false;
        }
        let Some(symbol) = ty.symbol() else {
            return false;
        };
        let declarations = symbol.declarations();
        if declarations.is_empty()
            || !declarations.iter().all(|node| {
                (data_template || self.data_declaration(*node))
                    && (is_data_class(*node)
                        || matches!(
                            node.kind(),
                            Kind::InterfaceDeclaration
                                | Kind::TypeLiteral
                                | Kind::ObjectLiteralExpression
                        ))
            })
        {
            return false;
        }
        // Why a member with methods stays out: a method belongs to the layout of the one literal
        // that wrote it, and the merged record has no owner to name.
        if member && method_owner(checker, ty).is_some() {
            return false;
        }
        checker.get_index_infos_of_type_exported(ty).is_empty()
            && checker
                .get_signatures_of_type_exported(ty, tsrs_checker::SignatureKind::Call)
                .is_empty()
            && checker
                .get_signatures_of_type_exported(ty, tsrs_checker::SignatureKind::Construct)
                .is_empty()
    }
    fn source_fields(&self, checker: &mut Checker, ty: P<Type>) -> Option<Vec<SourceField>> {
        if self.rest_types.contains(&ty) {
            return self.rest_fields(checker, ty);
        }
        if is_mapped(ty) {
            return self.mapped_fields(checker, ty);
        }
        if let Some(pattern) = self.parameter_patterns.get(&ty).copied().or_else(|| {
            checker
                .pattern_for_type
                .get(&ty)
                .copied()
                .filter(|pattern| self.parameter_sources.contains(pattern))
        })
            // Why a pattern that names only some fields falls through: the type is then the
            // contextual type of the parameter (`pts.map(({ x }) => x)`), which has a layout of its
            // own, while the anonymous type a pattern implies always has every field it names.
            && let Some(fields) = self.parameter_fields(checker, ty, pattern)
        {
            return Some(fields);
        }
        if let Some(fields) = self.tuple_fields(checker, ty) {
            return Some(fields);
        }
        // An intersection of record types has the layout of one record with all their properties,
        // which the checker has already merged; a member that is not a plain record keeps it out.
        let members: Vec<P<Type>> = if ty.flags() == TypeFlags::Intersection {
            ty.types().to_vec()
        } else {
            vec![ty]
        };
        let intersection = ty.flags() == TypeFlags::Intersection;
        for member in &members {
            if !self.is_plain_record(checker, *member, intersection) {
                return None;
            }
        }
        let owner = method_owner(checker, ty);
        if let Some(owner) = owner {
            let mut ordinary = true;
            owner.for_each_child(&mut |property| {
                ordinary &= matches!(
                    property.kind(),
                    Kind::PropertyAssignment
                        | Kind::ShorthandPropertyAssignment
                        | Kind::MethodDeclaration
                        | Kind::GetAccessor
                        | Kind::SetAccessor
                );
                false
            });
            if !ordinary {
                return None;
            }
        }
        let mut fields = Vec::new();
        for symbol in checker.get_properties_of_type_exported(ty) {
            let declarations = symbol.declarations();
            if let [method] = declarations
                && method.kind() == Kind::MethodDeclaration
                && method.parent() == owner
                && self.record_nodes.contains(method)
                && method
                    .name()
                    .is_some_and(|name| name.kind() == Kind::Identifier)
                && method.modifier_flags().is_empty()
                && !super::value_methods::is_value_method(checker, *method)
            {
                continue;
            }
            if declarations.len() == 2
                && declarations.iter().all(|method| {
                    matches!(method.kind(), Kind::GetAccessor | Kind::SetAccessor)
                        && method.parent() == owner
                        && self.record_nodes.contains(method)
                        && method
                            .name()
                            .is_some_and(|name| name.kind() == Kind::Identifier)
                        && method.modifier_flags().is_empty()
                })
                && declarations
                    .iter()
                    .any(|method| method.kind() == Kind::GetAccessor)
                && declarations
                    .iter()
                    .any(|method| method.kind() == Kind::SetAccessor)
            {
                continue;
            }
            // Why skipped: the checker gives each arm of a union of object literals an optional
            // `undefined` member for a property only another arm writes, which no literal wrote.
            if self.literal_arms.contains(&ty) && symbol.flags().intersects(SymbolFlags::Optional) {
                continue;
            }
            // A destructuring default can contextually mark an explicitly
            // initialized object-literal property optional. Its own source
            // assignment still proves the slot exists; optional signatures do not.
            if symbol.flags().intersects(SymbolFlags::Optional)
                && !declarations.iter().all(|node| {
                    matches!(
                        node.kind(),
                        Kind::PropertyAssignment
                            | Kind::ShorthandPropertyAssignment
                            | Kind::PropertySignature
                            | Kind::MethodSignature
                    )
                })
            {
                return None;
            }
            if declarations.is_empty()
                || !declarations.iter().all(|node| {
                    let value_method = super::value_methods::is_value_method(checker, *node);
                    (self.data_declaration(*node) || node.parent().is_some_and(is_data_template))
                        && ((node.kind() == Kind::PropertyDeclaration
                            && node.parent().is_some_and(is_data_class))
                            || value_method
                            || matches!(
                                node.kind(),
                                Kind::PropertySignature
                                    | Kind::MethodSignature
                                    | Kind::PropertyAssignment
                                    | Kind::ShorthandPropertyAssignment
                            ))
                })
            {
                return None;
            }
            let name = symbol.name();
            if name == "__proto__" {
                return None;
            }
            let optional = symbol.flags().intersects(SymbolFlags::Optional)
                && declarations.iter().all(|node| {
                    matches!(node.kind(), Kind::PropertySignature | Kind::MethodSignature)
                });
            // Why not an `undefined` slot: a property the literal omits is looked up on
            // `Object.prototype`, so `toString` reads as a function in Node, not `undefined`.
            if optional && OBJECT_PROTOTYPE_MEMBERS.contains(&name) {
                return None;
            }
            let field_type = super::element_types::symbol_type(checker, *symbol);
            let field_type = super::types::without_polymorphic_this(checker, field_type);
            // A property typed `void` holds `undefined` (`IteratorResult<T, void>`).
            let field_type = if field_type.flags() == TypeFlags::Void {
                checker.get_undefined_type()
            } else {
                field_type
            };
            let readonly_declaration =
                |node: &P<Node>| node.modifier_flags().contains(ModifierFlags::Readonly);
            // Why `all` for an intersection: a property redeclared by several members is writable
            // when any one declaration is, so one `readonly` must not freeze the merged field.
            let mutable = !symbol
                .check_flags()
                .contains(tsrs_ast::CheckFlags::Readonly)
                && if ty.flags() == TypeFlags::Intersection {
                    !declarations.iter().all(readonly_declaration)
                } else {
                    !declarations.iter().any(readonly_declaration)
                };
            fields.push(SourceField {
                name: name.into(),
                ty: field_type,
                mutable,
                optional,
                role: FieldRole::Declared,
            });
        }
        fields.sort_by(|a, b| a.name.cmp(&b.name));
        Some(fields)
    }
    pub(super) fn reference_shape(&self, ty: P<Type>) -> Option<ShapeId> {
        self.known_types.get(&ty).copied().or_else(|| {
            self.classes
                .iter()
                .find_map(|(expected, shape)| (*expected == ty).then_some(*shape))
        })
    }
    /// The element kind identifies the payload. Only a Map value has a separate
    /// storage proof for the flags of a nullable record array.
    fn map_array_value(
        &self,
        map_value: bool,
        checker: &mut Checker,
        ty: P<Type>,
        resolve: &impl Fn(P<Type>) -> Option<ShapeId>,
    ) -> Option<crate::hir::MapValueKind> {
        let (element, kind, depth) = super::types::array_leaf_layout(
            checker,
            ty,
            self.array_targets,
            self.udon_int,
            super::types::Layouts::Collecting(resolve),
            self,
        )
        .ok()?;
        let kind = match kind {
            ArrayElementKind::Scalar(_)
            | ArrayElementKind::TypedArray(_)
            | ArrayElementKind::List(_)
            | ArrayElementKind::NullableList(_)
            | ArrayElementKind::Array(_) => kind,
            ArrayElementKind::Mixed(_)
            | ArrayElementKind::Object(_)
            | ArrayElementKind::View(_)
            | ArrayElementKind::NullableObject(_)
            | ArrayElementKind::NullableUndefinedObject(_)
            | ArrayElementKind::NullableView(_) => {
                if nullability::may_be_undefined(element)
                    && !(map_value && depth == 0 && kind.has_record_slot_state_tags())
                {
                    return None;
                }
                kind
            }
            ArrayElementKind::NullOnly
            | ArrayElementKind::UndefinedObject(_)
            | ArrayElementKind::UndefinedList(_)
            | ArrayElementKind::NullableUndefinedList(_)
            | ArrayElementKind::NullableMixed(_)
            | ArrayElementKind::Int32Number
            | ArrayElementKind::Int64BigInt
            | ArrayElementKind::NullHoles(_)
            | ArrayElementKind::SparseNullableScalar(_)
            | ArrayElementKind::NullableScalar(_)
            | ArrayElementKind::External(_)
            | ArrayElementKind::NullableExternal(_)
            | ArrayElementKind::Vector(_)
            | ArrayElementKind::Promise => return None,
        };
        Some(crate::hir::MapValueKind::Array(kind.nested(depth)?))
    }
    fn map_reference_kind(
        &self,
        map_value: bool,
        checker: &mut Checker,
        ty: P<Type>,
        resolve: &impl Fn(P<Type>) -> Option<ShapeId>,
    ) -> Option<crate::hir::MapValueKind> {
        self.view_types
            .get(&ty)
            .copied()
            .map(crate::hir::MapValueKind::View)
            // Why only these two: they are the branded integers whose DataToken getter the
            // unpacking names; the other branded numbers are not verified through a Map.
            .or_else(|| {
                self.branded_scalar(ty)
                    // A function value of a tagged signature is the only branded number of an
                    // object type: its tag is held as a plain number is.
                    .filter(|kind| {
                        *kind == ScalarKind::UdonLong
                            || (*kind == ScalarKind::Number && ty.flags() == TypeFlags::Object)
                    })
                    .or_else(|| {
                        super::types::is_udon_int(ty, self.udon_int).then_some(ScalarKind::UdonInt)
                    })
                    .map(crate::hir::MapValueKind::Scalar)
            })
            .or_else(|| resolve(ty).map(crate::hir::MapValueKind::Object))
            .or_else(|| {
                self.is_regexp_match_array(ty)
                    .then_some(crate::hir::MapValueKind::Array(ArrayElementKind::Scalar(
                        ScalarKind::String,
                    )))
            })
            .or_else(|| self.map_array_value(map_value, checker, ty, resolve))
            .or_else(|| match self.typed_array_targets.value_type(ty) {
                Some(ValueType {
                    payload: Some(PayloadKind::TypedArray(kind)),
                    null: false,
                    undefined: false,
                }) => Some(crate::hir::MapValueKind::TypedArray(kind)),
                _ => None,
            })
            .or_else(|| {
                (self.builtin_type(checker, ty)
                    == Some(ValueType::builtin(crate::hir::BuiltinKind::Promise)))
                .then_some(crate::hir::MapValueKind::Promise)
            })
    }
    /// Whether `target` is one of the library collection interfaces this program represents as a
    /// table: `Map`, `ReadonlyMap`, `Set`, `ReadonlySet` or `WeakMap`.
    fn collection_target(&self, target: Option<P<Type>>) -> Option<usize> {
        let target = target?;
        [
            self.map_target,
            self.readonly_map_target,
            self.set_target,
            self.readonly_set_target,
            self.weak_map_target,
        ]
        .iter()
        .position(|known| *known == Some(target))
    }
    /// The type arguments of a `Map`, `Set` or `WeakMap`, whether or not they have a table kind.
    pub fn collection_arguments(&self, checker: &mut Checker, ty: P<Type>) -> Option<Vec<P<Type>>> {
        (ty.flags() == TypeFlags::Object
            && ty.object_flags().intersects(ObjectFlags::Reference)
            && self.collection_target(ty.target()).is_some())
        .then(|| crate::type_arguments(checker, ty).to_vec())
    }
    pub fn set_type(&self, checker: &mut Checker, ty: P<Type>) -> Option<crate::hir::MapType> {
        maps::set_type(
            checker,
            ty,
            [self.set_target, self.readonly_set_target],
            |checker, key| {
                self.map_reference_kind(false, checker, key, &|ty| self.reference_shape(ty))
            },
        )
    }
    pub fn map_type(&self, checker: &mut Checker, ty: P<Type>) -> Option<crate::hir::MapType> {
        self.map_type_in(checker, ty, super::types::Layouts::Laid(&[]))
    }
    /// The table kind of `ty`, whose references are laid out as `layouts` knows them.
    pub(super) fn map_type_in(
        &self,
        checker: &mut Checker,
        ty: P<Type>,
        layouts: super::types::Layouts<'_>,
    ) -> Option<crate::hir::MapType> {
        let resolve = |ty| layouts.interned(self, ty);
        let reference =
            |checker: &mut Checker, item| self.map_reference_kind(false, checker, item, &resolve);
        maps::map_type(
            checker,
            ty,
            [self.map_target, self.readonly_map_target],
            reference,
            |checker, item| self.map_reference_kind(true, checker, item, &resolve),
        )
        .or_else(|| {
            maps::set_type(
                checker,
                ty,
                [self.set_target, self.readonly_set_target],
                reference,
            )
        })
        .or_else(|| {
            maps::map_type(
                checker,
                ty,
                [self.weak_map_target, None],
                reference,
                reference,
            )
            .filter(weak_keys_are_objects)
        })
        .or_else(|| maps::table_type(checker, ty, reference))
    }
    pub fn table_type(&self, checker: &mut Checker, ty: P<Type>) -> Option<crate::hir::MapType> {
        maps::table_type(checker, ty, |checker, item| {
            self.map_reference_kind(false, checker, item, &|ty| self.reference_shape(ty))
        })
    }
    /// The checked carrier a source field and its physical layout must agree on.
    fn field_view_type(&self, ty: P<Type>, present: impl FnOnce() -> P<Type>) -> Option<ValueType> {
        // Do not ask the checker for a projection when no view can carry the value.
        if self.view_types.is_empty() {
            return None;
        }
        let view = self
            .view_types
            .get(&present())
            .copied()
            .or_else(|| self.nullable_union_view(ty))?;
        Some(Self::nullable_view(view, ty))
    }

    /// `T[]` or `(T | null)[]` of one external class that the Inspector can fill; an element read
    /// is `T | null` either way, so both have one carrier. Only a serialized field may carry it; every other storage keeps the scalar-array diagnostic.
    pub fn external_array(&self, checker: &mut Checker, ty: P<Type>) -> Option<ValueType> {
        if let Some(element) = self.native_array_targets.element_of(checker, ty) {
            if element.flags() == TypeFlags::String {
                return Some(ValueType::external_array(
                    crate::hir::InspectorElement::String,
                    crate::hir::ExternalArrayReads::Native,
                ));
            }
            return self.inspector_element(
                checker,
                element,
                crate::hir::ExternalArrayReads::Native,
            );
        }
        let (leaf, 0) = super::arrays::element_leaf(checker, ty, self.array_targets).ok()? else {
            return None;
        };
        self.inspector_element(checker, leaf, crate::hir::ExternalArrayReads::JsArray)
    }
    pub fn native_list_value(&self, checker: &mut Checker, ty: P<Type>) -> Option<ValueType> {
        self.native_array_targets.value_type(checker, ty)
    }

    pub fn native_list_kind(
        &self,
        checker: &mut Checker,
        ty: P<Type>,
    ) -> Option<crate::hir::NativeArrayKind> {
        self.native_array_targets.list_kind(checker, ty)
    }
    pub fn is_native_list(&self, ty: P<Type>) -> bool {
        self.native_array_targets.is_list(ty)
    }

    pub fn native_array_element(&self, checker: &mut Checker, ty: P<Type>) -> Option<P<Type>> {
        self.native_array_targets.element_of(checker, ty)
    }
    fn inspector_element(
        &self,
        checker: &mut Checker,
        mut element: P<Type>,
        reads: crate::hir::ExternalArrayReads,
    ) -> Option<ValueType> {
        // Why not `undefined` too: the host array answers only an object or `null`.
        if element.flags() == TypeFlags::Union && !nullability::may_be_undefined(element) {
            element = checker.get_non_nullable_type(element);
        }
        let NativeKind::External(class) =
            super::types::native_kind(checker, element, &self.native_types)?
        else {
            return None;
        };
        (class.0.unity_object && !class.0.struct_storage.is_some() && !class.0.component_array)
            .then(|| ValueType::external_array(crate::hir::InspectorElement::Class(class), reads))
    }
    /// Whether the field carries the authenticated @SerializeField decorator, including through an
    /// aliased import. A bare @UdonSynced field is an ordinary JavaScript value.
    pub fn serialize_field_decorated(&self, checker: &mut Checker, declaration: P<Node>) -> bool {
        if self.inspector_serialize_field.is_empty() {
            return false;
        }
        declaration.decorators().iter().any(|decorator| {
            let Some(name) = decorator
                .expression()
                .filter(|e| e.kind() == Kind::Identifier)
            else {
                return false;
            };
            let Some(mut symbol) = checker.get_symbol_at_location_exported(name) else {
                return false;
            };
            if symbol.flags().contains(SymbolFlags::Alias) {
                symbol = checker.get_aliased_symbol(symbol);
            }
            matches!(symbol.declarations(), [only] if self.inspector_serialize_field.contains(only))
        })
    }
    /// An authenticated @SerializeField string[]. A field decorated only with
    /// @UdonSynced is an ordinary JavaScript array despite having a decorator.
    pub fn inspector_string_field(&self, checker: &mut Checker, declaration: P<Node>) -> bool {
        if declaration.kind() != Kind::PropertyDeclaration
            || declaration.decorators().is_empty()
            || declaration.modifier_flags().contains(ModifierFlags::Static)
        {
            return false;
        }
        if !self.serialize_field_decorated(checker, declaration) {
            return false;
        }
        let Some(symbol) = declaration
            .name()
            .and_then(|name| checker.get_symbol_at_location_exported(name))
        else {
            return false;
        };
        if symbol.declarations() != [declaration] {
            return false;
        }
        let ty = super::element_types::symbol_type(checker, symbol);
        matches!(
            super::arrays::element_leaf(checker, ty, self.array_targets),
            Ok((leaf, 0)) if leaf.flags() == TypeFlags::String
        )
    }
    /// The declaration behind `this.field` or `object.field`, when it is such a string field.
    pub fn inspector_string_receiver(&self, checker: &mut Checker, receiver: P<Node>) -> bool {
        if receiver.kind() != Kind::PropertyAccessExpression {
            return false;
        }
        let Some(symbol) = super::called_body::local_value_symbol(checker, receiver) else {
            return false;
        };
        let [declaration] = symbol.declarations() else {
            return false;
        };
        self.inspector_string_field(checker, *declaration)
    }
    pub(super) fn typed_array_leaf(&self, ty: P<Type>) -> Option<ArrayElementKind> {
        match self.typed_array_targets.value_type(ty) {
            Some(ValueType {
                payload: Some(PayloadKind::TypedArray(kind)),
                null: false,
                undefined: false,
            }) => Some(ArrayElementKind::TypedArray(kind)),
            _ => None,
        }
    }
    /// The carrier of the parameter declaration `declaration`, when the `ArrayLike` proof
    /// gave it a typed array class. The declaration, not the type: every parameter written
    /// `ArrayLike<number>` has that one type.
    pub fn array_like_declaration(&self, declaration: P<Node>) -> Option<ValueType> {
        self.array_like_view
            .declaration_kind(declaration)
            .map(ValueType::typed_array)
    }
    /// The carrier of the value `expression` reads, when the `ArrayLike` view proves it
    /// (`check::array_like::View::expression_kind`). The answer a consumer that holds a use,
    /// rather than a type, asks in place of the type's own carrier.
    pub fn array_like_expression(
        &self,
        checker: &mut Checker,
        expression: P<Node>,
    ) -> Option<ValueType> {
        self.array_like_view
            .expression_kind(checker, expression)
            .map(ValueType::typed_array)
    }
    /// The carrier of the array `expression` reads, when it is a literal (or a binding of
    /// one) whose elements the `ArrayLike` view proves to be one typed array class.
    pub fn array_like_array_literal(
        &self,
        checker: &mut Checker,
        expression: P<Node>,
    ) -> Option<ValueType> {
        self.array_like_view
            .array_literal_kind(checker, expression)
            .map(|kind| ValueType::array(ArrayElementKind::TypedArray(kind)))
    }
    /// Whether `ty` is one of the authenticated default-library match-array interfaces.
    pub fn is_regexp_match_array(&self, ty: P<Type>) -> bool {
        ty.symbol().is_some_and(|symbol| {
            !symbol.declarations().is_empty()
                && symbol
                    .declarations()
                    .iter()
                    .all(|declaration| self.regexp_match_arrays.contains(declaration))
        })
    }

    /// Whether `ty` is the authenticated default-library `RegExpStringIterator` type.
    pub fn is_regexp_string_iterator(&self, ty: P<Type>) -> bool {
        ty.symbol().is_some_and(|symbol| {
            !symbol.declarations().is_empty()
                && symbol
                    .declarations()
                    .iter()
                    .all(|declaration| self.regexp_string_iterators.contains(declaration))
        })
    }

    /// Whether `ty` is the authenticated default-library global `RegExp` type.
    pub fn is_regexp_value(&self, ty: P<Type>) -> bool {
        ty.symbol().is_some_and(|symbol| {
            !symbol.declarations().is_empty()
                && symbol
                    .declarations()
                    .iter()
                    .all(|declaration| self.regexp_declarations.contains(declaration))
        })
    }

    /// The helper-class shape of the authenticated default-library `RegExp` type `ty`, when the
    /// typed value lowering has that class.
    pub fn regexp_value_shape_of(&self, ty: P<Type>) -> Option<ShapeId> {
        self.regexp_value_shape.filter(|_| self.is_regexp_value(ty))
    }

    pub fn builtin_type(&self, checker: &mut Checker, ty: P<Type>) -> Option<ValueType> {
        if let Some(shape) = self.regexp_value_shape_of(ty) {
            return Some(ValueType::object(shape));
        }
        if self.is_regexp_match_array(ty) {
            return Some(ValueType::array(ArrayElementKind::Scalar(
                ScalarKind::String,
            )));
        }
        // By its symbol too: each instance of a generic match array has its own `groups` type.
        if self
            .regexp_groups_types
            .iter()
            .any(|&groups| groups == ty || ty.symbol().is_some() && groups.symbol() == ty.symbol())
        {
            return Some(ValueType::array(ArrayElementKind::Scalar(
                ScalarKind::String,
            )));
        }
        if self.is_regexp_string_iterator(ty) {
            return Some(ValueType::array(
                ArrayElementKind::Scalar(ScalarKind::String)
                    .nested(1)
                    .expect("one array nesting level is representable"),
            ));
        }
        self.builtin_targets
            .value_type(ty)
            .or_else(|| self.typed_array_targets.value_type(ty))
            .or_else(|| self.native_array_targets.value_type(checker, ty))
            .or_else(|| {
                super::types::native_kind(checker, ty, &self.native_types).map(ValueType::native)
            })
            .or_else(|| super::types::nullable_external(checker, ty, &self.native_types))
    }
    pub fn branded_scalar(&self, ty: P<Type>) -> Option<ScalarKind> {
        self.brands
            .iter()
            .find_map(|(expected, kind)| is_udon_int(ty, *expected).then_some(*kind))
    }
    /// The brand of an array element that is one branded scalar or that scalar with `undefined`
    /// (`UdonLong | undefined`): the element then lives in the array with its presence array.
    /// Why not `null`: a presence array tells present from absent and cannot tell `null` from
    /// `undefined`.
    pub fn optional_branded_scalar(&self, ty: P<Type>) -> Option<ScalarKind> {
        if let Some(kind) = self.branded_scalar(ty) {
            return Some(kind);
        }
        if ty.flags() != TypeFlags::Union {
            return None;
        }
        let mut kind = None;
        for member in ty.types().iter() {
            if nullability::is_undefined(*member) {
                continue;
            }
            let found = self.branded_scalar(*member)?;
            if kind.replace(found).is_some_and(|before| before != found) {
                return None;
            }
        }
        // Why not `Single`: its array has no presence array, so `(UdonFloat | undefined)[]` has
        // to keep failing closed; `null` beside it is the boxed `NullableScalar` element.
        kind.filter(|kind| *kind != ScalarKind::Single)
    }
    /// A branded scalar that may be `null`, `undefined` or both, as the element of an array:
    /// `(UdonLong | null)[]` keeps the `null` as a null element, and one that also allows
    /// `undefined` marks it with the presence flag, as the elements of other kinds do.
    fn nullable_branded_scalar(&self, ty: P<Type>) -> Option<(ScalarKind, bool, bool)> {
        if ty.flags() != TypeFlags::Union {
            return None;
        }
        let (mut kind, mut null, mut undefined) = (None, false, false);
        for member in ty.types().iter() {
            if nullability::is_null(*member) {
                null = true;
            } else if nullability::is_undefined(*member) {
                undefined = true;
            } else {
                let found = self.branded_scalar(*member)?;
                if kind.replace(found).is_some_and(|before| before != found) {
                    return None;
                }
            }
        }
        kind.filter(|kind| {
            matches!(
                kind,
                ScalarKind::UdonByte
                    | ScalarKind::UdonLong
                    | ScalarKind::UdonUInt
                    | ScalarKind::UdonULong
                    | ScalarKind::Single
            )
        })
        .filter(|_| null)
        .map(|kind| (kind, null, undefined))
    }
    /// The element kind of an array element that is a branded scalar, or a scalar with `null`
    /// beside it; `None` leaves a plain scalar and every other type to the caller.
    pub(super) fn scalar_element(
        &self,
        ty: P<Type>,
        udon_int: Option<P<Type>>,
    ) -> Option<ArrayElementKind> {
        if let Some(kind) = self.optional_branded_scalar(ty) {
            return Some(ArrayElementKind::Scalar(kind));
        }
        let (kind, null, undefined) = self
            .nullable_branded_scalar(ty)
            .or_else(|| super::types::holed_scalar(ty, udon_int))?;
        // An `undefined` with no `null` beside it is left to `array_scalar_kind`.
        null.then_some(if undefined {
            ArrayElementKind::NullableScalar(kind)
        } else {
            ArrayElementKind::NullHoles(kind)
        })
    }
    /// The shape interned for the tuple type of a Map entry, which `collect` met in the type of an
    /// array literal or `Array.from` call that holds the entries.
    /// For an array of Map entries: `Some(Some(shape))` when the entry is a tuple record,
    /// `Some(None)` when it is a pair of one type, which is an array of two, `None` otherwise.
    /// The record laid out for a tuple whose elements differ in type.
    pub fn tuple_shape(&self, ty: P<Type>) -> Option<ShapeId> {
        self.known_types.get(&ty).copied()
    }
    /// How an array holds the `[index, element]` pair of an array's `entries()`: the record of its
    /// tuple, or, for an array of numbers, an array of two.
    pub fn pair_element(
        &self,
        checker: &mut Checker,
        pair: P<Type>,
    ) -> Option<crate::hir::ArrayElementKind> {
        if let Some(shape) = self.known_types.get(&pair) {
            return Some(crate::hir::ArrayElementKind::Object(*shape));
        }
        let same = arrays::fixed_pair_element(checker, pair).is_some();
        same.then(|| crate::hir::ArrayElementKind::Scalar(ScalarKind::Number).nested(1))
            .flatten()
    }
    /// A constructor extracts both positions. A structural object or a variable length
    /// tuple cannot establish either the layout or the presence of those positions.
    pub fn entry_element(
        &self,
        checker: &mut Checker,
        array: P<Type>,
        kind: crate::hir::MapType,
    ) -> Option<ArrayElementKind> {
        self.array_targets.reference_readonly(array)?;
        let entry = *crate::type_arguments(checker, array).first()?;
        if !arrays::is_fixed_tuple(entry) || entry.target()?.as_tuple_type().fixed_length() != 2 {
            return None;
        }
        match self.entry_shape(checker, array)? {
            Some(shape) => Some(ArrayElementKind::Object(shape)),
            None if kind.key_type() == kind.value_type() => kind
                .array_element(crate::hir::MapProjection::Keys)?
                .nested(1),
            None => None,
        }
    }
    pub fn entry_shape(&self, checker: &mut Checker, array: P<Type>) -> Option<Option<ShapeId>> {
        if !arrays::is_canonical(array, self.array_targets) {
            return None;
        }
        let entry = *crate::type_arguments(checker, array).first()?;
        if let Some(shape) = self.known_types.get(&entry) {
            return Some(Some(*shape));
        }
        arrays::fixed_pair_element(checker, entry).map(|_| None)
    }
    /// A structural record already registered at this exact array element layout.
    pub(super) fn matches_plain_record(
        &self,
        checker: &mut Checker,
        item: P<Type>,
        udon_int: Option<P<Type>>,
        shape: ShapeId,
    ) -> bool {
        self.class_type(shape).is_none()
            && self.is_plain_record(checker, item, true)
            && self.shape(checker, item, udon_int) == Some(shape)
    }

    pub(super) fn shape_of_literal_owner_offset(&self, offset: u32) -> Option<ShapeId> {
        self.keys
            .iter()
            .find(|(owner, _, _)| *owner == Some(offset))
            .map(|(_, _, shape)| *shape)
    }

    /// Layout of a source object literal, including when an explicit variable
    /// annotation is the checker's type of the literal.
    pub(super) fn shape_at_object_literal(
        &self,
        checker: &mut Checker,
        literal: P<Node>,
        udon_int: Option<P<Type>>,
    ) -> Option<ShapeId> {
        if literal.kind() != Kind::ObjectLiteralExpression {
            return None;
        }
        let ty = crate::check::element_types::type_at(checker, literal);
        if let Some(shape) = self.shape(checker, ty, udon_int) {
            return Some(shape);
        }
        let fields = self.source_fields(checker, ty)?;
        let array_view = |_| None;
        let base = self.base_key(
            checker,
            ty,
            &fields,
            udon_int,
            &|ty| self.reference_shape(ty),
            &array_view,
        )?;
        let key = self.with_literals(checker, ty, &fields, base);
        let owner = method_owner_offset(checker, ty).or_else(|| literal.global_pos());
        self.keys
            .find(owner, &key)
            .or_else(|| self.keys.find(None, &key))
    }

    pub fn shape(
        &self,
        checker: &mut Checker,
        ty: P<Type>,
        udon_int: Option<P<Type>>,
    ) -> Option<ShapeId> {
        if self.view_types.contains_key(&ty) {
            return None;
        }
        if let Some(shape) = self.known_types.get(&ty) {
            return Some(*shape);
        }
        if let Some(shape) = self.merged_literal_union(ty) {
            return Some(shape);
        }
        if let Some(memo) = self.shape_memo.borrow_mut().as_mut() {
            // Why the views are asked: a view given to a type after the layouts are fixed can
            // change which layout a record that holds that type resolves to.
            if memo.views != self.view_types.generation() {
                memo.views = self.view_types.generation();
                memo.answers.clear();
            }
            if let Some(known) = memo.answers.get(&ty) {
                return *known;
            }
        }
        let found = self.resolve_shape(checker, ty, udon_int);
        if let Some(memo) = self.shape_memo.borrow_mut().as_mut() {
            memo.answers.insert(ty, found);
        }
        found
    }
    fn resolve_shape(
        &self,
        checker: &mut Checker,
        ty: P<Type>,
        udon_int: Option<P<Type>>,
    ) -> Option<ShapeId> {
        // A contextual receiver can be the union of separately authored
        // checker-identical data signatures (for example the element of a
        // fixed tuple). The checked source identity and every constituent's
        // actual registered layout must agree. Do not merge layouts or views.
        if ty.flags() == TypeFlags::Union && self.view_type(ty).is_none() {
            let [first, rest @ ..] = ty.types() else {
                return None;
            };
            if !rest.is_empty()
                && rest
                    .iter()
                    .all(|other| same_unowned_primitive_record(checker, *first, *other))
                && let Some(shape) = self.shape(checker, *first, udon_int)
                && rest
                    .iter()
                    .all(|other| self.shape(checker, *other, udon_int) == Some(shape))
            {
                return Some(shape);
            }
        }
        // Later checker queries can create fresh identities after collection.
        // Resolve only already-interned layouts; this cannot admit a new shape
        // or turn an unresolved recursive layout into an accepted contract.
        // Why the answers already given are not walked again, and every layout found on the way
        // is kept: a layout depends only on what the record holds, so asking about each of n
        // nested records must not resolve all those beneath it each time.
        let known = |ty| {
            let memo = self.shape_memo.borrow();
            memo.as_ref()
                .and_then(|memo| memo.answers.get(&ty).copied().flatten())
        };
        let candidates = self.source_graph(checker, vec![ty], &|ty| known(ty).is_some());
        let mut resolved = HashMap::default();
        loop {
            let before = resolved.len();
            // Why from the last: the graph lists a record before those it holds, and each needs
            // theirs first.
            for (candidate, fields) in candidates.iter().rev() {
                if resolved.contains_key(candidate) {
                    continue;
                }
                let Some(base) = self.base_key(
                    checker,
                    *candidate,
                    fields,
                    udon_int,
                    &|ty| {
                        resolved
                            .get(&ty)
                            .copied()
                            .or_else(|| known(ty))
                            .or_else(|| self.reference_shape(ty))
                    },
                    &|_| None,
                ) else {
                    continue;
                };
                let key = self.with_literals(checker, *candidate, fields, base);
                let owner = method_owner_offset(checker, *candidate);
                if let Some(shape) = self.keys.find(owner, &key) {
                    resolved.insert(*candidate, shape);
                } else if let Some(shape) = self.arm_layout_of(checker, *candidate, &key) {
                    resolved.insert(*candidate, shape);
                }
            }
            if resolved.len() == before || resolved.contains_key(&ty) {
                let found = resolved.get(&ty).copied();
                if let Some(memo) = self.shape_memo.borrow_mut().as_mut() {
                    memo.answers
                        .extend(resolved.into_iter().map(|(ty, shape)| (ty, Some(shape))));
                }
                return found;
            }
        }
    }
}

/// Whether `node` states the type expected of the expressions below it, whatever is expected of
/// `node` itself: a function or a declaration with a declared type, an assertion to a type, an
/// assignment, whose right side is expected to have the type of its target, and a call, whose
/// arguments are expected to have the types of its parameters.
fn states_expected_type(node: P<Node>) -> bool {
    match node.kind() {
        Kind::AsExpression | Kind::TypeAssertionExpression => !tsrs_ast::is_const_assertion(node),
        Kind::CallExpression | Kind::NewExpression => true,
        Kind::BinaryExpression => {
            node.as_binary_expression().operator_token().kind() == Kind::EqualsToken
        }
        _ => {
            (tsrs_ast::is_function_like(node)
                || matches!(
                    node.kind(),
                    Kind::VariableDeclaration | Kind::PropertyDeclaration | Kind::Parameter
                ))
                && node.type_node().is_some()
        }
    }
}

/// An explicitly declared unowned structural record of ordinary primitive
/// data. Its declaration does not select a class, accessor, method, view or
/// nested owner-specific storage. This is the source side of the proof that
/// distinct checker handles can denote the same array element type; the
/// array kind still has to authenticate their actual canonical layouts.
pub fn is_unowned_primitive_record(checker: &mut Checker, ty: P<Type>) -> bool {
    data_signature(checker, ty, |checker, symbol| {
        crate::unsafe_assertions::ordinary_primitive_target(super::element_types::symbol_type(
            checker, symbol,
        ))
    })
}

fn data_signature(
    checker: &mut Checker,
    ty: P<Type>,
    mut accepts: impl FnMut(&mut Checker, P<tsrs_ast::Symbol>) -> bool,
) -> bool {
    if ty.flags() != TypeFlags::Object
        || ty
            .object_flags()
            .intersects(ObjectFlags::Reference | ObjectFlags::Mapped)
        || !ty.symbol().is_some_and(|symbol| {
            let declarations = symbol.declarations();
            !declarations.is_empty()
                && declarations
                    .iter()
                    .all(|node| node.kind() == Kind::TypeLiteral)
        })
        || !checker.get_index_infos_of_type_exported(ty).is_empty()
        || !checker
            .get_signatures_of_type_exported(ty, tsrs_checker::SignatureKind::Call)
            .is_empty()
        || !checker
            .get_signatures_of_type_exported(ty, tsrs_checker::SignatureKind::Construct)
            .is_empty()
    {
        return false;
    }
    let properties = checker.get_properties_of_type_exported(ty);
    !properties.is_empty()
        && properties.iter().all(|symbol| {
            let declarations = symbol.declarations();
            !declarations.is_empty()
                && declarations
                    .iter()
                    .all(|node| node.kind() == Kind::PropertySignature)
                && accepts(checker, *symbol)
        })
}

/// A projected record still uses its original fields. A readonly array member
/// may expose a mutable array only with exactly the same element carrier.
pub(super) fn projects_record(
    checker: &mut Checker,
    concrete: P<Type>,
    declared: P<Type>,
    arrays: arrays::Targets,
) -> bool {
    concrete != declared
        && data_signature(checker, concrete, |_, _| true)
        && checker.is_type_assignable_to_exported(concrete, declared)
        && data_signature(checker, declared, |checker, property| {
            let Some(actual) = checker.get_property_of_type_exported(concrete, property.name())
            else {
                return false;
            };
            if !checker.is_readonly_symbol_exported(property)
                || property.flags().contains(SymbolFlags::Optional)
                || actual.flags().contains(SymbolFlags::Optional)
            {
                return false;
            }
            let own = checker.get_type_of_symbol_exported(actual);
            let held = checker.get_type_of_symbol_exported(property);
            own == held
                || (arrays.is_readonly(held)
                    && arrays.reference_readonly(own) == Some(false)
                    && arrays::array_item_type(checker, own)
                        .is_some_and(|item| Some(item) == arrays::array_item_type(checker, held)))
        })
}

/// A data signature may use the original class carrier only when every member
/// denotes a real instance field with the very same checked storage contract.
/// Structural assignability alone admits accessors and covariant field types.
pub(super) fn projects_class(
    checker: &mut Checker,
    concrete: P<Type>,
    declared: P<Type>,
    project: &HashSet<P<Node>>,
) -> bool {
    let Some(class) = class_node(concrete) else {
        return false;
    };
    if !project.contains(&class)
        || !class.type_parameters().is_empty()
        || !checker.is_type_assignable_to_exported(concrete, declared)
    {
        return false;
    }
    let (members, parameters) = declared_fields(class);
    data_signature(checker, declared, |checker, property| {
        let Some(actual) = checker.get_property_of_type_exported(concrete, property.name()) else {
            return false;
        };
        let [field] = actual.declarations() else {
            return false;
        };
        (members.contains(field) || parameters.contains(field))
            && !property.flags().contains(SymbolFlags::Optional)
            && !actual.flags().contains(SymbolFlags::Optional)
            && checker.get_type_of_symbol_exported(actual)
                == checker.get_type_of_symbol_exported(property)
    })
}

/// Checker-identical explicit data signatures with no independent owner.
pub fn same_unowned_primitive_record(
    checker: &mut Checker,
    first: P<Type>,
    other: P<Type>,
) -> bool {
    is_unowned_primitive_record(checker, first)
        && is_unowned_primitive_record(checker, other)
        && checker.is_type_identical_to(first, other)
}

// Method implementations are part of a literal's semantic shape. Data-only
// structural interning must not merge two objects with different method bodies.
fn method_owner_offset(checker: &mut Checker, ty: P<Type>) -> Option<u32> {
    method_owner(checker, ty).and_then(|owner| owner.global_pos())
}

pub(super) fn object_literal(ty: P<Type>) -> Option<P<Node>> {
    let [owner] = ty.symbol()?.declarations() else {
        return None;
    };
    (owner.kind() == Kind::ObjectLiteralExpression).then_some(*owner)
}

/// Actual callable member kind of a source-owned record literal.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum CallableKind {
    Method,
    Get,
    Set,
}

pub(super) fn callable_kind(member: P<Node>) -> Option<CallableKind> {
    Some(match member.kind() {
        Kind::MethodDeclaration => CallableKind::Method,
        Kind::GetAccessor => CallableKind::Get,
        Kind::SetAccessor => CallableKind::Set,
        _ => return None,
    })
}

/// A callable declaration that retains its object receiver. A value method
/// instead becomes a function value, so it must not enter the retained-method
/// census when a local binding supplies a more precise record shape.
pub fn retained_callable_kind(checker: &mut Checker, member: P<Node>) -> Option<CallableKind> {
    let kind = callable_kind(member)?;
    (!super::value_methods::is_value_method(checker, member)).then_some(kind)
}

/// The literal of `ty` when it has methods or accessors that are members of the literal.
pub(super) fn method_owner(checker: &mut Checker, ty: P<Type>) -> Option<P<Node>> {
    let owner = object_literal(ty)?;
    let mut members = Vec::new();
    owner.for_each_child(&mut |child| {
        if callable_kind(child).is_some() {
            members.push(child);
        }
        false
    });
    members
        .into_iter()
        .any(|member| retained_callable_kind(checker, member).is_some())
        .then_some(owner)
}

/// Why a `WeakMap` is checked here and not in `map_reference_kind`: that function serves `Map`
/// too, and only a `WeakMap` throws a `TypeError` for a bigint key, which is what a branded
/// integer is in Node.
fn weak_keys_are_objects(kind: &crate::hir::MapType) -> bool {
    !matches!(
        kind.key,
        crate::hir::MapValueKind::Scalar(ScalarKind::UdonInt | ScalarKind::UdonLong)
    )
}

/// The parameters of `constructor` that declare a field.
pub(super) fn parameter_fields(constructor: P<Node>) -> impl Iterator<Item = P<Node>> {
    constructor
        .parameters()
        .to_vec()
        .into_iter()
        .filter(move |&parameter| {
            tsrs_ast::is_parameter_property_declaration(parameter, constructor)
        })
}

/// The members that declare the instance fields of `class`, and the parameters of its constructor
/// that do.
pub(super) fn declared_fields(class: P<Node>) -> (Vec<P<Node>>, Vec<P<Node>>) {
    let mut members = Vec::new();
    let mut parameters = Vec::new();
    for member in class.as_class_declaration().members().nodes() {
        match super::method_fields::member_kind(*member) {
            Kind::PropertyDeclaration
                if !member.modifier_flags().contains(ModifierFlags::Static) =>
            {
                members.push(*member);
            }
            Kind::Constructor => parameters.extend(parameter_fields(*member)),
            _ => {}
        }
    }
    (members, parameters)
}
