//! Closed Boolean-discriminated data-record views. The source contract is
//! authenticated separately from the owned control-flow projection proof.
use super::called_body::CalledBodies;
use super::held_literal::{ContextualLiterals, held_literal};
use super::source::is_in_generic;
use super::view_tests::{Operand, ViewTest};
use super::*;
use crate::files::GlobalPosition as _;
use crate::hir::{ShapeId, View};
use crate::wrappers;
use std::collections::BTreeSet;
use typeudon_semantics::constant::{js_string_units, number_text};

mod tagged_literals;
pub use tagged_literals::TaggedArm;

#[derive(Clone)]
pub enum Read {
    /// The singleton contributes a constant. Only the broad arm reads its field.
    StoredBoolean {
        shape: ShapeId,
        field: u32,
        singleton: bool,
    },
    Tag {
        shape: ShapeId,
    },
    Field {
        shape: ShapeId,
        field: u32,
    },
    /// A field both arms of a union view have, with the same type: read from whichever arm the
    /// view holds.
    Shared {
        arms: Vec<(ShapeId, u32)>,
    },
}
/// A layout of an arm whose objects take the header of their discriminator's value.
#[derive(Clone, Debug)]
pub struct Valued {
    /// The identity of the field of the discriminator.
    pub field: u32,
    /// The literal of the arm the layout belongs to: the value that gives the layout's own header.
    pub own: TagLiteral,
}
/// The arms of one union, each with the literal of the tag it is told apart by.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArmSet {
    pub(super) tag: String,
    pub(super) arms: Vec<(ShapeId, TagLiteral)>,
}

/// A collision-free spelling of a record tag literal for copied ABI contracts.
/// Only ASCII hex and separators can reach a signature, so literal text cannot
/// change the fragment grammar.
pub(super) fn encode_tag_literal(tag: &TagLiteral) -> String {
    match tag {
        TagLiteral::Boolean(value) => {
            let flag = u8::from(*value);
            format!("b{flag}")
        }
        TagLiteral::String(units) => {
            let mut out = String::from("s");
            for unit in units {
                out.push_str(&format!("{unit:04x}"));
            }
            out
        }
        TagLiteral::Number(bits) => format!("n{bits:016x}"),
    }
}
/// A plain read of a field of an arm, which another layout that holds the arm may answer.
#[derive(Clone, Debug)]
pub struct ArmRead {
    shape: ShapeId,
    field: u32,
    name: String,
    view: crate::hir::ViewId,
}
/// Keep the checker declaration distinct from a singleton inferred by counting its values.
/// A union never grants a literal header, even if its leaves have the same representation.
enum TagDeclaration {
    Literal(TagLiteral),
    Union(Vec<TagLiteral>),
}

impl TagDeclaration {
    fn resolve(checker: &mut Checker, ty: P<Type>) -> Option<Self> {
        if !ty.flags().intersects(TypeFlags::Union) {
            return tag_literal(checker, ty).map(Self::Literal);
        }
        let mut values = Vec::new();
        for &member in ty.types() {
            match Self::resolve(checker, member)? {
                Self::Literal(value) => values.push(value),
                Self::Union(nested) => values.extend(nested),
            }
        }
        (!values.is_empty()).then_some(Self::Union(values))
    }

    fn values(&self) -> &[TagLiteral] {
        match self {
            Self::Literal(value) => std::slice::from_ref(value),
            Self::Union(values) => values,
        }
    }

    fn into_strings(self) -> Option<Vec<Vec<u16>>> {
        let mut strings = Vec::new();
        let values = match self {
            Self::Literal(value) => vec![value],
            Self::Union(values) => values,
        };
        for literal in values {
            let TagLiteral::String(value) = literal else {
                return None;
            };
            if !strings.contains(&value) {
                strings.push(value);
            }
        }
        Some(strings)
    }

    fn in_domain(&self, allowed: &impl Fn(&TagLiteral) -> bool) -> Option<u8> {
        let values = self.values();
        values
            .iter()
            .all(allowed)
            .then_some(values.len().min(2) as u8)
    }
}
/// The value a record's discriminator is declared to have.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TagLiteral {
    Boolean(bool),
    // Why the code units: a tag with a lone surrogate has no `String`.
    String(Vec<u16>),
    // Why the bits: the literal is part of a layout key, which is compared and hashed.
    Number(u64),
}
/// A declared finite String domain, not an initializer or a stored-tag proof.
pub(super) fn declared_string_tag_literals(
    checker: &mut Checker,
    ty: P<Type>,
) -> Option<Vec<Vec<u16>>> {
    TagDeclaration::resolve(checker, ty)?.into_strings()
}

/// A checked discriminator value read, not a description of a union's physical layouts.
#[derive(Clone)]
pub enum LiteralTagRead {
    /// The tag is known, but the receiver must still be evaluated once.
    Known((ShapeId, TagLiteral)),
    /// Test these arms in order; the final arm's literal needs no layout test.
    Dispatch {
        tests: Vec<(ShapeId, TagLiteral)>,
        fallback: TagLiteral,
    },
}

impl LiteralTagRead {
    pub fn requires_stable_receiver(&self) -> bool {
        self.tests_and_fallback().0.len() > 1
    }

    pub fn tests_and_fallback(&self) -> (&[(ShapeId, TagLiteral)], &TagLiteral) {
        match self {
            // Keep one layout test with the same literal in either branch. Returning only the
            // literal could skip receiver evaluation, for example a call with side effects.
            Self::Known(arm) => (std::slice::from_ref(arm), &arm.1),
            Self::Dispatch { tests, fallback } => (tests, fallback),
        }
    }
}

/// A union found by `collect`, registered once every literal of its arms is known.
struct Pending {
    /// The type node that names the union, if one does, and the union without `null` and
    /// `undefined`.
    node: Option<P<Node>>,
    present: P<Type>,
    ty: P<Type>,
    view: crate::hir::ViewId,
    shapes: Vec<ShapeId>,
    /// The shapes of the arms in order: the identity of the union among the unions of its tag.
    key: Vec<ShapeId>,
    /// Each tag with the literals of the arms, and whether the union is told apart by it.
    tags: Vec<(String, Vec<TagLiteral>, bool)>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Variant {
    shape: ShapeId,
    tag: String,
    literal: TagLiteral,
    /// Whether a union is told apart by this tag, which is then the tag the layout keeps the
    /// literal of; a record that widens any other tag still has the layout.
    primary: bool,
}
// Why the resolved type and not the annotation: `-1` and an alias of a literal are literal types
// that no literal annotation node spells.
pub(super) fn tag_literal(checker: &mut Checker, ty: P<Type>) -> Option<TagLiteral> {
    if ty.flags().intersects(TypeFlags::BooleanLiteral) {
        return Some(TagLiteral::Boolean(
            ty == checker.true_type || ty == checker.get_true_type(),
        ));
    }
    if !ty
        .flags()
        .intersects(TypeFlags::StringLiteral | TypeFlags::NumberLiteral)
    {
        return None;
    }
    match ty.as_literal_type().value()? {
        LiteralValue::String(text) => Some(TagLiteral::String(js_string_units(text.as_bytes()))),
        LiteralValue::Number(number) => Some(TagLiteral::Number(number.0.to_bits())),
        _ => None,
    }
}
/// The discriminators `ty` is an arm of, asked of the type: the layout lists the arms that
/// have it, and the type is one of them when the literal it declares for each tag is the literal
/// the arm was registered with.
// Why the type is asked and not only its layout: a layout may be shared by an arm and a record
// that declares the same property as `boolean`, which is no arm.
fn arm_variants<'a>(
    checker: &mut Checker,
    records: &records::Records,
    variants: &'a HashMap<ShapeId, Vec<Variant>>,
    ty: P<Type>,
    udon_int: Option<P<Type>>,
) -> Vec<&'a Variant> {
    let Some(own) = records
        .shape(checker, ty, udon_int)
        .and_then(|shape| variants.get(&shape))
    else {
        return Vec::new();
    };
    own.iter()
        .filter(|variant| {
            // Why only the primary tags: the layout keeps the literal of those alone, so a type
            // that widens another tag is laid out as the arm and aliases its objects, and a write
            // through it must still be refused.
            !variant.primary
                || checker
                    .get_type_of_property_of_type_exported(ty, &variant.tag)
                    // An optional tag's type also has `undefined`, which its objects never hold.
                    .map(|declared| checker.get_non_nullable_type(declared))
                    .and_then(|declared| tag_literal(checker, declared))
                    .as_ref()
                    == Some(&variant.literal)
        })
        .collect()
}
/// The types held inside `ty`, under a type argument, a property, a signature or a member of a
/// union, whose record has a layout that an arm shares with a plain record.
// Why the walk is over the whole type: a container of arms held as a container of the records
// (`Arm[]` as `Plain[]`, `{ slot: Arm }` as `{ slot: Plain }`, a function of the one as a function
// of the other) lets a store put a record that is no arm where the arm is read.
fn shared_layout_parts(
    checker: &mut Checker,
    records: &records::Records,
    udon_int: Option<P<Type>>,
    ty: P<Type>,
    seen: &mut HashSet<P<Type>>,
    inside: bool,
    found: &mut HashSet<P<Type>>,
) {
    if !seen.insert(ty) {
        return;
    }
    // Why also the layout the type is held as, and not only one it was interned with: the
    // parameter of a generic call has an instantiated type (`Bag<number>`) that no declaration
    // interned. Why not of an object literal's own type: the literal is checked as the expression
    // it is, against the type expected of it.
    let declared = ty.flags() == TypeFlags::Object
        && !ty.object_flags().intersects(ObjectFlags::ObjectLiteral);
    if inside
        && records
            .known_shape(ty)
            .or_else(|| {
                declared
                    .then(|| records.shape(checker, ty, udon_int))
                    .flatten()
            })
            .is_some_and(|shape| records.shared.contains(&shape))
    {
        found.insert(ty);
    }
    if ty.flags().intersects(TypeFlags::UnionOrIntersection) {
        for member in ty.types().to_vec() {
            shared_layout_parts(checker, records, udon_int, member, seen, true, found);
        }
        return;
    }
    let mut parts: Vec<P<Type>> = Vec::new();
    if ty.object_flags().intersects(ObjectFlags::Reference) && ty.target().is_some() {
        parts.extend_from_slice(crate::type_arguments(checker, ty));
    }
    // Why only the types the project writes: the members of a library type (the methods of an
    // array) hold no record that the container's type arguments do not.
    if ty.object_flags().intersects(ObjectFlags::Anonymous) || records.known_shape(ty).is_some() {
        for symbol in checker.get_properties_of_type_exported(ty) {
            parts.push(crate::check::element_types::symbol_type(checker, *symbol));
        }
        for kind in [SignatureKind::Call, SignatureKind::Construct] {
            for &signature in checker.get_signatures_of_type_exported(ty, kind) {
                parts.push(checker.get_return_type_of_signature_exported(signature));
                for &parameter in signature.parameters() {
                    parts.push(crate::check::element_types::symbol_type(checker, parameter));
                }
            }
        }
    }
    for part in parts {
        shared_layout_parts(checker, records, udon_int, part, seen, true, found);
    }
}
fn has_spread(node: P<Node>) -> bool {
    let mut spread = false;
    node.for_each_child(&mut |property| {
        spread |= property.kind() == Kind::SpreadAssignment;
        false
    });
    spread
}
fn shared_layout_set(
    checker: &mut Checker,
    records: &records::Records,
    udon_int: Option<P<Type>>,
    ty: P<Type>,
) -> HashSet<P<Type>> {
    let mut found = HashSet::default();
    shared_layout_parts(
        checker,
        records,
        udon_int,
        ty,
        &mut HashSet::default(),
        false,
        &mut found,
    );
    found
}
/// Whether no value reached through `ty` is an arm: `ty` is made of primitives, arrays and records
/// that are no arm, all the way down.
// Why only these, and `false` for every other type: a caller lets a container stand in for another
// on this answer, so a member the walk does not follow (an index signature, a signature, a union
// of records) has to count as one that may hold an arm. Why not `shared_layout_set`: that finds
// layouts to refuse, and a type it walks past is not thereby shown to hold none.
fn holds_no_arm(
    checker: &mut Checker,
    records: &records::Records,
    variants: &HashMap<ShapeId, Vec<Variant>>,
    udon_int: Option<P<Type>>,
    ty: P<Type>,
    seen: &mut HashSet<P<Type>>,
) -> bool {
    const PRIMITIVE: TypeFlags = TypeFlags::NumberLike
        .union(TypeFlags::StringLike)
        .union(TypeFlags::BooleanLike)
        .union(TypeFlags::Null)
        .union(TypeFlags::Undefined);
    let ty = checker.get_non_nullable_type(ty);
    if ty.flags().intersects(PRIMITIVE) || !seen.insert(ty) {
        return true;
    }
    if ty.flags() == TypeFlags::Union {
        return ty
            .types()
            .to_vec()
            .into_iter()
            .all(|member| member.flags().intersects(PRIMITIVE));
    }
    if ty.flags() != TypeFlags::Object {
        return false;
    }
    let parts: Vec<P<Type>> = if checker.is_array_type_exported(ty) {
        crate::type_arguments(checker, ty).to_vec()
    } else {
        if records.shape(checker, ty, udon_int).is_none()
            || !arm_variants(checker, records, variants, ty, udon_int).is_empty()
            || !checker.get_index_infos_of_type_exported(ty).is_empty()
            || [SignatureKind::Call, SignatureKind::Construct]
                .into_iter()
                .any(|kind| !checker.get_signatures_of_type_exported(ty, kind).is_empty())
        {
            return false;
        }
        checker
            .get_properties_of_type_exported(ty)
            .to_vec()
            .into_iter()
            .map(|symbol| crate::check::element_types::symbol_type(checker, symbol))
            .collect()
    };
    parts
        .into_iter()
        .all(|part| holds_no_arm(checker, records, variants, udon_int, part, seen))
}
/// The discriminator's installed own data slot while the literal is still a fresh allocation.
/// Before publication no alias can target this allocation, but a later computed definition in
/// the literal can replace the slot. Prove disjointness from the actual key expression, never
/// from its checked type (which may be stale after a write through a widened alias).
/// A caller already proving the entire set of own slots can use the same rule on one
/// non-computed property assignment; the caller then owns uniqueness across the literal.
pub fn own_tag_initializer(checker: &mut Checker, source: P<Node>, tag: &str) -> Option<P<Node>> {
    let units: Vec<u16> = tag.encode_utf16().collect();
    let mut initializer = None;
    let mut exact = true;
    let mut inspect = |member: P<Node>| {
        if !exact {
            return false;
        }
        let Some(name) = member.name() else {
            // A spread can write an own property regardless of the source's declared type.
            exact = false;
            return false;
        };
        let matches = match name.kind() {
            Kind::Identifier | Kind::NumericLiteral => name.text() == tag,
            Kind::StringLiteral => js_string_units(name.text().as_bytes()) == units,
            Kind::ComputedPropertyName => {
                let expression = name.as_computed_property_name().expression();
                exact = match held_literal(checker, expression) {
                    Some(TagLiteral::String(key)) => key != units,
                    Some(TagLiteral::Boolean(key)) => (if key { "true" } else { "false" }) != tag,
                    Some(TagLiteral::Number(key)) => number_text(f64::from_bits(key)) != tag,
                    None => false,
                };
                // Only ordinary data declarations may provide the proven discriminator. Even a
                // computed key which is known to equal it is not a second initializer proof.
                return false;
            }
            _ => {
                exact = false;
                return false;
            }
        };
        if matches {
            if initializer.is_some() {
                exact = false;
                return false;
            }
            initializer = match member.kind() {
                // The non-computed prototype setter is not an own slot.
                Kind::PropertyAssignment if tag != "__proto__" => member.initializer(),
                Kind::ShorthandPropertyAssignment => member.name(),
                _ => None,
            };
            exact = initializer.is_some();
        }
        false
    };
    match source.kind() {
        Kind::ObjectLiteralExpression => {
            source.for_each_child(&mut inspect);
        }
        Kind::PropertyAssignment => {
            inspect(source);
        }
        _ => return None,
    }
    if exact { initializer } else { None }
}

// Each with whether it is optional. An object of an optional tag's arm still writes the property:
// a literal that omits it builds another layout, which the union refuses.
fn boolean_properties(checker: &mut Checker, ty: P<Type>) -> Vec<(String, bool, bool)> {
    let mut found = Vec::new();
    for symbol in checker.get_properties_of_type_exported(ty).to_vec() {
        let declared = crate::check::element_types::symbol_type(checker, symbol);
        let present = checker.get_non_nullable_type(declared);
        if let Some(TagLiteral::Boolean(truth)) = tag_literal(checker, present) {
            let optional = symbol.flags().intersects(SymbolFlags::Optional);
            found.push((symbol.name().to_string(), truth, optional));
        }
    }
    found
}
fn offset(node: P<Node>, source: &str) -> Option<u32> {
    node.global_pos()
        .map(|n| tsrs_scanner::skip_trivia(source, n))
}
type Arms = Vec<(P<Type>, TagLiteral)>;
/// The discriminating properties of every record that is an arm, each of which its layout keeps
/// the literal of.
pub type ArmTags = HashMap<P<Type>, BTreeSet<String>>;
struct Union {
    ty: P<Type>,
    present: P<Type>,
    arms: Arms,
    tag: String,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum HeaderTagRefusal {
    NotLiteral,
    NonSingleton,
    Boolean,
    MixedKinds,
    Overlap,
}

/// A declared tag can name several checked arms. Keep the arm as the key until a
/// representation proves that a value can be used to select it unambiguously.
/// These domains say nothing about which values were stored through aliases.
struct ArmTagDomains {
    arms: Vec<(P<Type>, TagDeclaration)>,
}

impl ArmTagDomains {
    fn resolve(checker: &mut Checker, members: &[P<Type>], name: &str) -> Option<Self> {
        let mut domains = Vec::with_capacity(members.len());
        for &arm in members {
            let ty = checker.get_type_of_property_of_type_exported(arm, name)?;
            domains.push((arm, TagDeclaration::resolve(checker, ty)?));
        }
        (!domains.is_empty()).then_some(Self { arms: domains })
    }

    fn overlaps(&self) -> bool {
        let mut owners = HashMap::<&TagLiteral, usize>::default();
        self.arms
            .iter()
            .enumerate()
            .any(|(index, (_, declaration))| {
                declaration.values().iter().any(|value| {
                    owners
                        .insert(value, index)
                        .is_some_and(|previous| previous != index)
                })
            })
    }
}

/// A header can identify the tag only if each layout declares exactly one distinct literal.
/// Why only string and number: a Boolean tag is told apart by `boolean_properties`.
fn header_tag_partition(
    checker: &mut Checker,
    members: &[P<Type>],
    name: &str,
) -> std::result::Result<Arms, HeaderTagRefusal> {
    let domains =
        ArmTagDomains::resolve(checker, members, name).ok_or(HeaderTagRefusal::NotLiteral)?;
    if domains.overlaps() {
        return Err(HeaderTagRefusal::Overlap);
    }
    let mut kind = None;
    let mut arms = Vec::with_capacity(members.len());
    for (arm, declaration) in domains.arms {
        let TagDeclaration::Literal(value) = declaration else {
            return Err(HeaderTagRefusal::NonSingleton);
        };
        if matches!(value, TagLiteral::Boolean(_)) {
            return Err(HeaderTagRefusal::Boolean);
        }
        let current = std::mem::discriminant(&value);
        if kind.replace(current).is_some_and(|first| first != current) {
            return Err(HeaderTagRefusal::MixedKinds);
        }
        arms.push((arm, value));
    }
    Ok(arms)
}
// Why the other fields are compared: two records that differ in nothing but the literal of the
// tag have one layout, are one record to the compiler and are accepted as such with any tag.
// Why the printed types: this runs before any layout exists.
// Why the type with its literals widened: two fields of `"bid"` and `"ask"` are laid out as the
// same string, so records that differ in nothing else have one layout.
// Why the members of a nested record and the arguments of a reference are walked: the printed
// type of `{ value: "x" }` differs from that of `{ value: "y" }` while both are laid out alike.
// Why the stack: a record that holds itself has no finite text, so a type met again is printed.
fn storage_text(
    checker: &mut Checker,
    ty: P<Type>,
    arms: &ArmTags,
    stack: &mut Vec<P<Type>>,
) -> String {
    let expanding = super::expanding_types::contains(ty);
    if ty.flags() == TypeFlags::Union && !expanding {
        let mut members: Vec<String> = ty
            .types()
            .to_vec()
            .into_iter()
            .map(|member| storage_text(checker, member, arms, stack))
            .collect();
        members.sort();
        members.dedup();
        return members.join(" | ");
    }
    if ty.flags() == TypeFlags::Object && !expanding && !stack.contains(&ty) {
        // Why only arrays, asked of the checker: the arguments of a generic record of the project
        // may be literals that its layout keeps when it is an arm, and a record may be named like
        // a built-in container.
        if checker.is_array_type_exported(ty) {
            stack.push(ty);
            let arguments: Vec<String> = crate::type_arguments(checker, ty)
                .to_vec()
                .into_iter()
                .map(|argument| storage_text(checker, argument, arms, stack))
                .collect();
            stack.pop();
            // Why one spelling: a mutable and a readonly array are laid out alike.
            return format!("Array<{}>", arguments.join(", "));
        }
        if declared_record(checker, ty) && inline_literal(ty) {
            stack.push(ty);
            let keep = layout_keep(checker, ty, arms, stack);
            let fields = record_fields(checker, ty, None, keep.as_ref(), arms, stack)
                .into_iter()
                .map(|(name, text, readonly, optional)| {
                    format!("{name:?}:{text}:{readonly}:{optional}")
                })
                .collect::<Vec<_>>();
            stack.pop();
            return format!("{{{}}}", fields.join(","));
        }
    }
    if ty.flags().intersects(TypeFlags::StringLiteral) {
        return "string".to_string();
    }
    if ty.flags().intersects(TypeFlags::NumberLiteral) {
        return "number".to_string();
    }
    if ty.flags().intersects(TypeFlags::BooleanLiteral) {
        return "boolean".to_string();
    }
    checker.type_to_string_exported(ty)
}
// Why only a record written in place: a record that has a name may be an arm of a union of its own,
// whose layout then holds the literal of its tag, and the printed name is what tells it from a
// record that differs in nothing but a literal.
// Why the fields are joined by hand: the debug text of a list escapes the text of every record it
// holds again at each level of nesting, which grows with the depth.
fn inline_literal(ty: P<Type>) -> bool {
    ty.symbol().is_some_and(|symbol| {
        symbol.declarations().iter().all(|node| {
            node.kind() == Kind::TypeLiteral
                && node
                    .parent()
                    .is_some_and(|parent| parent.kind() != Kind::TypeAliasDeclaration)
        })
    })
}
// Why the tags of every arm of the same fields: a layout holds the literal of each property that
// an arm of those fields is told apart by (`Records::with_literals`), so a record written alike to
// an arm keeps the same literals whether or not it is an arm itself.
fn layout_keep(
    checker: &mut Checker,
    ty: P<Type>,
    arms: &ArmTags,
    stack: &mut Vec<P<Type>>,
) -> Option<BTreeSet<String>> {
    if arms.is_empty() {
        return None;
    }
    // Why the property names first: the fields of a record are printed through its children, and
    // a record that no arm shares its property names with needs no such walk.
    let names = |checker: &mut Checker, ty: P<Type>| -> BTreeSet<String> {
        checker
            .get_properties_of_type_exported(ty)
            .iter()
            .map(|symbol| symbol.name().to_string())
            .collect()
    };
    let own_names = names(checker, ty);
    let siblings: Vec<_> = arms
        .keys()
        .copied()
        .filter(|arm| *arm != ty && names(checker, *arm) == own_names)
        .collect();
    let mut keep = BTreeSet::new();
    if let Some(tags) = arms.get(&ty) {
        keep.extend(tags.iter().cloned());
    }
    if !siblings.is_empty() {
        let widened = record_fields(checker, ty, None, None, arms, stack);
        for arm in siblings {
            let Some(tags) = arms.get(&arm) else { continue };
            if !declared_record(checker, arm) || stack.contains(&arm) {
                continue;
            }
            stack.push(arm);
            let same = record_fields(checker, arm, None, None, arms, stack) == widened;
            stack.pop();
            if same {
                keep.extend(tags.iter().cloned());
            }
        }
    }
    (!keep.is_empty()).then_some(keep)
}
pub(super) fn other_fields(
    checker: &mut Checker,
    ty: P<Type>,
    tag: &str,
    arms: &ArmTags,
) -> Vec<(String, String, bool, bool)> {
    record_fields(checker, ty, Some(tag), None, arms, &mut vec![ty])
}
fn record_fields(
    checker: &mut Checker,
    ty: P<Type>,
    tag: Option<&str>,
    keep: Option<&BTreeSet<String>>,
    arms: &ArmTags,
    stack: &mut Vec<P<Type>>,
) -> Vec<(String, String, bool, bool)> {
    let mut fields: Vec<(String, String, bool, bool)> = checker
        .get_properties_of_type_exported(ty)
        .iter()
        .filter(|symbol| Some(symbol.name()) != tag)
        .map(|symbol| {
            let property = crate::check::element_types::symbol_type(checker, *symbol);
            // Why the mutability and the optionality: both are part of the layout, so arms that
            // differ only in one of them have two layouts.
            let readonly = symbol.declarations().iter().any(|declaration| {
                declaration
                    .modifier_flags()
                    .contains(ModifierFlags::Readonly)
            });
            (
                symbol.name().to_string(),
                // Why the literal of an arm's own tag is kept: the layout of an arm holds it, while
                // its other literals are widened like those of any record.
                if keep.is_some_and(|tags| tags.contains(symbol.name()))
                    && tag_literal(checker, property).is_some()
                {
                    checker.type_to_string_exported(property)
                } else {
                    storage_text(checker, property, arms, stack)
                },
                readonly,
                symbol.flags().intersects(SymbolFlags::Optional),
            )
        })
        .collect();
    fields.sort();
    fields
}
// Why a pair of declared records: a longer union leaves a sub-union where a test of the tag
// narrows it, which no view stands for, and a record that is a class or a host type has no
// stored fields to tell apart.
fn valued_pair(
    checker: &mut Checker,
    a: P<Type>,
    b: P<Type>,
    known: &ArmTags,
) -> Option<(String, Arms)> {
    if !declared_record_arm(checker, a) || !declared_record_arm(checker, b) {
        return None;
    }
    let names: Vec<String> = checker
        .get_properties_of_type_exported(a)
        .iter()
        .map(|symbol| symbol.name().to_string())
        .collect();
    for name in names {
        let Ok(arms) = header_tag_partition(checker, &[a, b], &name) else {
            continue;
        };
        if other_fields(checker, a, &name, known) != other_fields(checker, b, &name, known) {
            return Some((name, arms));
        }
    }
    None
}
// Why a longer union is told apart only by a string or number tag: a Boolean has two values, and
// a union of three records has to leave a sub-union where a test of the tag names one of them,
// which the view of the union stands for (`ViewTypes::narrowed`).
fn tagged_arms(checker: &mut Checker, present: P<Type>, known: &ArmTags) -> Option<(String, Arms)> {
    // Why the tag that tells every arm apart by its fields first: a tag registered for a pair or
    // test by its header stays the one a guard narrows by, and a later tag that only some arms
    // differ in by their fields is taken when no tag does.
    tagged_arms_by(checker, present, known, true)
        .or_else(|| tagged_arms_by(checker, present, known, false))
}
fn tagged_arms_by(
    checker: &mut Checker,
    present: P<Type>,
    known: &ArmTags,
    all_differ: bool,
) -> Option<(String, Arms)> {
    let members = present.types().to_vec();
    if !members.iter().all(|arm| declared_record_arm(checker, *arm)) {
        return None;
    }
    let names: Vec<String> = checker
        .get_properties_of_type_exported(members[0])
        .iter()
        .map(|symbol| symbol.name().to_string())
        .collect();
    for name in names {
        let Ok(arms) = header_tag_partition(checker, &members, &name) else {
            continue;
        };
        // Why some other fields differ: arms that differ in nothing else have one layout.
        let fields: Vec<_> = members
            .iter()
            .map(|arm| other_fields(checker, *arm, &name, known))
            .collect();
        let distinct = fields.iter().collect::<HashSet<_>>().len();
        if if all_differ {
            distinct < fields.len()
        } else {
            distinct == 1
        } {
            continue;
        }
        return Some((name, arms));
    }
    None
}
fn pair(checker: &mut Checker, present: P<Type>, known: &ArmTags) -> Option<(String, Arms)> {
    if present.types().len() > 2 {
        return tagged_arms(checker, present, known);
    }
    let [a, b] = present.types() else {
        return None;
    };
    // Why every Boolean property is asked: the first one may be shared by both arms with one
    // literal, and a later one tells them apart.
    let (left, right) = (
        boolean_properties(checker, *a),
        boolean_properties(checker, *b),
    );
    let (left_tags, right_tags) = (&left, &right);
    let shared = |optional: bool| {
        left_tags.iter().filter_map(move |(tag, av, a_optional)| {
            let (_, bv, b_optional) = right_tags.iter().find(|(other, ..)| other == tag)?;
            // Why not both optional: an object with neither property would be of either arm.
            (av != bv && (*a_optional || *b_optional) == optional && !(*a_optional && *b_optional))
                .then(|| {
                    let arms = vec![
                        (*a, TagLiteral::Boolean(*av)),
                        (*b, TagLiteral::Boolean(*bv)),
                    ];
                    (tag.clone(), arms)
                })
        })
    };
    if let Some(found) = shared(false).next() {
        return Some(found);
    }
    if let Some(found) = valued_pair(checker, *a, *b, known) {
        return Some(found);
    }
    // Why last, and only where other fields differ: an arm's optional tag is laid out as a
    // required field, which must not change how a union already told apart is, nor give two
    // arms one layout.
    shared(true).find(|(tag, _)| {
        other_fields(checker, *a, tag, known) != other_fields(checker, *b, tag, known)
    })
}
// Why the other tags of a pair: arms that two properties tell apart are one pair of one view, and
// a test of either property narrows it.
fn other_tags(checker: &mut Checker, a: P<Type>, b: P<Type>, primary: &str) -> Vec<(String, Arms)> {
    let mut tags = Vec::new();
    let (left, right) = (
        boolean_properties(checker, a),
        boolean_properties(checker, b),
    );
    for (name, av, a_optional) in &left {
        if let Some((_, bv, b_optional)) = right.iter().find(|(other, ..)| other == name)
            && av != bv
            && !(*a_optional || *b_optional)
            && name != primary
        {
            tags.push((
                name.clone(),
                vec![(a, TagLiteral::Boolean(*av)), (b, TagLiteral::Boolean(*bv))],
            ));
        }
    }
    let names: Vec<String> = checker
        .get_properties_of_type_exported(a)
        .iter()
        .map(|symbol| symbol.name().to_string())
        .collect();
    for name in names {
        if name == primary {
            continue;
        }
        if let Ok(arms) = header_tag_partition(checker, &[a, b], &name) {
            tags.push((name, arms));
        }
    }
    tags
}
fn union(checker: &mut Checker, node: P<Node>, known: &ArmTags) -> Option<Union> {
    // Ask the checker about an inline intersection too: its resolved type may be a
    // union of record arms, just as it would be behind a type alias. A reference with type
    // arguments names a union that no alias declaration has the type of.
    let instantiation = node.kind() == Kind::TypeReference && !node.type_arguments().is_empty();
    if !instantiation
        && !matches!(
            node.kind(),
            Kind::UnionType | Kind::IntersectionType | Kind::TypeAliasDeclaration
        )
    {
        return None;
    }
    let ty = crate::check::element_types::type_at(checker, node);
    union_of(checker, ty, instantiation, known)
}
/// The discriminated union `ty` is. `instantiation` says that no declaration spells its arms.
fn union_of(
    checker: &mut Checker,
    ty: P<Type>,
    instantiation: bool,
    known: &ArmTags,
) -> Option<Union> {
    let present = checker.get_non_nullable_type(ty);
    if present.flags() != TypeFlags::Union {
        return None;
    }
    let (tag, arms) = pair(checker, present, known)?;
    // Why not an instantiation whose arms differ in the tag alone: they have one layout, which
    // is held as one record, and as a union it would be refused.
    if instantiation
        && let [(a, _), (b, _)] = arms[..]
        && other_fields(checker, a, &tag, known) == other_fields(checker, b, &tag, known)
    {
        return None;
    }
    Some(Union {
        ty,
        present,
        arms,
        tag,
    })
}
// Why the resolved type and not the annotation: `-1` and an alias of a literal are literal types
// that no literal annotation node spells.
fn literal_property(checker: &mut Checker, ty: P<Type>) -> Vec<(String, String)> {
    let mut names = Vec::new();
    for symbol in checker.get_properties_of_type_exported(ty) {
        let property = crate::check::element_types::symbol_type(checker, *symbol);
        if property.flags().intersects(
            TypeFlags::StringLiteral | TypeFlags::NumberLiteral | TypeFlags::BooleanLiteral,
        ) {
            let text = checker.type_to_string_exported(property);
            names.push((symbol.name().to_string(), text));
        }
    }
    names
}
fn supported_pair(checker: &mut Checker, present: P<Type>, known: &ArmTags) -> bool {
    pair(checker, present, known).is_some()
}
fn tagged_union_tag(
    checker: &mut Checker,
    present: P<Type>,
    records: &records::Records,
    udon_int: Option<P<Type>>,
) -> Option<String> {
    let arms = present.types().to_vec();
    if arms.len() < 2
        || arms.iter().any(|arm| {
            !arm.flags().intersects(TypeFlags::Object) && !intersected_records(checker, *arm)
        })
    {
        return None;
    }
    // Why a tag whose literal differs between arms: arms that all carry one literal are not told
    // apart by it, and their fields alone decide which record a value is.
    let tagged: Vec<Vec<(String, String)>> = arms
        .iter()
        .map(|arm| literal_property(checker, *arm))
        .collect();
    let tag = tagged[0]
        .iter()
        .map(|(name, _)| name)
        .find(|name| {
            let literals: Vec<_> = tagged
                .iter()
                .map(|arm| arm.iter().find(|(n, _)| n == *name))
                .collect();
            literals.iter().all(|literal| literal.is_some())
                && literals.iter().any(|literal| *literal != literals[0])
        })
        .cloned()?;
    // Why the layouts are compared: arms that share one layout are one record to the compiler,
    // which accepts them with any tag; only arms told apart by their fields would need a view.
    let shapes: Option<Vec<ShapeId>> = arms
        .iter()
        .map(|arm| records.shape(checker, *arm, udon_int))
        .collect();
    let shapes = shapes?;
    (!shapes
        .iter()
        .all(|shape| records.same_fields(shapes[0], *shape)))
    .then_some(tag)
}
/// How many types of a refused storage type are searched for the union.
const SEARCHED_TYPES: usize = 256;
// Why an object literal too: the type of a data-only literal (`typeof defaults`) is a record of
// stored fields like a written one.
// Why signatures are asked: an interface that is called, constructed or indexed is refused for
// that, and rewriting a union it holds would not make it a record.
pub(super) fn declared_record(checker: &mut Checker, ty: P<Type>) -> bool {
    ty.symbol().is_some_and(|symbol| {
        let declarations = symbol.declarations();
        !declarations.is_empty()
            && declarations.iter().all(|node| {
                matches!(
                    node.kind(),
                    Kind::TypeLiteral | Kind::InterfaceDeclaration | Kind::ObjectLiteralExpression
                )
            })
    }) && checker.get_index_infos_of_type_exported(ty).is_empty()
        && [SignatureKind::Call, SignatureKind::Construct]
            .into_iter()
            .all(|kind| checker.get_signatures_of_type_exported(ty, kind).is_empty())
}
// Why the parts are asked and not the symbol: an intersection has no declaration of its own, and
// its merged properties are stored fields when every part is a declared record. A union
// intersected with a record reaches here as arms of this kind, one per arm of the union.
fn intersected_records(checker: &mut Checker, ty: P<Type>) -> bool {
    ty.flags() == TypeFlags::Intersection
        && ty
            .types()
            .to_vec()
            .into_iter()
            .all(|part| declared_record(checker, part))
}
// Why the checker-resolved arm and not a rewritten declaration: `Common & (A | B)`
// already gives the checker a union whose constituents are intersected records. The
// ordinary record interning walk must still authenticate each merged field/layout.
fn declared_record_arm(checker: &mut Checker, ty: P<Type>) -> bool {
    declared_record(checker, ty) || intersected_records(checker, ty)
}
// Why this runs where a storage type is refused and not over every declaration: an alias that no
// stored value has the type of is erased, and must keep compiling. Why a diagnostic at all: the
// storage checks see only the layout that no join accepts, and name a record with more
// properties than another or a type with no representation, which does not lead the author to
// the union they wrote.
pub(super) fn stored_tagged_union(
    checker: &mut Checker,
    ty: P<Type>,
    records: &records::Records,
    udon_int: Option<P<Type>>,
    visited: &mut HashSet<P<Type>>,
) -> Option<String> {
    // Why a count and not only the visited set: a generic record that holds itself at another
    // argument (`Chain<T>` with a `Chain<T[]>` field) is a new type at every step, so no type is
    // seen twice. Past the bound the storage check's own error is given.
    if visited.len() == SEARCHED_TYPES || !visited.insert(ty) {
        return None;
    }
    let present = checker.get_non_nullable_type(ty);
    if present.flags() == TypeFlags::Union {
        // Why the members are still walked for a supported pair: an arm may hold a refused union.
        if !supported_pair(checker, present, &records.arms)
            && let Some(tag) = tagged_union_tag(checker, present, records, udon_int)
        {
            return Some(format!(
                "`{}` is a union of records told apart by the literal property `{tag}`, which has no representation; only records told apart by a literal of their own, a string or number literal or a Boolean tag `true` or `false` for two, form a union; declare one record whose `{tag}` is the shared type of the tags and whose other fields are the union of the arms' fields",
                checker.type_to_string_exported(present)
            ));
        }
        let members = present.types().to_vec();
        return members
            .into_iter()
            .find_map(|member| stored_tagged_union(checker, member, records, udon_int, visited));
    }
    if let Ok((leaf, _)) = records.array_leaf(checker, present)
        && leaf != present
    {
        return stored_tagged_union(checker, leaf, records, udon_int, visited);
    }
    if let Some(arguments) = records.collection_arguments(checker, present) {
        return arguments.into_iter().find_map(|argument| {
            stored_tagged_union(checker, argument, records, udon_int, visited)
        });
    }
    // Why only declared records: the properties of a class or a host type are not stored fields,
    // and a record that holds the union has no layout of its own to ask for.
    if !declared_record(checker, present) && !intersected_records(checker, present) {
        return None;
    }
    let properties = checker.get_properties_of_type_exported(present);
    properties.iter().find_map(|symbol| {
        let property = crate::check::element_types::symbol_type(checker, *symbol);
        stored_tagged_union(checker, property, records, udon_int, visited)
    })
}
/// A union of records told apart by a literal property, known by its types alone.
pub(super) struct Discriminated {
    pub tag: String,
    pub arms: Vec<P<Type>>,
    /// The union as written, with and without its nullable members.
    pub types: Vec<P<Type>>,
    /// Where the first node of the union is: the identity of its view.
    pub at: u32,
    /// The first node that gives each of `types`.
    given_by: Vec<P<Node>>,
}
impl Discriminated {
    /// Whether `ty` is a union that a test of the tag narrows this one to.
    pub fn narrows(&self, ty: P<Type>) -> bool {
        ty.flags() == TypeFlags::Union && {
            let members = ty.types().to_vec();
            members.len() < self.arms.len() && members.iter().all(|arm| self.arms.contains(arm))
        }
    }
}
// Why types and not layouts: this runs before any layout is interned, and it decides which
// records are told apart by the literal of a property.
pub(super) fn discriminated_unions(
    checker: &mut Checker,
    nodes: &[P<Node>],
    unwritten: &[(P<Type>, u32)],
    source: &str,
    dropped: &[Vec<P<Type>>],
    decisions: &mut layout_decisions::LayoutDecisions,
) -> (Vec<Discriminated>, ArmTags) {
    // Why a fixpoint: whether a record is an arm decides how its enclosing record is compared
    // (an arm keeps the literal of its tag in its layout), and a record that holds it may be an
    // arm in turn. Starting from no arms only adds records, so it ends with the set that no
    // further pass enlarges.
    // Why the dropped unions add no arms: a union whose arm has no layout counts for nothing, so
    // its arms keep no literal and compare like any record.
    let mut known = ArmTags::default();
    loop {
        let mut found = discriminated_with(checker, nodes, unwritten, source, &known);
        found.retain(|union| !omits_optional_tag(checker, nodes, union));
        let mut grown = false;
        for union in found
            .iter()
            .filter(|union| !dropped.iter().any(|arms| same_arms(arms, &union.arms)))
        {
            for arm in union.arms.iter().copied() {
                grown |= known.entry(arm).or_default().insert(union.tag.clone());
            }
        }
        if !grown {
            for &node in found.iter().flat_map(|union| &union.given_by) {
                decisions.keep(node);
            }
            return (found, known);
        }
    }
}
/// Whether `node` is an object literal without an optional property of the type expected of it,
/// which `omits_optional_tag` asks of a union that only a copy may name.
pub(super) fn omits_an_optional_property(checker: &mut Checker, node: P<Node>) -> bool {
    if node.kind() != Kind::ObjectLiteralExpression {
        return false;
    }
    let Some(context) = checker.get_contextual_type_exported(node, ContextFlags::None) else {
        return false;
    };
    let context = checker.get_non_nullable_type(context);
    let targets = if context.flags() == TypeFlags::Union {
        context.types().to_vec()
    } else {
        vec![context]
    };
    let ty = crate::check::element_types::type_at(checker, node);
    targets.into_iter().any(|target| {
        checker
            .get_properties_of_type_exported(target)
            .to_vec()
            .iter()
            .filter(|symbol| symbol.flags().intersects(SymbolFlags::Optional))
            .any(|symbol| {
                checker
                    .get_type_of_property_of_type_exported(ty, symbol.name())
                    .is_none()
            })
    })
}
/// Whether an object literal of an arm with an optional tag leaves the tag out.
// Why such a union is no union: the arm then has objects without the property, whose layout must
// keep it optional, and no header may answer a read of it.
fn omits_optional_tag(checker: &mut Checker, nodes: &[P<Node>], union: &Discriminated) -> bool {
    let optional: Vec<P<Type>> = union
        .arms
        .iter()
        .copied()
        .filter(|arm| {
            checker
                .get_properties_of_type_exported(*arm)
                .iter()
                .any(|symbol| {
                    symbol.name() == union.tag && symbol.flags().intersects(SymbolFlags::Optional)
                })
        })
        .collect();
    if optional.is_empty() {
        return false;
    }
    nodes
        .iter()
        .filter(|node| node.kind() == Kind::ObjectLiteralExpression)
        .any(|node| {
            let Some(context) = checker.get_contextual_type_exported(*node, ContextFlags::None)
            else {
                return false;
            };
            let context = checker.get_non_nullable_type(context);
            let targets = if context.flags() == TypeFlags::Union {
                context.types().to_vec()
            } else {
                vec![context]
            };
            optional.iter().any(|arm| targets.contains(arm)) && {
                let ty = crate::check::element_types::type_at(checker, *node);
                checker
                    .get_type_of_property_of_type_exported(ty, &union.tag)
                    .is_none()
            }
        })
}
/// The properties that something in `nodes` writes.
// Why by name and not by the record written: a store through a record that declares the property
// as `boolean` writes the discriminator of an arm that the same object is held as, and the
// header an arm is told by does not change, so the layouts of arm and plain record stay apart
// for a property that is ever written. Why a call of `Object.assign` counts for each tag its
// target has: it writes properties the program does not name.
// Why the declaration and not the spelling: a method of the program that is called `assign` and
// only reads its argument writes nothing.
pub(super) fn is_object_assign(checker: &mut Checker, callee: P<Node>) -> bool {
    // Why the member names: these library functions write properties the program does not name
    // (`Object.assign`, `Object.defineProperty`, `Reflect.set`); the declaration decides below.
    if !matches!(
        callee.as_property_access_expression().name().text(),
        "assign" | "defineProperty" | "defineProperties" | "set" | "deleteProperty"
    ) {
        return false;
    }
    super::called_body::declared_symbol(checker, callee).is_some_and(|symbol| {
        symbol.declarations().iter().any(|declaration| {
            // Why another file than the call's: an interface of the program may be called
            // `ObjectConstructor` too.
            let in_library = tsrs_ast::get_source_file_of_node(*declaration)
                .is_some_and(|file| Some(file) != tsrs_ast::get_source_file_of_node(callee));
            in_library
                && declaration
                    .parent()
                    .map(|owner| {
                        if owner.kind() == Kind::ModuleBlock {
                            owner.parent().unwrap_or(owner)
                        } else {
                            owner
                        }
                    })
                    .is_some_and(|owner| {
                        matches!(
                            owner.kind(),
                            Kind::InterfaceDeclaration | Kind::ModuleDeclaration
                        ) && owner.name().is_some_and(|name| {
                            matches!(name.text(), "ObjectConstructor" | "Reflect")
                        })
                    })
        })
    })
}
// Why updates and `delete` count with assignments: each of them leaves the stored value other than
// the one the header was written from.
/// A checked write occurrence, not a proof that its receiver is a particular allocation.
/// Preserve the real AST site (including a computed key and the enclosing assignment), since
/// the structural type and a property spelling alone cannot identify an owning object.
#[derive(Clone, Copy)]
pub enum RecordStoreSite {
    Named(P<Node>),
    Indexed(P<Node>),
    ObjectAssign(P<Node>),
}

impl RecordStoreSite {
    pub fn at(checker: &mut Checker, node: P<Node>) -> Option<Self> {
        match node.kind() {
            Kind::PropertyAccessExpression if super::is_written(node) => Some(Self::Named(node)),
            Kind::ElementAccessExpression if super::is_written(node) => Some(Self::Indexed(node)),
            Kind::CallExpression
                if node.expression().is_some_and(|callee| {
                    callee.kind() == Kind::PropertyAccessExpression
                        && is_object_assign(checker, callee)
                }) =>
            {
                Some(Self::ObjectAssign(node))
            }
            _ => None,
        }
    }

    pub(super) fn receiver(self) -> Option<P<Node>> {
        match self {
            Self::Named(node) | Self::Indexed(node) => node.expression(),
            Self::ObjectAssign(node) => node
                .as_call_expression()
                .arguments()
                .nodes()
                .first()
                .copied(),
        }
    }
}

/// The property spellings that existing record-layout admission must treat as written where they
/// discriminate a union. An indexed store or Object.assign retains the existing conservative
/// visible-property policy here; this spelling set must never be used as successful ownership proof.
pub(super) fn written_names(
    checker: &mut Checker,
    nodes: &[P<Node>],
) -> layout_decisions::WrittenNames {
    let mut written = layout_decisions::WrittenNames::default();
    for &node in nodes {
        let Some(store) = RecordStoreSite::at(checker, node) else {
            continue;
        };
        match store {
            RecordStoreSite::Named(member) => {
                let name = member.as_property_access_expression().name().text();
                written.names.insert(name.to_string());
            }
            RecordStoreSite::Indexed(_) | RecordStoreSite::ObjectAssign(_) => {
                if let Some(receiver) = store.receiver() {
                    // Why every name where the type is not known: the store may reach any.
                    let Some(ty) = declared_types::declared_value(checker, receiver) else {
                        written.any = true;
                        continue;
                    };
                    let ty = checker.get_non_nullable_type(ty);
                    for symbol in checker.get_properties_of_type_exported(ty) {
                        written.names.insert(symbol.name().to_string());
                    }
                }
            }
        }
    }
    written
}
/// Finite string domains indexed by checked arm, never by payload shape.
pub(super) struct StringTagDomains {
    pub name: String,
    domains: Vec<(P<Type>, Vec<Vec<u16>>)>,
    overlaps: bool,
}

impl StringTagDomains {
    pub(super) fn resolve(checker: &mut Checker, arms: &[P<Type>], name: String) -> Option<Self> {
        let tag = Self::strings(checker, arms, name)?;
        tag.domains
            .iter()
            .any(|(_, values)| values.len() > 1)
            .then_some(tag)
    }

    pub(super) fn strings(checker: &mut Checker, arms: &[P<Type>], name: String) -> Option<Self> {
        let checked = ArmTagDomains::resolve(checker, arms, &name)?;
        let overlaps = checked.overlaps();
        let domains = checked
            .arms
            .into_iter()
            .map(|(arm, declaration)| Some((arm, declaration.into_strings()?)))
            .collect::<Option<Vec<_>>>()?;
        Some(Self {
            name,
            domains,
            overlaps,
        })
    }

    pub(super) fn repeated_singletons(checker: &mut Checker, arms: &[P<Type>]) -> Option<Self> {
        let names: Vec<_> = checker
            .get_properties_of_type_exported(*arms.first()?)
            .iter()
            .map(|field| field.name().to_owned())
            .collect();
        let mut candidates = names.into_iter().filter_map(|name| {
            let tag = Self::strings(checker, arms, name)?;
            (tag.overlaps
                && tag.domains.iter().all(|(_, domain)| domain.len() == 1)
                && tag
                    .domains
                    .iter()
                    .any(|(_, domain)| domain != &tag.domains[0].1))
            .then_some(tag)
        });
        let tag = candidates.next()?;
        candidates.next().is_none().then_some(tag)
    }

    pub(super) fn overlaps(&self) -> bool {
        self.overlaps
    }

    /// Inspect neither payload nor layout to break ties. A comparison on
    /// a multi-valued arm still needs the actual field after testing its layout.
    pub(super) fn unique_owner(&self, value: &[u16]) -> Option<(P<Type>, bool)> {
        let mut owners = self
            .domains
            .iter()
            .filter(|(_, domain)| domain.iter().any(|v| v == value));
        let (arm, domain) = owners.next()?;
        owners.next().is_none().then_some((*arm, domain.len() > 1))
    }
}

pub(super) fn boolean_members(
    checker: &mut Checker,
    arms: &[P<Type>],
    name: &str,
) -> Option<(P<Type>, bool)> {
    let domains = ArmTagDomains::resolve(checker, arms, name)?;
    let [(a, x), (b, y)] = domains.arms.as_slice() else {
        return None;
    };
    let (broad, values, singleton) = match (x, y) {
        (TagDeclaration::Literal(TagLiteral::Boolean(value)), TagDeclaration::Union(values)) => {
            (*b, values, *value)
        }
        (TagDeclaration::Union(values), TagDeclaration::Literal(TagLiteral::Boolean(value))) => {
            (*a, values, *value)
        }
        _ => return None,
    };
    (values.len() == 2
        && values.contains(&TagLiteral::Boolean(true))
        && values.contains(&TagLiteral::Boolean(false)))
    .then_some((broad, singleton))
}

pub(super) fn overlapping_boolean(checker: &mut Checker, arms: &[P<Type>]) -> Option<String> {
    let [first, _] = arms else { return None };
    let names: Vec<_> = checker
        .get_properties_of_type_exported(*first)
        .iter()
        .map(|s| s.name().to_owned())
        .collect();
    let mut tags = names
        .into_iter()
        .filter(|name| boolean_members(checker, arms, name).is_some());
    let tag = tags.next()?;
    tags.next().is_none().then_some(tag)
}

pub(super) fn grouped_tag(checker: &mut Checker, arms: &[P<Type>]) -> Option<StringTagDomains> {
    let first = *arms.first()?;
    let names: Vec<String> = checker
        .get_properties_of_type_exported(first)
        .iter()
        .map(|symbol| symbol.name().to_string())
        .collect();
    names
        .into_iter()
        .find_map(|name| grouped_tag_named(checker, arms, name))
}

/// The grouped tag of the property `name`, for a caller that has chosen the property.
pub(super) fn grouped_tag_named(
    checker: &mut Checker,
    arms: &[P<Type>],
    name: String,
) -> Option<StringTagDomains> {
    let tag = StringTagDomains::resolve(checker, arms, name)?;
    (!tag.overlaps()).then_some(tag)
}

// Why as sets: the alias and the union written out may list the arms in another order.
pub(super) fn same_arms(left: &[P<Type>], right: &[P<Type>]) -> bool {
    left.len() == right.len() && left.iter().all(|arm| right.contains(arm))
}
fn discriminated_with(
    checker: &mut Checker,
    nodes: &[P<Node>],
    unwritten: &[(P<Type>, u32)],
    source: &str,
    known: &ArmTags,
) -> Vec<Discriminated> {
    let mut found: Vec<Discriminated> = Vec::new();
    let mut unions = Vec::new();
    // Why the nodes outside generic declarations first: the union's view is named by the first
    // node met, and only the registration of a generic copy sees the union at a node typed by a
    // type parameter, so that copy would name another view than the rest of the program.
    let (generic, plain): (Vec<P<Node>>, Vec<P<Node>>) =
        nodes.iter().copied().partition(|node| is_in_generic(*node));
    for node in plain.into_iter().chain(generic) {
        if let Some(union) = union(checker, node, known)
            && let Some(at) = offset(node, source)
        {
            unions.push((union, at, Some(node)));
        }
    }
    for (ty, at) in unwritten {
        if let Some(union) = union_of(checker, *ty, true, known) {
            unions.push((union, *at, None));
        }
    }
    for (union, at, node) in unions {
        let arms: Vec<P<Type>> = union.arms.iter().map(|(arm, _)| *arm).collect();
        // Why one entry per pair of arms: the alias and the union written out are one type to the
        // checker, and every node of them must name the one view.
        if let Some(entry) = found.iter_mut().find(|entry| same_arms(&entry.arms, &arms)) {
            // Why every type of the pair: two aliases that spell out the union are two types to the
            // checker, and each must name the view.
            for ty in [union.ty, union.present] {
                if !entry.types.contains(&ty) {
                    entry.types.push(ty);
                    entry.given_by.extend(node);
                }
            }
            continue;
        }
        let types = vec![union.ty, union.present];
        found.push(Discriminated {
            tag: union.tag,
            arms,
            types,
            at,
            given_by: node.into_iter().collect(),
        });
    }
    found
}
/// Whether the objects of the layout `shape`, which an arm and a record share, can take the header
/// of their discriminator's value, and records that they do.
// Why only an arm of one union told apart by one tag: the header of an object is one value, and
// the literals it is told apart by in two unions are two.
fn valued_layout(
    records: &records::Records,
    variants: &HashMap<ShapeId, Vec<Variant>>,
    shape: ShapeId,
    valued: &mut HashMap<ShapeId, Valued>,
) -> bool {
    // Why no second tag of any kind: the header names the arm by the one tag, and a read or a test
    // of another tag the union has would take the value of the arm's literal for it.
    let [variant] = variants.get(&shape).map_or(&[][..], Vec::as_slice) else {
        return false;
    };
    if !variant.primary {
        return false;
    }
    let Some(field) = records
        .shapes
        .get(&shape)
        .and_then(|shape| shape.fields.iter().find(|field| field.name == variant.tag))
    else {
        return false;
    };
    // Why only a Boolean: a string or number held under a union of literals may be any value an
    // assertion put there, and the two headers cannot tell a third value apart.
    if !matches!(variant.literal, TagLiteral::Boolean(_)) {
        return false;
    }
    let entry = Valued {
        field: field.identity,
        own: variant.literal.clone(),
    };
    valued.entry(shape).or_insert(entry).field == field.identity
}
// Why this is said here although the store is refused anyway: a record that declares a
// discriminator as `boolean` has another layout than the arm with the same fields, and the
// checks of storage that refuse the store name a layout, not the two types that were written.
fn refuse_stand_in(
    checker: &mut Checker,
    node: P<Node>,
    records: &records::Records,
    variants: &HashMap<ShapeId, Vec<Variant>>,
    view_facts: &ViewFacts,
    valued: &mut HashMap<ShapeId, Valued>,
    udon_int: Option<P<Type>>,
) -> Result<()> {
    let own = crate::check::element_types::type_at(checker, node);
    // Why the literal under parentheses: `(literal)` holds the literal, laid out as its arm.
    let mut inner = node;
    inner = wrappers::skip_outer_expressions(inner, wrappers::PARENTHESES);
    let own = records.literal_arm(checker, inner).unwrap_or(own);
    let own = checker.get_non_nullable_type(own);
    let shape = records.shape(checker, own, udon_int);
    // Why not the operand of `satisfies`: the type it names is expected of the operand, but the
    // expression keeps the operand's own type and value, so nothing is held under that type.
    // Why the walk passes conditionals and the operators that yield an operand: they hand the
    // expected type on to their operands, as in `(flag ? arm : other) satisfies Plain`.
    // Why not an assignment: `(plain = arm) satisfies Plain` does hold the arm as a plain record.
    // Why not an array or object literal: its storage is laid out for the expected type, so
    // `[arm] satisfies Plain[]` stores the arm as an element of plain records.
    let mut outer = node;
    while let Some(parent) = outer.parent()
        && (matches!(
            parent.kind(),
            Kind::ParenthesizedExpression | Kind::ConditionalExpression | Kind::NonNullExpression
        ) || (parent.kind() == Kind::BinaryExpression
            && matches!(
                parent.as_binary_expression().operator_token().kind(),
                Kind::BarBarToken
                    | Kind::AmpersandAmpersandToken
                    | Kind::QuestionQuestionToken
                    | Kind::CommaToken
            )))
    {
        outer = parent;
    }
    if outer.parent().is_some_and(|parent| {
        parent.kind() == Kind::SatisfiesExpression && parent.expression() == Some(outer)
    }) {
        return Ok(());
    }
    // Why from `outer`: `(plain as { done: boolean }) as Union` holds the value under the union.
    let asserted = outer.parent().filter(|parent| {
        matches!(
            parent.kind(),
            Kind::AsExpression | Kind::TypeAssertionExpression
        ) && parent.expression() == Some(outer)
    });
    let expected = match asserted {
        Some(parent) => crate::check::element_types::type_at(checker, parent),
        None => match checker.get_contextual_type_exported(node, ContextFlags::None) {
            Some(expected) => expected,
            None => return Ok(()),
        },
    };
    let expected = checker.get_non_nullable_type(expected);
    // Why any other type that differs: only a record held directly as the record cannot be given
    // anything else by a store, while a container of arms read as a container of records can.
    typeudon_hir::ensure_supported!(
        own == expected
            || records.shared.is_empty()
            || records.readonly_boolean_holder(own, expected)
            // Why not a literal: each of its elements is checked as the expression it is, but a
            // spread copies a container the literal does not spell.
            || node.kind() == Kind::ArrayLiteralExpression
            || (node.kind() == Kind::ObjectLiteralExpression && !has_spread(node))
            // Why no comparison of what each holds: the same arms can stand at other places on the
            // two sides, and a store through one place puts a record that is no arm at another.
            || shared_layout_set(checker, records, udon_int, own).is_empty()
            || shared_layout_set(checker, records, udon_int, expected).is_empty()
            // Why both sides: a container of plain records read as a container of arms is the same
            // hazard the other way round.
            || [own, expected].into_iter().all(|ty| {
                holds_no_arm(checker, records, variants, udon_int, ty, &mut HashSet::default())
            }),
        "an arm of a discriminated union and a record that declares its discriminator as boolean do not stand in for each other"
    );
    // Why a record that declares a tag of the union as a type that is no literal of an arm is
    // refused whatever its layout: its value for the tag is not one that either arm has, so it
    // would be taken for the arm that has the layout. One that declares both literals (`boolean`)
    // is told by the header it is built with (`Valued`), which the layout of the arm it shares
    // has once the union holds it.
    let mut plain_arm = false;
    if let Some(view) = records
        .view_types
        .get(&expected)
        .and_then(|view| view_facts.views.get(view))
        && own.flags() != TypeFlags::Union
        && arm_variants(checker, records, variants, own, udon_int).is_empty()
        && !records.view_types.contains_key(&own)
    {
        let tags: Vec<(&String, &TagLiteral)> = variants
            .iter()
            .filter(|(shape, _)| view.implementations.contains_key(shape))
            .flat_map(|(_, own)| own.iter().map(|variant| (&variant.tag, &variant.literal)))
            .collect();
        plain_arm = true;
        for (tag, _) in &tags {
            let declared = checker.get_type_of_property_of_type_exported(own, tag);
            let Some(declared) = declared else {
                continue;
            };
            let count = TagDeclaration::resolve(checker, declared).and_then(|declaration| {
                declaration.in_domain(&|literal| {
                    tags.iter()
                        .any(|(name, held)| name == tag && *held == literal)
                })
            });
            typeudon_hir::ensure_supported!(
                count.is_some(),
                "an arm of a discriminated union and a record that declares its discriminator as boolean do not stand in for each other"
            );
            plain_arm &= count.is_some_and(|count| count > 1);
        }
    }
    let Some(shape) = shape else {
        return Ok(());
    };
    let own_arm = !arm_variants(checker, records, variants, own, udon_int).is_empty();
    // Each twin with whether it is an arm: a member of a view is one when its layout was
    // registered as an arm, the type that is expected otherwise by what it declares.
    // Why an arm held as a record of its own layout is no twin: the layout is shared only when no
    // store writes the discriminator (`written_tags`), so the arm keeps its header under the
    // record's type. Why a record held as an arm is one: the layout has the header of the arm,
    // which the record's discriminator may contradict.
    let twins: Vec<(ShapeId, bool)> = match records.view_types.get(&expected) {
        Some(view) => view_facts.views.get(view).map_or(Vec::new(), |view| {
            if view.implementations.contains_key(&shape) {
                // Why a record that is no arm is held as one only with a header of its own value:
                // the layout is the arm's, and so is its header, unless the object is built with
                // the header of the other literal.
                if own_arm || (plain_arm && valued_layout(records, variants, shape, valued)) {
                    Vec::new()
                } else {
                    vec![(shape, true)]
                }
            } else {
                view.implementations
                    .keys()
                    .map(|other| (*other, variants.contains_key(other)))
                    .collect()
            }
        }),
        None => records
            .shape(checker, expected, udon_int)
            .into_iter()
            .map(|other| {
                let arm = !arm_variants(checker, records, variants, expected, udon_int).is_empty();
                (other, arm)
            })
            .filter(|(other, arm)| *other != shape || (*arm && !own_arm))
            .collect(),
    };
    typeudon_hir::ensure_supported!(
        !twins.into_iter().any(|(other, other_arm)| {
            (other_arm || own_arm) && records.same_fields(shape, other)
        }),
        "an arm of a discriminated union and a record that declares its discriminator as boolean do not stand in for each other"
    );
    Ok(())
}
pub type Variants = HashMap<ShapeId, Vec<Variant>>;
type Unions = HashMap<(Vec<ShapeId>, String), crate::hir::ViewId>;
type ViewTags = HashMap<crate::hir::ViewId, Vec<String>>;
type ArmSets = Vec<ArmSet>;

/// The arms a registration found, and the layouts that its text holds under a value of their
/// discriminator.
#[derive(Clone, Debug, Default)]
pub struct ScannedUnions {
    /// The type nodes whose unions were given a view.
    nodes: HashSet<(Option<u32>, Option<u32>)>,
    variants: Variants,
    /// Whether a record shares the layout of an arm.
    shares_layouts: bool,
    valued: HashMap<ShapeId, Valued>,
}

impl ScannedUnions {
    /// Whether the scan that made this one checked every use, outside the body of the active
    /// instance, of what the instance found.
    // Why the types and not their layouts or views: a use is looked up by the type expected of it,
    // and `T | B` with an argument for `T` is another type than an alias of the same arms, or than
    // the union with a record of the same fields, though all of them have one view.
    // Why only the nodes that scan gave a view: it leaves out the unions that only a generic or an
    // unused function names, and a value held under one was not checked although the text names it.
    // Why not when a record shares the layout of an arm: a store between the two is refused by the
    // records their types hold, which are known only for the types laid out, and the arguments of a
    // call make types that only the instance lays out. Without a shared layout such a store is
    // between two layouts, which the checks of storage refuse.
    fn covers(
        &self,
        pending: &[(Option<P<Node>>, P<Type>)],
        variants: &Variants,
        shared: &HashSet<ShapeId>,
        source: &str,
    ) -> bool {
        let known: HashSet<P<Type>> = pending
            .iter()
            .filter(|(node, _)| {
                node.is_some_and(|node| {
                    self.nodes.contains(&source_span(node))
                        && !super::source::in_active_instance(node, source)
                })
            })
            .map(|(_, present)| *present)
            .collect();
        // Why of both: a body that writes the discriminator gives the two their own layouts in the
        // instance, while the text around it is lowered with the shared one.
        !self.shares_layouts
            && shared.is_empty()
            && pending.iter().all(|(_, present)| known.contains(present))
            && variants.iter().all(|(shape, own)| {
                self.variants
                    .get(shape)
                    .is_some_and(|known| own.iter().all(|variant| known.contains(variant)))
            })
    }
}

fn source_span(node: P<Node>) -> (Option<u32>, Option<u32>) {
    (node.global_pos(), node.global_end())
}
type ArmReads = HashMap<SourceOffset, ArmRead>;

#[allow(clippy::too_many_arguments)]
pub(super) fn collect(
    checker: &mut Checker,
    local_uses: &super::source::LocalBindingUses<'_>,
    read: &[P<Node>],
    records: &mut records::Records,
    host: &host_registry::HostRegistry,
    source: &str,
    checked: &mut CheckedSource,
    decisions: &mut layout_decisions::LayoutDecisions,
) -> Result<()> {
    let udon_int = host.core.udon_int;
    let nodes = local_uses.source_nodes();
    // Why a list per record: a record may be an arm of unions told apart by different properties, and
    // each of them asks for its own tag and literal.
    let (pending, arm_sets) = pending_unions(checker, read, records, udon_int, source)?;
    // Why the nodes outside generic declarations first: one inside is no use of the union that a
    // copy of that declaration can rely on (`ScannedUnions::covers`).
    let mut known = HashSet::default();
    let (generic, plain): (Vec<_>, Vec<_>) = pending
        .iter()
        .filter_map(|union| Some((union.node?, union.present)))
        .partition(|(node, _)| is_in_generic(*node));
    for (node, present) in plain.into_iter().chain(generic) {
        if known.insert(present) {
            decisions.keep(node);
        }
    }
    let named: Vec<_> = pending
        .iter()
        .map(|union| (union.node, union.present))
        .collect();
    let (variants, unions, view_tags) = register_unions(records, checked, pending)?;
    let mut valued: HashMap<ShapeId, Valued> = HashMap::default();
    // The reads of a field of an arm by a plain identifier, to dispatch once the layouts that hold
    // the arm are known.
    let mut arm_reads = ArmReads::default();
    if variants.is_empty() {
        return Ok(());
    }
    let skips = Skips {
        project: code_free::ProjectCode::collect(nodes),
        arrays: host.core.array_targets,
        library: &host.library,
    };
    let mut calls = CalledBodies::default();
    let mut literals = ContextualLiterals::default();
    macro_rules! scan {
        () => {
            Scan {
                checker: &mut *checker,
                records: &mut *records,
                checked: &mut *checked,
                udon_int,
                source,
                variants: &variants,
                unions: &unions,
                view_tags: &view_tags,
                valued: &mut valued,
                arm_reads: &mut arm_reads,
                skips: &skips,
                calls: &mut calls,
                literals: &mut literals,
                nodes,
            }
        };
    }
    // An instance gives the text only what it finds in its own declaration, and the registration
    // of the whole text refused what stands elsewhere and found the layouts it holds by value.
    // Why not when the instance has a union of its own: an argument can make a type a union told
    // apart by a tag that is none in the text as written, and what is held under it elsewhere (an
    // argument of the call) was never asked about.
    let scanned = crate::site::active_instance_number()
        .and(checked.object_facts.record_seed.as_ref())
        .map(|seed| &seed.unions)
        .filter(|scanned| scanned.covers(&named, &variants, &records.shared, source));
    let own_only = scanned.is_some();
    if let Some(scanned) = scanned {
        valued.clone_from(&scanned.valued);
    }
    let used: Vec<P<Node>> = nodes
        .iter()
        .copied()
        .filter(|&node| !own_only || super::source::in_active_instance(node, source))
        .collect();
    let fresh = tagged_literals::register(checker, &used, records, &variants, source, checked)?;
    for &node in &used {
        let literal = if fresh.contains_key(&node) {
            Ok(())
        } else {
            scan!().literal_node(node)
        };
        literal
            .and_then(|()| scan!().tag_read_node(node))
            .map_err(|error| crate::files::at_node(error, node))?;
    }
    records.scanned_unions = ScannedUnions {
        nodes: named
            .iter()
            .filter_map(|(node, _)| Some(source_span((*node)?)))
            .collect(),
        variants,
        shares_layouts: !records.shared.is_empty(),
        valued: valued.clone(),
    };
    checked.view_facts.arm_sets = arm_sets;
    checked.view_facts.arm_reads = arm_reads;
    checked.view_facts.valued = valued;
    arm_header_facts(&records.shapes, &mut checked.view_facts);
    Ok(())
}

/// The unions told apart by a literal tag that the nodes name, and the arms each one holds.
fn pending_unions(
    checker: &mut Checker,
    nodes: &[P<Node>],
    records: &mut records::Records,
    udon_int: Option<P<Type>>,
    source: &str,
) -> Result<(Vec<Pending>, ArmSets)> {
    let mut pending: Vec<Pending> = Vec::new();
    let mut arm_sets: ArmSets = Vec::new();
    let mut unions: Vec<(Option<P<Node>>, Union)> = nodes
        .iter()
        .filter_map(|node| Some((Some(*node), union(checker, *node, &records.arms)?)))
        .collect();
    for (ty, _) in &records.unwritten_unions {
        unions.extend(union_of(checker, *ty, true, &records.arms).map(|union| (None, union)));
    }
    for (
        node,
        Union {
            ty,
            present,
            arms,
            tag: name,
        },
    ) in unions
    {
        let Some(shapes) = arms
            .iter()
            .map(|(arm, _)| records.shape(checker, *arm, udon_int))
            .collect::<Option<Vec<ShapeId>>>()
        else {
            continue;
        };
        let distinct = shapes.iter().enumerate().all(|(index, shape)| {
            shapes[..index]
                .iter()
                .all(|before| !records.same_fields(*before, *shape))
        });
        // Why only a Boolean tag asks for distinct layouts: the arms of a string or number tag
        // keep the literal in their layout, so arms of the same other fields are two shapes.
        if !distinct && matches!(arms[0].1, TagLiteral::Boolean(_)) {
            let error = typeudon_hir::Unsupported::reject(
                "discriminated records require distinct physical layouts",
            );
            return Err(match node.map(source_span) {
                Some((Some(start), Some(end))) => typeudon_hir::in_construct(
                    error,
                    "type",
                    typeudon_hir::Origin {
                        start: tsrs_scanner::skip_trivia(source, start),
                        end,
                    },
                ),
                _ => error,
            });
        }
        let mut key = shapes.clone();
        key.sort();
        // Why the view is read and not made here: a record that holds the union as a field was
        // laid out with it, before any shape of the arms existed.
        let Some(view) = records.view_types.get(&present).copied() else {
            continue;
        };
        arm_sets.push(ArmSet {
            tag: name.clone(),
            arms: shapes
                .iter()
                .copied()
                .zip(arms.iter().map(|(_, literal)| literal.clone()))
                .collect(),
        });
        let mut tags = vec![(
            name.clone(),
            arms.iter().map(|(_, literal)| literal.clone()).collect(),
            true,
        )];
        if let [(a, _), (b, _)] = arms[..] {
            tags.extend(
                other_tags(checker, a, b, &name)
                    .into_iter()
                    .map(|(tag, arms)| {
                        (
                            tag,
                            arms.into_iter().map(|(_, literal)| literal).collect(),
                            false,
                        )
                    }),
            );
        }
        pending.push(Pending {
            node,
            present,
            ty,
            view,
            shapes,
            key,
            tags,
        });
    }
    Ok((pending, arm_sets))
}

/// Registers the tags and views of the pending unions after resolving which literals conflict.
fn register_unions(
    records: &mut records::Records,
    checked: &mut CheckedSource,
    pending: Vec<Pending>,
) -> Result<(Variants, Unions, ViewTags)> {
    let mut variants: Variants = HashMap::default();
    let mut unions: Unions = HashMap::default();
    let mut view_tags: ViewTags = HashMap::default();
    // Why the literals are gathered before any is registered: the layout of a record holds the
    // literal of the tag its union is told apart by and no other, so two records of one shape may
    // carry different literals of another property, and a tag that cannot be asked of the shape
    // is left to be an ordinary field.
    let mut literals: HashMap<(ShapeId, String), (Vec<TagLiteral>, bool)> = HashMap::default();
    for entry in &pending {
        for (tag, pair, primary) in &entry.tags {
            for (shape, literal) in entry.shapes.iter().zip(pair) {
                let (seen, was_primary) = literals.entry((*shape, tag.clone())).or_default();
                if !seen.contains(literal) {
                    seen.push(literal.clone());
                }
                *was_primary |= *primary;
            }
        }
    }
    let mut conflicts: HashSet<(ShapeId, String)> = HashSet::default();
    for (key, (seen, primary)) in literals {
        if seen.len() > 1 {
            typeudon_hir::ensure_supported!(
                !primary,
                "a record that is an arm of two unions told apart by different literals of one property is not supported"
            );
            conflicts.insert(key);
        }
    }
    for Pending {
        ty,
        view,
        shapes,
        key,
        tags,
        ..
    } in pending
    {
        for (name, pair, primary) in tags {
            if !primary
                && shapes
                    .iter()
                    .any(|shape| conflicts.contains(&(*shape, name.clone())))
            {
                continue;
            }
            unions.insert((key.clone(), name.clone()), view);
            view_tags.entry(view).or_default().push(name.clone());
            for (shape, literal) in shapes.iter().copied().zip(pair) {
                let own = variants.entry(shape).or_default();
                match own.iter_mut().find(|old| old.tag == name) {
                    Some(old) => old.primary |= primary,
                    None => own.push(Variant {
                        shape,
                        tag: name.clone(),
                        literal,
                        primary,
                    }),
                }
            }
        }
        records.view_types.insert(ty, view);
        checked
            .view_facts
            .views
            .entry(view)
            .or_insert_with(|| View {
                members: HashMap::default(),
                implementations: shapes
                    .iter()
                    .map(|shape| (*shape, HashMap::default()))
                    .collect(),
            });
    }
    Ok((variants, unions, view_tags))
}

/// What the nodes of the program say about the tags of a union: the state of one walk.
struct Scan<'a> {
    checker: &'a mut Checker,
    records: &'a mut records::Records,
    checked: &'a mut CheckedSource,
    udon_int: Option<P<Type>>,
    source: &'a str,
    variants: &'a Variants,
    unions: &'a Unions,
    view_tags: &'a ViewTags,
    valued: &'a mut HashMap<ShapeId, Valued>,
    arm_reads: &'a mut ArmReads,
    /// Whether an operand of a comparison can be left unevaluated.
    skips: &'a Skips<'a>,
    calls: &'a mut CalledBodies,
    literals: &'a mut ContextualLiterals,
    nodes: &'a [P<Node>],
}

/// What the test that stands for a comparison of a tag asks before it drops the other operand.
struct Skips<'a> {
    project: code_free::ProjectCode,
    arrays: arrays::Targets,
    library: &'a host_registry::LibraryDeclarations,
}

impl Scan<'_> {
    /// An object literal, a type predicate or a use of an arm that the tag decides.
    fn literal_node(self, node: P<Node>) -> Result<()> {
        let Scan {
            checker,
            records,
            checked,
            udon_int,
            source,
            variants,
            unions,
            valued,
            literals,
            nodes,
            ..
        } = self;
        if node.kind() == Kind::ObjectLiteralExpression {
            let raw_ty = crate::check::element_types::type_at(checker, node);
            let literal_arm = records.literal_arm(checker, node);
            let ty = literal_arm.unwrap_or(raw_ty);
            {
                for variant in arm_variants(checker, records, variants, ty, udon_int) {
                    let value = own_tag_initializer(checker, node, &variant.tag);
                    let actual = value.and_then(|value| literals.read(checker, nodes, value));
                    // Why a discriminator that is no literal of the arm still has a layout: the
                    // object is built with the header of the value it holds, so an arm typed
                    // `true` by an assertion is told by what it is. The other literal must be one
                    // the union has, which only a Boolean's type says: a string or number asserted
                    // to a literal may hold any other value.
                    typeudon_hir::ensure_supported!(
                        actual.as_ref() == Some(&variant.literal)
                            || value.is_some_and(|value| {
                                super::literal_reads::require_narrowed_literal(
                                    checker,
                                    value,
                                    source,
                                    checked,
                                    &variant.literal,
                                )
                            })
                            || (value.is_some()
                                && variant.primary
                                && valued_layout(records, variants, variant.shape, valued)),
                        "record discriminator requires its actual literal initializer"
                    );
                }
            }
        }
        if matches!(
            node.kind(),
            Kind::SpreadAssignment | Kind::ElementAccessExpression
        ) && let Some(receiver) = node.expression()
        {
            let ty = crate::check::element_types::type_at(checker, receiver);
            let ty = checker.get_non_nullable_type(ty);
            typeudon_hir::ensure_supported!(
                arm_variants(checker, records, variants, ty, udon_int).is_empty()
                    && !records
                        .view_types
                        .get(&ty)
                        .is_some_and(|id| unions.values().any(|v| v == id)),
                "discriminated records do not support spreads or computed access"
            );
        }
        if tsrs_ast::is_expression_node(node) {
            refuse_stand_in(
                checker,
                node,
                records,
                variants,
                &checked.view_facts,
                valued,
                udon_int,
            )?;
        }
        if node.kind() == Kind::Identifier
            && tsrs_ast::is_expression_node(node)
            && !node.parent().is_some_and(|parent| {
                parent.kind() == Kind::PropertyAccessExpression
                    && parent.as_property_access_expression().expression() == node
            })
        {
            let ty = crate::check::element_types::type_at(checker, node);
            if let Some(shape) = records.shape(checker, ty, udon_int)
                && !arm_variants(checker, records, variants, ty, udon_int).is_empty()
                && let Some(site) = crate::site::Site::of_tsrs_ident(source, node)
            {
                // Narrowing requests a projection; owned flow must certify it.
                checked.view_facts.variant_values.insert(site, shape);
            }
        }
        Ok(())
    }

    /// A read of a property of a value whose type is a union told apart by a tag, written
    /// `value.name` or as the key `name` of a pattern that reads `value`.
    fn tag_read_node(self, node: P<Node>) -> Result<()> {
        let Scan {
            checker,
            records,
            checked,
            udon_int,
            source,
            variants,
            unions,
            view_tags,
            arm_reads,
            skips,
            calls,
            nodes,
            ..
        } = self;
        let Some(PropertyRead {
            receiver,
            name: name_node,
            ty: received,
        }) = property_read(checker, node)
        else {
            return Ok(());
        };
        let access = (node.kind() == Kind::PropertyAccessExpression).then_some(node);
        let ty = checker.get_non_nullable_type(received);
        let shape = records.shape(checker, ty, udon_int);
        // Why only a pattern over a union: a pattern over one record is admitted by its fields.
        if access.is_none() && shape.is_some() {
            return Ok(());
        }
        // Why only views with a catalog: an interface view is named before this pass for record
        // layout, and its implementations are read after it; it is no union of these records.
        let view = records
            .view_types
            .get(&ty)
            .copied()
            .filter(|id| checked.view_facts.views.contains_key(id));
        let name = name_node.text();
        // Why the arms the type names: a value narrowed to some arms of a union has the view of
        // them all, and a field only those arms share is read from the arms it holds.
        let held: Option<HashSet<ShapeId>> = (ty.flags() == TypeFlags::Union).then(|| {
            ty.types()
                .to_vec()
                .into_iter()
                .filter_map(|arm| records.shape(checker, arm, udon_int))
                .collect()
        });
        // Why the tag of the view: an arm of two unions has a variant for each, and the union the
        // value is typed as is the one whose tag and literal the read asks about.
        let view_tags_of = view.and_then(|id| view_tags.get(&id));
        let own_arms = arm_variants(checker, records, variants, ty, udon_int);
        let mut candidates: Vec<_> = variants
            .values()
            .flatten()
            .filter(|v| {
                own_arms.iter().any(|own| std::ptr::eq(*own, *v))
                    || view.is_some_and(|id| {
                        view_tags_of.is_some_and(|tags| tags.contains(&v.tag))
                            && checked.view_facts.views[&id]
                                .implementations
                                .contains_key(&v.shape)
                    })
            })
            .collect();
        // Why by layout: the walk of a hash map moves with the identities, and a dispatch tests the
        // layouts in this order.
        candidates.sort_by_key(|v| v.shape);
        if candidates.is_empty() {
            return Ok(());
        }
        let tag = candidates.iter().any(|v| v.tag == name);
        let candidates: Vec<_> = if tag {
            candidates.into_iter().filter(|v| v.tag == name).collect()
        } else {
            candidates
        };
        if tag
            && candidates
                .iter()
                .any(|v| !matches!(v.literal, TagLiteral::Boolean(_)))
        {
            let siblings: Vec<ShapeId> = match (view, shape) {
                (Some(id), _) => checked.view_facts.views[&id]
                    .implementations
                    .keys()
                    .copied()
                    .collect(),
                (None, Some(shape)) => {
                    let mut pairs = unions
                        .keys()
                        .filter(|(shapes, tag)| tag == name && shapes.contains(&shape));
                    match (pairs.next(), pairs.next()) {
                        (Some((shapes, _)), None) => shapes.clone(),
                        // Why the arm alone only when nothing stored the receiver as a union: its own
                        // literal is known without asking a sibling, but the type of a field or
                        // variable declared as a union is narrowed by a test that a write through
                        // another reference does not undo, so the stored arm is asked.
                        _ => {
                            match declared_receiver(checker, node, receiver)?.and_then(|declared| {
                                stored_view(checker, records, &checked.view_facts, declared)
                            }) {
                                Some(id) => checked.view_facts.views[&id]
                                    .implementations
                                    .keys()
                                    .copied()
                                    .collect(),
                                None => vec![shape],
                            }
                        }
                    }
                }
                (None, None) => Vec::new(),
            };
            let mut siblings: Vec<&Variant> = siblings
                .iter()
                .filter_map(|shape| variants.get(shape))
                .flatten()
                .filter(|v| v.tag == name)
                .collect();
            siblings.sort_by_key(|v| v.shape);
            // Why the receiver's own arm is asked first: a value narrowed out of a view of another
            // union holds that arm, and the other arm of this pair may lie outside that view.
            if let (None, Some(shape)) = (view, shape) {
                siblings.sort_by_key(|v| v.shape != shape);
            }
            // Why the arm alone for a call: the type of a call is its declared return type, which
            // flow does not narrow, so it names the one arm the value holds, and asking the other
            // arms would evaluate the call again for each of them. Any other receiver, a field
            // for one, has a type that TypeScript narrows and a write through an alias does not
            // widen again, so it is asked at run time.
            let called = receiver
                .map(tsrs_ast::skip_parentheses)
                .filter(|receiver| receiver.kind() == Kind::CallExpression);
            if view.is_none()
                && shape.is_some()
                && let Some(receiver) = called
            {
                // Why a refusal when the callee may return another arm: the declared type is
                // all the lowering knows, and an overload, an assertion or a narrowed field in
                // the callee lets the value be an arm that the type does not name.
                typeudon_hir::ensure_supported!(
                    call_returns_declared_arm(
                        checker,
                        (calls, nodes),
                        receiver,
                        name,
                        &mut Vec::new()
                    ),
                    "a tag read of a call whose callee may return another arm of the union is unsupported"
                );
                siblings.truncate(1);
            }
            literal_tag_read(
                checker,
                skips,
                (node, name_node, received != ty),
                &siblings,
                source,
                checked,
            )?;
        } else if tag {
            typeudon_hir::ensure_supported!(
                !crate::check::is_written(node),
                "record discriminator writes are unsupported"
            );
            let truth = candidates
                .iter()
                .find(|v| v.literal == TagLiteral::Boolean(true))
                .map(|v| v.shape)
                .or_else(|| {
                    view.and_then(|id| {
                        variants
                            .values()
                            .flatten()
                            .find(|v| {
                                v.tag == name
                                    && v.literal == TagLiteral::Boolean(true)
                                    && checked.view_facts.views[&id]
                                        .implementations
                                        .contains_key(&v.shape)
                            })
                            .map(|v| v.shape)
                    })
                });
            // A concrete false variant uses its own header then negates below.
            let (shape, negate) = truth
                .map(|s| (s, false))
                .unwrap_or((candidates[0].shape, true));
            if let Some(start) = offset(name_node, source) {
                checked
                    .view_facts
                    .variant_reads
                    .insert(SourceOffset(start), (Read::Tag { shape }, negate));
            }
        } else if let Some(shape) = shape
            && let Some(field) = records.shapes[&shape]
                .fields
                .iter()
                .find(|field| field.name == name)
            && let Some(start) = offset(name_node, source)
        {
            // Why the declared type: a binding declared as the arm holds an object of that
            // layout and has no view to dispatch on, and only the pair of the union the binding
            // is declared as can hold it.
            let Some(receiver) = receiver else {
                return Ok(());
            };
            let declared_view = checker
                .get_symbol_at_location_exported(receiver)
                .map(|symbol| crate::check::element_types::symbol_type(checker, symbol))
                .map(|declared| checker.get_non_nullable_type(declared))
                .and_then(|declared| records.view_types.get(&declared).copied())
                .filter(|id| checked.view_facts.views.contains_key(id));
            if let Some(declared_view) = declared_view
                && is_plain_read(node, receiver, received == ty)
            {
                arm_reads.insert(
                    SourceOffset(start),
                    ArmRead {
                        shape,
                        field: field.identity,
                        name: name.to_string(),
                        view: declared_view,
                    },
                );
            }
            checked.view_facts.variant_reads.insert(
                SourceOffset(start),
                (
                    Read::Field {
                        shape,
                        field: field.identity,
                    },
                    false,
                ),
            );
        } else if shape.is_none()
            && view.is_some()
            && let Some(arms) = shared_field(
                &per_arm(&candidates)
                    .into_iter()
                    .filter(|variant| {
                        held.as_ref()
                            .is_none_or(|held| held.contains(&variant.shape))
                    })
                    .collect::<Vec<_>>(),
                records,
                name,
            )
            && let Some(start) = offset(name_node, source)
            && access.is_none_or(|access| is_plain_read_of(access, received == ty))
        {
            if let Some(view) = view
                && let Some(receiver) = receiver
            {
                hold_receiver(checker, receiver, view, source, checked);
            }
            checked
                .view_facts
                .variant_reads
                .insert(SourceOffset(start), (Read::Shared { arms }, false));
        } else if shape.is_none()
            && view.is_some()
            && let Some(arms) = shared_written_field(
                &per_arm(&candidates)
                    .into_iter()
                    .filter(|variant| {
                        held.as_ref()
                            .is_none_or(|held| held.contains(&variant.shape))
                    })
                    .collect::<Vec<_>>(),
                records,
                name,
            )
            && let Some(start) = offset(name_node, source)
            && let Some(receiver) = receiver
            && access.is_some()
            && is_plain_write(node, receiver, received == ty)
        {
            checked
                .view_facts
                .shared_writes
                .insert(SourceOffset(start), arms);
        }
        Ok(())
    }
}

impl ViewFacts {
    /// Header domain before HIR instance copying supplies the physical header identity.
    pub fn layout_header_domain(&self, shape: ShapeId) -> crate::hir::LayoutHeaders<&TagLiteral> {
        crate::hir::LayoutHeaders::new(
            crate::hir::HeaderId::of(shape),
            self.valued.get(&shape).map(|valued| &valued.own),
        )
    }
}

/// Names the headers of the objects of each arm, and dispatches the reads of an arm's field over
/// the layouts that hold the arm. Why computed from the inputs and not extended: which layouts are
/// valued is a fact of the whole program, which each copy of a generic declaration adds to.
fn arm_header_facts(shapes: &HashMap<ShapeId, RecordShape>, facts: &mut ViewFacts) {
    facts.arm_headers.clear();
    // Why after every node: a record held as an arm anywhere makes the layout valued for the whole
    // program, and a test of the arm must name the headers of every layout that holds its literal.
    for set in &facts.arm_sets {
        for own in &set.arms {
            let mut headers = vec![facts.layout_header_domain(own.0).primary()];
            for other in set.arms.iter().filter(|other| other.0 != own.0) {
                if let Some(header) = facts.layout_header_domain(other.0).alternate_for(&own.1) {
                    headers.push(header);
                }
            }
            let known = facts.arm_headers.entry(own.0).or_default();
            for header in headers {
                if !known.contains(&header) {
                    known.push(header);
                }
            }
        }
    }
    // Why a dispatch: an object of another layout holds this arm too, so the layout the read names
    // is only one of those the header may tell, and the field is read from the layout it has.
    for (&start, read) in &facts.arm_reads {
        let others: Vec<(ShapeId, u32)> = facts
            .arm_sets
            .iter()
            .flat_map(|set| {
                set.arms
                    .iter()
                    .filter(|own| own.0 == read.shape)
                    .flat_map(move |own| {
                        set.arms
                            .iter()
                            .filter(move |other| other.0 != own.0)
                            .map(move |other| (own, other))
                    })
            })
            .filter(|(own, other)| {
                facts
                    .layout_header_domain(other.0)
                    .alternate_for(&own.1)
                    .is_some()
            })
            .filter(|(_, other)| {
                facts
                    .views
                    .get(&read.view)
                    .is_some_and(|view| view.implementations.contains_key(&other.0))
            })
            .filter_map(|(_, other)| {
                let named = |shape: ShapeId| {
                    shapes[&shape]
                        .fields
                        .iter()
                        .find(|field| field.name == read.name)
                };
                let (found, own) = (named(other.0)?, named(read.shape)?);
                (own.ty == found.ty && own.optional == found.optional)
                    .then_some((other.0, found.identity))
            })
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        if let [(other, other_field)] = others[..] {
            let arms = vec![(read.shape, read.field), (other, other_field)];
            facts
                .variant_reads
                .insert(start, (Read::Shared { arms }, false));
        }
    }
}

impl CheckedSource {
    /// Takes what the registration of a copy of a generic declaration found about the layouts that
    /// hold arms. Why apart from the site tables: a layout is valued for the whole program, so a
    /// record that only the copy sees held as an arm changes the headers and the reads of the text
    /// too. Run after `merge_shapes` and `merge_instance`, which give the layouts, the views and
    /// the reads of the copy's body.
    pub fn merge_arm_layouts(&mut self, instance: &CheckedInstance) -> Result<()> {
        let from = &instance.facts.view_facts;
        let facts = &mut self.view_facts;
        // Why joined aside and kept only once every check passed: a caller may drop the copy and go
        // on, and a layout valued here without its headers derived takes the wrong arm.
        let mut arm_sets = facts.arm_sets.clone();
        for set in &from.arm_sets {
            if !arm_sets.contains(set) {
                arm_sets.push(set.clone());
            }
        }
        let mut valued = facts.valued.clone();
        for (&shape, found) in &from.valued {
            let known = valued.entry(shape).or_insert_with(|| found.clone());
            typeudon_hir::ensure_supported!(
                known.field == found.field && known.own == found.own,
                "an arm of a discriminated union and a record that declares its discriminator as boolean do not stand in for each other"
            );
        }
        // Why each union of a valued layout is asked again: the header of its objects is told by one
        // discriminator, and a union that only another registration saw may use another.
        let shapes = &self.object_facts.record_shapes;
        for set in &arm_sets {
            for (shape, literal) in &set.arms {
                let Some(valued) = valued.get(shape) else {
                    continue;
                };
                typeudon_hir::ensure_supported!(
                    valued.own == *literal
                        && shapes[shape]
                            .fields
                            .iter()
                            .any(|field| field.identity == valued.field && field.name == set.tag),
                    "an arm of a discriminated union and a record that declares its discriminator as boolean do not stand in for each other"
                );
            }
        }
        facts.arm_sets = arm_sets;
        facts.valued = valued;
        arm_header_facts(shapes, facts);
        let terms = &mut self.object_facts.record_header_terms;
        for (shape, incoming) in &instance.facts.object_facts.record_header_terms {
            let known = terms.entry(*shape).or_default();
            for term in incoming {
                if !known.contains(term) {
                    known.push(term.clone());
                }
            }
            known.sort();
        }
        Ok(())
    }
}
// Why the same type and not the same name alone: a write through the view has one type whichever
// arm holds it (a read may join, see `joined_shape_field`).
// Why one entry per arm: an arm has a variant for each tag its pair is told apart by, and a field
// the arms share does not depend on which of them is asked.
fn per_arm<'a>(candidates: &[&'a Variant]) -> Vec<&'a Variant> {
    let mut seen = HashSet::default();
    candidates
        .iter()
        .copied()
        .filter(|variant| seen.insert(variant.shape))
        .collect()
}
fn shared_written_field(
    candidates: &[&Variant],
    records: &records::Records,
    name: &str,
) -> Option<Vec<(ShapeId, u32)>> {
    shared_shape_field(candidates.iter().map(|v| v.shape), records, name, None)
}
fn shared_field(
    candidates: &[&Variant],
    records: &records::Records,
    name: &str,
) -> Option<Vec<(ShapeId, u32)>> {
    let shapes = candidates.iter().map(|v| v.shape);
    shared_shape_field(shapes.clone(), records, name, None)
        .or_else(|| joined_shape_field(shapes, records, name))
}
/// The field of each of `shapes` for a read, when their types differ only in what one cell can hold
/// beside each other: `null`, `undefined` and the primitive kinds of a mixed union. The read takes
/// the join of the arms. Why not any pair `join` accepts: it also widens a Single to a Number and a
/// class to its base, and the read of an arm converts neither.
fn joined_shape_field(
    shapes: impl ExactSizeIterator<Item = ShapeId>,
    records: &records::Records,
    name: &str,
) -> Option<Vec<(ShapeId, u32)>> {
    if shapes.len() < 2 {
        return None;
    }
    let fields = shapes
        .map(|shape| {
            let field = records
                .shapes
                .get(&shape)?
                .fields
                .iter()
                .find(|field| field.name == name)?;
            Some((shape, field))
        })
        .collect::<Option<Vec<_>>>()?;
    let (_, first) = fields.first()?;
    let joined = fields
        .iter()
        .try_fold(first.ty, |joined, (_, field)| joined.join(field.ty).ok())?;
    fields
        .iter()
        .all(|(_, field)| {
            field.optional == first.optional
                && (field.ty.payload.is_none()
                    || field.ty.payload == joined.payload
                    || matches!(joined.payload, Some(PayloadKind::Mixed(_))))
        })
        .then(|| {
            fields
                .iter()
                .map(|(shape, field)| (*shape, field.identity))
                .collect()
        })
}
pub(super) fn shared_shape_field(
    shapes: impl ExactSizeIterator<Item = ShapeId>,
    records: &records::Records,
    name: &str,
    required: Option<ValueType>,
) -> Option<Vec<(ShapeId, u32)>> {
    if shapes.len() < 2 {
        return None;
    }
    let mut first = None;
    let mut found = Vec::new();
    for shape in shapes {
        let field = records
            .shapes
            .get(&shape)?
            .fields
            .iter()
            .find(|field| field.name == name)?;
        let first = *first.get_or_insert((field.ty, field.optional));
        if (field.ty, field.optional) != first
            || required.is_some_and(|ty| field.ty != ty || field.optional)
        {
            return None;
        }
        found.push((shape, field.identity));
    }
    Some(found)
}
// Why only an identifier receiver that is read, for an arm's own field: the read asks the view which arm it holds and
// then reads the arm, so the receiver is evaluated twice and must not run code; a write, an
// update or a delete of the field has no arm to go to, and an absent receiver throws.
pub fn is_plain_read(node: P<Node>, receiver: P<Node>, present: bool) -> bool {
    receiver.kind() == Kind::Identifier && is_plain_read_of(node, present)
}

/// Records that a shared field read may keep `receiver` in a variable of `view`, so that what it
/// runs runs once and what is proven about its arm is proven of one value.
pub(super) fn hold_receiver(
    checker: &mut Checker,
    receiver: P<Node>,
    view: crate::hir::ViewId,
    source: &str,
    checked: &mut CheckedSource,
) {
    if receiver.kind() != Kind::Identifier
        && let Some(site) = crate::site::Site::of_tsrs_expr(source, receiver)
    {
        checked.view_facts.view_receivers.insert(site, view);
        // Why `this.a.b` is kept too: what is proven of a field's arm is proven of a chain from
        // a variable or of one field of `this`.
        let proven = stable_chain(checker, receiver)
            && !(receiver.kind() == Kind::PropertyAccessExpression
                && chain_root(receiver.as_property_access_expression().expression())
                    == Kind::ThisKeyword
                && receiver.as_property_access_expression().expression().kind()
                    != Kind::ThisKeyword);
        if !proven {
            checked.view_facts.evaluated_once.insert(site);
        }
    }
}

fn chain_root(mut link: P<Node>) -> Kind {
    while link.kind() == Kind::PropertyAccessExpression {
        link = link.as_property_access_expression().expression();
    }
    link.kind()
}

/// A variable or `this`, or a chain of plain record field reads from one: reading it again runs
/// nothing.
pub(super) fn stable_chain(checker: &mut Checker, receiver: P<Node>) -> bool {
    let mut link = receiver;
    loop {
        match link.kind() {
            Kind::Identifier | Kind::ThisKeyword => break,
            Kind::PropertyAccessExpression => {
                let access = link.as_property_access_expression();
                let plain_field = access.question_dot_token().is_none()
                    && checker
                        .get_symbol_at_location_exported(access.name())
                        .is_some_and(|symbol| {
                            !symbol.declarations().is_empty()
                                && symbol.declarations().iter().all(|declaration| {
                                    matches!(
                                        declaration.kind(),
                                        Kind::PropertySignature | Kind::PropertyDeclaration
                                    )
                                })
                        });
                if !plain_field {
                    return false;
                }
                link = access.expression();
            }
            _ => return false,
        }
    }
    true
}

pub(super) fn is_plain_read_of(node: P<Node>, present: bool) -> bool {
    present
        && !super::is_written(node)
        && node
            .as_property_access_expression()
            .question_dot_token()
            .is_none()
}

// Why the same receiver rule as a read: the write asks the view which arm it holds, then writes
// the arm, so the receiver is evaluated twice. Why not a delete: it has no arm to go to.
pub(super) fn is_plain_write(node: P<Node>, receiver: P<Node>, present: bool) -> bool {
    present
        && receiver.kind() == Kind::Identifier
        && node
            .as_property_access_expression()
            .question_dot_token()
            .is_none()
        && super::value_flow::write_of(node).is_some_and(|write| {
            // Why the target must be the direct child: a destructuring, parenthesised or
            // `for (... of ...)` target is lowered as a place, which has no arm to go to.
            !write.deletes && write.is_direct() && node.parent() == Some(write.node)
        })
}

// Why a test against a literal is told apart: a value of the union is a view, which has no field
// of its own for the tag, so reading the tag asks which arm the view holds and then names the
// arm's literal. A test of the tag against a literal is that question itself, which is also what
// narrows the value, and it is read once whatever the receiver is.
// Why not a nullable receiver: reading the tag of an absent value throws in ECMAScript, which
// the test of the arm does not.
/// The view the value of the declared type `declared` is stored as, which may hold an arm other
/// than the one its flow narrowed type names when something else wrote to it.
fn stored_view(
    checker: &mut Checker,
    records: &records::Records,
    view_facts: &super::ViewFacts,
    declared: P<Type>,
) -> Option<crate::hir::ViewId> {
    let declared = checker.get_non_nullable_type(declared);
    records
        .view_types
        .get(&declared)
        .copied()
        .filter(|id| view_facts.views.contains_key(id))
}
/// The receiver, name and receiver type of a property read: `value.name`, or the key of an
/// object pattern. A pattern in the head of a `for...of` has no receiver expression.
struct PropertyRead {
    receiver: Option<P<Node>>,
    name: P<Node>,
    ty: P<Type>,
}

/// The declared type of the value the property read `node` reads from, or a refusal where it is
/// not known.
fn declared_receiver(
    checker: &mut Checker,
    node: P<Node>,
    receiver: Option<P<Node>>,
) -> Result<Option<P<Type>>> {
    let declared =
        match receiver.map(|receiver| wrappers::skip_outer_expressions(receiver, wrappers::ANY)) {
            Some(receiver) => declared_types::declared_value(checker, receiver),
            None => node
                .parent()
                .and_then(|pattern| declared_types::pattern_value(checker, pattern)),
        };
    typeudon_hir::ensure_supported!(
        declared.is_some(),
        "a tag read of a value whose declared type is not known is unsupported"
    );
    Ok(declared)
}

fn property_read(checker: &mut Checker, node: P<Node>) -> Option<PropertyRead> {
    if node.kind() == Kind::PropertyAccessExpression {
        let member = node.as_property_access_expression();
        let receiver = member.expression();
        return Some(PropertyRead {
            receiver: Some(receiver),
            name: member.name(),
            ty: crate::check::element_types::type_at(checker, receiver),
        });
    }
    if node.kind() != Kind::BindingElement
        || node.as_binding_element().dot_dot_dot_token().is_some()
    {
        return None;
    }
    let pattern = node
        .parent()
        .filter(|parent| parent.kind() == Kind::ObjectBindingPattern)?;
    let declaration = pattern
        .parent()
        .filter(|parent| parent.kind() == Kind::VariableDeclaration)?;
    let name = node
        .property_name_or_name()
        .filter(|name| name.kind() == Kind::Identifier)?;
    let receiver = declaration.initializer();
    let ty = crate::check::element_types::type_at(checker, receiver.unwrap_or(pattern));
    Some(PropertyRead { receiver, name, ty })
}

fn literal_tag_read(
    checker: &mut Checker,
    skips: &Skips<'_>,
    (node, name, nullable): (P<Node>, P<Node>, bool),
    siblings: &[&Variant],
    source: &str,
    checked: &mut CheckedSource,
) -> Result<()> {
    typeudon_hir::ensure_supported!(
        !crate::check::is_written(node),
        "record discriminator writes are unsupported"
    );
    // Why the parentheses are skipped: `(p.type) === "b"` compares the same tag, and a test the
    // checker did not register would read the tag as a value and refuse the narrowed payload.
    let mut operand_node = node;
    operand_node = wrappers::outer(operand_node, wrappers::PARENTHESES);
    let test = operand_node
        .parent()
        .filter(|parent| parent.kind() == Kind::BinaryExpression)
        .and_then(|parent| {
            let binary = parent.as_binary_expression();
            let negate = match binary.operator_token().kind() {
                Kind::EqualsEqualsEqualsToken => false,
                Kind::ExclamationEqualsEqualsToken => true,
                _ => return None,
            };
            let (operand, other) = if binary.left() == operand_node {
                (Operand::MemberLeft, binary.right())
            } else {
                (Operand::MemberRight, binary.left())
            };
            // Why only what runs nothing: the test stands for the whole comparison.
            let literal = held_literal(checker, other).filter(|_| {
                skips
                    .project
                    .runs_none(checker, other, skips.arrays, skips.library)
            })?;
            let mut named = siblings.iter().filter(|v| v.literal == literal);
            let shape = named.next()?.shape;
            named
                .next()
                .is_none()
                .then_some((parent, shape, operand, negate))
        });
    // Why `?.` is admitted only when compared with a literal: the view test answers false for an
    // absent view, which is what `undefined === literal` is, and a tag read that is not compared
    // would have to produce the `undefined` itself.
    let chained = super::registration::in_optional_chain(node);
    typeudon_hir::ensure_supported!(
        if chained { test.is_some() } else { !nullable },
        "the discriminator of a union of records that may be absent is not supported"
    );
    let Some((binary, shape, operand, negate)) = test else {
        let read = match siblings {
            [] => typeudon_hir::bail_unsupported!(
                "the discriminator of a union of records is read through its arms"
            ),
            [only] => LiteralTagRead::Known((only.shape, only.literal.clone())),
            [tests @ .., fallback] => LiteralTagRead::Dispatch {
                tests: tests
                    .iter()
                    .map(|arm| (arm.shape, arm.literal.clone()))
                    .collect(),
                fallback: fallback.literal.clone(),
            },
        };
        if let Some(site) = crate::site::Site::of_tsrs(source, name) {
            checked.view_facts.variant_tag_values.insert(site, read);
        }
        return Ok(());
    };
    if let Some(site) = crate::site::Site::of_tsrs_expr(source, binary) {
        checked.view_facts.view_tests.insert(
            site,
            ViewTest {
                shapes: vec![shape],
                operand,
                negate,
                arms: true,
                stored: None,
                asked: None,
                by_keys: Vec::new(),
            },
        );
    }
    Ok(())
}
// Why one place: every storage boundary that refuses a type has to give the same answer, and a
// boundary that kept its own error would say a layout cannot be joined where this says why.
pub fn name_tagged_union(
    checker: &mut Checker,
    ty: P<Type>,
    records: &records::Records,
    udon_int: Option<P<Type>>,
    error: anyhow::Error,
) -> anyhow::Error {
    match stored_tagged_union(checker, ty, records, udon_int, &mut HashSet::default()) {
        Some(reason) => anyhow::anyhow!(crate::hir::Unsupported {
            shapes: Vec::new(),
            ask: None,
            reason,
            origin: crate::hir::Origin::default(),
        }),
        None => error,
    }
}

/// Whether the value `call` returns is of the type its signature declares: the callee is one
/// function with a body, and every returned expression comes from a form whose type is its
/// value's (see `declared_origin`).
fn call_returns_declared_arm(
    checker: &mut Checker,
    calls: (&mut CalledBodies, &[P<Node>]),
    call: P<Node>,
    tag: &str,
    visited: &mut Vec<P<Node>>,
) -> bool {
    // Why not an overload: its signature declares a narrower type than the body is checked to.
    let Some(declaration) = calls
        .0
        .of(checker, calls.1, call)
        .filter(|&body| checker.get_resolved_signature_exported(call).declaration() == Some(body))
    else {
        return false;
    };
    let Some(body) = declaration.body() else {
        return false;
    };
    // Why a visited set: a callee already being examined returns what its other returns return.
    if visited.contains(&declaration) {
        return true;
    }
    visited.push(declaration);
    let mut returned = Vec::new();
    if body.kind() == Kind::Block {
        let mut pending = vec![body];
        while let Some(node) = pending.pop() {
            if node.kind() == Kind::ReturnStatement {
                returned.extend(node.expression());
                continue;
            }
            node.for_each_child(&mut |child| {
                if !tsrs_ast::is_function_like_declaration(child) && !tsrs_ast::is_class_like(child)
                {
                    pending.push(child);
                }
                false
            });
        }
    } else {
        returned.push(body);
    }
    returned.into_iter().all(|expression| {
        declared_origin(checker, (&mut *calls.0, calls.1), expression, tag, visited)
    })
}

// Why a whitelist of forms: an assertion hidden behind a variable, a call or a conditional
// launders the type as well as one written in the return, and so does a parameter, a getter or a
// narrowed field, whose value comes from outside the callee; any such form is refused.
fn declared_origin(
    checker: &mut Checker,
    calls: (&mut CalledBodies, &[P<Node>]),
    mut expression: P<Node>,
    tag: &str,
    visited: &mut Vec<P<Node>>,
) -> bool {
    // A const assertion only freezes the type of the literal under it.
    while expression.kind() == Kind::ParenthesizedExpression
        || (matches!(
            expression.kind(),
            Kind::AsExpression | Kind::TypeAssertionExpression
        ) && tsrs_ast::is_const_assertion(expression))
    {
        expression = if expression.kind() == Kind::ParenthesizedExpression {
            expression.as_parenthesized_expression().expression()
        } else {
            let Some(inner) = expression.expression() else {
                return false;
            };
            inner
        };
    }
    match expression.kind() {
        Kind::NewExpression => true,
        Kind::ObjectLiteralExpression => own_tag_initializer(checker, expression, tag)
            .is_some_and(|value| held_literal::holds_only(checker, value, &|_| true)),
        Kind::ConditionalExpression => {
            let conditional = expression.as_conditional_expression();
            declared_origin(
                checker,
                (&mut *calls.0, calls.1),
                conditional.when_true(),
                tag,
                visited,
            ) && declared_origin(checker, calls, conditional.when_false(), tag, visited)
        }
        Kind::CallExpression => call_returns_declared_arm(checker, calls, expression, tag, visited),
        Kind::Identifier => {
            let Some(declaration) = checker
                .get_symbol_at_location_exported(expression)
                .and_then(|symbol| symbol.value_declaration())
            else {
                return false;
            };
            match declaration.kind() {
                Kind::VariableDeclaration => {
                    let constant = declaration
                        .parent()
                        .is_some_and(|list| list.flags().contains(tsrs_ast::NodeFlags::Const));
                    match declaration.initializer() {
                        Some(initializer) if constant => {
                            declared_origin(checker, calls, initializer, tag, visited)
                        }
                        _ => false,
                    }
                }
                _ => false,
            }
        }
        _ => false,
    }
}
