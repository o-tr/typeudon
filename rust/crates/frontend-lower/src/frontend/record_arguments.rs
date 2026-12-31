//! A record passed to a method of another behaviour.
//!
//! A shared parameter carries its existing descriptor. For copied parameters each
//! field travels in separate variables, and the receiver builds a fresh object.
//! The latter requires the handover proof in `handover::kept_parameters`.
use super::*;

/// v2 transports property membership separately from the value's definedness.
/// Only record tuples have a checked prefix. Their literals reject holes, fixed conversions
/// copy a dense prefix, and the sole writable optional tail updates length together with
/// presence. Deletion and direct length changes would need another transport.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Property {
    Always,
    Flag,
    Prefix(usize),
    Length,
}

/// One field of a record that one variable (or a few) carries: its variable is
/// `<parameter variable>__<index>`.
pub(super) struct Leaf {
    pub property: Property,
    pub name: String,
    pub identity: u32,
    pub index: usize,
    pub ty: h::ValueType,
}

/// A field that is a record of its own. Its fields are carried like those of the record that holds
/// it (`fields`), and a group that may be null has a Boolean variable of its own that says whether
/// it is there (`<parameter variable>__<flag>`).
pub(super) struct Group {
    pub property: Property,
    pub name: String,
    pub identity: u32,
    pub shape: h::ShapeId,
    pub ty: h::ValueType,
    pub flag: Option<usize>,
    pub fields: Vec<Field>,
}

/// A field that is an array of records. It crosses as columns, one fixed array per leaf of the
/// element record (and a flag column for a leaf that may be null or undefined), all of the length
/// of the array: the callee builds fresh records from the columns, element by element. The
/// variable of the column of leaf `n` is `<variable of this field>__<n>`, where this field's own
/// variable is `<parameter variable>__<index>`: the leaves of an element are numbered from zero.
/// Why no column of holes: an array of records is a reference array, whose storage is dense (a
/// hole of one cannot be held, `ArrayDensity::for_element`).
pub(super) struct Rows {
    pub name: String,
    pub identity: u32,
    pub ty: h::ValueType,
    pub shape: h::ShapeId,
    pub index: usize,
    pub fields: Vec<Field>,
}

/// A field of a record in the order of its declaration.
pub(super) enum Field {
    Leaf(Leaf),
    Group(Group),
    Rows(Rows),
}

impl Field {
    pub fn property(&self) -> Property {
        match self {
            Self::Leaf(leaf) => leaf.property,
            Self::Group(group) => group.property,
            Self::Rows(_) => Property::Always,
        }
    }

    pub fn property_variable(&self, base: &str) -> Option<String> {
        let index = match self {
            Self::Leaf(leaf) if leaf.property == Property::Flag => leaf.index,
            Self::Group(group) if group.property == Property::Flag => {
                group.flag.expect("optional group has a flag")
            }
            _ => return None,
        };
        Some(format!("{}{}", variable(base, index), PROPERTY_SUFFIX))
    }

    pub fn name(&self) -> &str {
        match self {
            Self::Leaf(leaf) => &leaf.name,
            Self::Group(group) => &group.name,
            Self::Rows(rows) => &rows.name,
        }
    }
    pub fn identity(&self) -> u32 {
        match self {
            Self::Leaf(leaf) => leaf.identity,
            Self::Group(group) => group.identity,
            Self::Rows(rows) => rows.identity,
        }
    }
}

/// Whether an array of records is among the fields, including under a group.
fn contains_rows(fields: &[Field]) -> bool {
    fields.iter().any(|field| match field {
        Field::Rows(_) => true,
        Field::Group(group) => contains_rows(&group.fields),
        Field::Leaf(_) => false,
    })
}

/// A leaf of the element of an array, with the fields to read from the element to reach it: each
/// is the record that holds the next field and the field's identity, the leaf's own last.
pub(super) struct ElementLeaf<'a> {
    pub path: Vec<(h::ShapeId, u32)>,
    pub leaf: &'a Leaf,
}

/// The leaves of the element record `shape` in the order of their variables.
pub(super) fn element_leaves<'a>(shape: h::ShapeId, fields: &'a [Field]) -> Vec<ElementLeaf<'a>> {
    fn collect<'a>(
        shape: h::ShapeId,
        fields: &'a [Field],
        prefix: &[(h::ShapeId, u32)],
        found: &mut Vec<ElementLeaf<'a>>,
    ) {
        for field in fields {
            let mut path = prefix.to_vec();
            path.push((shape, field.identity()));
            match field {
                Field::Leaf(leaf) => found.push(ElementLeaf { path, leaf }),
                Field::Group(group) => collect(group.shape, &group.fields, &path, found),
                // The columns of an array of records inside the element are its own.
                Field::Rows(_) => {}
            }
        }
    }
    let mut found = Vec::new();
    collect(shape, fields, &[], &mut found);
    found
}

/// An array of records inside the element of another, with the fields to read from the element
/// to reach it (the array's own last).
pub(super) struct ElementRows<'a> {
    pub path: Vec<(h::ShapeId, u32)>,
    pub rows: &'a Rows,
}

/// The arrays of records inside the element record `shape`, in the order of their declaration.
pub(super) fn element_rows<'a>(shape: h::ShapeId, fields: &'a [Field]) -> Vec<ElementRows<'a>> {
    fn collect<'a>(
        shape: h::ShapeId,
        fields: &'a [Field],
        prefix: &[(h::ShapeId, u32)],
        found: &mut Vec<ElementRows<'a>>,
    ) {
        for field in fields {
            let mut path = prefix.to_vec();
            path.push((shape, field.identity()));
            match field {
                Field::Rows(rows) => found.push(ElementRows { path, rows }),
                Field::Group(group) => collect(group.shape, &group.fields, &path, found),
                Field::Leaf(_) => {}
            }
        }
    }
    let mut found = Vec::new();
    collect(shape, fields, &[], &mut found);
    found
}

/// What carries one field of a record.
pub(super) enum LeafCarrier {
    /// A scalar, string or Unity reference, or a scalar that may be null (a value and a flag).
    Parameter(catalog::ParameterCarrier),
    /// An array of scalars, which crosses as the fixed Udon array of its positions and the fixed
    /// Boolean array that says which of them hold an element (the others are holes): the caller
    /// copies the JavaScript array into the two and the callee copies them back into a fresh one,
    /// so the two heaps never share an array.
    Array(catalog::CarriedArray),
    /// A scalar or string that may be undefined (an optional field): the
    /// variable of the present value, with the literal it holds while the field is undefined, and
    /// a presence flag (`catalog::carried_optional`).
    Optional {
        /// The variable of the present value, as `catalog::carried` describes it.
        value: catalog::ParameterCarrier,
        absent: h::Literal,
    },
    /// An array of scalars that may be undefined: the fixed arrays as `Array` carries them (of an
    /// empty array while the field is undefined) and a presence flag.
    OptionalArray(catalog::CarriedArray),
    NullableOptional(catalog::ParameterCarrier),
}

/// `ty` without `undefined`: what an optional field holds when it is present.
pub(super) fn present(ty: h::ValueType) -> h::ValueType {
    h::ValueType {
        undefined: false,
        ..ty
    }
}

pub(super) fn leaf_carrier(ty: h::ValueType) -> Option<LeafCarrier> {
    if ty.undefined && !ty.null {
        let present = present(ty);
        if let Some(kind) = catalog::carried_flat_array(present) {
            return Some(LeafCarrier::OptionalArray(kind));
        }
        let (variable, initializer, coalesce, absent) = catalog::carried_optional(ty)?;
        return Some(LeafCarrier::Optional {
            value: catalog::ParameterCarrier::One(variable, initializer, coalesce),
            absent,
        });
    }
    if ty.undefined && ty.null {
        return catalog::carried_parameter(present(ty)).map(LeafCarrier::NullableOptional);
    }
    catalog::carried_parameter(ty)
        .map(LeafCarrier::Parameter)
        .or_else(|| catalog::carried_flat_array(ty).map(LeafCarrier::Array))
}

/// The fields of the record `ty` in the order of its layout, when every one is carried by a
/// variable of its own (a scalar that may be null takes a value and a flag, as a parameter does,
/// and so does a field that may be undefined) or is a record that is carried the same way.
/// Property membership follows the same plan for scalar variables and columns.
/// A class, which may have methods and an identity a copy cannot carry, is not a record.
pub(super) fn leaves(
    facts: &check::ObjectFacts,
    ty: h::ValueType,
) -> Option<(h::ShapeId, Vec<Field>)> {
    if ty.nullable() || ty.undefined {
        return None;
    }
    let Some(h::PayloadKind::Object(shape)) = ty.payload else {
        return None;
    };
    let fields = fields_of(facts, shape, &mut vec![shape], &mut 0, Position::default())?;
    Some((shape, fields))
}

/// Where a record is: `element` is set for the record that an array holds, whose fields travel as
/// columns (each must be one scalar, `column_plan`, or a record of such), and `guarded` for one
/// that is read only when a flag says it is there. Why an array of records is not carried under
/// a flag: the callee builds its elements in statements before the record that holds them, and
/// the columns of a record that is not there are what an earlier call left.
#[derive(Clone, Copy, Default)]
struct Position {
    element: bool,
    guarded: bool,
}

/// The fields of the record `shape`; `open` are the records that hold it, which a record that
/// contains itself would repeat without end, and `next` numbers the variables.
fn fields_of(
    facts: &check::ObjectFacts,
    shape: h::ShapeId,
    open: &mut Vec<h::ShapeId>,
    next: &mut usize,
    position: Position,
) -> Option<Vec<Field>> {
    let Position { element, guarded } = position;
    if facts.source_object_shapes.contains(&shape)
        || facts.source_constructed_shapes.contains(&shape)
        || facts.behaviour_shapes.contains(&shape)
        || facts.widened_shapes.contains(&shape)
    {
        return None;
    }
    let record = facts.record_shapes.get(&shape)?;
    if record.fields.is_empty() {
        return None;
    }
    record
        .fields
        .iter()
        .map(|field| {
            let property = match field.role {
                check::FieldRole::TupleOptional(index) => Property::Prefix(index),
                check::FieldRole::TupleLength => Property::Length,
                check::FieldRole::Declared | check::FieldRole::TupleRest => {
                    if field.optional {
                        Property::Flag
                    } else {
                        Property::Always
                    }
                }
            };
            if let Some(h::PayloadKind::Object(nested)) = field.ty.payload
                && (!field.may_be_absent() || field.ty.undefined)
                && !(field.ty.null && field.ty.undefined)
            {
                // A record that may be null or undefined has a flag of its own; one that may be
                // both would need a second state, which no variable of the layout carries.
                let absent = field.ty.null || field.ty.undefined;
                if open.contains(&nested) || (element && absent) {
                    return None;
                }
                let flag = absent.then(|| {
                    *next += 1;
                    *next - 1
                });
                open.push(nested);
                let fields = fields_of(
                    facts,
                    nested,
                    open,
                    next,
                    Position {
                        element,
                        guarded: guarded || absent,
                    },
                );
                open.pop();
                return Some(Field::Group(Group {
                    property,
                    name: field.name.clone(),
                    identity: field.identity,
                    shape: nested,
                    ty: field.ty,
                    flag,
                    fields: fields?,
                }));
            }
            if let Some(h::PayloadKind::Array(h::ArrayElementKind::Object(nested))) =
                field.ty.payload
            {
                // An array of records that may be null or undefined, or that sits under a record
                // that may be null, is not carried: the callee builds the elements first.
                if guarded
                    || field.may_be_absent()
                    || field.ty.nullable()
                    || field.ty.undefined
                    || open.contains(&nested)
                {
                    return None;
                }
                let index = *next;
                *next += 1;
                open.push(nested);
                let fields = fields_of(
                    facts,
                    nested,
                    open,
                    &mut 0,
                    Position {
                        element: true,
                        guarded: false,
                    },
                );
                open.pop();
                return Some(Field::Rows(Rows {
                    name: field.name.clone(),
                    identity: field.identity,
                    ty: field.ty,
                    shape: nested,
                    index,
                    fields: fields?,
                }));
            }
            ((!field.may_be_absent() || field.ty.undefined)
                && leaf_carrier(field.ty).is_some()
                && (!element || column_plan(field.ty).is_some()))
            .then(|| {
                *next += 1;
                Field::Leaf(Leaf {
                    property,
                    name: field.name.clone(),
                    identity: field.identity,
                    index: *next - 1,
                    ty: field.ty,
                })
            })
        })
        .collect()
}

/// How a leaf of the record that an array holds travels as columns: the fixed array of its values
/// and, for a leaf that may be null or undefined, the Boolean array that says which elements have
/// one (`PRESENCE_SUFFIX`).
#[derive(Clone)]
pub(super) struct ColumnPlan {
    pub kind: h::NativeArrayKind,
    /// The leaf is an array of the element: its arrays are joined end to end in the variables
    /// of the leaf (`catalog::CarriedArray`), and a column of counts says how long each one is.
    /// `kind` is then the kind of the counts, and the arrays' own kind is `carried`.
    pub carried: Option<catalog::CarriedArray>,
    /// The literal that stands in the column of values while the leaf is absent, and the literal
    /// the callee reads for it: `null` or `undefined`.
    pub absent: Option<(h::Literal, h::Literal)>,
}

impl ColumnPlan {
    /// The literal that a read of a position past the end of the column takes: the position is
    /// always in range, and only a read the backend cannot prove so needs a value that is not
    /// `undefined`.
    pub fn filler(&self) -> h::Literal {
        match self.kind {
            h::NativeArrayKind::Boolean => h::Literal::Boolean(false),
            h::NativeArrayKind::String => h::Literal::String(String::new()),
            h::NativeArrayKind::BigInt => {
                h::Literal::BigInt(h::literals::BigIntLiteral::from_i128(0))
            }
            h::NativeArrayKind::Int32 => h::Literal::Int32(0),
            _ => h::Literal::Number(0.0),
        }
    }
}

/// The column plan of a leaf of type `ty`: a number, boolean, string, `UdonInt` or `bigint`
/// that may be null or undefined, but not both. What has no plan is not carried inside an array
/// of records, and an array that holds one is refused where it is passed.
pub(super) fn column_plan(ty: h::ValueType) -> Option<ColumnPlan> {
    // An array of numbers, booleans, strings, bigints or `UdonInt`s that is always there.
    if let Some(carried @ catalog::CarriedArray::Scalars(_)) = catalog::carried_array(ty) {
        return Some(ColumnPlan {
            kind: h::NativeArrayKind::Number,
            carried: Some(carried),
            absent: None,
        });
    }
    // An array that may be undefined: its counts and joined arrays as above (an absent array has
    // none) and a flag column that says which elements have one. The stand-in of `absent` is
    // unused: the caller writes an empty array for it, which no literal spells.
    if ty.undefined
        && !ty.null
        && let Some(carried @ catalog::CarriedArray::Scalars(_)) =
            catalog::carried_array(present(ty))
    {
        return Some(ColumnPlan {
            kind: h::NativeArrayKind::Number,
            carried: Some(carried),
            absent: Some((h::Literal::Undefined, h::Literal::Undefined)),
        });
    }
    let Some(h::PayloadKind::Scalar(scalar)) = ty.payload else {
        return None;
    };
    let kind = match scalar {
        h::ScalarKind::Number => h::NativeArrayKind::Number,
        h::ScalarKind::Boolean => h::NativeArrayKind::Boolean,
        h::ScalarKind::String => h::NativeArrayKind::String,
        h::ScalarKind::BigInt => h::NativeArrayKind::BigInt,
        h::ScalarKind::UdonInt => h::NativeArrayKind::Int32,
        _ => return None,
    };
    let absent = match (ty.null, ty.undefined) {
        (false, false) => None,
        (true, true) => return None,
        (null, _) => {
            let stand_in = match scalar {
                h::ScalarKind::String => h::Literal::String(String::new()),
                h::ScalarKind::BigInt => {
                    h::Literal::BigInt(h::literals::BigIntLiteral::from_i128(0))
                }
                _ => catalog::default_literal(scalar)?,
            };
            let read = if null {
                h::Literal::Null
            } else {
                h::Literal::Undefined
            };
            Some((stand_in, read))
        }
    };
    Some(ColumnPlan {
        kind,
        carried: None,
        absent,
    })
}

/// How a parameter of one type crosses a behaviour boundary, derived from the type alone.
/// Both programs derive it, so admission, the signature spelling, the call site's writes and the
/// callee's reads cannot disagree about which variables a value takes.
pub(super) enum Layout {
    /// A scalar, string or Unity reference in one variable, or a nullable scalar in two.
    Value(catalog::ParameterCarrier),
    /// A scalar or string that may be undefined, and a presence flag.
    Optional(catalog::ParameterCarrier),
    Array(catalog::CarriedArray),
    /// The original array or shared record in one wire variable.
    Reference(h::ValueType),
    /// The actual remote allocation and its owning Behaviour travel together.
    OwnerReference {
        view: h::ViewId,
        nullable: bool,
    },
    /// A record, field by field; `nullable` adds the record's own presence flag.
    Record {
        shape: h::ShapeId,
        fields: Vec<Field>,
        nullable: bool,
    },
    /// An array of records, as columns.
    Rows(Rows),
}

/// What crossing can do to locally addressable aggregate storage.
/// An owner handle delegates operations to its owner without exposing
/// the owner's storage to a direct write in the other program.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum StorageEffect {
    NoLocalStorage,
    Copy,
    ForeignElementWrites,
}

impl Layout {
    pub(super) fn storage_effect(&self) -> StorageEffect {
        match self {
            Self::Array(_) | Self::Record { .. } | Self::Rows(_) => StorageEffect::Copy,
            Self::Reference(_) => StorageEffect::ForeignElementWrites,
            Self::Value(_) | Self::Optional(_) | Self::OwnerReference { .. } => {
                StorageEffect::NoLocalStorage
            }
        }
    }
}

/// The layout of a parameter of type `ty`, or `None` when no copy of it means the same.
pub(super) fn layout(facts: &check::ObjectFacts, ty: h::ValueType) -> Option<Layout> {
    match value_layout(facts, ty)? {
        Layout::Array(catalog::CarriedArray::Scalars(h::NativeArrayKind::Number)) => {
            Some(Layout::Reference(ty))
        }
        // Keep the original root too: a peer replacing a child must change
        // what every holder of the parent reads. The checked record order
        // is the physical order of ReadyField::ConstructedValue. Only
        // required untagged cells fit it. Scalar-only records need no
        // child storage proof, but both sides must use identical cells.
        Layout::Record {
            shape,
            fields,
            nullable: false,
        } if !facts.tuple_shapes.contains(&shape)
            && facts.record_header_contract(shape).is_none()
            && (fields.iter().all(|field| shared_array_field(facts, field))
                || fields.iter().all(fixed_scalar_field)) =>
        {
            Some(Layout::Reference(ty))
        }
        form => Some(form),
    }
}

// These cells have one fixed physical type. A Number can have local
// range specializations, and optional slots need a separate tag proof.
fn fixed_scalar_field(field: &Field) -> bool {
    matches!(field, Field::Leaf(leaf)
        if leaf.property == Property::Always
            && !leaf.ty.null
            && !leaf.ty.undefined
            && matches!(leaf.ty.payload,
                Some(h::PayloadKind::Scalar(h::ScalarKind::Boolean | h::ScalarKind::UdonInt))))
}

fn shared_array_field(facts: &check::ObjectFacts, field: &Field) -> bool {
    let Field::Leaf(leaf) = field else {
        return false;
    };
    leaf.property == Property::Always
        && matches!(leaf.ty.payload, Some(h::PayloadKind::Array(_)))
        && matches!(layout(facts, leaf.ty), Some(Layout::Reference(_)))
}

pub(super) fn value_layout(facts: &check::ObjectFacts, ty: h::ValueType) -> Option<Layout> {
    if let Some(h::PayloadKind::View(view)) = ty.payload
        && !ty.undefined
        && facts.owner_reference_views.contains_key(&view)
    {
        return Some(Layout::OwnerReference {
            view,
            nullable: ty.null,
        });
    }
    if let Some((variable, initializer, coalesce, _)) = catalog::carried_optional(ty) {
        return Some(Layout::Optional(catalog::ParameterCarrier::One(
            variable,
            initializer,
            coalesce,
        )));
    }
    if let Some(carrier) = catalog::carried_parameter(ty) {
        return Some(Layout::Value(carrier));
    }
    if let Some(kind) = catalog::carried_array(ty) {
        return Some(Layout::Array(kind));
    }
    if let Some(kind) = catalog::carried_reference(ty).filter(|_| !ty.null) {
        return Some(Layout::Reference(h::ValueType::native_array(kind)));
    }
    if let Some((shape, fields, nullable)) = parameter_leaves(facts, ty) {
        return Some(Layout::Record {
            shape,
            fields,
            nullable,
        });
    }
    parameter_rows(facts, ty).map(Layout::Rows)
}

/// The fields of a record parameter and whether the record itself may be null. A record that may
/// be null takes the variables of its fields and a flag that says whether it is there
/// (`<parameter variable>__typeudon_present`): the caller writes the fields only of a record that
/// is, and the callee builds its object only then.
fn parameter_leaves(
    facts: &check::ObjectFacts,
    ty: h::ValueType,
) -> Option<(h::ShapeId, Vec<Field>, bool)> {
    let (shape, fields) = leaves(facts, h::ValueType { null: false, ..ty })?;
    // The callee builds the elements of an array of records before the record that holds them.
    if ty.null && contains_rows(&fields) {
        return None;
    }
    Some((shape, fields, ty.null))
}

/// The columns of an array of records that a parameter is: the array is always there (a parameter
/// that may be null or undefined is not carried, as a field of a record is not), and its columns
/// are named from the parameter's own variable (`<parameter variable>__<n>`).
pub(super) fn parameter_rows(facts: &check::ObjectFacts, ty: h::ValueType) -> Option<Rows> {
    if ty.nullable() || ty.undefined {
        return None;
    }
    let Some(h::PayloadKind::Array(h::ArrayElementKind::Object(shape))) = ty.payload else {
        return None;
    };
    let fields = fields_of(
        facts,
        shape,
        &mut vec![shape],
        &mut 0,
        Position {
            element: true,
            guarded: false,
        },
    )?;
    Some(Rows {
        name: String::new(),
        identity: 0,
        ty,
        shape,
        index: 0,
        fields,
    })
}

/// How a result crosses a behaviour boundary by copy: the layout a parameter of the type has. A
/// copy requires the provider's separate ownership decision; a layout never grants it.
pub(super) struct ResultLayout {
    pub form: Layout,
    /// An object or array that may be null has a presence variable around its whole layout, which
    /// the caller tests before it reads or builds any part of the copy.
    pub presence: bool,
}

impl ResultLayout {
    /// The leaves of a record that is always there and holds only values one variable each
    /// carries. Such a copy shares nothing below its root.
    pub(super) fn flat_leaves(&self) -> Option<Vec<&Leaf>> {
        let Layout::Record { fields, .. } = &self.form else {
            return None;
        };
        if self.presence {
            return None;
        }
        fields
            .iter()
            .map(|field| match field {
                Field::Leaf(leaf) if catalog::carried_parameter(leaf.ty).is_some() => Some(leaf),
                _ => None,
            })
            .collect()
    }
}

/// The caller and provider choose the same wire representation from their checked result type.
pub(super) fn result_layout(facts: &check::ObjectFacts, ty: h::ValueType) -> Option<ResultLayout> {
    // Why only a result that may be null: a callee that never ran leaves the variable null,
    // and a caller of a result that is always there would need an exception the author did not
    // write.
    if let Some(kind) = catalog::carried_reference(ty) {
        return ty.null.then_some(ResultLayout {
            form: Layout::Reference(h::ValueType::native_array(kind)),
            presence: false,
        });
    }
    if ty.null
        && let Some(form) = value_layout(facts, h::ValueType { null: false, ..ty })
        && form.storage_effect() == StorageEffect::Copy
    {
        return Some(ResultLayout {
            form,
            presence: true,
        });
    }
    value_layout(facts, ty)
        .filter(|form| !matches!(form, Layout::OwnerReference { .. }))
        .map(|form| ResultLayout {
            form,
            presence: false,
        })
}

/// The pair uses the same parameter root on both sides of the typed ABI.
pub(super) fn owner_reference_variables(base: &str) -> (String, String) {
    (
        format!("{base}__typeudon_owner"),
        format!("{base}__typeudon_allocation"),
    )
}

pub(super) fn result_presence_variable(base: &str) -> String {
    format!("{base}{}", catalog::PRESENCE_SUFFIX)
}

/// Both sides spell the nullable envelope in the result fragment: a caller
/// expecting it must not read a presence slot from a present-only export.
pub(super) fn result_kind_name(facts: &check::ObjectFacts, ty: h::ValueType) -> String {
    let Some(result) = result_layout(facts, ty) else {
        return parameter_kind(facts, ty, false).0;
    };
    let mut kind = result.form.kind(
        facts,
        h::ValueType {
            null: ty.null && !result.presence,
            ..ty
        },
    );
    if result.presence || matches!(result.form, Layout::Reference(_)) {
        kind.push('?');
    }
    kind
}

/// The variable of leaf `index` of the parameter variable `base`. A name built from the field
/// names would be ambiguous (`{ a__b, a: { b } }`), so the position is what names it.
pub(super) const PROPERTY_SUFFIX: &str = "__typeudon_own";
pub(super) const DEFINED_SUFFIX: &str = "__typeudon_defined";

pub(super) fn variable(base: &str, index: usize) -> String {
    format!("{base}__{index}")
}

/// Ownership is a property of a copied aggregate. Neither a scalar nor a
/// reference that already preserves identity needs the caller's last use.
pub(super) fn parameter_kind(
    facts: &check::ObjectFacts,
    ty: h::ValueType,
    owns: bool,
) -> (String, bool) {
    let Some(form) = layout(facts, ty) else {
        return (assembly::kind_name(ty), false);
    };
    let mut kind = form.kind(facts, ty);
    if owns && form.storage_effect() == StorageEffect::Copy {
        kind.push('!');
    }
    let leaves = matches!(form, Layout::Array(carrier) if carrier.copy_target().scalar_array_transfer() == Some(h::ScalarArrayTransfer::SentLeaves));
    (kind, leaves)
}

/// The kind of the fields of a record in braces, a nested record in braces of its own and followed
/// by `?` when it may be null.
fn fields_kind(fields: &[Field]) -> String {
    describe_fields(fields, None)
}

fn describe_fields(fields: &[Field], shared: Option<&check::ObjectFacts>) -> String {
    let fields: Vec<_> = fields
        .iter()
        .map(|field| {
            let name = field.name();
            let length = name.encode_utf16().count();
            let kind = match field {
                Field::Group(group) => {
                    let nested = fields_kind(&group.fields);
                    // `?` for a record that may be null and `~` for one that may be undefined,
                    // as for a scalar field: the callee reads other literals for the two.
                    match (group.flag.is_some(), group.ty.undefined) {
                        (true, true) => nested + "~",
                        (true, false) => nested + "?",
                        _ => nested,
                    }
                }
                // The kind of the element in brackets: the columns are named by the position of
                // each leaf, so a reordered or retyped element must fail the check.
                Field::Rows(rows) => format!("[{}]", fields_kind(&rows.fields)),
                Field::Leaf(leaf) => {
                    if let Some(facts) = shared {
                        layout(facts, leaf.ty)
                            .expect("checked shared field")
                            .kind(facts, leaf.ty)
                    } else {
                        // `~` marks a field that may be undefined. It travels in the variables of a
                        // field that may be null (`?`), so the two must not be spelled alike.
                        let mut kind = assembly::kind_name(present(leaf.ty));
                        // `[_]` is an array that travels with its holes. An artifact built while a
                        // record's array travelled alone (`[]`) reads and writes other variables.
                        if matches!(leaf.ty.payload, Some(h::PayloadKind::Array(_))) {
                            kind = kind.replace("[]", "[_]");
                        }
                        if leaf.ty.undefined {
                            kind.push('~');
                        }
                        kind
                    }
                }
            };
            format!(
                "{length}.{name}={kind}{}",
                if field.property() == Property::Flag {
                    "^"
                } else {
                    ""
                }
            )
        })
        .collect();
    format!("{{{}}}", fields.join(","))
}

/// The spelling of a reference that is shared and not copied. `*` is in no Udon type name, so no
/// copied kind can be spelled alike.
fn reference_kind_name(kind: h::NativeArrayKind) -> String {
    format!("{kind:?}Array*")
}

/// How the type id spells a parameter: a record that may be null ends in `?`, as a scalar that may
/// be null does, so a caller built for the record that is always there (it writes no flag) fails
/// the check instead of leaving the callee to read a flag nobody wrote.
impl Layout {
    /// Field order and UTF-16 name lengths are part of the guard because
    /// independently compiled programs address the fields by position.
    fn kind(&self, facts: &check::ObjectFacts, ty: h::ValueType) -> String {
        match self {
            Self::Value(_) => assembly::kind_name(ty),
            Self::Optional(_) => assembly::kind_name(present(ty)) + "~",
            Self::Reference(wire) => match wire.payload {
                Some(h::PayloadKind::NativeArray(kind)) => reference_kind_name(kind),
                Some(h::PayloadKind::Array(_)) => format!("{}*v1", assembly::kind_name(*wire)),
                Some(h::PayloadKind::Object(_)) => {
                    let (_, fields) = leaves(facts, *wire).expect("checked shared record");
                    format!("{}*v1", describe_fields(&fields, Some(facts)))
                }
                _ => unreachable!("shared reference"),
            },
            Self::OwnerReference { view, nullable } => {
                let identity = facts.owner_reference_views[view].segment_identity();
                format!(
                    "OwnerReference{identity}{}",
                    if *nullable { "?" } else { "" }
                )
            }
            Self::Record {
                shape,
                fields,
                nullable,
            } => {
                let mut kind = fields_kind(fields) + if *nullable { "?" } else { "" };
                if let Some(contract) = facts.record_header_contract(*shape) {
                    kind.push('|');
                    kind.push_str(&contract);
                }
                kind
            }
            Self::Rows(rows) => format!("[{}]", fields_kind(&rows.fields)),
            Self::Array(_) => assembly::kind_name(ty).replace("[]", "[_]"),
        }
    }
}
