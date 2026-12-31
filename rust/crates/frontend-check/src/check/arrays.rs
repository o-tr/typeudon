use super::registration::SymbolAt as _;
use super::*;

#[derive(Clone, Copy, Default)]
pub struct Targets {
    mutable: Option<P<Type>>,
    readonly: Option<P<Type>>,
}
impl Targets {
    pub fn authenticate(checker: &mut Checker, mutable: &[P<Node>], readonly: &[P<Node>]) -> Self {
        fn target(checker: &mut Checker, declarations: &[P<Node>]) -> Option<P<Type>> {
            let declaration = declarations
                .iter()
                .find(|node| node.kind() == Kind::InterfaceDeclaration)?;
            let symbol = checker.get_symbol_at_location_exported(declaration.name()?)?;
            symbol
                .declarations()
                .iter()
                .all(|node| declarations.contains(node))
                .then(|| checker.get_declared_type_of_symbol_exported(symbol))
        }
        Self {
            mutable: target(checker, mutable),
            readonly: target(checker, readonly),
        }
    }
    /// An actual canonical Array/ReadonlyArray reference, not a tuple or
    /// structurally similar object. Keep its source mutability for projection.
    pub fn reference_readonly(self, ty: P<Type>) -> Option<bool> {
        (ty.flags() == TypeFlags::Object
            && ty.object_flags().intersects(ObjectFlags::Reference)
            && self.contains(ty.target()))
        .then(|| ty.target() == self.readonly)
    }

    pub(super) fn is_readonly(self, ty: P<Type>) -> bool {
        self.reference_readonly(ty) == Some(true)
    }

    pub(super) fn contains(self, target: Option<P<Type>>) -> bool {
        target.is_some() && (target == self.mutable || target == self.readonly)
    }
}

pub fn is_canonical(ty: P<Type>, target: Targets) -> bool {
    is_empty_tuple(ty)
        || (ty.flags() == TypeFlags::Object
            && ty.object_flags().intersects(ObjectFlags::Reference)
            && (target.contains(ty.target()) || is_fixed_tuple(ty) || is_variable_length_tuple(ty)))
}

/// An `Array` of `never`: the type TypeScript gives an empty literal that has no contextual type.
pub fn is_never_array(checker: &mut Checker, ty: P<Type>, target: Targets) -> bool {
    ty.flags() == TypeFlags::Object
        && ty.object_flags().intersects(ObjectFlags::Reference)
        && target.contains(ty.target())
        && {
            let arguments = crate::type_arguments(checker, ty);
            arguments.len() == 1 && arguments[0].flags() == TypeFlags::Never
        }
}

pub fn is_tuple(ty: P<Type>) -> bool {
    ty.flags() == TypeFlags::Object
        && (ty.object_flags().intersects(ObjectFlags::Tuple)
            || (ty.object_flags().intersects(ObjectFlags::Reference)
                && ty
                    .target()
                    .is_some_and(|target| target.object_flags().intersects(ObjectFlags::Tuple))))
}

/// tsrs can represent an empty tuple directly or by a reference to its tuple target.
pub fn is_empty_tuple(ty: P<Type>) -> bool {
    if ty.flags() != TypeFlags::Object {
        return false;
    }
    let tuple = if ty.object_flags().intersects(ObjectFlags::Reference) {
        let Some(target) = ty.target() else {
            return false;
        };
        target
    } else {
        ty
    };
    tuple.object_flags().intersects(ObjectFlags::Tuple)
        && tuple.as_tuple_type().fixed_length() == 0
        && tuple.as_tuple_type().combined_flags().is_empty()
}

/// A tuple whose every element is required: its length is part of the type, and at run time it is
/// the same JavaScript array an `Array` of its element type would be.
pub fn is_fixed_tuple(ty: P<Type>) -> bool {
    // `target` is defined only for an object type that is a reference to a generic one; asking any
    // other type (a union, `any`, a primitive) is a checker error, not "no".
    is_empty_tuple(ty)
        || (ty.flags() == TypeFlags::Object
            && ty.object_flags().intersects(ObjectFlags::Reference)
            && ty.target().is_some_and(|target| {
                target.object_flags().intersects(ObjectFlags::Tuple)
                    && target.as_tuple_type().combined_flags() == ElementFlags::Required
                    && target.as_tuple_type().fixed_length() > 0
            }))
}

/// A tuple with an optional or rest element. Its length is a value, not part of the type, so at
/// run time it is the JavaScript array of its element type; `is_homogeneous_variable_tuple` says
/// whether that array can carry it.
pub(super) fn is_variable_length_tuple(ty: P<Type>) -> bool {
    ty.flags() == TypeFlags::Object
        && ty.object_flags().intersects(ObjectFlags::Reference)
        && ty.target().is_some_and(|target| {
            target.object_flags().intersects(ObjectFlags::Tuple)
                && target.as_tuple_type().combined_flags().intersects(
                    ElementFlags::Optional | ElementFlags::Rest | ElementFlags::Variadic,
                )
        })
}

/// A tuple with optional or rest elements that is the array of its one element type.
pub fn is_array_tuple(checker: &mut Checker, ty: P<Type>) -> bool {
    let ty = checker.get_non_nullable_type(ty);
    is_variable_length_tuple(ty) && variable_tuple_element(checker, ty).is_some()
}

/// A tuple with a length that is a value and that is a record when its elements differ in type:
/// one whose only non-required elements are optional, or one whose required elements are followed
/// by a single rest element. Its length is the number of positions that were written.
pub fn is_optional_tuple(ty: P<Type>) -> bool {
    ty.flags() == TypeFlags::Object
        && ty.object_flags().intersects(ObjectFlags::Reference)
        && ty.target().is_some_and(|target| {
            target.object_flags().intersects(ObjectFlags::Tuple) && {
                let flags = target.as_tuple_type().combined_flags();
                flags.intersects(ElementFlags::Optional)
                    && !flags.intersects(ElementFlags::Rest | ElementFlags::Variadic)
            }
        })
        || is_rest_tuple(ty)
}

/// A tuple of required elements followed by one rest element (`[number, ...string[]]`). Why not
/// a rest element in front of required ones: the rest array would end where the tuple's length
/// minus the trailing count says, which no field holds.
pub fn is_rest_tuple(ty: P<Type>) -> bool {
    ty.flags() == TypeFlags::Object
        && ty.object_flags().intersects(ObjectFlags::Reference)
        && ty.target().is_some_and(|target| {
            target.object_flags().intersects(ObjectFlags::Tuple) && {
                let flags = target.as_tuple_type().element_flags();
                matches!(flags.split_last(), Some((last, leading))
                    if *last == ElementFlags::Rest
                        && leading.iter().all(|flag| *flag == ElementFlags::Required))
            }
        })
}

/// A rest tuple whose elements differ in type: a record. One whose elements share a type is the
/// array of that type.
pub fn is_rest_record(checker: &mut Checker, ty: P<Type>) -> bool {
    is_rest_tuple(ty) && variable_tuple_element(checker, ty).is_none()
}

/// The one element type of a tuple with optional or rest elements, if it has one. TypeScript adds
/// `undefined` to the type argument of an optional position, which the array represents by
/// reading past its length, so that addition does not make the positions differ.
pub(super) fn variable_tuple_element(checker: &mut Checker, ty: P<Type>) -> Option<P<Type>> {
    let flags = ty.target()?.as_tuple_type().element_flags();
    let arguments = crate::type_arguments(checker, ty);
    // Why not carry null next to an optional position: its added `undefined` is removed with
    // `get_non_nullable_type`, which would remove a declared `null` too and pick a carrier that
    // cannot store it. Without an optional position nothing is removed.
    if flags
        .iter()
        .any(|flag| flag.intersects(ElementFlags::Optional))
        && arguments
            .iter()
            .any(|argument| nullability::may_be_null(*argument))
    {
        return None;
    }
    let mut element = None;
    for (argument, flag) in arguments.iter().zip(&flags) {
        if !flag.intersects(ElementFlags::Optional)
            && *element.get_or_insert(*argument) != *argument
        {
            return None;
        }
    }
    let element = match element {
        Some(element) => element,
        None => checker.get_non_nullable_type(*arguments.first()?),
    };
    let homogeneous = arguments.iter().zip(&flags).all(|(argument, flag)| {
        !flag.intersects(ElementFlags::Optional)
            || *argument == element
            || checker.get_non_nullable_type(*argument) == element
    });
    // Why the optional position's own type (with `undefined`) is the leaf: `[1, undefined]` is a
    // legal value, and an element that is present and `undefined` must not be read as a hole,
    // which the leaf says by admitting `undefined`.
    let optional = arguments
        .iter()
        .zip(&flags)
        .find_map(|(argument, flag)| flag.intersects(ElementFlags::Optional).then_some(*argument));
    homogeneous.then_some(optional.unwrap_or(element))
}

/// The type one item of an array-carried value has: the single type argument of an `Array`, or the
/// element type of a tuple with optional or rest positions.
pub fn array_item_type(checker: &mut Checker, ty: P<Type>) -> Option<P<Type>> {
    if is_variable_length_tuple(ty) {
        return variable_tuple_element(checker, ty);
    }
    let [element] = crate::type_arguments(checker, ty) else {
        return None;
    };
    Some(*element)
}

/// The single checked element of a fixed tuple. Distinct syntax can supply
/// distinct checker handles for identical unowned data signatures. Only the
/// checker's identity relation, not assignability or a spelling comparison,
/// permits those handles to be compared, and actual carrier agreement is
/// checked by the shared type-to-array-kind projection.
pub(super) fn fixed_tuple_element(checker: &mut Checker, ty: P<Type>) -> Option<P<Type>> {
    if !is_fixed_tuple(ty) {
        return None;
    }
    let [first, rest @ ..] = crate::type_arguments(checker, ty) else {
        return None;
    };
    rest.iter()
        .all(|other| same_fixed_element(checker, *first, *other))
        .then_some(*first)
}

/// The element of a fixed pair, through the same decision as other tuples.
pub(super) fn fixed_pair_element(checker: &mut Checker, ty: P<Type>) -> Option<P<Type>> {
    if !is_fixed_tuple(ty) || is_empty_tuple(ty) || ty.target()?.as_tuple_type().fixed_length() != 2
    {
        return None;
    }
    fixed_tuple_element(checker, ty)
}

fn same_fixed_element(checker: &mut Checker, first: P<Type>, other: P<Type>) -> bool {
    if first == other {
        return true;
    }
    if nullability::may_be_null(first) != nullability::may_be_null(other)
        || nullability::may_be_undefined(first) != nullability::may_be_undefined(other)
    {
        return false;
    }
    let a = checker.get_non_nullable_type(first);
    let b = checker.get_non_nullable_type(other);
    a == b && checker.is_type_identical_to(first, other)
        || super::records::same_unowned_primitive_record(checker, a, b)
            && checker.is_type_identical_to(first, other)
}

/// A fixed tuple whose elements do not all have one type: a record, not an array.
pub fn is_heterogeneous_tuple(checker: &mut Checker, ty: P<Type>) -> bool {
    if is_optional_tuple(ty) {
        return variable_tuple_element(checker, ty).is_none();
    }
    if !is_fixed_tuple(ty) {
        return false;
    }
    !is_empty_tuple(ty) && fixed_tuple_element(checker, ty).is_none()
}

pub fn element_leaf(checker: &mut Checker, ty: P<Type>, target: Targets) -> Result<(P<Type>, u32)> {
    element_leaf_with_equivalents(checker, ty, target, |_| {})
}

/// The same canonical leaf, recording distinct but checked-identical
/// fixed tuple element handles so a carrier projection verifies each layout.
pub(super) fn element_leaf_with_equivalents(
    checker: &mut Checker,
    mut ty: P<Type>,
    target: Targets,
    mut equivalent: impl FnMut(P<Type>),
) -> Result<(P<Type>, u32)> {
    if !is_canonical(ty, target) {
        reject_unsupported_tuple(checker, ty)?;
        typeudon_hir::bail_unsupported!(
            "arrays require the canonical Array or ReadonlyArray of one supported element kind"
        );
    }
    let mut seen = HashSet::default();
    let mut rank = 0u32;
    // A tuple of different element types inside an array is that array's element, a record, and
    // not one more level of array.
    while is_canonical(ty, target) && !(rank > 0 && is_heterogeneous_tuple(checker, ty)) {
        // There is no element type to inspect. Retain the empty tuple as the leaf marker;
        // array_leaf_kind maps it to the carrier of a fresh zero-length array.
        if is_empty_tuple(ty) {
            return Ok((ty, rank));
        }
        if !seen.insert(ty) {
            typeudon_hir::bail_unsupported!("recursive array element types are unsupported");
        }
        let arguments = crate::type_arguments(checker, ty);
        // Why not a record of the elements: a tuple whose elements share one type is the array
        // of that type; elements of different types would need a field per position.
        let [element, rest @ ..] = arguments else {
            typeudon_hir::bail_unsupported!("arrays require exactly one element type");
        };
        if is_fixed_tuple(ty) {
            typeudon_hir::ensure_supported!(
                fixed_tuple_element(checker, ty).is_some(),
                "`{}` has no supported representation: a tuple is supported only when every element has the same type",
                checker.type_to_string_exported(ty)
            );
            for other in rest.iter().filter(|other| *other != element) {
                equivalent(super::types::without_polymorphic_this(checker, *other));
            }
        } else if is_variable_length_tuple(ty) {
            // Why not a record with a length: elements of different types would need a field per
            // position and a value for the length; only one element type is the array's.
            let Some(item) = variable_tuple_element(checker, ty) else {
                typeudon_hir::bail_unsupported!(
                    "`{}` has no supported representation: optional or rest tuple elements are unsupported unless every element has the same type",
                    checker.type_to_string_exported(ty)
                );
            };
            rank = rank.checked_add(1).ok_or_else(|| {
                typeudon_hir::Unsupported::reject(
                    "array nesting depth exceeds representation".to_string(),
                )
            })?;
            ty = item;
            continue;
        } else if !rest.is_empty() {
            typeudon_hir::bail_unsupported!("arrays require exactly one element type");
        }
        rank = rank.checked_add(1).ok_or_else(|| {
            typeudon_hir::Unsupported::reject(
                "array nesting depth exceeds representation".to_string(),
            )
        })?;
        ty = super::types::without_polymorphic_this(checker, *element);
    }
    reject_unsupported_tuple(checker, ty)?;
    Ok((ty, rank - 1))
}

pub(super) fn reject_unsupported_tuple(checker: &mut Checker, ty: P<Type>) -> Result<()> {
    if is_tuple(ty) && !is_fixed_tuple(ty) && !is_variable_length_tuple(ty) {
        typeudon_hir::bail_unsupported!(
            "`{}` has no supported representation: optional or rest tuple elements are unsupported",
            checker.type_to_string_exported(ty)
        );
    }
    Ok(())
}

/// Whether the actually selected member of each present receiver arm is an array's
/// length. A union property is synthetic too: its lack of declarations is not by
/// itself a tuple receipt, and a tuple backed by a record has no array to read.
pub fn member_is_array_length(
    checker: &mut Checker,
    library: &host_registry::LibraryDeclarations,
    member: &super::registration::MemberAccess,
) -> bool {
    let Some(symbol) = member.symbol(checker) else {
        return false;
    };
    let ty = checker.type_at(member.expression());
    let ty = checker.get_non_nullable_type(ty);
    // The checked use can select the library declaration through a contextual
    // generic or evolving array, even when looking up a member on its current
    // receiver type would yield a different instantiated symbol.
    if !ty.flags().intersects(TypeFlags::Union)
        && library.declares_array_length(symbol.declarations())
    {
        return !is_heterogeneous_tuple(checker, ty);
    }
    // Otherwise the actual use must select the length property of this type.
    // Why its symbol: a synthetic union member or a tuple property has no
    // library declaration of its own.
    if checker.get_property_of_type_exported(ty, "length") != Some(symbol) {
        return false;
    }
    let arms = super::declared_types::members(&ty).to_vec();
    arms.into_iter().all(|arm| {
        if is_heterogeneous_tuple(checker, arm) {
            return false;
        }
        let Some(selected) = checker.get_property_of_type_exported(arm, "length") else {
            return false;
        };
        let declarations = selected.declarations();
        library.declares_array_length(declarations)
            || declarations.is_empty() && (is_fixed_tuple(arm) || is_array_tuple(checker, arm))
    })
}

/// The same checked member authority for the array append/clear rewrites.
pub(super) fn is_array_length(
    checker: &mut Checker,
    library: &host_registry::LibraryDeclarations,
    name: P<Node>,
    receiver: P<Node>,
) -> bool {
    name.parent()
        .and_then(|access| super::registration::MemberAccess::checked(access, checker))
        .is_some_and(|member| {
            member.expression() == receiver && member_is_array_length(checker, library, &member)
        })
}
