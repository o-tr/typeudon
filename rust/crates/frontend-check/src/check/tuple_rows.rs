use super::registration::SymbolAt as _;
use super::*;
use crate::files::GlobalPosition as _;

/// The operands of an index read whose type is a fixed tuple of one non-nullable element type,
/// with the tuple's length. `shared_writes` refuses each write that would give a tuple another
/// length. An element may still be missing: this runs on a program that is checked without
/// `noUncheckedIndexedAccess`, where `[a[i]]` is a `[number]` whatever `a` lacks.
/// `array_mutation::include_foreign_changes` drops the fact where another program can resize an
/// array of this one.
pub(super) fn collect(
    checker: &mut Checker,
    nodes: &[P<Node>],
    source: &str,
    strict: &strict_reads::Strict,
    checked: &mut CheckedSource,
) {
    for &node in nodes {
        if node.kind() != Kind::ElementAccessExpression || node.question_dot_token().is_some() {
            continue;
        }
        let operand = node.as_element_access_expression().expression();
        let ty = crate::check::element_types::type_at(checker, operand);
        let Some(length) = proved_length(checker, operand, ty, strict) else {
            continue;
        };
        let (Some(start), Some(end)) = (operand.global_pos(), operand.global_end()) else {
            continue;
        };
        checked.tuple_rows.insert(
            InstanceSpan::authored(tsrs_scanner::skip_trivia(source, start), end),
            length,
        );
    }
}

/// The union of the type flags a variable is declared with when every member is primitive
/// (`number`, `string | undefined`). Narrowing leaves a subtype of the declared type, so the type
/// at any reference holds no tuple, and no string when the flags have none. Why asked before the
/// type at a reference: that type walks the control flow back from the reference, which a function
/// of many statements pays for at every reference of the variable.
pub fn declared_primitive(checker: &mut Checker, symbol: P<tsrs_ast::Symbol>) -> Option<TypeFlags> {
    if !symbol
        .flags()
        .intersects(SymbolFlags::FunctionScopedVariable | SymbolFlags::BlockScopedVariable)
    {
        return None;
    }
    let primitive = TypeFlags::StringLike
        | TypeFlags::NumberLike
        | TypeFlags::BigIntLike
        | TypeFlags::BooleanLike
        | TypeFlags::ESSymbolLike
        | TypeFlags::Void
        | TypeFlags::Undefined
        | TypeFlags::Null;
    let declared = crate::check::element_types::symbol_type(checker, symbol);
    let members = if declared.flags().intersects(TypeFlags::Union) {
        declared.types().to_vec()
    } else {
        vec![declared]
    };
    members.iter().try_fold(TypeFlags::empty(), |all, member| {
        let flags = member.flags();
        (!flags.is_empty() && primitive.contains(flags)).then_some(all | flags)
    })
}

/// Whether `node` is a reference to a variable declared with primitive types only.
pub(super) fn is_primitive_reference(checker: &mut Checker, node: P<Node>) -> bool {
    node.kind() == Kind::Identifier
        && checker
            .get_symbol_at_location_exported(node)
            .is_some_and(|symbol| declared_primitive(checker, symbol).is_some())
}

fn dense_literal(value: P<Node>) -> Option<P<Node>> {
    let value = tsrs_ast::skip_parentheses(value);
    if !tsrs_ast::is_array_literal_expression(value)
        || value.elements().iter().any(|&element| {
            matches!(value_flow::origin(element), value_flow::Origin::Each)
                || tsrs_ast::is_omitted_expression(element)
        })
    {
        return None;
    }
    Some(value)
}

/// The allocation supplies the initial count, including explicit undefined.
/// Indexed stores into the dense prefix or immediately past it cannot
/// shrink it, create a gap or grow it again. The spread copies the elements,
/// so only this use ends the whole-allocation walk.
pub fn literal_segment(
    checker: &mut Checker,
    nodes: &[P<Node>],
    objects: &mut value_flow::HeldObjects,
    library: &host_registry::LibraryDeclarations,
    operand: P<Node>,
    required_execution: Option<P<Node>>,
) -> Option<TupleSegment> {
    if !tsrs_ast::is_identifier(operand) {
        return None;
    }
    let ty = checker.type_at(operand);
    if !(arrays::is_fixed_tuple(ty) || arrays::is_optional_tuple(ty))
        || arrays::is_rest_tuple(ty)
        || arrays::is_heterogeneous_tuple(checker, ty)
    {
        return None;
    }
    let (declaration, _) = held_literal::constant_at(checker, operand)?;
    if module_evaluation::module_owned_declaration(declaration) {
        return None;
    }
    objects.bind_scalar_tuple_reads(checker, nodes, library);
    let component = objects.connected_arrays(checker, nodes, operand, Some(operand))?;
    if required_execution.is_some_and(|owner| !component.within_execution(owner)) {
        return None;
    }
    let mut segment: Option<TupleSegment> = None;
    for site in component.direct_store_sites() {
        let (literal, stores) = site?;
        if !tsrs_ast::is_function_like_declaration(value_flow::running_code(literal)?) {
            return None;
        }
        let literal = dense_literal(literal)?;
        let current = literal_site_segment(checker, literal, stores)?;
        if let Some(previous) = &mut segment {
            if previous.initial != current.initial {
                return None;
            }
            previous.may_append |= current.may_append;
        } else {
            segment = Some(current);
        }
    }
    let segment = segment?;
    // A wider alias cannot supply an unchecked extra element.
    (segment.initial + usize::from(segment.may_append) <= crate::type_arguments(checker, ty).len())
        .then_some(segment)
}

fn literal_site_segment(
    checker: &mut Checker,
    literal: P<Node>,
    stores: &[shared_writes::flow::whole::StoredWrite],
) -> Option<TupleSegment> {
    let initial = literal.elements().len();
    let mut may_append = false;
    for store in stores {
        let value_flow::Accessed::Element(Some(keys)) =
            value_flow::accessed_names(checker, store.target?)
        else {
            return None;
        };
        for key in keys {
            let index = key.parse::<usize>().ok()?;
            if index > initial {
                return None;
            }
            may_append |= index == initial;
        }
    }
    Some(TupleSegment {
        initial,
        may_append,
    })
}

/// A positional read needs both the actual dense width and the single
/// element carrier of the declared tuple. Neither alone proves both.
pub(super) fn held_projection(
    checker: &mut Checker,
    uses: &source::LocalBindingUses<'_>,
    objects: &mut value_flow::HeldObjects,
    library: &host_registry::LibraryDeclarations,
    operand: P<Node>,
) -> Option<(usize, P<Type>)> {
    let length = held_length(checker, uses, operand).or_else(|| {
        // Expanding one identifier into separate checked position reads is
        // local to an execution. A captured tuple additionally needs the
        // generated environment's actual checked storage receipt.
        let owner = value_flow::running_code(operand)?;
        let segment = literal_segment(
            checker,
            uses.source_nodes(),
            objects,
            library,
            operand,
            Some(owner),
        )?;
        (!segment.may_append).then_some(segment.initial)
    })?;
    let ty = checker.type_at(operand);
    if length != fixed_length(checker, ty)? as usize {
        return None;
    }
    Some((length, arrays::fixed_tuple_element(checker, ty)?))
}

/// A fresh, initialized local with no other use cannot acquire an alias or
/// change length before the spread. The declared optional positions alone
/// never tell us which arguments are present.
pub fn held_length(
    checker: &mut Checker,
    uses: &source::LocalBindingUses<'_>,
    operand: P<Node>,
) -> Option<usize> {
    // Expanding the positions repeats this read, so it must be a local name.
    if !tsrs_ast::is_identifier(operand) {
        return None;
    }
    let (declaration, value) = held_literal::constant_at(checker, operand)?;
    if module_evaluation::module_owned_declaration(declaration)
        || uses.by_declaration(checker).get(&declaration)?.as_slice() != [operand]
    {
        return None;
    }
    let value = dense_literal(value)?;
    let ty = checker.type_at(value);
    if arrays::is_empty_tuple(ty) {
        return Some(0);
    }
    fixed_length(checker, ty).map(|length| length as usize)
}

/// The `fixed_length` of `ty`, the type of `node`, if every value the node can have is that long.
pub fn proved_length(
    checker: &mut Checker,
    node: P<Node>,
    ty: P<Type>,
    strict: &strict_reads::Strict,
) -> Option<u32> {
    fixed_length(checker, ty).filter(|_| keeps_length(node, ty, strict))
}

/// Whether every value `node` can have is as long as `ty`, the fixed tuple that is its type.
/// Why its type here does not say so: an element read has lost its `undefined` in it, and with it
/// the fallback of `a[i] ?? [7]`, however far from the read the value is used.
pub fn keeps_length(node: P<Node>, ty: P<Type>, strict: &strict_reads::Strict) -> bool {
    strict_reads::type_of(node, strict, |told, value| {
        let value = told.get_non_nullable_type(value);
        shared_writes::spread_length(value) == shared_writes::spread_length(ty)
    })
    // Why not where nothing answers: the length is then unknown.
    .unwrap_or(false)
}

/// The length of a fixed tuple of one element type that has no `undefined`, `null` or open type.
pub fn fixed_length(checker: &mut Checker, ty: P<Type>) -> Option<u32> {
    if !arrays::is_fixed_tuple(ty) || arrays::is_empty_tuple(ty) {
        return None;
    }
    let elements = crate::type_arguments(checker, ty);
    let present = elements.first().is_some_and(|element| {
        !matches!(
            element.flags(),
            TypeFlags::Any
                | TypeFlags::Unknown
                | TypeFlags::Undefined
                | TypeFlags::Null
                | TypeFlags::Union
                | TypeFlags::TypeParameter
        )
    });
    if !present || arrays::is_heterogeneous_tuple(checker, ty) {
        return None;
    }
    Some(ty.target()?.as_tuple_type().fixed_length() as u32)
}
