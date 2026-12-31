//! Reading the fault contracts, which are a column of the table of host operations
//! (`typeudon_externs::host_effects::host_row`). Both the type domain of an expression and the
//! question whether a `try` body may contain it read them, so admitting another operation is
//! stating its signatures there. Lowering checks the operands of the list operations and numeric
//! conversions against the same rows, through the `*_misfit` functions.
use crate::hir::{
    HostCall, ListOp, MapType, MathIntrinsic, NativeArrayKind, NewTarget, PayloadKind, ScalarKind,
    ValueType,
};
pub(crate) use typeudon_externs::fault_contracts::{Operand, Output, Receiver, Signature};
use typeudon_externs::fault_contracts::{list, new};

/// The constructions. A length that is not a proved array length raises the `RangeError` of
/// ECMAScript, which a handler catches like any thrown error; a valid length too large for the
/// host's element limit still faults natively, the resource-limit caveat of arrays.
use Operand::{ExactInteger, ListValue, Number};

static NEW_OF_LENGTH: &[Signature] = &[new(Receiver::None, &[Number], 1)];
static NEW_EMPTY: &[Signature] = &[new(Receiver::None, &[], 0)];
static NEW_LIST: &[Signature] = &[new(Receiver::None, &[ExactInteger], 0)];
static NEW_LIST_OF: &[Signature] = &[Signature {
    rest: Some(ListValue),
    ..new(Receiver::None, &[], 0)
}];
/// Copy from a present native array of the exact requested collection kind.
/// The copy uses its actual length and allocates matching destination storage.
static NEW_FROM_NATIVE: &[Signature] = &[new(Receiver::None, &[Operand::NativeSource], 1)];
/// The copy of a present array: a fixed array allocated at its length and filled by one block
/// copy, so nothing reads past either.
static NEW_NATIVE_COPY: &[Signature] = &[new(Receiver::None, &[Operand::ScalarArraySource], 1)];
static NEW_FROM_ARRAY: &[Signature] = &[new(Receiver::None, &[Operand::PresentArray], 1)];

/// The contract of `new`, and the native element kind its operands require. `None` for a construction
/// whose contract is not a list of operand types.
pub(crate) fn construction(
    target: &NewTarget,
) -> Option<(&'static [Signature], Option<NativeArrayKind>)> {
    Some(match target {
        NewTarget::TypedArray(_) | NewTarget::Array(_) | NewTarget::JoinTexts => {
            (NEW_OF_LENGTH, None)
        }
        NewTarget::Map(_) | NewTarget::Ready(_) => (NEW_EMPTY, None),
        NewTarget::List(_) => (NEW_LIST, None),
        NewTarget::ListOf(kind) => (NEW_LIST_OF, Some(*kind)),
        NewTarget::ListFromNative(kind, _) | NewTarget::ArrayFromNative(kind) => {
            (NEW_FROM_NATIVE, Some(*kind))
        }
        NewTarget::NativeArray(kind) if kind.copy_source_type().is_some() => {
            (NEW_NATIVE_COPY, Some(*kind))
        }
        NewTarget::NativeArrayOfElements(_)
        | NewTarget::NativeArrayOfPositions(_)
        | NewTarget::NativeArrayOfNulls
        | NewTarget::NativeArrayOfPresence
        | NewTarget::BoxedArrayOfElements => (NEW_FROM_ARRAY, None),
        _ => return None,
    })
}

/// The checked List length operation answers a present Number on normal
/// completion. This says nothing about whether a receiver is a present List.
pub fn list_length_has_number_result(arguments: usize) -> bool {
    let Some([signature]) = signatures(HostCall::List(ListOp::Length)) else {
        return false;
    };
    matches!(signature.receiver, Receiver::List { except } if except.is_empty())
        && signature.accepts_arity(arguments)
        && matches!(signature.output, Output::Plain(ScalarKind::Number))
}

/// A non-escaping list use that preserves the item count. Even a call
/// that only rearranges items can expose a mutable alias through its result.
pub(crate) fn isolated_list_result(host: HostCall, arguments: usize) -> Option<Output> {
    use typeudon_externs::host_effects::{Length, host_row};
    let row = host_row(&host);
    let [signature] = row.faults else {
        return None;
    };
    (matches!(signature.receiver, Receiver::List { .. })
        && signature.accepts_arity(arguments)
        && row.effect.length == Length::Same
        && !row.effect.retains
        && !row.effect.runs_project_code
        && matches!(
            signature.output,
            Output::NativeArrayCopy | Output::Plain(_) | Output::ListElement | Output::Untracked
        ))
    .then_some(signature.output)
}

/// The registered receiver-free Math extremum call answers a present Number on
/// normal completion. This is a result fact, not admission of its operands or a
/// guarantee of finite, integral or nonzero output.
pub(crate) fn math_extremum_has_number_result(host: HostCall, arguments: usize) -> bool {
    if !matches!(
        host,
        HostCall::Math(MathIntrinsic::Max | MathIntrinsic::Min)
    ) {
        return false;
    }
    let Some(signatures) = signatures(host) else {
        return false;
    };
    let mut matching = signatures.iter().filter(|signature| {
        matches!(signature.receiver, Receiver::None) && signature.accepts_arity(arguments)
    });
    let Some(first) = matching.next() else {
        return false;
    };
    std::iter::once(first)
        .chain(matching)
        .all(|signature| matches!(signature.output, Output::Plain(ScalarKind::Number)))
}

pub(crate) fn primitive_type(ty: ValueType) -> bool {
    ty.payload.is_none() || matches!(ty.payload, Some(PayloadKind::Scalar(_)))
}

/// Whether a key of type `ty` may be absent where no entry has an absent key, so that `has`,
/// `get` and `delete` answer it as a miss without reaching the dictionary. `null` is a key of a
/// map with null keys.
pub fn lookup_may_miss(kind: MapType, ty: ValueType) -> bool {
    ty.nullable() && ty.present() == kind.key.value_type() && (!kind.null_key || ty.undefined)
}

/// The element kind of a list that is neither `null` nor `undefined`.
pub fn present_list(ty: ValueType) -> Option<NativeArrayKind> {
    match ty.payload {
        Some(PayloadKind::List(kind)) if !ty.null && !ty.undefined => Some(kind),
        _ => None,
    }
}

/// Whether a value of type `ty` is `operand`, for the operands that a type alone decides; `None`
/// for one that also needs the expression. `kind` is the checked collection element kind.
pub(crate) fn typed_operand_fits(
    operand: Operand,
    kind: Option<NativeArrayKind>,
    ty: Option<ValueType>,
) -> Option<bool> {
    let plain = |kind| ty == Some(ValueType::plain(kind));
    if let Some((kinds, or_undefined)) = scalars(operand) {
        return Some(
            kinds.iter().any(|kind| plain(*kind))
                || or_undefined && ty == Some(ValueType::UNDEFINED),
        );
    }
    Some(match operand {
        Operand::ListValue => kind.is_some_and(|kind| plain(kind.element())),
        Operand::ListSearchNeedle => kind.zip(ty).is_some_and(|(list, ty)| {
            matches!(
                ty,
                ValueType {
                    payload: Some(PayloadKind::Scalar(needle)),
                    null: false,
                    undefined: false,
                } if list.element().accepts_search_needle(needle)
            )
        }),
        Operand::ListOther => kind.is_some_and(|kind| ty == Some(ValueType::list(kind))),
        Operand::ScalarArraySource => kind
            .and_then(NativeArrayKind::copy_source_type)
            .is_some_and(|source| ty == Some(source)),
        Operand::NativeSource => kind.is_some_and(|kind| ty == Some(ValueType::native_array(kind))),
        _ => return None,
    })
}

/// The scalar kinds an operand admits and whether it also admits `undefined`, where that is all
/// there is to it.
fn scalars(operand: Operand) -> Option<(&'static [ScalarKind], bool)> {
    const INTEGERS: &[ScalarKind] = &[ScalarKind::Number, ScalarKind::UdonInt];
    match operand {
        Operand::ExactInteger => Some((INTEGERS, false)),
        Operand::Bound => Some((INTEGERS, true)),
        Operand::OneOf(kinds) => Some((kinds, false)),
        _ => None,
    }
}

/// The first way in which the operand types of a call differ from its row. It displays as what
/// the call requires, in source spelling, to follow the name of the call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Misfit {
    Arity {
        least: usize,
        most: usize,
    },
    /// Not the list's element.
    Element {
        position: usize,
        element: ScalarKind,
    },
    /// Not a list of the same kind.
    List {
        position: usize,
        element: ScalarKind,
    },
    /// Not the native array of the list's kind.
    NativeArray {
        position: usize,
        element: ScalarKind,
    },
    /// Not a scalar of an admitted kind.
    Scalar {
        position: usize,
        kinds: &'static [ScalarKind],
        or_undefined: bool,
    },
    /// An operand that its type does not decide, for this check knows no expression.
    Undecided {
        position: usize,
    },
}

impl std::fmt::Display for Misfit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match *self {
            Self::Arity { least, most } if least == most => {
                write!(f, "takes {most} argument(s)")
            }
            Self::Arity { least, most } => write!(f, "takes {least} to {most} arguments"),
            Self::Element { position, element } => write!(
                f,
                "requires argument {} to be a present {}, the list's element type",
                position + 1,
                element.source_name()
            ),
            Self::List { position, element } => write!(
                f,
                "requires argument {} to be a UdonList<{}>",
                position + 1,
                element.source_name()
            ),
            Self::NativeArray { position, element } => write!(
                f,
                "requires argument {} to be a UdonArray<{}>",
                position + 1,
                element.source_name()
            ),
            Self::Undecided { position } => write!(
                f,
                "cannot check argument {} against its contract",
                position + 1
            ),
            Self::Scalar {
                position,
                kinds,
                or_undefined,
            } => {
                let mut names: Vec<_> = kinds.iter().map(|kind| kind.source_name()).collect();
                if or_undefined {
                    names.push("undefined");
                }
                write!(
                    f,
                    "requires argument {} of type {}",
                    position + 1,
                    names.join(" or ")
                )
            }
        }
    }
}

/// For rows whose operands are all decided by their types.
fn misfit(
    signature: &Signature,
    list: Option<NativeArrayKind>,
    operands: &[ValueType],
) -> Option<Misfit> {
    if !signature.accepts_arity(operands.len()) {
        return Some(Misfit::Arity {
            least: signature.required,
            most: signature.operands.len(),
        });
    }
    operands.iter().enumerate().find_map(|(position, ty)| {
        let operand = signature.operand(position);
        if typed_operand_fits(operand, list, Some(*ty)) == Some(true) {
            return None;
        }
        if let Some((kinds, or_undefined)) = scalars(operand) {
            return Some(Misfit::Scalar {
                position,
                kinds,
                or_undefined,
            });
        }
        // Why not skip an operand no type decides: skipping it would answer that it fits.
        Some(match (operand, list.map(NativeArrayKind::element)) {
            (Operand::ListValue | Operand::ListSearchNeedle, Some(element)) => {
                Misfit::Element { position, element }
            }
            (Operand::ListOther, Some(element)) => Misfit::List { position, element },
            (Operand::NativeSource, Some(element)) => Misfit::NativeArray { position, element },
            _ => Misfit::Undecided { position },
        })
    })
}

/// The operands of an operation on a list of `kind`, against its row.
pub fn list_misfit(
    operation: ListOp,
    kind: NativeArrayKind,
    operands: &[ValueType],
) -> Option<Misfit> {
    misfit(&list(operation)[0], Some(kind), operands)
}

/// Whether the row of a list operation covers a list of `kind`. Where it does not, the operation
/// can raise on an element of that kind, and lowering emits the check that raises.
pub fn list_row_covers(operation: ListOp, kind: NativeArrayKind) -> bool {
    matches!(
        list(operation)[0].receiver,
        Receiver::List { except } if !except.contains(&kind.element())
    )
}

/// Whether some signature of `host` takes `given` operands. Lowering asks only this of an
/// operation whose operand types it admits more widely than its rows do.
pub fn host_takes(host: HostCall, given: usize) -> bool {
    signatures(host).is_some_and(|rows| rows.iter().any(|row| row.accepts_arity(given)))
}

/// The operands of a collection construction, against its row. `None` also where the construction has
/// no row.
pub fn construction_misfit(target: &NewTarget, operands: &[ValueType]) -> Option<Misfit> {
    let (signatures, list) = construction(target)?;
    misfit(&signatures[0], list, operands)
}

/// The operands of a receiver-free operation with one signature whose operands are all decided by
/// their types, against its row. `None` also for an operation without a row.
pub fn host_misfit(host: HostCall, operands: &[ValueType]) -> Option<Misfit> {
    misfit(&signatures(host)?[0], None, operands)
}

/// The signatures of `host`, or `None` where the table declares none.
pub(crate) fn signatures(host: HostCall) -> Option<&'static [Signature]> {
    let faults = typeudon_externs::host_effects::host_row(&host).faults;
    (!faults.is_empty()).then_some(faults)
}
