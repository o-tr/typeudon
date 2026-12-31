//! Effects of typed HIR host operations, including operations lowered to several externs.
//! The instruction-level ABI contracts live in the same catalog crate; HIR consumers ask about
//! the semantic operation, not the implementation-specific sequence of extern signatures.
//!
//! `host_row` is an exhaustive match that also states each operation's fault contract, so a new `HostCall` is a build error until it has a row,
//! and no analysis keeps a list of its own with a default arm that could be less cautious than
//! another's. Each analysis asks a question of the descriptor (`pure`, `reads_only`, `result`,
//! `reach`, `length`) and never matches on `HostCall` for memory effects.
use crate::KnownExtern;
use crate::fault_contracts::{self as faults, Signature};
use typeudon_hir::{
    BuiltinKind, ByteArrayCall, CallTarget, Expr, ExprKind, ExternalAccess, ExternalMember,
    HostCall, ListOp, MapIteration, MapMember, MapType, MathIntrinsic, NativeCallContract,
    NativeConstructor, NativeMember, NewTarget, StringSearch, SystemArrayCall, UdonConverter,
    ValueType,
};

/// What the call does to the length of its receiver.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Length {
    Same,
    /// Adds at the end only: no position moves, no earlier bound stops holding.
    Appends,
    /// Adds at the front: positions move, but no length gets smaller.
    Inserts,
    /// Removes at most one element from a regular array.
    RemovesOne,
    /// Removes elements without a known bound.
    Shrinks,
    /// May remove and add.
    Changes,
}

/// What the call may reach beyond its operands.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Reach {
    /// Its operands and nothing else.
    Contained,
    /// It reads the state of the engine and writes nothing the program holds.
    Query,
    /// It runs in the engine or another behaviour, which can change values the program holds but
    /// holds no reference to an array it could resize.
    Engine,
    /// It carries values through a cell, a handle or a payload of unknown content: anything the
    /// program holds may be reachable from it.
    Program,
}

/// Which entries of a `Map` receiver the call reads or writes, as values.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MapValues {
    /// None: the receiver is no map, or the call asks for one key.
    Untouched,
    /// The entry of one key.
    Keyed(MapType, MapMember),
    /// The entries as a whole, or a projection of them, the keys alone included.
    Whole,
    /// The call is not proved to leave them alone.
    Unknown,
}

/// What the call evaluates to.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ResultKind {
    /// A scalar, a string or nothing that is an array.
    Scalar,
    /// An array allocated by this call.
    Fresh,
    /// The receiver itself.
    Receiver,
    /// An element of the receiver, taken out of it.
    Element,
    /// A value of unknown origin: an element of something, or whatever the engine returned.
    Unknown,
}

/// Which operands (by position) a call applies to.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ArgSet {
    None,
    /// Every operand from this position on.
    From(usize),
    /// The operands whose bit is set, the first 64 only.
    Mask(u64),
}

impl ArgSet {
    pub fn contains(self, position: usize) -> bool {
        match self {
            Self::None => false,
            Self::From(start) => position >= start,
            Self::Mask(bits) => position < 64 && bits & (1 << position) != 0,
        }
    }

    /// Select the declared operand positions, in their original order.
    pub fn operands<'a, T>(self, arguments: &'a [T]) -> impl Iterator<Item = &'a T> + Clone + 'a {
        arguments
            .iter()
            .enumerate()
            .filter_map(move |(position, argument)| self.contains(position).then_some(argument))
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct HostEffect {
    /// Operands conservatively followed as stored by retention/escape analysis. This includes
    /// positions that can be kept in a newly allocated result, and can include non-value bounds.
    /// Why apart from `retains`: that says an operand outlives the call, this describes the route.
    pub stores: ArgSet,
    /// The argument whose array elements are replaced, when the destination is known to
    /// be a single argument. Absence does not rule out writes through other operands.
    pub written_argument: Option<usize>,
    /// Exactly the value operands written into elements of the existing regular-array receiver.
    /// Positions used only as indices or counts and operands copied into a fresh result are not
    /// element payloads of that receiver. This does not prove that a write actually takes place.
    pub receiver_elements: ArgSet,
    /// Every element it moves, replaces, removes or appends is one of its receiver's.
    pub writes_receiver_only: bool,
    pub length: Length,
    /// Stores into elements that exist before the call, of the receiver or an operand.
    pub writes_elements: bool,
    /// Keeps an operand in memory that outlives the call (an element, a map entry, a cell).
    pub retains: bool,
    pub result: ResultKind,
    /// An ordinary array result has the receiver's declared element kind.
    /// This does not identify the object or establish element presence.
    pub same_array_kind_result: bool,
    pub reach: Reach,
    /// A transport-only descriptor can alias opaque storage, but never
    /// exposes a program array or runs an operation that can resize one.
    pub transport_only: bool,
    /// Publishes or resolves an authenticated local object. Its fields can
    /// alias program storage, but an independent local allocation cannot.
    pub local_owner_reference: bool,
    /// Whether the call can run code of the program. Why not derived from `reach`: the lowered
    /// map loops and the list primitives run none, but only the calls proved so say so.
    pub runs_project_code: bool,
    /// A compile-time array layout requirement, not an emitted array operation.
    /// Evaluating its receiver is still an ordinary operand evaluation.
    pub array_layout_requirement: bool,
    /// Whether the operation can halt rather than produce a value.
    pub may_abort: bool,
    /// Whether the call writes output, which no rewrite may drop or repeat.
    pub emits: bool,
    /// Whether the call changes the contents of a map or a list: storage that is no program array
    /// and that no typed-array view shares, so the array analyses leave it out.
    pub native_container: bool,
    /// Native scratch created by lowering, with no name or view in the source program.
    /// This still changes storage and must not make the call pure.
    private_native_storage: bool,
    /// Touches only storage the invocation owns, so sliced async work may make the call.
    /// Clock, RNG and output are not local even if they do not write a program array.
    pub closed_graph_local: bool,
    /// Works on scalars alone: it reads no element, length or entry, which is what a summary of
    /// the reads takes any other contained call to do. No permission to discard or fold the call.
    pub scalar_summary: bool,
    /// Answers from something beside its operands and their contents, such as the clock.
    pub varies: bool,
    /// Changes a live Map iterator must account for, independently of memory reach.
    pub map_iteration: MapIteration,
    pub map_values: MapValues,
}

impl HostEffect {
    const PURE: Self = Self {
        stores: ArgSet::None,
        written_argument: None,
        receiver_elements: ArgSet::None,
        writes_receiver_only: false,
        length: Length::Same,
        writes_elements: false,
        retains: false,
        result: ResultKind::Scalar,
        same_array_kind_result: false,
        reach: Reach::Contained,
        transport_only: false,
        local_owner_reference: false,
        runs_project_code: false,
        array_layout_requirement: false,
        may_abort: false,
        emits: false,
        native_container: false,
        private_native_storage: false,
        closed_graph_local: true,
        scalar_summary: false,
        varies: false,
        map_iteration: MapIteration::Unchanged,
        map_values: MapValues::Untouched,
    };
    /// The conservative row: it may do anything. A row for a call that is not proved otherwise.
    const ANY: Self = Self {
        stores: ArgSet::None,
        written_argument: None,
        receiver_elements: ArgSet::None,
        writes_receiver_only: false,
        length: Length::Changes,
        writes_elements: true,
        retains: true,
        result: ResultKind::Unknown,
        same_array_kind_result: false,
        reach: Reach::Program,
        transport_only: false,
        local_owner_reference: false,
        runs_project_code: true,
        array_layout_requirement: false,
        may_abort: true,
        emits: false,
        native_container: false,
        private_native_storage: false,
        closed_graph_local: false,
        scalar_summary: false,
        varies: true,
        map_iteration: MapIteration::Unknown,
        map_values: MapValues::Unknown,
    };
    const FRESH: Self = Self {
        result: ResultKind::Fresh,
        ..Self::PURE
    };
    const LAYOUT_REQUIREMENT: Self = Self {
        array_layout_requirement: true,
        ..Self::PURE
    };
    /// A call that stores into its operands in place.
    const WRITES: Self = Self {
        writes_elements: true,
        ..Self::PURE
    };

    /// The named array of a write. A missing explicit destination must not select
    /// the source instead. Other calls use the receiver or the first static operand.
    pub fn written_operand<'a, T>(
        &self,
        receiver: Option<&'a T>,
        arguments: &'a [T],
    ) -> Option<&'a T> {
        match self.written_argument {
            Some(index) => arguments.get(index),
            None => receiver.or_else(|| arguments.first()),
        }
    }

    /// Where the exact receiver store and the conservative storage route know the same operands.
    const fn with_receiver_stores(mut self, operands: ArgSet) -> Self {
        self.stores = operands;
        self.receiver_elements = operands;
        self
    }

    fn computes_value(&self) -> bool {
        self.length == Length::Same
            && !self.writes_elements
            && self.reach == Reach::Contained
            && !self.runs_project_code
            && !self.may_abort
            && !self.emits
    }

    /// A computation of a value from the operands and the contents of the arrays among them: it
    /// writes nothing and runs no code of the program.
    pub fn pure(&self) -> bool {
        self.computes_value() && !self.retains && !self.native_container
    }

    /// A computation that may additionally retain operands in its newly allocated result or
    /// write lowering-owned native scratch. It cannot change existing source-visible storage
    /// or observe external state. A scratch store must still be kept and ordered.
    pub fn computes_in_owned_storage(&self) -> bool {
        self.closed_graph_local
            && (self.pure()
                || (self.computes_value()
                    && !self.writes_receiver_only
                    && self.receiver_elements == ArgSet::None
                    && self.map_iteration == MapIteration::Unchanged
                    && (!self.retains || self.result == ResultKind::Fresh)
                    && (!self.native_container || self.private_native_storage)))
    }
    /// Whether the call leaves every element of every operand as it is, so a typed array or a
    /// view is not written through it.
    pub fn reads_only(&self) -> bool {
        (!self.writes_elements || self.native_container) && self.reach == Reach::Contained
    }
}

/// What the table states about one operation: what it does to memory, and under which operand
/// types it cannot fault natively. Every arm states both, so an operation is left out of neither.
pub struct HostRow {
    pub effect: HostEffect,
    /// Empty where no operand types are declared (`fault_contracts::UNDECLARED`).
    pub faults: &'static [Signature],
    native_member: Option<NativeMember>,
}

pub fn host_effect(host: &HostCall) -> HostEffect {
    host_row(host).effect
}

impl HostRow {
    fn native(member: NativeMember, effect: HostEffect) -> Self {
        Self {
            effect,
            faults: faults::UNDECLARED,
            native_member: Some(member),
        }
    }

    /// Whether the selected host receives a copy of the declared struct at this argument
    /// position. This says nothing about writes through its referents or the receiver.
    pub fn copies_struct_argument(&self, position: usize) -> bool {
        use typeudon_fold_vm::abi::{Direction, ExternAbi};
        let Some(contract) = self.native_member.and_then(NativeMember::call_abi) else {
            return false;
        };
        if !contract
            .arguments
            .get(position)
            .is_some_and(|ty| ty.sdk_struct_storage().is_some())
        {
            return false;
        }
        let Some(abi) = ExternAbi::parse(contract.signature) else {
            return false;
        };
        // The registered call puts its receiver first. Ordinary instance signatures omit that
        // implicit receiver; native operators encode it as their first static ABI parameter.
        // The remaining positions are the declared arguments plus the compiler's explicit type
        // operand and trailing Ref result, if any. An unaccounted layout gives no copy proof.
        let declared = contract.arguments.len()
            + usize::from(contract.type_argument.is_some())
            + usize::from(contract.ref_result);
        let receiver_prefix = match abi.parameters().count().checked_sub(declared) {
            Some(0) => 0,
            Some(1) if contract.has_receiver => 1,
            _ => return false,
        };
        let abi_position = receiver_prefix
            + position
            + usize::from(
                contract
                    .type_argument
                    .is_some_and(|ordinal| ordinal <= position),
            );
        abi.parameters()
            .nth(abi_position)
            .is_some_and(|parameter| parameter.direction == Direction::In)
    }
}

/// `local`: the call resolves an object of this program, not a token of a remote holder.
fn owner_reference_effect(local: bool) -> HostEffect {
    HostEffect {
        stores: ArgSet::From(0),
        retains: true,
        result: ResultKind::Unknown,
        reach: Reach::Program,
        // A remote holder checks owner metadata and forwards the
        // original token. Only local resolution can expose fields.
        transport_only: !local,
        local_owner_reference: local,
        may_abort: true,
        private_native_storage: true,
        map_values: MapValues::Unknown,
        ..HostEffect::PURE
    }
}

/// The rows of the operations that change an array or build one from it.
fn array_row(host: &HostCall) -> (HostEffect, &'static [Signature]) {
    use HostCall as H;
    let pure = HostEffect::PURE;
    let fresh = HostEffect {
        result: ResultKind::Fresh,
        same_array_kind_result: true,
        ..pure
    };
    match host {
        H::ArrayPush => (
            HostEffect {
                writes_receiver_only: true,
                length: Length::Appends,
                retains: true,
                ..pure.with_receiver_stores(ArgSet::From(0))
            },
            faults::INSERTION,
        ),
        // The argument of `ArrayPushHole` is the source whose position is left a hole, which
        // nothing keeps.
        H::ArrayPushHole => (
            HostEffect {
                writes_receiver_only: true,
                length: Length::Appends,
                ..pure
            },
            faults::PUSH_HOLE,
        ),
        H::ArrayUnshift => (
            HostEffect {
                writes_receiver_only: true,
                length: Length::Inserts,
                writes_elements: true,
                retains: true,
                ..pure.with_receiver_stores(ArgSet::From(0))
            },
            faults::INSERTION,
        ),
        H::ArrayPop | H::ArrayShift => (
            HostEffect {
                writes_receiver_only: true,
                length: Length::RemovesOne,
                writes_elements: true,
                result: ResultKind::Element,
                ..pure
            },
            faults::SHIFT,
        ),
        // The first two operands are the start and the count.
        H::ArraySplice => (
            HostEffect {
                writes_receiver_only: true,
                length: Length::Changes,
                writes_elements: true,
                retains: true,
                result: ResultKind::Fresh,
                same_array_kind_result: true,
                ..pure.with_receiver_stores(ArgSet::From(2))
            },
            faults::SPLICE,
        ),
        H::ArrayReverse => (
            HostEffect {
                writes_receiver_only: true,
                writes_elements: true,
                result: ResultKind::Receiver,
                same_array_kind_result: true,
                ..pure
            },
            faults::REVERSE,
        ),
        H::ArrayCopyWithin => (
            HostEffect {
                writes_receiver_only: true,
                writes_elements: true,
                result: ResultKind::Receiver,
                same_array_kind_result: true,
                ..pure
            },
            faults::COPY_WITHIN,
        ),
        H::ArrayFill => (
            HostEffect {
                // The existing conservative retention route includes bounds.
                stores: ArgSet::From(0),
                writes_receiver_only: true,
                writes_elements: true,
                retains: true,
                result: ResultKind::Receiver,
                same_array_kind_result: true,
                ..pure.with_receiver_stores(ArgSet::Mask(1))
            },
            faults::FILL,
        ),
        H::ArraySlice => (HostEffect { ..fresh }, faults::SLICE),
        H::ArrayCopy => (fresh, faults::ARRAY_COPY),
        // An operand of a concat that is an element and not an array to spread is stored.
        H::ArrayConcat { elements } => (
            HostEffect {
                stores: ArgSet::Mask(*elements),
                retains: true,
                ..fresh
            },
            faults::CONCAT,
        ),
        _ => unreachable!("an array operation"),
    }
}

/// The rows of the operations on a Map or a list.
fn collection_row(host: &HostCall) -> (HostEffect, &'static [Signature]) {
    use HostCall as H;
    let pure = HostEffect::PURE;
    match host {
        H::Map(kind, member) => {
            let pure = HostEffect {
                map_values: MapValues::Keyed(*kind, *member),
                ..pure
            };
            match member {
                MapMember::Get => (
                    HostEffect {
                        result: ResultKind::Unknown,
                        ..pure
                    },
                    faults::MAP_GET,
                ),
                MapMember::GetPresent => (
                    HostEffect {
                        result: ResultKind::Unknown,
                        ..pure
                    },
                    faults::MAP_GET_PRESENT,
                ),
                MapMember::Set => (
                    HostEffect {
                        map_iteration: MapIteration::Sets,
                        retains: true,
                        ..pure
                    },
                    faults::MAP_SET,
                ),
                MapMember::Has => (pure, faults::MAP_HAS),
                // Why not `pure`: they remove entries, which changes the size of the map.
                MapMember::Delete | MapMember::Clear => (
                    HostEffect {
                        map_iteration: MapIteration::Removes,
                        native_container: true,
                        ..pure
                    },
                    if *member == MapMember::Delete {
                        faults::MAP_HAS
                    } else {
                        faults::MAP_CLEAR
                    },
                ),
            }
        }
        H::MapFirstKey(_) => (
            HostEffect {
                result: ResultKind::Unknown,
                ..pure
            },
            faults::MAP_FIRST_KEY,
        ),
        H::MapToArray(..) | H::MapLoop(..) => (
            HostEffect {
                // The lowered loop is the scaffold of one the program wrote; its body is separate.
                runs_project_code: true,
                map_values: MapValues::Whole,
                ..HostEffect::FRESH
            },
            if matches!(host, H::MapToArray(..)) {
                faults::MAP_ITEMS
            } else {
                faults::UNDECLARED
            },
        ),
        // The items of a list are scalars (`NativeArrayKind`), so no list call retains an array
        // of the program, and its primitives call no function of it. The list itself changes.
        H::List(op) => (
            {
                // The closed-graph proof does not admit native list storage.
                let pure = HostEffect {
                    closed_graph_local: false,
                    ..pure
                };
                let list = HostEffect {
                    native_container: true,
                    ..pure
                };
                match op {
                    ListOp::Length
                    | ListOp::Get
                    | ListOp::IndexOf
                    | ListOp::Includes
                    | ListOp::Reserve => pure,
                    ListOp::Slice | ListOp::Concat => HostEffect {
                        result: ResultKind::Fresh,
                        ..pure
                    },
                    ListOp::ToNative => HostEffect {
                        result: ResultKind::Fresh,
                        ..pure
                    },
                    ListOp::Set | ListOp::Reverse | ListOp::Fill => HostEffect {
                        writes_receiver_only: true,
                        writes_elements: true,
                        ..list
                    },
                    ListOp::Sort => HostEffect {
                        writes_receiver_only: true,
                        writes_elements: true,
                        result: ResultKind::Receiver,
                        ..list
                    },
                    ListOp::Push => HostEffect {
                        writes_receiver_only: true,
                        length: Length::Appends,
                        ..list
                    },
                    ListOp::Insert => HostEffect {
                        writes_receiver_only: true,
                        length: Length::Inserts,
                        writes_elements: true,
                        ..list
                    },
                    ListOp::Pop
                    | ListOp::Clear
                    | ListOp::Truncate
                    | ListOp::Resize
                    | ListOp::RemoveAt => HostEffect {
                        writes_receiver_only: true,
                        length: Length::Shrinks,
                        writes_elements: true,
                        ..list
                    },
                }
            },
            faults::list(*op),
        ),
        _ => unreachable!("a Map or list operation"),
    }
}

/// The Math family owns its scalar effects and totality contracts as one row.
fn math_row(op: MathIntrinsic) -> (HostEffect, &'static [Signature]) {
    let pure = HostEffect::PURE;
    (
        HostEffect {
            closed_graph_local: op != MathIntrinsic::Random,
            varies: op == MathIntrinsic::Random,
            scalar_summary: true,
            ..pure
        },
        match op {
            MathIntrinsic::Floor
            | MathIntrinsic::Ceil
            | MathIntrinsic::Trunc
            | MathIntrinsic::Abs
            | MathIntrinsic::Sqrt => faults::MATH_UNARY,
            MathIntrinsic::Round | MathIntrinsic::Sign | MathIntrinsic::Clz32 => {
                faults::MATH_PRESENT_UNARY
            }
            MathIntrinsic::Max | MathIntrinsic::Min => faults::MATH_EXTREMUM,
            MathIntrinsic::Imul => faults::MATH_IMUL,
            MathIntrinsic::Fround
            | MathIntrinsic::Pow
            | MathIntrinsic::Random
            | MathIntrinsic::Hypot
            | MathIntrinsic::Exp
            | MathIntrinsic::Log
            | MathIntrinsic::Atan
            | MathIntrinsic::Atan2
            | MathIntrinsic::Cbrt
            | MathIntrinsic::Asin
            | MathIntrinsic::Acos
            | MathIntrinsic::Log10
            | MathIntrinsic::Log2
            | MathIntrinsic::Sin
            | MathIntrinsic::Cos
            | MathIntrinsic::Tan
            | MathIntrinsic::Expm1
            | MathIntrinsic::Log1p
            | MathIntrinsic::Asinh
            | MathIntrinsic::Acosh
            | MathIntrinsic::Atanh
            | MathIntrinsic::Sinh
            | MathIntrinsic::Cosh
            | MathIntrinsic::Tanh
            | MathIntrinsic::RelativePosition => faults::UNDECLARED,
        },
    )
}

pub fn host_row(host: &HostCall) -> HostRow {
    use HostCall as H;
    let pure = HostEffect::PURE;
    let (effect, faults) = match host {
        H::OwnerReference { .. }
        | H::OwnerReferenceReceive { .. }
        | H::OwnerReferenceReadOwner { .. }
        | H::OwnerReferenceReadToken { .. } => (
            owner_reference_effect(matches!(host, H::OwnerReference { .. })),
            faults::UNDECLARED,
        ),
        H::Math(op) => math_row(*op),
        H::Convert(call) if let Some(checked) = faults::checked_narrowing(*call) => (
            // The guest throw is observable even where the result is unused.
            HostEffect {
                may_abort: true,
                scalar_summary: true,
                ..pure
            },
            checked.faults,
        ),
        H::Mathf(_) | H::Convert(_) | H::Number => (
            HostEffect {
                scalar_summary: true,
                ..pure
            },
            match host {
                H::Convert(typeudon_hir::ConvertCall {
                    input: typeudon_hir::ScalarKind::Number,
                    output: typeudon_hir::ScalarKind::UdonInt,
                }) => faults::CONVERT_NUMBER_TO_INT,
                _ => faults::UNDECLARED,
            },
        ),
        H::MinInt64 => (
            HostEffect {
                scalar_summary: true,
                ..pure
            },
            faults::MIN_INT64,
        ),
        H::BigInt(_) => (
            HostEffect {
                scalar_summary: true,
                ..pure
            },
            faults::BIGINT,
        ),
        H::BigIntAsUdonInt => (
            HostEffect {
                scalar_summary: true,
                ..pure
            },
            faults::BIGINT_AS_INT,
        ),
        H::UdonConvert(converter) => (
            HostEffect {
                scalar_summary: true,
                ..pure
            },
            match converter {
                UdonConverter::ToUdonInt => faults::TO_INT,
                UdonConverter::TruncToUdonInt => faults::TRUNC_TO_INT,
                UdonConverter::ToUdonFloat => faults::TO_FLOAT,
                UdonConverter::ToUdonDouble => faults::TO_DOUBLE,
                UdonConverter::ToUdonByte => faults::TO_BYTE,
                UdonConverter::ToUdonUInt => faults::TO_UINT,
                UdonConverter::ToUdonLong => faults::TO_LONG,
                UdonConverter::ToUdonULong => faults::TO_ULONG,
            },
        ),
        H::StringSlice => (pure, faults::STRING_RANGE),
        H::StringSearch(search) => (
            pure,
            match search {
                StringSearch::Substring | StringSearch::Substr => faults::STRING_RANGE,
                StringSearch::CharAt | StringSearch::Repeat => faults::STRING_AT,
                StringSearch::CharCodeAt => faults::STRING_CHAR_CODE,
                StringSearch::CodePointAt => faults::STRING_CODE_POINT,
                StringSearch::IndexOf | StringSearch::LastIndexOf => faults::STRING_POSITION,
                StringSearch::Includes | StringSearch::StartsWith | StringSearch::EndsWith => {
                    faults::STRING_TEST
                }
                StringSearch::Concat => faults::STRING_CONCAT,
            },
        ),
        H::StringTransform(_)
        | H::StringToString {
            optional_receiver: false,
        } => (pure, faults::STRING_NULLARY),
        H::NumberPredicate(_) => (
            HostEffect {
                scalar_summary: true,
                ..pure
            },
            faults::NUMBER_PREDICATE,
        ),
        H::StringFromCharCode => (
            HostEffect {
                scalar_summary: true,
                ..pure
            },
            faults::FROM_CHAR_CODE,
        ),
        H::ArrayLengthCheck => (
            HostEffect {
                scalar_summary: true,
                ..pure
            },
            faults::ARRAY_LENGTH_CHECK,
        ),
        H::DateNow => (
            HostEffect {
                varies: true,
                closed_graph_local: false,
                scalar_summary: true,
                ..pure
            },
            faults::UNDECLARED,
        ),
        H::StringToString {
            optional_receiver: true,
        }
        | H::BitConverter(_)
        | H::SystemString(_)
        => (pure, faults::UNDECLARED),
        H::ArrayIndexOf | H::ArrayLastIndexOf => (pure, faults::SEARCH),
        H::NumberToLong { unsigned } => (
            pure,
            if *unsigned {
                faults::NUMBER_TO_ULONG
            } else {
                faults::NUMBER_TO_LONG
            },
        ),
        H::ArrayRequireDense
        | H::ArrayRequireHoleFree
        | H::ArrayRequireUniformUnset
        | H::ArrayRequireNoStoredUndefined
        | H::ArrayRequireNoUndefinedStoredHere
        | H::ArrayRequireNeverLacking
        | H::ArrayRequireIndexOnlyKeys => (HostEffect::LAYOUT_REQUIREMENT, faults::REQUIRE),
        H::ArrayIndexOccupied => (pure, faults::INDEX_OCCUPANCY),
        H::ArrayIncludes => (pure, faults::INCLUDES),
        H::ArrayJoin => (pure, faults::JOIN),
        // The store is into a native array the lowering made, which no source name or view
        // reaches: no element or length of the program changes, and the store still may not be
        // dropped or moved past the join that reads it.
        H::JoinStore => (
            HostEffect {
                native_container: true,
                private_native_storage: true,
                ..pure
            },
            faults::JOIN_STORE,
        ),
        H::JoinStored => (pure, faults::JOIN_STORED),
        H::DebugLog(_) | H::ConsoleLog(_) => (
            HostEffect {
                emits: true,
                closed_graph_local: false,
                scalar_summary: true,
                ..pure
            },
            faults::DEBUG_LOG,
        ),
        H::ArrayPush
        | H::ArrayPushHole
        | H::ArrayUnshift
        | H::ArrayPop
        | H::ArrayShift
        | H::ArraySplice
        | H::ArrayReverse
        | H::ArrayCopyWithin
        | H::ArrayFill
        | H::ArraySlice
        | H::ArrayCopy
        | H::ArrayConcat { .. } => array_row(host),
        H::StringSplit => (HostEffect::FRESH, faults::STRING_SPLIT),
        H::TypedArraySubarray => (HostEffect::FRESH, faults::SUBARRAY),
        H::TypedArraySet => (HostEffect::WRITES, faults::SET),
        H::SystemArray(call) => (
            HostEffect {
                written_argument: Some(call.written_argument()),
                // Why `retains` for the JavaScript copies: they move references between arrays.
                retains: matches!(call, SystemArrayCall::CopyJs | SystemArrayCall::CopyJsRange),
                ..HostEffect::WRITES
            },
            faults::UNDECLARED,
        ),
        H::SystemByteArray(call)
        | H::SystemInt32Array(call)
        | H::SystemInt64Array(call)
        | H::SystemBooleanArray(call)
        | H::SystemSingleArray(call)
        | H::SystemNativeByteArray(call) => (
            match call {
                ByteArrayCall::Create => HostEffect::FRESH,
                ByteArrayCall::Get | ByteArrayCall::Length => pure,
                ByteArrayCall::Set => HostEffect::WRITES,
            },
            faults::UNDECLARED,
        ),
        H::Map(..) | H::MapFirstKey(_) | H::MapToArray(..) | H::MapLoop(..) | H::List(_) => {
            collection_row(host)
        }
        H::Native(member @ NativeMember::External(external)) if is_valid_member(external) => {
            return HostRow::native(*member, native_read(Reach::Query, false));
        }
        // Why `may_abort`: a null receiver or argument still faults, so no pass may move the
        // call ahead of what guards it.
        H::Native(member) if reads_state_only(*member) => {
            let reach = if computes_only(*member) { Reach::Contained } else { Reach::Query };
            return HostRow::native(*member, native_read(reach, true));
        }
        H::Native(member) => return HostRow::native(*member, native_row(*member)),
        H::PropagateCompletion => (
            HostEffect {
                reach: Reach::Engine,
                result: ResultKind::Unknown,
                ..HostEffect::ANY
            },
            faults::UNDECLARED,
        ),
        // The packet is immutable. Narrowing checks the kind and can halt, but it neither calls
        // project code nor writes array elements.
        H::OpaqueNarrow(_) | H::OpaqueFunction(_) => (
            HostEffect {
                may_abort: true,
                closed_graph_local: false,
                ..pure
            },
            faults::UNDECLARED,
        ),
        H::ReasonPacketIsError | H::ReasonPacketIsPromise => (pure, faults::OWNED_BOOLEAN_READ),
        H::ReasonPacketText => (pure, faults::OWNED_TEXT_READ),
        H::ReasonPacketValue(ty) if !ty.nullable() && matches!(ty.payload, Some(typeudon_hir::PayloadKind::Object(_))) => (HostEffect { result: ResultKind::Element, ..pure }, faults::OWNED_OBJECT_PROJECTION),
        H::ReasonPacketValue(ty) if *ty == ValueType::builtin(BuiltinKind::Error) => (HostEffect { result: ResultKind::Element, ..pure }, faults::OWNED_ERROR_PROJECTION),
        H::PromiseCellReasonPacket(_) | H::PromiseCellStartedReasonPacket(_) | H::ReasonPacketValue(_) => (HostEffect { result: ResultKind::Element, ..pure }, faults::PROMISE),
        H::ReasonPacketPack(_) => (HostEffect { stores: ArgSet::From(0), retains: true, result: ResultKind::Fresh, ..pure }, faults::PROMISE),
        H::PromiseReject
        | H::PromiseResolve(_)
        | H::PromiseCellReason | H::PromiseCellReasonValue(_)
        | H::PromiseExecutorCell { .. }
        | H::PromiseExecutorSettle { .. }
        | H::PromiseExecutorAdopt
        | H::PromiseExecutorResult
        | H::PromiseAdopt(_)
        | H::PromiseAdoptThenable { .. }
        | H::PromiseCellValue(..)
        | H::PromiseStart
        // None of these touches a Map itself: the project calls they start are their operands, and
        // what waits for a Promise runs as a later job.
        | H::PromiseCombinator { .. } => (
            HostEffect {
                map_iteration: MapIteration::Unchanged,
                ..HostEffect::ANY
            },
            faults::PROMISE,
        ),
        H::PromiseExecutorPending => (
            HostEffect {
                map_iteration: MapIteration::Unchanged,
                ..HostEffect::ANY
            },
            faults::OWNED_BOOLEAN_READ,
        ),
    };
    HostRow {
        effect,
        faults,
        native_member: None,
    }
}

/// Native reads answer from the engine or their operands and mutate no program storage.
fn native_read(reach: Reach, may_abort: bool) -> HostEffect {
    HostEffect {
        reach,
        may_abort,
        closed_graph_local: false,
        map_iteration: MapIteration::Unknown,
        map_values: MapValues::Unknown,
        result: ResultKind::Unknown,
        ..HostEffect::PURE
    }
}

/// The row of a native member. Every one is as conservative as any engine call; only what it puts
/// into its receiver is stated.
fn native_row(member: NativeMember) -> HostEffect {
    use NativeMember as N;
    let engine = HostEffect {
        reach: Reach::Engine,
        result: ResultKind::Unknown,
        ..HostEffect::ANY
    };
    match member {
        N::ListAdd => HostEffect {
            stores: ArgSet::Mask(0b1),
            ..engine
        },
        N::ListInsert | N::ListSetItem | N::DictionarySetValue => HostEffect {
            stores: ArgSet::Mask(0b10),
            ..engine
        },
        _ => engine,
    }
}

/// The catalog row of the extern `member` calls; `Some(None)` for a read no extern names.
fn catalog_row(member: NativeMember) -> Option<Option<crate::Effect>> {
    let contract;
    let signature = match member {
        NativeMember::External(member) => match &member.access {
            ExternalAccess::Method {
                signature,
                result_by_reference: None,
                ..
            }
            | ExternalAccess::Constructor { signature, .. } => signature.as_str(),
            ExternalAccess::Property { getter, .. } => getter.as_str(),
            // A component of the owner is a heap variable, which no extern reads.
            ExternalAccess::Owner => return Some(None),
            ExternalAccess::Method { .. } => return None,
        },
        // The getters of an immutable vector value, which no extern signature of the program names.
        NativeMember::VectorConstant(..)
        | NativeMember::Vector3X
        | NativeMember::Vector3Y
        | NativeMember::Vector3Z
        | NativeMember::Vector3Magnitude
        | NativeMember::Vector3Normalized
        | NativeMember::Vector2X
        | NativeMember::Vector2Y
        | NativeMember::Vector2SqrMagnitude => return Some(None),
        member => match NativeCallContract::for_member(member) {
            Ok(found) => {
                contract = found;
                contract.signature
            }
            // Why not assumed: a member without a callable signature has no catalog row.
            Err(_) => return None,
        },
    };
    Some(Some(crate::effect(signature)))
}

/// Whether a construction makes a fresh value that nothing else can name yet and runs no code of
/// the program: an array, a list, a typed array, an `Error`, a vector, or an external value the
/// extern catalog records as computed from its operands.
pub fn fresh(target: &NewTarget) -> bool {
    match target {
        NewTarget::Builtin(kind, _) => *kind == BuiltinKind::Error,
        NewTarget::Native(NativeConstructor::Vector3 | NativeConstructor::Vector2) => true,
        NewTarget::Native(NativeConstructor::External(member)) => {
            computes_only(NativeMember::External(member))
        }
        NewTarget::Map(_)
        | NewTarget::Ready(_)
        | NewTarget::Constructor { .. }
        | NewTarget::Native(_) => false,
        NewTarget::TypedArray(_)
        | NewTarget::TypedArrayLiteral(_)
        | NewTarget::NativeArray(_)
        | NewTarget::JoinTexts
        | NewTarget::List(_)
        | NewTarget::ListOf(_)
        | NewTarget::ListFromNative(..)
        | NewTarget::NativeArrayOfElements(_)
        | NewTarget::NativeArrayOfPositions(_)
        | NewTarget::NativeArrayOfNulls
        | NewTarget::NativeArrayOfPresence
        | NewTarget::Array(_)
        | NewTarget::ArrayFromNative(_)
        | NewTarget::ArrayFromNativeElements(_)
        | NewTarget::ArrayFromNativeNulls
        | NewTarget::BoxedArrayOfElements
        | NewTarget::ArrayFromBoxedElements(_)
        | NewTarget::JaggedPositions
        | NewTarget::JaggedPresence
        | NewTarget::ArrayFromJagged(_) => true,
    }
}
/// Whether evaluating `expr` builds its array or list, so that nothing else names that object
/// yet: a literal, a fresh construction (`fresh`) or a call the table says allocates its result.
/// A `subarray` is such an object, but it shares its storage, so a consumer that needs the
/// storage to itself asks for the element type too. A project
/// function's result is not decided here. Why not a call that returns a fresh receiver, such as
/// `fill`: handing those over by value costs more than it saves, so a consumer that wants them
/// asks about the receiver.
pub fn builds_fresh_array(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Array { .. } => true,
        ExprKind::New { target, .. } => fresh(target),
        ExprKind::Call {
            target: CallTarget::Host(host),
            ..
        } => host_effect(host).result == ResultKind::Fresh,
        ExprKind::Call {
            target: CallTarget::Project { .. },
            ..
        }
        | ExprKind::Assign { .. }
        | ExprKind::Update { .. }
        | ExprKind::Await(_)
        | ExprKind::PromiseThen { .. }
        | ExprKind::SetCaughtScalar { .. }
        | ExprKind::Get { .. }
        | ExprKind::Caught(_)
        | ExprKind::CaughtIsError(_)
        | ExprKind::ViewUpcast { .. }
        | ExprKind::ViewDowncast { .. }
        | ExprKind::ViewIs { .. }
        | ExprKind::MixedNarrow { .. }
        | ExprKind::NumberText { .. }
        | ExprKind::Literal(_)
        | ExprKind::Local(_)
        | ExprKind::Module(_)
        | ExprKind::This
        | ExprKind::Unary { .. }
        | ExprKind::Binary { .. }
        | ExprKind::Logical { .. }
        | ExprKind::Conditional { .. }
        | ExprKind::Index(_)
        | ExprKind::Record { .. }
        | ExprKind::Template { .. } => false,
    }
}

/// Whether the extern catalog records that the member computes its result from its operands
/// alone: it writes nothing and runs no code of the program, whatever its class or name.
pub fn computes_only(member: NativeMember) -> bool {
    catalog_row(member).is_some_and(|row| {
        row.is_none_or(|effect| {
            effect.memory == crate::Purity::Pure && effect.cannot_run_project_code()
        })
    })
}

/// A repeated read needs a stable value, not just the absence of writes.
/// A fresh handle or a getter with an unproved receiver fault is not storage.
pub fn repeatable_member(member: NativeMember) -> bool {
    computes_only(member)
        && catalog_row(member).is_some_and(|row| {
            row.is_none_or(|effect| !effect.allocates && effect.faults == crate::Faults::Never)
        })
}

/// Whether the extern catalog records that the member writes nothing and runs no code of the
/// program, though its answer may rest on the state of the engine.
pub fn reads_state_only(member: NativeMember) -> bool {
    catalog_row(member).is_some_and(|row| {
        row.is_none_or(|effect| {
            effect.memory.leaves_state_intact() && effect.cannot_run_project_code()
        })
    })
}

/// Whether the catalog says that `member` runs no code of the program, whatever it writes.
pub fn member_runs_no_project_code(member: NativeMember) -> bool {
    catalog_row(member).is_some_and(|row| row.is_none_or(|effect| effect.cannot_run_project_code()))
}

/// Whether the catalog says that storing into the property `member` runs no code of the program.
pub fn member_store_runs_no_project_code(member: &ExternalMember) -> bool {
    match &member.access {
        ExternalAccess::Property {
            setter: Some(setter),
            ..
        } => crate::effect(setter).cannot_run_project_code(),
        ExternalAccess::Property { setter: None, .. }
        | ExternalAccess::Method { .. }
        | ExternalAccess::Constructor { .. }
        | ExternalAccess::Owner => false,
    }
}

/// Whether calling, constructing or reading the external member cannot run code of the program:
/// only a reviewed row of the extern catalog says so. Why not every property read: that no getter
/// of a scene object raises an event is not established. Whatever has no such row may re-enter,
/// and so may every property write, which this does not answer for.
pub fn runs_no_program_code(access: &ExternalAccess) -> bool {
    let signature = match access {
        // A component of the owner is a heap variable.
        ExternalAccess::Owner => return true,
        ExternalAccess::Property { getter, .. } => getter.as_str(),
        ExternalAccess::Method { signature, .. }
        | ExternalAccess::Constructor { signature, .. } => signature.as_str(),
    };
    crate::effect(signature).cannot_run_project_code()
}

/// `Utilities.IsValid`, which answers false for null.
pub fn is_valid_member(member: &ExternalMember) -> bool {
    member.is_static
        && matches!(
            &member.access,
            ExternalAccess::Method { signature, .. }
                if KnownExtern::of(signature) == Some(KnownExtern::UtilitiesIsValid)
        )
}
