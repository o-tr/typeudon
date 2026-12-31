//! The pure type adaptation and fit decisions of a storage boundary, shared by the emitter
//! and the pre-emission store facts.
//!
//! Why one module: a store adapts its value (opaque or mixed boxing, view upcast, Single
//! widening, native-reference presence) before deciding whether the adapted type fits the
//! destination. The pre-emission facts must make the same decision as the emitter, so the
//! emitter applies the side effects selected here rather than keeping a second copy of the
//! conditions.
use super::*;

/// An actual opaque initializer cannot establish a different local carrier. Checked scalar
/// narrowing has already produced its value before this storage boundary.
pub(super) fn require_local_initializer(initial: ValueType, declared: ValueType) -> Result<()> {
    if initial.is_opaque() && !declared.is_opaque() {
        return Err(crate::refusals::RuleId::OpaqueLocalRequiresOpaqueStorage.error());
    }
    Ok(())
}

/// A nullable Single keeps its declaration and tag. A present Single's actual carrier is selected
/// for this local, and a mutable local may retain it only from an actual Single initializer.
pub(super) fn local_single_storage(
    initial: ValueType,
    declared: ValueType,
    mutable: bool,
) -> Result<bool> {
    let nullable_single =
        declared.nullable() && declared.payload == Some(PayloadKind::Scalar(ScalarKind::Single));
    let single = !nullable_single
        && (declared == ValueType::plain(ScalarKind::Single)
            || initial == ValueType::plain(ScalarKind::Single));
    if single && mutable && initial != ValueType::plain(ScalarKind::Single) {
        return Err(crate::refusals::RuleId::SingleLocalRequiresActualSingleOrImmutable.error());
    }
    Ok(single)
}

/// Both branches of a default parameter store the actual post-widening carrier in one declared
/// slot. A source declaration alone is not the fit proof for either evaluated branch.
pub(super) fn require_default_parameter_fit(
    expected: ValueType,
    retained: ValueType,
    fallback: ValueType,
) -> Result<()> {
    if expected.accepts(retained) && expected.accepts(fallback) {
        Ok(())
    } else {
        Err(crate::refusals::RuleId::DefaultParameterRequiresDeclaredFit.error())
    }
}

/// Which storage boundary a value is written to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StoreBoundary {
    /// A slot store (`copy_value`): opaque/mixed boxing, view upcast, Single widening and
    /// native-reference presence.
    Slot,
    /// An object-field store (`write_object_field`): opaque/mixed boxing, Single widening.
    ObjectField,
    /// An indexed array element store: mixed boxing, Single widening.
    ArrayElement,
    /// `push`/`unshift`/`splice`/`fill` argument checks: Single widening.
    ArrayAppend,
    /// The pre-store check of a logical assignment to a slot: no adaptation before the check.
    LogicalSlot,
}

/// Why a type adaptation cannot be applied before emission.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum AdaptationFailure {
    OpaqueNative,
    NotAnObject,
    UnknownView,
    ObjectDoesNotImplementView,
    IncompatibleViews,
    NothingImplementsView,
}

impl AdaptationFailure {
    pub(super) fn message(self) -> &'static str {
        match self {
            Self::OpaqueNative => "opaque unknown transport does not support native payloads",
            Self::NotAnObject => "interface views require an actual project object",
            Self::UnknownView => "unknown interface view",
            Self::ObjectDoesNotImplementView => "object does not implement the interface view",
            Self::IncompatibleViews => "incompatible interface views",
            Self::NothingImplementsView => {
                "no class that implements this interface is constructed in the program, so no value of it exists to read a member of or call a method on; construct an implementing class with `new`, or use a class type"
            }
        }
    }
}

/// The adaptation a boundary applies to a source type before the fit test.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) struct StoreAdaptation {
    pub(super) ty: ValueType,
    pub(super) opaque: bool,
    pub(super) mixed: bool,
    pub(super) view: Option<ViewId>,
    pub(super) present_native: bool,
}

/// A slot copy reads storage capability after its value adaptation. Its destination may admit
/// either class, defer an unknown proof in symbolic/dead validation, or have a fixed class.
#[derive(Clone, Copy)]
pub(super) struct CopyDensityMode {
    pub defer_unknown: bool,
    pub uncalled_root: bool,
}

impl From<&EmitMode> for CopyDensityMode {
    fn from(mode: &EmitMode) -> Self {
        Self {
            defer_unknown: mode.validating || mode.unreachable,
            uncalled_root: mode.uncalled_root,
        }
    }
}

/// Outcome of the same storage-density obligation, without any heap slots.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ArrayCopyDecision {
    Copy,
    Defer,
    SparseReference,
    Incompatible,
}

impl ArrayCopyDecision {
    pub(super) fn select(
        element: ArrayElementKind,
        source: ArrayDensity,
        destination: ArrayDensity,
        mode: CopyDensityMode,
    ) -> Self {
        let source = source.for_element(element);
        let destination = destination.for_element(element);
        if source == ArrayDensity::Unknown
            && destination != ArrayDensity::Unknown
            && mode.defer_unknown
        {
            return Self::Defer;
        }
        // An uncalled retained body has no actual holder of its argument.
        if mode.uncalled_root
            && source == ArrayDensity::Unknown
            && destination == ArrayDensity::Sparse
        {
            return Self::Copy;
        }
        if destination.accepts_storage(source) {
            Self::Copy
        } else if element.is_reference() && source == ArrayDensity::Sparse {
            Self::SparseReference
        } else {
            Self::Incompatible
        }
    }
}

/// Why a type does not fit a slot store destination.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum CopyFailure {
    Undefined,
    Null,
    NumberForSingle,
    WidthSubtyping,
    DoesNotFit,
}

/// Why a type does not fit an object-field store destination.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ObjectFailure {
    Undefined,
    WidthSubtyping,
    DoesNotFit,
}

/// Why a type does not fit an array element or append destination.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ArrayFailure {
    NumberForSingle,
    WidthSubtyping,
    DoesNotFit,
}

/// Why a type does not fit `array.push`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum PushFailure {
    NumberForSingle,
    WidthSubtyping,
    Undefined,
    DoesNotFit,
}

/// The error for a type adaptation that cannot be applied.
pub(super) fn adaptation_error(failure: AdaptationFailure) -> anyhow::Error {
    let rule = match failure {
        AdaptationFailure::OpaqueNative => crate::refusals::RuleId::AdaptationOpaqueNative,
        AdaptationFailure::NotAnObject => crate::refusals::RuleId::AdaptationNotAnObject,
        AdaptationFailure::UnknownView => crate::refusals::RuleId::AdaptationUnknownView,
        AdaptationFailure::ObjectDoesNotImplementView => {
            crate::refusals::RuleId::AdaptationObjectDoesNotImplementView
        }
        AdaptationFailure::IncompatibleViews | AdaptationFailure::NothingImplementsView => {
            crate::refusals::RuleId::AdaptationIncompatibleViews
        }
    };
    crate::refusals::reject(rule, format_args!("{}", failure.message()))
}

/// A present value whose kind does not fit a storage boundary. Why one typed table: admission
/// and the emitter read the same fit decision, so the diagnostic and its RuleId come from one
/// place instead of duplicated strings at each caller.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum StoreMismatch {
    Slot,
    ObjectField,
    ArrayStore,
    ArrayPush,
    ArrayUnshift,
    ArraySplice,
    ArrayFill,
    LogicalSlot,
}

impl StoreMismatch {
    pub(super) fn rule(self) -> crate::refusals::RuleId {
        use crate::refusals::RuleId;
        match self {
            Self::Slot => RuleId::RuntimeValueDoesNotFitTheDeclaredStorageType,
            Self::ObjectField => RuleId::RuntimeValueDoesNotFitTheObjectFieldType,
            Self::ArrayStore => RuleId::ArrayStoreRequiresItsActualElementKind,
            Self::ArrayPush => RuleId::ArrayPushRequiresTheActualElementKind2,
            Self::ArrayUnshift => RuleId::ArrayUnshiftRequiresItsActualElementKind,
            Self::ArraySplice => RuleId::SpliceInsertionRequiresTheArrayElementType,
            Self::ArrayFill => RuleId::FillStoresAValueOfTheElement,
            Self::LogicalSlot => RuleId::LogicalAssignmentValueDoesNotFitStorage,
        }
    }

    pub(super) fn error(self) -> anyhow::Error {
        crate::refusals::reject(self.rule(), format_args!("{}", self.rule().rule().text))
    }
}

/// Checked opaque-boxing adaptation, shared by store analysis and actual boxing.
/// A native payload has no ordinary opaque transport; rejection reasons have
/// their own representation and do not consume this adaptation for native values.
pub(super) fn opaque_adaptation(
    source: ValueType,
    expected: ValueType,
) -> Result<Option<ValueType>, AdaptationFailure> {
    if !expected.is_opaque()
        || source.is_opaque()
        || source.payload.is_none()
        || !expected.opaque_accepts(source)
    {
        return Ok(None);
    }
    if matches!(source.payload, Some(PayloadKind::Native(_))) {
        return Err(AdaptationFailure::OpaqueNative);
    }
    Ok(Some(ValueType {
        payload: expected.payload,
        ..source
    }))
}

/// The mixed-boxing type adaptation, when a scalar fills a union of primitive kinds.
/// Why presence is not part of the question, as for `opaque_adaptation`: whether a scalar needs its
/// box depends on its kind alone. An array element is asked with its present type, so a `null` that
/// the array does admit would leave the scalar unboxed and still pass the fit test, which reads the
/// admitted type. The adapted type keeps the presence of the source, and the fit test refuses it.
pub(super) fn mixed_adaptation(source: ValueType, expected: ValueType) -> Option<ValueType> {
    if matches!(expected.payload, Some(PayloadKind::Mixed(_)))
        && matches!(source.payload, Some(PayloadKind::Scalar(_)))
        && expected.present().accepts(source.present())
    {
        Some(ValueType {
            payload: expected.payload,
            ..source
        })
    } else {
        None
    }
}

/// The type of a value upcast to an interface view, with the compatibility checks the
/// emitter applies.
pub(super) fn view_upcast_type(
    objects: &typeudon_hir::Objects,
    source: ValueType,
    view: ViewId,
) -> Result<ValueType, AdaptationFailure> {
    let implementations = &objects
        .views
        .get(&view)
        .ok_or(AdaptationFailure::UnknownView)?
        .implementations;
    match source.payload {
        Some(PayloadKind::Object(shape)) => {
            if !implementations.contains_key(&objects.copied_class(shape)) {
                return Err(AdaptationFailure::ObjectDoesNotImplementView);
            }
        }
        Some(PayloadKind::View(actual)) => {
            let compatible = actual == view
                || objects.views.get(&actual).is_some_and(|from| {
                    from.implementations
                        .keys()
                        .all(|shape| implementations.contains_key(shape))
                });
            if !compatible {
                // A view that nothing implements exists only for calls of an absent value.
                return Err(if implementations.is_empty() {
                    AdaptationFailure::NothingImplementsView
                } else {
                    AdaptationFailure::IncompatibleViews
                });
            }
        }
        None => return Ok(source),
        _ => return Err(AdaptationFailure::NotAnObject),
    }
    Ok(ValueType {
        payload: Some(PayloadKind::View(view)),
        ..source
    })
}

/// The view conversion a slot copy actually performs. The same checked
/// adaptation describes the input to a callable frame before its arguments
/// are joined; the physical handle and absence remain the source's.
pub(super) fn view_adaptation(
    objects: &typeudon_hir::Objects,
    source: ValueType,
    expected: ValueType,
) -> Result<Option<(ValueType, ViewId)>, AdaptationFailure> {
    let to = match (source.payload, expected.payload) {
        (Some(PayloadKind::View(from)), Some(PayloadKind::View(to))) if from != to => to,
        (Some(PayloadKind::Object(_)), Some(PayloadKind::View(to))) => to,
        _ => return Ok(None),
    };
    Ok(Some((view_upcast_type(objects, source, to)?, to)))
}

/// The checked scalar storage destination, independent of the presence an array's
/// density permits. A nullable array element has a different carrier, not just a
/// wider admission mask.
#[derive(Clone, Copy)]
pub(super) enum ScalarStorage {
    Slot(ValueType),
    Array(ArrayElementKind),
}

impl ScalarStorage {
    fn value_type(self) -> ValueType {
        match self {
            Self::Slot(ty) => ty,
            Self::Array(element) => element.value_type(),
        }
    }

    fn ordinary_bigint(self) -> bool {
        match self {
            Self::Slot(ty) => ty == ValueType::plain(ScalarKind::BigInt),
            // Int64-backed arrays have a separate range/physical storage plan.
            Self::Array(element) => element == ArrayElementKind::Scalar(ScalarKind::BigInt),
        }
    }
}

/// A present UdonInt is a branded JS bigint. Once its native computation has
/// completed, an ordinary bigint store holds that same signed, already-wrapped
/// integer as a decimal string. Do not change the native operator or its result
/// computation, and do not infer this storage from a mixed/nullable destination.
pub(super) fn scalar_escape_type(source: ValueType, storage: ScalarStorage) -> ValueType {
    if source == ValueType::plain(ScalarKind::UdonInt) && storage.ordinary_bigint() {
        ValueType::plain(ScalarKind::BigInt)
    } else {
        source
    }
}

/// The adaptation a store boundary applies, and the adapted type the fit test reads.
pub(super) fn adapt(
    program: &Program,
    boundary: StoreBoundary,
    source: ValueType,
    expected: ValueType,
    scalar_storage: Option<ScalarStorage>,
) -> Result<StoreAdaptation, AdaptationFailure> {
    let mut ty = source;
    let mut plan = StoreAdaptation {
        ty: source,
        opaque: false,
        mixed: false,
        view: None,
        present_native: false,
    };
    if matches!(boundary, StoreBoundary::Slot | StoreBoundary::ObjectField)
        && let Some(next) = opaque_adaptation(ty, expected)?
    {
        ty = next;
        plan.opaque = true;
    }
    if matches!(
        boundary,
        StoreBoundary::Slot | StoreBoundary::ObjectField | StoreBoundary::ArrayElement
    ) && let Some(next) = mixed_adaptation(ty, expected)
    {
        ty = next;
        plan.mixed = true;
    }
    if boundary != StoreBoundary::LogicalSlot && widens_single(ty, expected) {
        ty.payload = Some(PayloadKind::Scalar(ScalarKind::Number));
    }
    if boundary != StoreBoundary::LogicalSlot
        && let Some(storage) = scalar_storage
    {
        ty = scalar_escape_type(ty, storage);
    }
    if boundary == StoreBoundary::Slot {
        if let Some((adapted, view)) = view_adaptation(&program.objects, ty, expected)? {
            ty = adapted;
            plan.view = Some(view);
        }
        if matches!(
            expected.payload,
            Some(PayloadKind::Native(NativeKind::External(_)))
        ) && !expected.nullable()
            && (ty.payload == expected.payload || expected.widens_from(ty))
        {
            ty = ty.present();
            plan.present_native = true;
        }
    }
    plan.ty = ty;
    Ok(plan)
}

/// A Single stored where a Number is held: the join of the two is the Number, and every Single
/// converts to it exactly.
pub(super) fn widens_single(source: ValueType, destination: ValueType) -> bool {
    destination.payload == Some(PayloadKind::Scalar(ScalarKind::Number))
        && source.payload == Some(PayloadKind::Scalar(ScalarKind::Single))
}

impl Emitter<'_> {
    pub(super) fn widen_all(
        &mut self,
        values: &[Value],
        element: ArrayElementKind,
    ) -> Result<Vec<Value>> {
        values
            .iter()
            .map(|value| self.widen_runtime_stored(*value, ScalarStorage::Array(element)))
            .collect()
    }

    /// The exact signed conversion selected by the pure storage plan. The
    /// canonical BigInt call converts the actual native cell without repeating
    /// its computation or using a Number (Double) intermediate.
    pub(super) fn escape_scalar_storage(
        &mut self,
        value: Value,
        storage: ScalarStorage,
    ) -> Result<Value> {
        let ty = scalar_escape_type(value.ty, storage);
        if ty == value.ty {
            return Ok(value);
        }
        Ok(self
            .bigint_call(hir::BigIntRepresentation::DecimalString, value, None)?
            .into())
    }

    /// Runtime stores already use the existing Single conversion. Apply the
    /// same scalar escape plan at these authenticated storage boundaries.
    pub(super) fn widen_runtime_stored(
        &mut self,
        value: Value,
        storage: ScalarStorage,
    ) -> Result<Value> {
        let value = self.widen_stored(value, storage.value_type());
        self.escape_scalar_storage(value, storage)
    }

    /// The value as it is held where `destination` is declared, for a Single filling a Number.
    pub(super) fn widen_stored(&mut self, mut value: Value, destination: ValueType) -> Value {
        if widens_single(value.ty, destination)
            && let Some(slot) = value.payload
        {
            let widened = self.widen_single(ScalarValue {
                slot,
                kind: ScalarKind::Single,
            });
            value.payload = Some(widened.slot);
            value.ty.payload = Some(PayloadKind::Scalar(ScalarKind::Number));
        }
        value
    }
}

pub(super) fn number_for_single(source: ValueType, destination: ValueType) -> bool {
    destination.payload == Some(PayloadKind::Scalar(ScalarKind::Single))
        && source.payload == Some(PayloadKind::Scalar(ScalarKind::Number))
}

/// The physical scalar fit for an already-selected ABI parameter. An assertion
/// is not a conversion, and a mismatched carrier cannot select another overload.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum SelectedScalarFit {
    Exact,
    WidenSingle,
    NumberForSingle,
    Mismatch,
}

pub(super) fn selected_scalar_fit(
    source: ScalarKind,
    destination: ScalarKind,
) -> SelectedScalarFit {
    let actual = ValueType::plain(source);
    let selected = ValueType::plain(destination);
    if source == destination {
        SelectedScalarFit::Exact
    } else if widens_single(actual, selected) {
        SelectedScalarFit::WidenSingle
    } else if number_for_single(actual, selected) {
        SelectedScalarFit::NumberForSingle
    } else {
        SelectedScalarFit::Mismatch
    }
}

/// Why `source` does not fit a slot store destination, or `None` when it fits.
pub(super) fn copy_failure(source: ValueType, destination: ValueType) -> Option<CopyFailure> {
    if destination.accepts(source) {
        return None;
    }
    let payload_fits = source.payload.is_none()
        || destination.payload == source.payload
        || destination.widens_from(source)
        || destination.opaque_accepts(source);
    if payload_fits && source.undefined && !destination.undefined {
        return Some(CopyFailure::Undefined);
    }
    if payload_fits && source.null && !destination.null {
        return Some(CopyFailure::Null);
    }
    if number_for_single(source, destination) {
        return Some(CopyFailure::NumberForSingle);
    }
    if nullable::object_layouts_differ(source, destination) {
        return Some(CopyFailure::WidthSubtyping);
    }
    Some(CopyFailure::DoesNotFit)
}

/// Why `source` does not fit an object-field store destination, or `None` when it fits.
pub(super) fn object_field_failure(
    source: ValueType,
    destination: ValueType,
) -> Option<ObjectFailure> {
    if destination.accepts(source) {
        return None;
    }
    if source.undefined
        && !destination.undefined
        && destination.accepts(ValueType {
            undefined: false,
            ..source
        })
    {
        return Some(ObjectFailure::Undefined);
    }
    if nullable::object_layouts_differ(source, destination) {
        return Some(ObjectFailure::WidthSubtyping);
    }
    Some(ObjectFailure::DoesNotFit)
}

/// Why `source` does not fit an array element or append destination, or `None` when it fits.
pub(super) fn array_failure(source: ValueType, destination: ValueType) -> Option<ArrayFailure> {
    if destination.accepts(source) {
        return None;
    }
    if number_for_single(source, destination) {
        return Some(ArrayFailure::NumberForSingle);
    }
    if nullable::object_layouts_differ(source, destination) {
        return Some(ArrayFailure::WidthSubtyping);
    }
    Some(ArrayFailure::DoesNotFit)
}

/// Why `source` does not fit `array.push`, or `None` when it fits.
pub(super) fn push_failure(source: ValueType, destination: ValueType) -> Option<PushFailure> {
    if destination.accepts(source) {
        return None;
    }
    if number_for_single(source, destination) {
        return Some(PushFailure::NumberForSingle);
    }
    if nullable::object_layouts_differ(source, destination) {
        return Some(PushFailure::WidthSubtyping);
    }
    if source.undefined && !destination.undefined {
        return Some(PushFailure::Undefined);
    }
    Some(PushFailure::DoesNotFit)
}

/// The element type an array of `element` admits at `density`, including the presence the
/// descriptor tracks.
pub(super) fn array_admitted_type(element: ArrayElementKind, density: ArrayDensity) -> ValueType {
    let holes = density == ArrayDensity::Sparse;
    let text = element.null_payload();
    ValueType {
        undefined: element.stores_undefined() || holes && element.admits_undefined(),
        null: element.null_holes() || text,
        ..element.value_type()
    }
}

/// The value type `fill` accepts: like the admitted array element, with `null` permitted for
/// every array whose holes or null payload can hold one.
pub(super) fn array_fill_type(element: ArrayElementKind, density: ArrayDensity) -> ValueType {
    ValueType {
        null: element.null_holes() || element.null_payload(),
        ..array_admitted_type(element, density)
    }
}
