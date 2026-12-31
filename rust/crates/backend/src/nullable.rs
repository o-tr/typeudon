use super::conditional_code::ConditionalCode;
use super::*;
use typeudon_externs::KnownExtern;

/// Whether the two types hold objects of different layouts, directly or as the elements of
/// arrays and the keys and values of maps of the same shape.
pub(super) fn object_layouts_differ(source: ValueType, destination: ValueType) -> bool {
    match (source.payload, destination.payload) {
        (Some(PayloadKind::Object(from)), Some(PayloadKind::Object(to))) => from != to,
        (Some(PayloadKind::Array(from)), Some(PayloadKind::Array(to))) => {
            object_layouts_differ(from.value_type(), to.value_type())
        }
        (Some(PayloadKind::Map(from)), Some(PayloadKind::Map(to))) => {
            object_layouts_differ(from.key.value_type(), to.key.value_type())
                || object_layouts_differ(from.value_type(), to.value_type())
        }
        _ => false,
    }
}

pub(super) fn canonical_native_reference(ty: ValueType) -> bool {
    matches!(
        ty.payload,
        Some(
            PayloadKind::NativeArray(
                NativeArrayKind::Int64 | NativeArrayKind::Byte | NativeArrayKind::Int32
            ) | PayloadKind::TypedArray(_)
        )
    )
}

/// A reference the SDK holds, whose null a cell carries itself.
fn sdk_reference(ty: ValueType) -> bool {
    matches!(ty.payload, Some(PayloadKind::Native(kind)) if kind.is_reference())
}

/// How the absence of a value held in a payload cell is tested.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Absence {
    /// Unity's `==`, so that a destroyed object counts.
    Destroyable,
    /// The reference is null.
    Reference,
    /// A null reference in a host's fresh answer. Why not for a stored value: one that was set
    /// absent keeps its old payload, so its tag stands.
    AnsweredReference,
    /// The tag alone.
    Tag,
}

/// The one choice of that test. Every payload and native kind is named, so that a new one has to
/// be decided here.
pub(super) fn absence(payload: Option<PayloadKind>) -> Absence {
    match payload {
        Some(PayloadKind::Native(kind)) => match kind {
            NativeKind::External(owner) if owner.0.unity_object => Absence::Destroyable,
            NativeKind::External(_) | NativeKind::List | NativeKind::Dictionary => {
                Absence::Reference
            }
            NativeKind::Vector3 | NativeKind::Vector2 | NativeKind::Token => Absence::Tag,
        },
        Some(PayloadKind::Scalar(ScalarKind::String) | PayloadKind::NativeArray(_)) => {
            Absence::AnsweredReference
        }
        Some(
            PayloadKind::Scalar(
                ScalarKind::Boolean
                | ScalarKind::Number
                | ScalarKind::Single
                | ScalarKind::UdonByte
                | ScalarKind::UdonInt
                | ScalarKind::UdonLong
                | ScalarKind::UdonUInt
                | ScalarKind::UdonULong
                | ScalarKind::BigInt,
            )
            | PayloadKind::Unknown
            | PayloadKind::OpaqueNonThenable
            | PayloadKind::View(_)
            | PayloadKind::Builtin(_)
            | PayloadKind::Map(_)
            | PayloadKind::Array(_)
            | PayloadKind::TypedArray(_)
            | PayloadKind::List(_)
            | PayloadKind::ExternalArray(..)
            | PayloadKind::Object(_)
            | PayloadKind::Mixed(_),
        )
        | None => Absence::Tag,
    }
}

/// Type assertions do not remove absence at runtime. Canonical native
/// references retain the argument's tags, but never change payload here.
pub(super) fn parameter_storage(declared: ValueType, argument: ValueType) -> Result<ValueType> {
    if canonical_native_reference(declared)
        && (argument.payload.is_none() || argument.payload == declared.payload)
    {
        declared.join(argument)
    } else {
        Ok(declared)
    }
}

pub(super) fn absent_refusal() -> anyhow::Error {
    crate::refusals::reject(
        crate::refusals::RuleId::AValueThatMayBeUndefinedSuch,
        format_args!(
            "a value that may be undefined, such as an array element the compiler cannot prove in bounds, is stored where the declared type excludes undefined; copy it into a local and test the local (`const v = a[i]; if (v !== undefined) ...`), or declare it as `T | undefined`"
        ),
    )
}

fn null_refusal() -> anyhow::Error {
    crate::refusals::reject(
        crate::refusals::RuleId::AValueThatMayBeNullIs,
        format_args!(
            "a value that may be null is stored where the declared type excludes null; declare it as `T | null` or check it first"
        ),
    )
}

// Nullable storage uses a typed payload and an Int32 tag: present=0,
// null=1, undefined=2. Plain scalars retain their original single slot.
impl Emitter<'_> {
    pub(super) fn null_object(&mut self) -> SlotId {
        let slot = SlotId(self.buffer.heap.len());
        self.buffer.heap.push(HeapSlot {
            kind: SlotKind::Internal,
            symbol: format!("__null_{}", slot.0),
            ty: "SystemObject".into(),
            initializer: None,
        });
        self.slots.null_objects.insert(slot);
        slot
    }

    pub(super) fn tag_literal(&mut self, tag: u8) -> SlotId {
        let slot = SlotId(self.buffer.heap.len());
        self.buffer.heap.push(HeapSlot {
            kind: SlotKind::Internal,
            symbol: format!("__tag_{}", slot.0),
            ty: "SystemInt32".into(),
            initializer: Some(tag.to_string()),
        });
        slot
    }

    pub(super) fn allocate(&mut self, ty: ValueType) -> Value {
        let value = self.allocate_slots(ty);
        if matches!(ty.payload, Some(PayloadKind::Builtin(_))) {
            self.slots.error_values.extend(value.payload);
        }
        if ty.is_opaque() {
            self.slots.unknown_values.extend(value.payload);
        }
        value
    }

    fn allocate_slots(&mut self, ty: ValueType) -> Value {
        Value {
            ty,
            array_bounds: ArrayBounds::UNKNOWN,
            array_density: ArrayDensity::Unknown,
            payload: ty.payload.map(|kind| match kind {
                PayloadKind::Unknown
                | PayloadKind::OpaqueNonThenable
                | PayloadKind::Mixed(_)
                | PayloadKind::Builtin(_)
                | PayloadKind::Map(_)
                | PayloadKind::List(_) => self.object_slot(),
                PayloadKind::Scalar(kind) => self.temporary(kind).slot,
                PayloadKind::Array(_) => self.array_slot(),
                PayloadKind::TypedArray(kind) => self.typed_array_slot(kind),
                PayloadKind::NativeArray(kind) => self.native_array_slot(kind),
                PayloadKind::ExternalArray(element, _) => self.external_array_slot(element),
                PayloadKind::Object(_) | PayloadKind::View(_) => self.object_slot(),
                PayloadKind::Native(kind) => self.native_slot(kind),
            }),
            tag: ty
                .tagged()
                .then(|| self.tag_literal(if ty.null { 1 } else { 2 })),
        }
    }

    pub(super) fn tag(&mut self, value: Value) -> SlotId {
        value.tag.unwrap_or_else(|| {
            self.tag_literal(if value.ty.null {
                1
            } else if value.ty.undefined {
                2
            } else {
                0
            })
        })
    }

    pub(super) fn require_erased_array_density(&self, value: Value) -> Result<()> {
        if matches!(value.ty.payload, Some(PayloadKind::Array(element))
                if element.is_reference() && value.array_density == ArrayDensity::Sparse)
        {
            return Err(
                crate::refusals::RuleId::ErasedSparseReferenceArrayRequiresDensityCapability
                    .error(),
            );
        }
        Ok(())
    }

    pub(super) fn copy_value(&mut self, source: Value, destination: Value) -> Result<()> {
        let mut source = self.adapt_opaque(source, destination.ty)?;
        source = self.adapt_mixed(source, destination.ty)?;
        // TypeScript reduces a union of interfaces to the wider one where a call goes through a union
        // of signatures, so a value can arrive typed by another view than the place it fills; it fits
        // when every class of its view is a class of the place's.
        // View to view alone is not enough: a later write has no contextual type to convert a class
        // instance, which only an initializer gets.
        let plan = store_fit::adapt(
            self.program,
            store_fit::StoreBoundary::Slot,
            source.ty,
            destination.ty,
            Some(store_fit::ScalarStorage::Slot(destination.ty)),
        )
        .map_err(store_fit::adaptation_error)?;
        if let Some(to) = plan.view {
            source = self.view_upcast(source, to)?;
        }
        source =
            self.widen_runtime_stored(source, store_fit::ScalarStorage::Slot(destination.ty))?;
        // Why before the narrowing below: what the checker narrowed can still be absent where the
        // program runs, and the cell it was read into then holds an earlier object.
        let absent_tag = source.ty.nullable().then(|| self.tag(source));
        // The checker narrowed a nullable Unity reference read through a field, whose presence
        // the backend does not track; the payload is the reference itself.
        if plan.present_native {
            source.ty = source.ty.present();
        }
        if let Some(failure) = store_fit::copy_failure(source.ty, destination.ty) {
            // Only the presence differs when the payload fits. That is a program whose value may be
            // absent where its declared type says it is not (an element read the compiler cannot
            // prove in bounds), which the author can fix, so it is a rejection and not an internal
            // failure. The declared type is not widened to admit it: a callable's declared result
            // is its exported layout, and a wider one would change that.
            match failure {
                store_fit::CopyFailure::Undefined => return Err(absent_refusal()),
                store_fit::CopyFailure::Null => return Err(null_refusal()),
                store_fit::CopyFailure::NumberForSingle => {
                    reject_number_for_single(destination.ty, source.ty)?;
                }
                store_fit::CopyFailure::WidthSubtyping => {
                    // Why not a conversion: a field is found by its ordinal in the layout of the
                    // concrete shape, so a record held under a type with fewer properties would be read
                    // at the wrong cells, and copying it would split the identity both views share.
                    return Err(crate::refusals::width_subtyping(
                        crate::refusals::RuleId::WidthSubtyping,
                        source.ty,
                        destination.ty,
                    ));
                }
                store_fit::CopyFailure::DoesNotFit => {
                    return Err(store_fit::StoreMismatch::Slot.error());
                }
            }
        }
        if let Some(PayloadKind::Array(element)) = source.ty.payload {
            use store_fit::ArrayCopyDecision;
            match ArrayCopyDecision::select(
                element,
                source.array_density,
                destination.array_density,
                (&self.mode).into(),
            ) {
                ArrayCopyDecision::Copy => {}
                ArrayCopyDecision::Defer => self.defer_reachable(ProofRule::AssignedDensity),
                ArrayCopyDecision::SparseReference => {
                    return Err(
                        crate::refusals::RuleId::SparseReferenceArrayStorageRequiresDense.error(),
                    );
                }
                ArrayCopyDecision::Incompatible => {
                    return Err(crate::refusals::RuleId::ArrayStorageDensityCapability.error());
                }
            }
        }
        // An external reference derives its presence from the payload, so an absent source must
        // leave a null reference behind rather than the previous object.
        if (canonical_native_reference(destination.ty) || sdk_reference(destination.ty))
            && source.ty.payload.is_none()
        {
            // An absent assignment must clear the reference, including undefined
            // transports that may later be narrowed without copying their slots.
            let null = self.allocate(destination.ty.present()).slot();
            self.copy(null, destination.slot());
        } else if let (Some(source), Some(destination)) = (source.payload, destination.payload) {
            self.copy(source, destination);
        }
        if let Some(destination) = destination.tag {
            let source = self.tag(source);
            self.copy(source, destination);
        }
        if let Some(tag) = absent_tag {
            // A present source copies the present tag, so the absent-payload
            // reset below could never run.
            self.clear_absent_payload(destination, tag);
        }
        Ok(())
    }

    // The exported payload is authoritative: external writers cannot update our
    // private tag. Snapshot it before applying normal nullable value semantics.
    pub(super) fn refresh_serialized_presence(&mut self, value: Value) {
        let Some(payload) = value
            .payload
            .filter(|p| self.slots.serialized_nullable_payloads.contains(p))
        else {
            return;
        };
        let tag = value.tag_slot();
        let Some(absent) = self.absent_reference(payload, Absence::Reference) else {
            return;
        };
        let present = self.label();
        let end = self.label();
        self.push(absent.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(present));
        let null_tag = self.tag_literal(1);
        self.copy(null_tag, tag);
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&present);
        let present_tag = self.tag_literal(0);
        self.copy(present_tag, tag);
        self.mark(&end);
    }

    /// Why the external reference too: a conditional read leaves its payload cell unwritten
    /// when the value is absent, and a later read of the variable would take the earlier
    /// object found there as present.
    fn clear_absent_payload(&mut self, value: Value, tag: SlotId) {
        let Some(payload) = value.payload.filter(|p| {
            sdk_reference(value.ty) || self.slots.serialized_nullable_payloads.contains(p)
        }) else {
            return;
        };
        let zero = self.tag_literal(0);
        let present = self.tags_equal(tag, zero);
        let absent = self.label();
        let end = self.label();
        self.push(present.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(absent));
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&absent);
        let null = self.allocate(value.ty.present()).slot();
        self.buffer.heap[null.0].initializer = None;
        self.copy(null, payload);
        self.mark(&end);
    }

    fn serialized_string_payload(&self, field: &ExprKind) -> Option<SlotId> {
        let ExprKind::Get {
            target: FieldTarget::Behavior(field),
            receiver: None,
        } = field
        else {
            return None;
        };
        self.storage
            .fields
            .get(field)?
            .value
            .payload
            .filter(|payload| self.slots.serialized_strings.contains(payload))
    }

    /// The exported payload that holds a serialized string field, which is authoritative: the
    /// presence tag beside it follows it.
    pub(super) fn serialized_string_field(&self, expression: &Expr) -> Option<ScalarValue> {
        if !self.optimize_number_inputs {
            return None;
        }
        Some(ScalarValue {
            slot: self.serialized_string_payload(&expression.kind)?,
            kind: ScalarKind::String,
        })
    }

    pub(super) fn tags_equal(&mut self, left: SlotId, right: SlotId) -> ScalarValue {
        let result = self.temporary(ScalarKind::Boolean);
        self.push(left);
        self.push(right);
        self.push(result.slot);
        self.buffer.code.push(Instruction::Extern(
            KnownExtern::IntEq.signature().into(),
            3,
        ));
        result
    }

    /// Whether a serialized reference of a non-nullable type is set. Why it is tested although the
    /// type is not nullable: Unity fills a serialized reference after the program is compiled, so a
    /// field declared `x!: T` may hold null, and ECMAScript reads that as absent. `None` for a value
    /// that is not such a handle.
    fn handle_set(&mut self, value: Value) -> Option<ScalarValue> {
        let (Some(PayloadKind::Native(NativeKind::External(owner))), Some(payload)) =
            (value.ty.payload, value.payload)
        else {
            return None;
        };
        if owner.0.struct_storage.is_some() {
            return None;
        }
        let absent = self.absent_reference(payload, absence(value.ty.payload))?;
        let signature = unary_signature(UnaryOperator::LogicalNot, ScalarKind::Boolean)
            .ok()
            .flatten()?;
        Some(self.extern_value(&signature, &[absent], ScalarKind::Boolean))
    }

    /// Asks the host whether `payload` is absent; `None`, and no extern, where the tag alone says.
    pub(super) fn absent_reference(
        &mut self,
        payload: SlotId,
        test: Absence,
    ) -> Option<ScalarValue> {
        let equality = match test {
            Absence::Destroyable => KnownExtern::ObjectEquality,
            Absence::Reference | Absence::AnsweredReference => KnownExtern::ReferenceEquals,
            Absence::Tag => return None,
        };
        let null = self.null_object();
        let absent = self.temporary(ScalarKind::Boolean);
        self.abi_extern(equality.signature(), &[payload, null], absent.slot);
        Some(absent)
    }

    /// The payload an extern receives for a value that may be `null`: an absent value may leave a
    /// stale reference in its payload, so the tag decides whether to pass the null `cell`.
    pub(super) fn null_tested_argument(
        &mut self,
        value: Value,
        cell: impl Fn(&mut Self) -> SlotId,
    ) -> SlotId {
        if value.ty.payload.is_none() {
            return cell(self);
        }
        let payload = value.slot();
        if !value.ty.null {
            return payload;
        }
        let null = cell(self);
        // The owned argument is overwritten on every call.
        let argument = cell(self);
        self.copy(payload, argument);
        let null_tag = self.tag_literal(1);
        let tag = self.tag(value);
        let absent = self.tags_equal(tag, null_tag);
        let done = self.label();
        self.push(absent.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(done));
        self.copy(null, argument);
        self.mark(&done);
        argument
    }

    pub(super) fn is_present(&mut self, value: Value) -> ScalarValue {
        if !value.ty.nullable() {
            if let Some(present) = self.handle_set(value) {
                return present;
            }
            return self.literal(ScalarKind::Boolean, "true".into());
        }
        if value.ty.payload.is_none() {
            return self.literal(ScalarKind::Boolean, "false".into());
        }
        let tag = self.tag(value);
        let present = self.tag_literal(0);
        self.tags_equal(tag, present)
    }

    /// A read in `asserted_reads` that may be absent: an absent or null one halts the program. Why
    /// a halt and not a catchable throw: a thrown error would add a handler path to every site.
    pub(super) fn assert_present(&mut self, value: Value) -> Result<Value> {
        if !value.ty.nullable() || value.ty.payload.is_none() {
            return Ok(value);
        }
        let fault = self.label();
        let end = self.label();
        let present = self.is_present(value);
        self.push(present.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(fault));
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&fault);
        self.halt();
        self.mark(&end);
        Ok(value.present())
    }

    /// Halts the Udon VM. Why not `abi_extern`: it may fold the call away, and this one exists to
    /// fault. A read through a null array halts the Udon VM.
    pub(super) fn halt(&mut self) {
        let signature = KnownExtern::Int32ArrayGet.signature();
        let array = self.heap_cell("absent_element_array", "SystemInt32Array");
        let index = self.int32_literal(0);
        let sink = self.heap_cell("absent_element", "SystemInt32");
        self.buffer.extern_inputs.insert(signature.to_owned(), 2);
        self.push(array);
        self.push(index.0);
        self.push(sink);
        self.buffer
            .code
            .push(Instruction::Extern(signature.into(), 3));
    }

    /// Branches to `end` when `value` is absent. A value whose type cannot be absent has no
    /// such path, so no test is emitted.
    pub(super) fn branch_if_absent(&mut self, value: Value, end: LabelId) {
        if !value.ty.nullable() {
            return;
        }
        let present = self.is_present(value);
        self.push(present.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
    }

    pub(super) fn truthiness(&mut self, value: Value) -> Result<ScalarValue> {
        if !value.ty.nullable() {
            if let Some(present) = self.handle_set(value) {
                return Ok(present);
            }
            return self.present_truthiness(value);
        }
        if !(!matches!(
            value.ty.payload,
            Some(PayloadKind::Native(kind)) if !kind.is_reference()
        )) {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::TruthinessOfAPossiblyAbsentVectorList,
                format_args!(
                    "truthiness of a possibly absent vector, list or dictionary is unsupported: nullable native values are unsupported, so test the index against the array's length instead"
                ),
            ));
        };
        let result = self.is_present(value);
        if value.ty.payload.is_some() {
            let end = self.label();
            self.push(result.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(end));
            let scalar = self.present_truthiness(value.present())?;
            self.copy(scalar.slot, result.slot);
            self.mark(&end);
        }
        Ok(result)
    }

    /// An `unknown` beside a present primitive, in that order.
    fn opaque_operands(left: Value, right: Value) -> Option<(Value, ScalarValue)> {
        let (boxed, other) = if left.ty.is_opaque() {
            (left, right)
        } else {
            (right, left)
        };
        if !boxed.ty.is_opaque() || other.ty.nullable() {
            return None;
        }
        let other = other.plain().ok()?;
        matches!(
            other.kind,
            ScalarKind::Number | ScalarKind::String | ScalarKind::Boolean | ScalarKind::BigInt
        )
        .then_some((boxed, other))
    }

    /// Whether two values are equal.
    pub(super) fn equality(
        &mut self,
        operator: BinaryOperator,
        left: Value,
        right: Value,
    ) -> Result<ScalarValue> {
        self.equality_reading(operator, left, right, None)
    }

    /// `equality` where `element` is the payload and Int32 cell of an element read that gave the
    /// operand that may be absent.
    pub(super) fn equality_reading(
        &mut self,
        operator: BinaryOperator,
        left: Value,
        right: Value,
        element: Option<(SlotId, SlotId)>,
    ) -> Result<ScalarValue> {
        let operator = operators::equality_operator(operator, left.ty, right.ty);
        // Which behaviour a handle stands for, and whether it is `this`, is not decided, so a handle is tested against null and never against another.
        let behaviour = |value: &Value| {
            matches!(value.ty.payload,
                Some(PayloadKind::Native(NativeKind::External(class))) if class.0.behaviour.is_some())
        };
        if !(!((behaviour(&left) && right.ty.payload.is_some())
            || (behaviour(&right) && left.ty.payload.is_some())))
        {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::EqualityBetweenBehaviourReferencesIsUnsupportedUntil,
                format_args!(
                    "equality between behaviour references is unsupported until their identity is decided: compare a reference with null"
                ),
            ));
        };
        if operator.is_strict_equality()
            && let Some((boxed, other)) = Self::opaque_operands(left, right)
        {
            return self.opaque_equality(operator, boxed, other);
        }
        if (left.ty.is_opaque() && right.ty.payload.is_some())
            || (right.ty.is_opaque() && left.ty.payload.is_some())
        {
            return Err(crate::refusals::RuleId::OpaqueUnknownComparisonRequiresNullish.error());
        }
        if (Self::is_mixed(left.ty) || Self::is_mixed(right.ty))
            && left.ty.payload.is_some()
            && right.ty.payload.is_some()
        {
            return self.mixed_equality(operator, left, right);
        }
        if matches!(
            operator,
            BinaryOperator::Equality | BinaryOperator::Inequality
        ) && (left.ty.payload.is_none() || right.ty.payload.is_none())
        {
            left.ty.join(right.ty)?;
            // Abstract equality against null/undefined tests nullishness;
            // it does not coerce a present scalar or object payload.
            let other = if left.ty.payload.is_none() {
                right
            } else {
                left
            };
            let present = self.is_present(other);
            if operator == BinaryOperator::Inequality {
                return Ok(present);
            }
            let signature =
                unary_signature(UnaryOperator::LogicalNot, ScalarKind::Boolean)?.unwrap();
            return Ok(self.extern_value(&signature, &[present], ScalarKind::Boolean));
        }
        // Why a strict comparison of an unset handle with null or undefined is one nullish test: the
        // field's value is Unity's null, which cannot say which of the two Node would hold.
        if matches!(
            operator,
            BinaryOperator::StrictEquality | BinaryOperator::StrictInequality
        ) && (left.ty.payload.is_none() != right.ty.payload.is_none())
        {
            let other = if left.ty.payload.is_none() {
                right
            } else {
                left
            };
            if !other.ty.nullable()
                && let Some(present) = self.handle_set(other)
            {
                if operator == BinaryOperator::StrictInequality {
                    return Ok(present);
                }
                let signature =
                    unary_signature(UnaryOperator::LogicalNot, ScalarKind::Boolean)?.unwrap();
                return Ok(self.extern_value(&signature, &[present], ScalarKind::Boolean));
            }
        }
        if let Some(kind) = operators::unsupported_native_equality(left.ty, right.ty) {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::NativeValueEquality,
                format_args!("equality between {kind} values is unsupported"),
            ));
        }
        if !left.ty.nullable()
            && !right.ty.nullable()
            && (operators::reference_operand(left.ty) || operators::reference_operand(right.ty))
        {
            return self.reference_equality(operator, left, right);
        }
        if !left.ty.nullable() && !right.ty.nullable() {
            let (left, right) = (left.plain()?, right.plain()?);
            // Every Single is exactly a Double, and so is every Byte. Why only two Bytes: a Byte
            // beside another carrier is refused below as a mixed comparison.
            let (left, right) = if [left, right]
                .iter()
                .all(|operand| operand.kind == ScalarKind::UdonByte)
            {
                (
                    self.widen_number_backed(left),
                    self.widen_number_backed(right),
                )
            } else {
                (self.widen_single(left), self.widen_single(right))
            };
            if bigint::bigint_comparison_kinds(left.kind, right.kind) {
                return self.bigint_comparison(operator, left, right);
            }
            // Why decided here and not by the extern: two strings are equal when their UTF-16 code
            // units are (ECMAScript `IsStrictlyEqual`), whatever the target's operator does, and a
            // test of a kind that a declaration fixed (`typeof x === "number"`) compares two texts the
            // program knows.
            if left.kind == ScalarKind::String
                && right.kind == ScalarKind::String
                && let (Some(left), Some(right)) = (
                    self.slots.known_strings.get(&left.slot),
                    self.slots.known_strings.get(&right.slot),
                )
            {
                let equal = left == right;
                let negated = matches!(
                    operator,
                    BinaryOperator::StrictInequality | BinaryOperator::Inequality
                );
                let result = self.constant_literal(&crate::fold::Const::Bool(equal != negated));
                if let Some(result) = result {
                    return Ok(result);
                }
            }
            if let Some(result) = self.uint32_equality(operator, left, right) {
                return Ok(result);
            }
            if let Some(result) = self.int32_equality(operator, left, right)? {
                return Ok(result);
            }
            // These present carriers represent different JavaScript primitive kinds, not
            // different physical layouts of the same kind (such as two Number carriers).
            // Both operands have already been evaluated; strict comparison does not coerce them.
            if matches!(
                (left.kind, right.kind),
                (ScalarKind::Boolean, ScalarKind::String)
                    | (ScalarKind::String, ScalarKind::Boolean)
            ) && matches!(
                operator,
                BinaryOperator::StrictEquality | BinaryOperator::StrictInequality
            ) {
                return Ok(self.literal(
                    ScalarKind::Boolean,
                    (operator == BinaryOperator::StrictInequality).to_string(),
                ));
            }
            let (signature, kind) = binary_signature(operator, left.kind, right.kind)?;
            let result = self.extern_value(&signature, &[left, right], kind);
            return Ok(result);
        }
        if !operator.is_strict_equality() {
            return Err(crate::refusals::RuleId::NullableComparisonRequiresStrictEquality.error());
        }
        // An object and a view of it, or two views, are one handle, which the present-operand
        // comparison below decides; only other payloads need a common type.
        if !matches!(
            (left.ty.payload, right.ty.payload),
            (
                Some(PayloadKind::Object(_) | PayloadKind::View(_)),
                Some(PayloadKind::Object(_) | PayloadKind::View(_)),
            )
        ) {
            left.ty.join(right.ty)?;
        }
        if left.ty.payload.is_some()
            && right.ty.payload.is_some()
            && left.ty.nullable() != right.ty.nullable()
        {
            return self.one_sided_equality(operator, left, right, element);
        }
        let left_tag = self.tag(left);
        let right_tag = self.tag(right);
        if self.optimize_number_inputs
            && operator == BinaryOperator::StrictInequality
            && (left.ty.payload.is_none() || right.ty.payload.is_none())
        {
            let result = self.temporary(ScalarKind::Boolean);
            self.abi_extern(
                KnownExtern::IntNe.signature(),
                &[left_tag, right_tag],
                result.slot,
            );
            return Ok(result);
        }
        let result = self.tags_equal(left_tag, right_tag);
        if left.ty.payload.is_some() && right.ty.payload.is_some() {
            let end = self.label();
            self.push(result.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(end));
            let present = self.is_present(left);
            self.push(present.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(end));
            let equal = self.equality(
                BinaryOperator::StrictEquality,
                left.present(),
                right.present(),
            )?;
            self.copy(equal.slot, result.slot);
            self.mark(&end);
        }
        if operator == BinaryOperator::StrictInequality {
            let signature = unary_signature(UnaryOperator::LogicalNot, ScalarKind::Boolean)?
                .expect("boolean negation signature");
            return Ok(self.extern_value(&signature, &[result], ScalarKind::Boolean));
        }
        Ok(result)
    }

    /// Strict (in)equality of a value that may be absent with one that cannot be: absence alone
    /// decides it, so the operands are compared only where the value is present. `element` is the
    /// payload and Int32 cell of an element read that gave the optional operand; its cell is written
    /// wherever the payload is present, so the comparison reads it instead of the Double.
    fn one_sided_equality(
        &mut self,
        operator: BinaryOperator,
        left: Value,
        right: Value,
        element: Option<(SlotId, SlotId)>,
    ) -> Result<ScalarValue> {
        let left_optional = left.ty.nullable();
        let optional = if left_optional { left } else { right };
        // Why a cell of its own and not the presence test's: a test that only its branch reads can
        // be threaded past by the paths that already know the outcome.
        let result = self.temporary(ScalarKind::Boolean);
        let decided = self.literal(
            ScalarKind::Boolean,
            (operator == BinaryOperator::StrictInequality).to_string(),
        );
        let present = self.is_present(optional);
        let absent = self.label();
        let end = self.label();
        self.push(present.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(absent));
        let value = match element {
            Some((payload, cell))
                if optional.payload == Some(payload)
                    && optional.ty.present() == ValueType::plain(ScalarKind::Number) =>
            {
                self.int32_temporary_number(integer::Int32Value(cell))
                    .into()
            }
            _ => optional.present(),
        };
        let (left, right) = if left_optional {
            (value, right)
        } else {
            (left, value)
        };
        let compared = self.equality(operator, left, right)?;
        self.copy(compared.slot, result.slot);
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&absent);
        self.copy(decided.slot, result.slot);
        self.mark(&end);
        Ok(result)
    }

    fn capture_expression(
        &mut self,
        expression: &Expr,
        returned: bool,
    ) -> Result<(Value, Vec<Instruction>)> {
        self.capture_expression_as(expression, returned, NumberAs::Natural, None)
    }

    fn capture_expression_as(
        &mut self,
        expression: &Expr,
        returned: bool,
        number_as: NumberAs,
        code: Option<&mut ConditionalCode>,
    ) -> Result<(Value, Vec<Instruction>)> {
        let start = self.buffer.code.len();
        // A conditional or logical operand nested in a returned one is returned as well.
        let value =
            self.expression_as_with_conditional_code(expression, returned, number_as, code)?;
        Ok((value, self.buffer.code.split_off(start)))
    }

    /// The code of a call that does not return. Why it is captured apart from the value of its
    /// sibling operand: that operand's result is what the expression yields on the path that
    /// continues.
    fn capture_diverging(&mut self, expression: &Expr) -> Result<Vec<Instruction>> {
        let start = self.buffer.code.len();
        self.discard_expression(expression)?;
        Ok(self.buffer.code.split_off(start))
    }
    fn conditional_with_diverging_arm(
        &mut self,
        test: &Expr,
        yes_expression: &Expr,
        no_expression: &Expr,
        returned: bool,
        code: &mut ConditionalCode,
    ) -> Result<Value> {
        let yes = self.label();
        let no = self.label();
        let end = self.label();
        self.condition(test, &yes, &no)?;
        let yes_diverges = completion_flow::calls_never(self.program, yes_expression);
        let (value, yes_code, no_code) = if yes_diverges {
            let yes_code = self.capture_diverging(yes_expression)?;
            let (value, no_code) =
                self.capture_expression_as(no_expression, returned, NumberAs::Natural, Some(code))?;
            (value, yes_code, no_code)
        } else {
            let (value, yes_code) = self.capture_expression_as(
                yes_expression,
                returned,
                NumberAs::Natural,
                Some(code),
            )?;
            let no_code = self.capture_diverging(no_expression)?;
            (value, yes_code, no_code)
        };
        self.mark(&yes);
        self.buffer.code.extend(yes_code);
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&no);
        self.buffer.code.extend(no_code);
        self.mark(&end);
        Ok(value)
    }

    pub(super) fn conditional_expression(
        &mut self,
        expression: &Expr,
        returned: bool,
        number_as: NumberAs,
        parent: Option<&mut ConditionalCode>,
    ) -> Result<Value> {
        let ExprKind::Conditional { test, yes, no } = &expression.kind else {
            unreachable!("conditional expression");
        };
        let start = self.buffer.code.len();
        let nested = parent.is_some();
        let mut root = ConditionalCode::default();
        let code = parent.unwrap_or(&mut root);
        let value =
            self.conditional_value(test, yes, no, returned, number_as == NumberAs::Int32, code)?;
        if nested {
            let marker = self.label();
            code.defer(&mut self.buffer.code, start, marker, expression.origin);
        } else {
            code.finish(&mut self.buffer.code, start, expression.origin);
        }
        Ok(value)
    }

    fn conditional_value(
        &mut self,
        test: &Expr,
        yes_expression: &Expr,
        no_expression: &Expr,
        returned: bool,
        merge_int32: bool,
        code: &mut ConditionalCode,
    ) -> Result<Value> {
        if completion_flow::calls_never(self.program, yes_expression)
            != completion_flow::calls_never(self.program, no_expression)
        {
            return self.conditional_with_diverging_arm(
                test,
                yes_expression,
                no_expression,
                returned,
                code,
            );
        }
        let yes = self.label();
        let no = self.label();
        let end = self.label();
        self.condition(test, &yes, &no)?;
        // Why the demand follows into a nested conditional: its merge in an Int32 cell is what the
        // outer merge needs from this branch.
        let demanded = |emitter: &mut Self, branch: &Expr| {
            if merge_int32
                && matches!(branch.kind, ExprKind::Conditional { .. })
                && emitter.int32_exact(branch)
            {
                NumberAs::Int32
            } else {
                NumberAs::Natural
            }
        };
        let number_as = demanded(self, yes_expression);
        let captured = self.capture_expression_as(yes_expression, returned, number_as, Some(code));
        let (consequent, mut yes_code) = captured?;
        let number_as = demanded(self, no_expression);
        let captured = self.capture_expression_as(no_expression, returned, number_as, Some(code));
        let (alternate, mut no_code) = captured?;
        let numbers = ValueType::plain(ScalarKind::Number);
        // Why both views are taken before either is tested: taking a view can emit a conversion
        // or a constant, which the output keeps whether or not the other branch has a view.
        let views = if merge_int32
            && self.optimize_number_inputs
            && consequent.ty == numbers
            && alternate.ty == numbers
        {
            let yes_view = self.int32_view_after(consequent, &mut yes_code)?;
            let no_view = self.int32_view_after(alternate, &mut no_code)?;
            yes_view.zip(no_view)
        } else {
            None
        };
        if let Some((yes_cell, no_cell)) = views {
            let cell = self.int32_temporary();
            self.mark(&yes);
            self.buffer.code.extend(yes_code);
            self.copy(yes_cell.slot, cell.0);
            self.buffer.code.push(Instruction::Jump(end));
            self.mark(&no);
            self.buffer.code.extend(no_code);
            self.copy(no_cell.slot, cell.0);
            self.mark(&end);
            return Ok(self.int32_temporary_number(cell).into());
        }
        let mut result = self.allocate(self.merged_type(consequent.ty, alternate.ty)?);
        // Why only a returned conditional skips a branch of `null`: a local that took the
        // narrowed density would refuse a later assignment of an array with other holes.
        result.array_density = if returned {
            consequent.joined_density(&alternate)
        } else {
            consequent.array_density.join(alternate.array_density)
        };
        if returned {
            result.array_bounds = consequent.joined_bounds(&alternate);
        }
        let scalar =
            result.tag.is_none() && matches!(result.ty.payload, Some(PayloadKind::Scalar(_)));
        if scalar {
            self.slots.conditional_results.insert(result.slot());
        }
        // A branch that is itself an unconsumed conditional of the same scalar type already
        // ends in writes to its private result cell, so those writes can target this result.
        let forward = |emitter: &mut Self,
                       branch: Value,
                       instructions: &mut [Instruction],
                       code: &mut ConditionalCode| {
            let Some(inner) = branch.payload.filter(|slot| {
                scalar
                    && branch.tag.is_none()
                    && branch.ty == result.ty
                    && emitter.slots.fresh_results.remove(slot)
            }) else {
                return false;
            };
            code.forward(instructions, inner, result.slot());
            true
        };
        let forward_yes = forward(self, consequent, &mut yes_code, code);
        let forward_no = forward(self, alternate, &mut no_code, code);
        self.mark(&yes);
        self.buffer.code.extend(yes_code);
        if !forward_yes {
            self.copy_value(consequent, result)?;
        }
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&no);
        self.buffer.code.extend(no_code);
        if !forward_no {
            self.copy_value(alternate, result)?;
        }
        self.mark(&end);
        if scalar {
            self.slots.fresh_results.insert(result.slot());
        }
        Ok(result)
    }

    pub(super) fn default_parameter(
        &mut self,
        incoming: Value,
        expression: &Expr,
        expected: ValueType,
    ) -> Result<Value> {
        // Capture even an unused default so unsupported syntax cannot hide in it.
        let (fallback, mut fallback_code) = self.capture_expression(expression, false)?;
        // Why whatever the calls pass: one frame holds the default and every argument, and an array
        // of objects with holes cannot share it with one without.
        self.require_erased_array_density(fallback)?;
        // A scalar storage conversion on either side occurs where it is produced:
        // the fallback after its own code, the argument in front of the test.
        let scalar_storage = store_fit::ScalarStorage::Slot(expected);
        let outer = std::mem::take(&mut self.buffer.code);
        let fallback = self.widen_runtime_stored(fallback, scalar_storage);
        fallback_code.extend(std::mem::replace(&mut self.buffer.code, outer));
        let fallback = fallback?;
        let incoming = self.widen_runtime_stored(incoming, scalar_storage)?;
        let retained = Value {
            ty: ValueType {
                undefined: false,
                ..incoming.ty
            },
            ..incoming
        };
        store_fit::require_default_parameter_fit(expected, retained.ty, fallback.ty)?;
        let mut result = self.allocate(expected);
        result.array_bounds = if incoming.ty == ValueType::UNDEFINED {
            fallback.array_bounds
        } else if !incoming.ty.undefined {
            incoming.array_bounds
        } else {
            incoming.array_bounds.join(fallback.array_bounds)
        };
        result.array_density = if incoming.ty == ValueType::UNDEFINED {
            fallback.array_density
        } else if !incoming.ty.undefined {
            incoming.array_density
        } else {
            incoming.array_density.join(fallback.array_density)
        };
        let use_default = self.label();
        let end = self.label();
        let undefined = if let Some(tag) = incoming.tag {
            let absent_tag = self.tag_literal(2);
            self.tags_equal(tag, absent_tag)
        } else {
            self.literal(ScalarKind::Boolean, incoming.ty.undefined.to_string())
        };
        self.push(undefined.slot);
        let retain = self.label();
        self.buffer.code.push(Instruction::JumpIfFalse(retain));
        self.buffer.code.push(Instruction::Jump(use_default));
        self.mark(&retain);
        if retained.ty.payload.is_some() || retained.ty.null {
            self.copy_value(retained, result)?;
        }
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&use_default);
        self.buffer.code.extend(fallback_code);
        // Why not copied for an argument that cannot be `undefined`: the branch is unreachable, and
        // copying would demand the default's array density of an argument that has another one.
        if incoming.ty.undefined {
            self.copy_value(fallback, result)?;
        }
        self.mark(&end);
        Ok(result)
    }

    pub(super) fn logical_assignment(
        &mut self,
        target: LValue,
        operator: LogicalOperator,
        expression: &Expr,
    ) -> Result<Value> {
        let previous = self.read_lvalue(target)?;
        let (right, right_code) = self.capture_expression(expression, false)?;
        if let LValue::Slot(place) = target
            && !place.value.ty.accepts(right.ty)
        {
            return Err(store_fit::StoreMismatch::LogicalSlot.error());
        }
        let coalesce = operator == LogicalOperator::Coalesce;
        let result_type = if coalesce {
            previous.ty.nullish_result(right.ty)?
        } else {
            previous.ty.join(right.ty)?
        };
        let mut result = self.allocate(result_type);
        result.array_density = previous.array_density.join(right.array_density);
        let assign = self.label();
        let end = self.label();
        let test = if coalesce {
            self.is_present(previous)
        } else {
            self.truthiness(previous)?
        };
        self.push(test.slot);
        if operator == LogicalOperator::And {
            let retain = self.label();
            self.buffer.code.push(Instruction::JumpIfFalse(retain));
            self.buffer.code.push(Instruction::Jump(assign));
            self.mark(&retain);
        } else {
            self.buffer.code.push(Instruction::JumpIfFalse(assign));
        }
        if !coalesce || previous.ty.payload.is_some() {
            self.copy_value(
                if coalesce {
                    previous.present()
                } else {
                    previous
                },
                result,
            )?;
        }
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&assign);
        self.buffer.code.extend(right_code);
        self.store_lvalue(target, right)?;
        self.copy_value(right, result)?;
        self.mark(&end);
        Ok(result)
    }

    pub(super) fn logical_value(
        &mut self,
        operator: LogicalOperator,
        left_expression: &Expr,
        right_expression: &Expr,
        returned: bool,
    ) -> Result<Value> {
        let indexed = if operator == LogicalOperator::Coalesce
            && let ExprKind::Index(read) = &left_expression.kind
        {
            Some(read.array.id)
        } else {
            None
        };
        self.mode.coalesced_read = indexed.is_some();
        // A wide fallback will merge as a Number, so converting the dictionary payload
        // would add a second, unused view. int32_coalesce still requires the actual cell.
        let requested =
            indexed.filter(|_| self.optimize_number_inputs && self.int32_exact(right_expression));
        let previous = std::mem::replace(&mut self.mode.int32_property_read, requested);
        let left = self.expression_in(left_expression, returned);
        self.mode.int32_property_read = previous;
        self.mode.coalesced_read = false;
        let left = left?;
        // The right operand runs when the left is truthy (`&&`) or falsy (`||`).
        let reached = match operator {
            LogicalOperator::And => Some(true),
            LogicalOperator::Or => Some(false),
            LogicalOperator::Coalesce => None,
        };
        if let Some(reached) = reached
            && self.evaluated_typeof_test(left_expression, left) == Some(!reached)
        {
            // Left is the JavaScript result. Its evaluation is already emitted, and the right
            // would not run; do not try to lower it just to compute a join or capture code.
            return Ok(left);
        }
        let diverges = completion_flow::calls_never(self.program, right_expression);
        let (mut right, right_code) = if diverges {
            let code = self.capture_diverging(right_expression)?;
            (Value::absent(ValueType::UNDEFINED), code)
        } else {
            self.capture_expression(right_expression, returned)?
        };
        let coalesce = operator == LogicalOperator::Coalesce;
        // Why not the merge below: a left that cannot be `undefined` or `null` is the result, and
        // returning it keeps the Int32 cell its Double view remembers, which a merge into a fresh
        // Double forgets. Why only a fallback with no code: dropping captured code would also drop
        // the labels and relocations it registered.
        if coalesce
            && !diverges
            && right_code.is_empty()
            && !left.ty.nullable()
            && left.ty.payload.is_some()
            && self.merged_type(left.ty.present(), right.ty)? == left.ty
        {
            return Ok(left);
        }
        if coalesce
            && !diverges
            && let Some(value) = self.byte_coalesce(left, right, &right_code)?
        {
            return Ok(value);
        }
        if coalesce
            && !diverges
            && let Some(value) = self.int32_coalesce(left, right, &right_code)?
        {
            return Ok(value);
        }
        // Why `||` keeps the left present: it is the result only when truthy, and a truthy value is
        // neither `undefined` nor `null`, so a `T | undefined` left does not make the result one.
        let truthy_kept = operator == LogicalOperator::Or;
        // A truthy array or function is never the result of `&&`: only its absent remainder is,
        // so the result takes its type, density and bounds from the right operand alone.
        let left_object_and = operator == LogicalOperator::And
            && left.ty.payload.is_some_and(|payload| {
                matches!(payload, PayloadKind::Array(_)) || self.is_function_payload(payload)
            });
        let left_kept = if left_object_and {
            // The tag stays, so an undefined left is returned as undefined and not as null.
            Value {
                ty: ValueType {
                    payload: None,
                    ..left.ty
                },
                payload: None,
                ..left
            }
        } else if coalesce || truthy_kept {
            left.present()
        } else {
            left
        };
        let retained_type = if left_object_and {
            left_kept.ty
        } else if coalesce || truthy_kept {
            left.ty.present()
        } else {
            left.ty
        };
        // Why the right operand takes the type of what is kept: it never produces a value, so the
        // result is the kept left alone.
        if diverges {
            right = Value {
                array_bounds: left_kept.array_bounds,
                array_density: left_kept.array_density,
                ..Value::absent(retained_type)
            };
        }
        let mut result = self.allocate(self.merged_type(retained_type, right.ty)?);
        // Why only a returned value skips a nullish-only side: see `conditional_value`.
        if returned {
            let kept = left_kept;
            result.array_density = kept.joined_density(&right);
            result.array_bounds = kept.joined_bounds(&right);
        } else {
            result.array_density = if left_object_and {
                right.array_density
            } else {
                left.array_density.join(right.array_density)
            };
        }
        let use_right = if indexed.is_some() {
            self.out_of_range_label()
        } else {
            self.label()
        };
        let end = self.label();
        let test = if coalesce {
            self.is_present(left)
        } else {
            self.truthiness(left)?
        };
        self.push(test.slot);
        if operator == LogicalOperator::And {
            let use_left = self.label();
            self.buffer.code.push(Instruction::JumpIfFalse(use_left));
            self.buffer.code.push(Instruction::Jump(use_right));
            self.mark(&use_left);
        } else {
            self.buffer.code.push(Instruction::JumpIfFalse(use_right));
        }
        if left_object_and {
            if left.ty.nullable() {
                self.copy_value(left_kept, result)?;
            }
        } else if !coalesce || left.ty.payload.is_some() {
            self.copy_value(left_kept, result)?;
        }
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&use_right);
        self.buffer.code.extend(right_code);
        if !diverges {
            self.copy_value(right, result)?;
        }
        self.mark(&end);
        Ok(result)
    }
}

/// A Number stored where a Single is declared. `x as UdonFloat` is the spelling that reaches it
/// and does not convert, so the generic mismatch would not tell the author what to write instead.
pub(super) fn reject_number_for_single(destination: ValueType, source: ValueType) -> Result<()> {
    if super::store_fit::number_for_single(source, destination) {
        return Err(number_for_single_error());
    }
    Ok(())
}

pub(super) fn number_for_single_error() -> anyhow::Error {
    crate::refusals::reject(
        crate::refusals::RuleId::ANumberIsStoredWhereAUdonfloat,
        format_args!(
            "a Number is stored where a UdonFloat (Single) is declared; `as UdonFloat` is a type assertion and does not convert, so write `UdonTypeConverters.toUdonFloat(value)`"
        ),
    )
}
