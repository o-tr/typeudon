//! The single table of intentional backend refusals.
//!
//! Why one module: every refusal the emitter can raise names a row here, whichever pass asks it.
//! The program as written is judged before anything is emitted, so where a refusal is raised does
//! not change what it means to the author. Admission modules may still construct `Unsupported`
//! directly, for refusals of their own.
#![allow(clippy::disallowed_macros, clippy::disallowed_methods)]
use super::*;

/// Declares the typed identities. `COUNT` is what the table's completeness is checked against.
macro_rules! rule_ids {
    ($($id:ident,)*) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub(crate) enum RuleId {
            $($id,)*
        }
        impl RuleId {
            const COUNT: usize = [$(Self::$id,)*].len();
        }
    };
}

rule_ids! {
    ABigintOrderedAgainstANumberIs,
    ACaughtValueCanOnlyBeRethrown,
    TheKindOfAWrittenCatchBinding,
    AGetterOrAnElementReadNarrowed,
    AHostEnumArgumentMustBeA,
    ALoopWithBreakOrContinueIn,
    AMapValueThatMayBeUndefined,
    ANumberIsStoredWhereAUdonfloat,
    APromiseHandlerThatReturnsAPromise,
    AReadModifyWriteOfAnArray,
    ARequiredPropertyThatMayBeUndefined,
    ASpreadOverAnEarlierValueOf,
    AStoreAtAKeyThatMay,
    AStoreAtAnIndexAboveMax,
    AStoreIntoAnArrayOfReferences,
    AStorePastTheLengthOfAnArray,
    AStringIsIndexedByANumber,
    AUnionOfPrimitiveKindsHoldsNumber,
    AValueThatMayBeNullIs,
    AValueThatMayBeUndefinedCannot,
    AValueThatMayBeUndefinedSuch,
    AVector2Vector3ArrayElementReadAt,
    AdaptationIncompatibleViews,
    AdaptationNotAnObject,
    AdaptationObjectDoesNotImplementView,
    AdaptationOpaqueNative,
    AdaptationUnknownView,
    AnArrayLiteralCanSpreadAnArray,
    AnArrayLongerThanSupported,
    AnArrayOfArraysMadeByNew,
    AnArrayOfArraysOfThisElement,
    AnArrayOfMoreThanMaxSparse,
    AnArrayOfObjectsMadeByNew,
    AnArrayThatHasHolesCannotBe,
    AnArrayWithAFlagFreeLayout,
    AnAsyncCallIsSupportedOnlyAs,
    AnAsyncFunctionReturnsAPromiseOnly,
    AnIndexStoreIntoAnArrayWith,
    AnUnknownValueIsNarrowedByTypeof,
    AndOfAUnionOfPrimitiveKinds,
    ArrayStoreRequiresItsActualElementKind,
    ArrayFromCopiesOnlyAnArrayWithout,
    ArrayIndexMustBeANumber,
    ArrayLengthMustBeAProvenNonnegative,
    ArrayOperationRequiresAStaticallyKnownPresence,
    ArrayPushRequiresTheActualElementKind,
    ArrayPushRequiresTheActualElementKind2,
    ArrayReceiverMustBePresent,
    ArrayReferenceRequired,
    ArrayStoreIndexRepresentable,
    ReferenceIdentityRequiresMatchingPresentTypes,
    ReferenceIdentityExcludesStructValues,
    ReferenceIdentityRequiresStrictEquality,
    OptionalArrayReadRequiresPropertyFreeLayout,
    NumericArrayPropertyRequiresScalarElement,
    ArraySpreadElementKind,
    ArrayUnshiftRequiresItsActualElementKind,
    AsUdonintOfABigintRequiresA,
    AssignmentToACatchBindingDoesNot,
    AsyncBudgetPromiseArgumentsRequireScalarFulfillment,
    AsyncBudgetSlicingDoesNotYetSupport,
    AsyncBudgetSlicingRequiresIsolatedEffects,
    AsyncBudgetSlicingRequiresIsolatedScalarArguments,
    AsyncRejectionIsNotSupportedYet,
    AwaitingAnUnknownOrInterfaceTypedValue,
    BigintDivisionRequiresADivisorProvedNon,
    BigintExponentiationRequiresANonNegativeLiteral,
    BigintNumberInputRequiresAProvenIntegral,
    CapturingPromiseHandlersAreNotSupportedYet,
    CompoundAssignmentToARejectionReasonIs,
    ConstructorMethodPublicationRequiresEveryFieldInitialized,
    ConstructorMethodPublicationRequiresTheConstructorBody,
    ConstructorNormalExitDoesNotEstablishEveryReadyField,
    DeferredProof,
    EffectfulPromiseHandlersAreNotSupportedYet,
    EqualityBetweenBehaviourReferencesIsUnsupportedUntil,
    ErrorMessageRequiresActualStringOrUndefined,
    ErrorPropertyAssignmentRequiresItsDeclaredType,
    ErrorPropertyRequiresAnActualPresentErrorReceiver,
    ExternalArrayReceiverMustBePresent,
    NativeValueEquality,
    FillStoresAValueOfTheElement,
    ForOfBindingRequiresTheActualElement,
    ForOfOverThisValueIsUnsupported,
    HelperAsk,
    ImplicitNumberToTextAdditionRequiresA,
    IntermediatePromiseHandlerResultsRequirePrimitiveValues,
    IntermediatePromiseHandlersRequireAnExpressionResult,
    InternalAMapValueKindWithNo,
    JoinJoinsAnArrayOfNumbersStrings,
    JoinTakesAStringSeparator,
    LogicalAssignmentToAnElementThatMay,
    LogicalAssignmentValueDoesNotFitStorage,
    MapKeyRequiresAnAuthenticatedPresentKey,
    MapOperationRequiresItsActualPresentContract,
    MapValueRequiresItsActualPresentStorageContract,
    MapUnknownProjectionRequiresOpaqueRepresentation,
    MapArrayProjectionNestingUnrepresentable,
    LogicalAssignmentRequiresSupportedPlace,
    LogicalAssignmentRequiresStableIndexedPlace,
    BrandedIntegerUpdateRequiresPresence,
    UdonByteUpdateRequiresConversion,
    NumberUpdateRequiresMutableStorage,
    NeverCallCannotProduceValue,
    VoidCallCannotProduceValue,
    ModuleBindingRequiresInitialization,
    DiscardedConstructorCannotProduceValue,
    ReadonlyObjectFieldAssignment,
    ReadonlyObjectFieldDeletion,
    OpaqueLocalRequiresOpaqueStorage,
    SingleLocalRequiresActualSingleOrImmutable,
    PromiseHandlerReturnRequiresPrimitive,
    PromiseDispatchCannotQueueJob,
    JavaScriptArrayCopyRequiresEffectFreeArguments,
    PromiseSettlingRequiresAtMostOneValue,
    ErasedSparseReferenceArrayRequiresDensityCapability,
    SparseReferenceArrayStorageRequiresDense,
    ArrayStorageDensityCapability,
    MapArrayRequiresFlaggedDescriptor,
    OpaqueUnknownComparisonRequiresNullish,
    NullableComparisonRequiresStrictEquality,
    DefaultParameterRequiresDeclaredFit,
    MixedBoxRequiresPrimitivePayload,
    MixedReadRequiresMemberKind,
    MixedComparisonRequiresStrictEquality,
    MapOfAnArrayThatMayHave,
    MathfIntegerConversionRequiresAProvenFinite,
    MathfIntegerConversionResultIsOutsideThe,
    MixedPrimitiveUnionsAreUnsupportedAsA,
    MixedScalarCoercionsAreUnsupported,
    ModuleInitializersCannotAccessBehaviorInstanceState,
    NativeArrayCopyRequiresADenseArray,
    NewArrayLengthOfAnArrayWith,
    NumberIsintegerIsnanIsfiniteAndIssafeintegerDo,
    ObjectLayoutIsTooLarge,
    OperationOfAnArrayOfStructsIs,
    OperationOfUndefinedSearchAnArrayWhose,
    OperationSearchAnArrayOfNumbersStrings,
    PresenceDemand,
    PromiseAllAndPromiseRaceAreSupported,
    PromiseAllResultsAreSupportedOverPlain,
    PromiseExecutorRejectRequiresAPrimitiveOr,
    PromiseExecutorResolveIsSupportedOnlyFor,
    PromiseHandlerParameterTypeMismatch,
    PromiseHandlerResultDoesNotMatchIts,
    PromiseHandlersCurrentlyCaptureOnlyImmutableScalar,
    PromiseNameIsNotSupportedOverAnArray,
    PromiseNameIsNotSupportedOverAnything,
    PromiseNameIsNotSupportedOverElements,
    PromiseRejectFulfillmentChainsAreNotSupported,
    PromiseRejectionHandlerResultDiffersFromThe,
    PromiseRejectionHandlerResultDiffersFromThe2,
    PromiseRejectionHandlingRequiresNonThrowingCall,
    PromiseRejectionReasonRequiresAnUnknownCarrier,
    PromiseResolveIsSupportedOnlyForA,
    PromiseResolveValueThenSupportsANumber,
    PromiseThenCurrentlyRequiresADirectInternal,
    PromiseThenCurrentlyRequiresAFulfillmentHandler,
    PromiseThenRuntimeIsNotSupported,
    ReadonlyFieldCannotBeWrittenAfterConstructorPublication,
    Refusal,
    ReturnValueDoesNotMatchCallableReturnType,
    RuntimeValueDoesNotFitTheDeclaredStorageType,
    RuntimeValueDoesNotFitTheObjectFieldType,
    SignatureIsNotSupportedByTheSelected,
    SpliceInsertionRequiresTheArrayElementType,
    SplitTakesAStringSeparatorAndA,
    SplitTakesAStringSeparatorAndA2,
    SpreadingAnArrayThatMayHaveHoles,
    StringCaseConversionRequiresAProvenAscii,
    SystemArrayCopyOfPossiblyAbsentElements,
    SystemArrayInitializerOperationRequiresProvedIn,
    SystemArrayOperationRequiresProvedInBounds,
    TextConversionRequiresAPrimitiveValueOr,
    TextOfAMixedTuple,
    ConcatOfAValueThatMayBeAnArray,
    TheKeysOfAMapOrSet,
    TheRequestedScalarIsNotAMember,
    TheTextOfACaughtValueRequires,
    TheTextOfAnArrayOfNumbers,
    TheTextOfAnOperandThatMay,
    ThisCannotBePassedAsAValue,
    ThisHasNoObjectToStandForItHere,
    ThisOperatorOnBigintOperandsIsUnsupported,
    TruthinessOfAPossiblyAbsentVectorList,
    TypedArraySubarrayView,
    TypeofCurrentlyRequiresAnOrdinaryPrimitiveOr,
    UdonArrayReceiverMustBePresent,
    UdonListReceiverMustBePresent,
    UdonarrayIndexingRequiresAProvedInBounds,
    UdonarrayLengthRequiresAProvedNonnegativeInt32,
    UnprovenNumberOperandOfAnImplicitNumber,
    UnsupportedBigintInputRepresentation,
    UnsupportedScalarBinaryOperatorOrOperandKind,
    UnsupportedUdonintOperator,
    UnsupportedUdonuintOperator,
    UnsupportedUdonulongOperator,
    ViewProjectionRequiresAControlFlowShape,
    WidthSubtyping,
    UdonlongOperandsRequireUint64ShiftCounts,
    UdonuintOperandsRequireUint32ShiftCounts,
    UdonintOperandsMustBothBePresentUdonint,
    NumberConversionRequiresUdonintUdonfloatOrAbsence,
    NativeByteScalarRequiresExplicitPromotion,
    BigintArithmeticRequiresBigintOperands,
    BigintInt64OperandRequiresIntegerCarrier,
    NumericOperatorsRequireNumber,
    RelativePositionRequiresNumberLength,
    OperationRequiresNonNullScalar,
    DebugLogRequiresScalarOrNullish,
    BehaviourCallProducesNoUdonulong,
    HostCallRequiresItsDeclaredOperands,
    ArraySearchFromIndexRequiresNumberOrUndefined,
    SearchRequiresCompatibleNeedle,
    SliceSupportsAtMostTwoArguments,
    Int32BackedUint16ArrayHasIndexingAndLengthOnly,
    TypedArraySetRequiresPresentSameClassSource,
    UdonArrayLengthRequiresNonnegativeInt32Integer,
    SystemArrayRejectsInt64ByteNativeCarriers,
}

/// One intentional refusal rule: its stable identity and diagnostic template.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Rule {
    pub(crate) id: RuleId,
    pub(crate) text: &'static str,
}

impl Rule {
    const fn new(id: RuleId, text: &'static str) -> Self {
        Self { id, text }
    }
}

/// Every intentional refusal the backend can raise.
pub(crate) const RULES: &[Rule] = &[
    Rule::new(
        RuleId::ABigintOrderedAgainstANumberIs,
        "a bigint ordered against a Number is supported only when the Number is a compile-time constant",
    ),
    Rule::new(
        RuleId::ACaughtValueCanOnlyBeRethrown,
        "a caught value can only be rethrown, tested with instanceof Error or converted to text: its type is not known when the program is compiled, so it cannot be passed on or used as anything else; to read its `message`, test it with `instanceof Error` first",
    ),
    Rule::new(
        RuleId::TheKindOfAWrittenCatchBinding,
        "the kind of a caught value cannot be read where the catch binding is assigned",
    ),
    Rule::new(
        RuleId::AGetterOrAnElementReadNarrowed,
        "a getter or an element read narrowed by instanceof to a class cannot be read as that class: test a local copy of it",
    ),
    Rule::new(
        RuleId::AHostEnumArgumentMustBeA,
        "a host enum argument must be a constant member of its enum",
    ),
    Rule::new(
        RuleId::ALoopWithBreakOrContinueIn,
        "a loop with break or continue in a constructor body must not publish the object being constructed",
    ),
    Rule::new(
        RuleId::AMapValueThatMayBeUndefined,
        "a Map value that may be undefined has no token",
    ),
    Rule::new(
        RuleId::ANumberIsStoredWhereAUdonfloat,
        "a Number is stored where a UdonFloat (Single) is declared; `as UdonFloat` is a type assertion and does not convert, so write `UdonTypeConverters.toUdonFloat(value)`",
    ),
    Rule::new(
        RuleId::APromiseHandlerThatReturnsAPromise,
        "a Promise handler that returns a Promise is not supported: the chain would adopt its state",
    ),
    Rule::new(
        RuleId::AReadModifyWriteOfAnArray,
        "a read-modify-write of an array with null elements needs an index proven inside its length",
    ),
    Rule::new(
        RuleId::ARequiredPropertyThatMayBeUndefined,
        "a required property that may be undefined",
    ),
    Rule::new(
        RuleId::ASpreadOverAnEarlierValueOf,
        "a spread over an earlier value of a property whose type excludes undefined cannot take a source property that this program may leave present with undefined: Node would store the undefined, and the type has no slot for it; declare the property as `T | undefined`",
    ),
    Rule::new(
        RuleId::AStoreAtAKeyThatMay,
        "a store at a key that may be undefined needs an array that can hold own properties",
    ),
    Rule::new(
        RuleId::AStoreAtAnIndexAboveMax,
        "a store at an index above {MAX_SPARSE_INDEX} would allocate a backing array that large; Udon has no sparse array representation",
    ),
    Rule::new(
        RuleId::AStorePastTheLengthOfAnArray,
        "a store that may be past the length of an array the compiler cannot give holes",
    ),
    Rule::new(
        RuleId::AStoreIntoAnArrayOfReferences,
        "a store into an array of references at a key not proven to be an array index: ECMAScript defines a property there, which this array cannot hold",
    ),
    Rule::new(
        RuleId::AStringIsIndexedByANumber,
        "a string is indexed by a number that is present",
    ),
    Rule::new(
        RuleId::AUnionOfPrimitiveKindsHoldsNumber,
        "a union of primitive kinds holds number, string, boolean and bigint values only",
    ),
    Rule::new(
        RuleId::AValueThatMayBeNullIs,
        "a value that may be null is stored where the declared type excludes null; declare it as `T | null` or check it first",
    ),
    Rule::new(
        RuleId::AValueThatMayBeUndefinedCannot,
        "a value that may be undefined cannot be stored in an array whose layout is not known",
    ),
    Rule::new(
        RuleId::AValueThatMayBeUndefinedSuch,
        "a value that may be undefined, such as an array element the compiler cannot prove in bounds, is stored where the declared type excludes undefined; copy it into a local and test the local (`const v = a[i]; if (v !== undefined) ...`), or declare it as `T | undefined`",
    ),
    Rule::new(
        RuleId::AVector2Vector3ArrayElementReadAt,
        "a Vector2/Vector3 array element read at an index that is not proven inside the array is unsupported: the element can be absent (undefined) and a vector cannot be nullable, so test the index against the array's length or iterate with a counted loop over the array",
    ),
    Rule::new(
        RuleId::AdaptationIncompatibleViews,
        "incompatible interface views",
    ),
    Rule::new(
        RuleId::AdaptationNotAnObject,
        "interface views require an actual project object",
    ),
    Rule::new(
        RuleId::AdaptationObjectDoesNotImplementView,
        "object does not implement the interface view",
    ),
    Rule::new(
        RuleId::AdaptationOpaqueNative,
        "opaque unknown transport does not support native payloads",
    ),
    Rule::new(RuleId::AdaptationUnknownView, "unknown interface view"),
    Rule::new(
        RuleId::AnArrayLiteralCanSpreadAnArray,
        "an array literal can spread an array or a string only, not another iterable",
    ),
    Rule::new(
        RuleId::AnArrayLongerThanSupported,
        "an array of more than {} elements is not supported",
    ),
    Rule::new(
        RuleId::AnArrayOfArraysMadeByNew,
        "an array of arrays made by `new Array<T[]>(length)` or written past its end has holes and cannot be passed to another behaviour; build it with `push` or an array literal",
    ),
    Rule::new(
        RuleId::AnArrayOfArraysOfThisElement,
        "an array of arrays of this element type has no fixed Udon array to travel in",
    ),
    Rule::new(
        RuleId::AnArrayOfMoreThanMaxSparse,
        "an Array of more than {MAX_SPARSE_INDEX} elements would allocate that many cells up front; Udon has no sparse array representation",
    ),
    Rule::new(
        RuleId::AnArrayOfObjectsMadeByNew,
        "an array of objects made by `new Array<T>(length)` or written past its end has holes and cannot be passed to another behaviour; build it with `push` or an array literal",
    ),
    Rule::new(
        RuleId::AnArrayThatHasHolesCannotBe,
        "an array that has holes cannot be a Map value: the Map hands it back without saying which elements are holes, so a hole would read as null",
    ),
    Rule::new(
        RuleId::AnArrayWithAFlagFreeLayout,
        "an array with a flag-free layout needs a presence cell here",
    ),
    Rule::new(
        RuleId::AnAsyncCallIsSupportedOnlyAs,
        "an async call is supported only as the operand of await or the receiver of Promise.then; returning, storing or discarding its Promise is not",
    ),
    Rule::new(
        RuleId::AnAsyncFunctionReturnsAPromiseOnly,
        "an async function returns a Promise only as `return Promise.reject(reason)` or `return Promise.resolve(value)`: adopting another Promise is not supported yet",
    ),
    Rule::new(
        RuleId::AnIndexStoreIntoAnArrayWith,
        "an index store into an array with null elements needs an index proven inside or at its length: a store past the end leaves holes, which read as undefined, while an unset flag here reads as null",
    ),
    Rule::new(
        RuleId::AnUnknownValueIsNarrowedByTypeof,
        "an unknown value is narrowed by typeof to number, string or boolean only",
    ),
    Rule::new(
        RuleId::AndOfAUnionOfPrimitiveKinds,
        "`++` and `--` of a union of primitive kinds need number and bigint kinds only",
    ),
    Rule::new(
        RuleId::ArrayStoreRequiresItsActualElementKind,
        "array store requires its actual element kind and permitted presence",
    ),
    Rule::new(
        RuleId::ArrayFromCopiesOnlyAnArrayWithout,
        "Array.from copies only an array without holes: Node makes each hole a present undefined element; create the array with its length (`new Array<number>(n).fill(0)`) and store only inside it (`const i = ...; if (Number.isInteger(i) && i >= 0 && i < a.length) a[i] = v`)",
    ),
    Rule::new(
        RuleId::ArrayIndexMustBeANumber,
        "array index must be a number",
    ),
    Rule::new(
        RuleId::ArrayLengthMustBeAProvenNonnegative,
        "Array length must be a proven nonnegative Int32 integer",
    ),
    Rule::new(
        RuleId::ArrayOperationRequiresAStaticallyKnownPresence,
        "array operation requires a statically known presence layout",
    ),
    Rule::new(
        RuleId::ArrayPushRequiresTheActualElementKind,
        "array push requires the actual element kind and permitted presence: the value may be undefined, which an array without holes cannot hold",
    ),
    Rule::new(
        RuleId::ArrayPushRequiresTheActualElementKind2,
        "array push requires the actual element kind and permitted presence",
    ),
    Rule::new(
        RuleId::ArrayReceiverMustBePresent,
        "array receiver must be present: copy the array into a local and test it for null or undefined before the use, with no `await` or `yield` in between",
    ),
    Rule::new(RuleId::ArrayReferenceRequired, "array reference required"),
    Rule::new(
        RuleId::ArrayStoreIndexRepresentable,
        "array store index is not a representable nonnegative array index",
    ),
    Rule::new(
        RuleId::ReferenceIdentityRequiresMatchingPresentTypes,
        "reference comparisons require matching present reference types",
    ),
    Rule::new(
        RuleId::ReferenceIdentityExcludesStructValues,
        "struct values are compared with their Equals method, not by identity",
    ),
    Rule::new(
        RuleId::ReferenceIdentityRequiresStrictEquality,
        "reference comparisons require strict equality",
    ),
    Rule::new(
        RuleId::OptionalArrayReadRequiresPropertyFreeLayout,
        "a read at a key that may be undefined needs an array that holds no own property",
    ),
    Rule::new(
        RuleId::NumericArrayPropertyRequiresScalarElement,
        "numeric own array properties require number, string, boolean or bigint elements",
    ),
    Rule::new(
        RuleId::ArraySpreadElementKind,
        "array spread element kind differs: no supported conversion preserves the element representation and presence",
    ),
    Rule::new(
        RuleId::ArrayUnshiftRequiresItsActualElementKind,
        "array unshift requires the actual element kind and permitted presence",
    ),
    Rule::new(
        RuleId::AsUdonintOfABigintRequiresA,
        "`as UdonInt` of a bigint requires a proved Int32 range, which this value lacks; check the value against the Int32 bounds and throw first, as in `if (value < -2147483648n || value > 2147483647n) throw ...`",
    ),
    Rule::new(
        RuleId::AssignmentToACatchBindingDoesNot,
        "assignment to a catch binding does not materialize a plain {:?}",
    ),
    Rule::new(
        RuleId::AsyncBudgetPromiseArgumentsRequireScalarFulfillment,
        "async budget Promise arguments require scalar fulfillment values",
    ),
    Rule::new(
        RuleId::AsyncBudgetSlicingDoesNotYetSupport,
        "async budget slicing does not yet support recursive async calls",
    ),
    Rule::new(
        RuleId::AsyncBudgetSlicingRequiresIsolatedEffects,
        "async budget slicing requires isolated effects",
    ),
    Rule::new(
        RuleId::AsyncBudgetSlicingRequiresIsolatedScalarArguments,
        "async budget slicing requires isolated scalar arguments",
    ),
    Rule::new(
        RuleId::AsyncRejectionIsNotSupportedYet,
        "async rejection is not supported yet",
    ),
    Rule::new(
        RuleId::AwaitingAnUnknownOrInterfaceTypedValue,
        "awaiting an unknown or interface-typed value that may be a thenable is not supported yet",
    ),
    Rule::new(
        RuleId::BigintDivisionRequiresADivisorProvedNon,
        "BigInt division requires a divisor proved non-zero: Node throws a RangeError by zero. Divide by a literal, or copy it into a `const` and bound it on one side of zero, as in `if (d > 0n && d <= 1000000n) { a / d }`",
    ),
    Rule::new(
        RuleId::BigintExponentiationRequiresANonNegativeLiteral,
        "BigInt exponentiation requires a non-negative literal exponent, or one the range analysis keeps from zero up: Node throws a RangeError for a negative one. Copy it into a `const` and bound it on both sides, as in `if (n >= 0n && n <= 64n) { base ** n }`",
    ),
    Rule::new(
        RuleId::BigintNumberInputRequiresAProvenIntegral,
        "BigInt Number input requires a proven integral {} range",
    ),
    Rule::new(
        RuleId::CapturingPromiseHandlersAreNotSupportedYet,
        "capturing Promise handlers are not supported yet",
    ),
    Rule::new(
        RuleId::CompoundAssignmentToARejectionReasonIs,
        "compound assignment to a rejection reason is unsupported",
    ),
    Rule::new(
        RuleId::ConstructorMethodPublicationRequiresEveryFieldInitialized,
        "constructor method publication requires every field initialized",
    ),
    Rule::new(
        RuleId::ConstructorMethodPublicationRequiresTheConstructorBody,
        "constructor method publication requires the constructor body",
    ),
    Rule::new(
        RuleId::ConstructorNormalExitDoesNotEstablishEveryReadyField,
        "constructor normal exit does not establish every Ready field",
    ),
    Rule::new(
        RuleId::DeferredProof,
        "a deferred proof was not settled before final emission",
    ),
    Rule::new(
        RuleId::EffectfulPromiseHandlersAreNotSupportedYet,
        "effectful Promise handlers are not supported yet",
    ),
    Rule::new(
        RuleId::EqualityBetweenBehaviourReferencesIsUnsupportedUntil,
        "equality between behaviour references is unsupported until their identity is decided: compare a reference with null",
    ),
    Rule::new(
        RuleId::ErrorMessageRequiresActualStringOrUndefined,
        "Error message requires actual String or undefined",
    ),
    Rule::new(
        RuleId::ErrorPropertyAssignmentRequiresItsDeclaredType,
        "Error property assignment requires its declared type",
    ),
    Rule::new(
        RuleId::ErrorPropertyRequiresAnActualPresentErrorReceiver,
        "Error property requires an actual present Error receiver",
    ),
    Rule::new(
        RuleId::ExternalArrayReceiverMustBePresent,
        "external array receiver must be present",
    ),
    Rule::new(
        RuleId::NativeValueEquality,
        "equality between {} values is unsupported",
    ),
    Rule::new(
        RuleId::FillStoresAValueOfTheElement,
        "fill stores a value of the element kind and permitted presence",
    ),
    Rule::new(
        RuleId::ForOfBindingRequiresTheActualElement,
        "for-of binding requires the actual element type",
    ),
    Rule::new(
        RuleId::ForOfOverThisValueIsUnsupported,
        "for-of over this value is unsupported: it iterates arrays and Inspector arrays, not another iterable",
    ),
    Rule::new(RuleId::HelperAsk, "compiler helper demand"),
    Rule::new(
        RuleId::ImplicitNumberToTextAdditionRequiresA,
        "implicit Number-to-text addition requires a String or undefined operand",
    ),
    Rule::new(
        RuleId::IntermediatePromiseHandlerResultsRequirePrimitiveValues,
        "intermediate Promise handler results require primitive values",
    ),
    Rule::new(
        RuleId::IntermediatePromiseHandlersRequireAnExpressionResult,
        "intermediate Promise handlers require an expression result",
    ),
    Rule::new(
        RuleId::InternalAMapValueKindWithNo,
        "internal: a Map value kind with no getter reached the Map lowering; the type representation admits only number, string, boolean, udon int and long scalars, and mixed, object, view, array and typed-array values",
    ),
    Rule::new(
        RuleId::JoinJoinsAnArrayOfNumbersStrings,
        "join joins an array of numbers, strings or booleans only",
    ),
    Rule::new(
        RuleId::JoinTakesAStringSeparator,
        "join takes a string separator",
    ),
    Rule::new(
        RuleId::LogicalAssignmentToAnElementThatMay,
        "logical assignment to an element that may be appended is unsupported",
    ),
    Rule::new(
        RuleId::LogicalAssignmentValueDoesNotFitStorage,
        "logical assignment value does not fit storage",
    ),
    Rule::new(
        RuleId::MapKeyRequiresAnAuthenticatedPresentKey,
        "Map key requires a key of one known kind that is not undefined; narrow a key that may be absent first, and fill an array by creating it with its length (`new Array<number>(n).fill(0)`) and storing only inside it",
    ),
    Rule::new(
        RuleId::MapOperationRequiresItsActualPresentContract,
        "Map operation requires its actual present key/value contract",
    ),
    Rule::new(
        RuleId::MapValueRequiresItsActualPresentStorageContract,
        "Map value requires its actual present storage contract",
    ),
    Rule::new(
        RuleId::MapUnknownProjectionRequiresOpaqueRepresentation,
        "Map unknown values require an opaque array representation",
    ),
    Rule::new(
        RuleId::MapArrayProjectionNestingUnrepresentable,
        "a Map of arrays nests too deeply",
    ),
    Rule::new(
        RuleId::LogicalAssignmentRequiresSupportedPlace,
        "logical assignments require a scalar slot, an array element or an object field",
    ),
    Rule::new(
        RuleId::LogicalAssignmentRequiresStableIndexedPlace,
        "logical assignment to an element requires a right side that cannot change the place",
    ),
    Rule::new(
        RuleId::BrandedIntegerUpdateRequiresPresence,
        "an update of a branded integer needs a value that is present: an element needs an index proven in range",
    ),
    Rule::new(
        RuleId::UdonByteUpdateRequiresConversion,
        "UdonByte has no arithmetic, `++` and `--` included: compute a UdonInt and convert it with toUdonByte",
    ),
    Rule::new(
        RuleId::NumberUpdateRequiresMutableStorage,
        "updates require mutable Number storage",
    ),
    Rule::new(
        RuleId::NeverCallCannotProduceValue,
        "a call of a never-typed function cannot be used as a value here",
    ),
    Rule::new(
        RuleId::VoidCallCannotProduceValue,
        "void call cannot be used as a value",
    ),
    Rule::new(
        RuleId::ModuleBindingRequiresInitialization,
        "module binding used before initialization",
    ),
    Rule::new(
        RuleId::DiscardedConstructorCannotProduceValue,
        "discarded constructor cannot be used as a value",
    ),
    Rule::new(
        RuleId::ReadonlyObjectFieldAssignment,
        "cannot assign to readonly object field",
    ),
    Rule::new(
        RuleId::ReadonlyObjectFieldDeletion,
        "cannot delete readonly object field",
    ),
    Rule::new(
        RuleId::OpaqueLocalRequiresOpaqueStorage,
        "opaque unknown values cannot establish a typed local carrier",
    ),
    Rule::new(
        RuleId::SingleLocalRequiresActualSingleOrImmutable,
        "Single values require immutable local storage",
    ),
    Rule::new(
        RuleId::PromiseHandlerReturnRequiresPrimitive,
        "Promise handler return requires a primitive value",
    ),
    Rule::new(
        RuleId::PromiseDispatchCannotQueueJob,
        "a Promise handler that queues a job cannot run in the dispatch routine",
    ),
    Rule::new(
        RuleId::JavaScriptArrayCopyRequiresEffectFreeArguments,
        "JavaScript array Copy requires effect-free arguments",
    ),
    Rule::new(
        RuleId::PromiseSettlingRequiresAtMostOneValue,
        "Promise.resolve and Promise.reject take at most one value",
    ),
    Rule::new(
        RuleId::SparseReferenceArrayStorageRequiresDense,
        "an array of objects made by `new Array<T>(length)` or written past its end, or one of Promises that stores `undefined`, has holes and cannot be returned or stored where an array of objects is held; build it with `push` or an array literal",
    ),
    Rule::new(
        RuleId::ArrayStorageDensityCapability,
        "array assignment cannot change its storage density capability",
    ),
    Rule::new(
        RuleId::MapArrayRequiresFlaggedDescriptor,
        "Map array storage requires a flagged descriptor",
    ),
    Rule::new(
        RuleId::ErasedSparseReferenceArrayRequiresDensityCapability,
        "sparse reference arrays require an explicit density capability at this storage boundary: the array has holes, or may have them, because a store may be past its length or `new Array<T>(length)` made it",
    ),
    Rule::new(
        RuleId::OpaqueUnknownComparisonRequiresNullish,
        "opaque unknown values support only null or undefined comparisons",
    ),
    Rule::new(
        RuleId::NullableComparisonRequiresStrictEquality,
        "nullable comparisons require strict equality",
    ),
    Rule::new(
        RuleId::DefaultParameterRequiresDeclaredFit,
        "default parameter value does not fit its declared type",
    ),
    Rule::new(
        RuleId::MixedBoxRequiresPrimitivePayload,
        "a value of this type does not fit a union of primitive kinds",
    ),
    Rule::new(
        RuleId::MixedReadRequiresMemberKind,
        "a union of primitive kinds is read as one of its kinds",
    ),
    Rule::new(
        RuleId::MixedComparisonRequiresStrictEquality,
        "a union of primitive kinds is compared with strict equality only",
    ),
    Rule::new(
        RuleId::MapOfAnArrayThatMayHave,
        "map of an array that may have holes needs a result whose holes the analysis tracked: a hole cannot be stored in an array of references",
    ),
    Rule::new(
        RuleId::MathfIntegerConversionRequiresAProvenFinite,
        "Mathf integer conversion requires a proven finite Int32-range result",
    ),
    Rule::new(
        RuleId::MathfIntegerConversionResultIsOutsideThe,
        "Mathf integer conversion result is outside the proven finite Int32 range",
    ),
    Rule::new(
        RuleId::MixedPrimitiveUnionsAreUnsupportedAsA,
        "mixed primitive unions are unsupported as a whole value in this operation: it needs the kind the value holds; narrow it first (`typeof v === \"string\"` or `v === 1`) or compare it with `===`",
    ),
    Rule::new(
        RuleId::MixedScalarCoercionsAreUnsupported,
        "mixed scalar coercions are unsupported",
    ),
    Rule::new(
        RuleId::ModuleInitializersCannotAccessBehaviorInstanceState,
        "module initializers cannot access behavior instance state",
    ),
    Rule::new(
        RuleId::NativeArrayCopyRequiresADenseArray,
        "native array copy requires a dense array without holes or undefined",
    ),
    Rule::new(
        RuleId::NewArrayLengthOfAnArrayWith,
        "new Array(length) of an array with null elements is not supported",
    ),
    Rule::new(
        RuleId::NumberIsintegerIsnanIsfiniteAndIssafeintegerDo,
        "Number.isInteger, isNaN, isFinite and isSafeInteger do not yet support native numeric storage",
    ),
    Rule::new(RuleId::ObjectLayoutIsTooLarge, "object layout is too large"),
    Rule::new(
        RuleId::OperationOfAnArrayOfStructsIs,
        "{operation} of an array of structs is not supported: structs are compared with their Equals method, not by identity",
    ),
    Rule::new(
        RuleId::OperationOfUndefinedSearchAnArrayWhose,
        "{operation} of undefined search an array whose elements may be undefined only",
    ),
    Rule::new(
        RuleId::OperationSearchAnArrayOfNumbersStrings,
        "{operation} search an array of numbers, strings, booleans or objects only",
    ),
    Rule::new(
        RuleId::PresenceDemand,
        "nullable object receiver requires a presence guard",
    ),
    Rule::new(
        RuleId::PromiseAllAndPromiseRaceAreSupported,
        "Promise.all and Promise.race are supported only as the operand of an awaited expression statement",
    ),
    Rule::new(
        RuleId::PromiseAllResultsAreSupportedOverPlain,
        "Promise.all results are supported over plain number, boolean, string, record and array values only",
    ),
    Rule::new(
        RuleId::PromiseExecutorRejectRequiresAPrimitiveOr,
        "Promise executor reject requires a primitive or Error reason",
    ),
    Rule::new(
        RuleId::PromiseExecutorResolveIsSupportedOnlyFor,
        "Promise executor resolve is supported only for a value that cannot be a thenable: an interface or unknown value may be adopted",
    ),
    Rule::new(
        RuleId::PromiseHandlerParameterTypeMismatch,
        "Promise handler parameter type mismatch",
    ),
    Rule::new(
        RuleId::PromiseHandlerResultDoesNotMatchIts,
        "Promise handler result does not match its declared type, or is a Promise that the chain would adopt",
    ),
    Rule::new(
        RuleId::PromiseHandlersCurrentlyCaptureOnlyImmutableScalar,
        "Promise handlers currently capture only immutable scalar bindings",
    ),
    Rule::new(
        RuleId::PromiseNameIsNotSupportedOverAnArray,
        "Promise.{name} is not supported over an array value that is not an array of Promises without holes",
    ),
    Rule::new(
        RuleId::PromiseNameIsNotSupportedOverAnything,
        "Promise.{name} is not supported over anything but direct calls of project async functions",
    ),
    Rule::new(
        RuleId::PromiseNameIsNotSupportedOverElements,
        "Promise.{name} is not supported over elements of different result types",
    ),
    Rule::new(
        RuleId::PromiseRejectFulfillmentChainsAreNotSupported,
        "Promise.reject fulfillment chains are not supported yet",
    ),
    Rule::new(
        RuleId::PromiseRejectionHandlerResultDiffersFromThe,
        "Promise rejection handler result differs from the fulfillment handler result",
    ),
    Rule::new(
        RuleId::PromiseRejectionHandlerResultDiffersFromThe2,
        "Promise rejection handler result differs from the fulfilled value it replaces",
    ),
    Rule::new(
        RuleId::PromiseRejectionHandlingRequiresNonThrowingCall,
        "Promise rejection handling requires non-throwing call arguments",
    ),
    Rule::new(
        RuleId::PromiseRejectionReasonRequiresAnUnknownCarrier,
        "Promise rejection reason requires an unknown carrier",
    ),
    Rule::new(
        RuleId::PromiseResolveIsSupportedOnlyForA,
        "Promise.resolve is supported only for a value that cannot be a thenable: an interface or unknown value may be adopted",
    ),
    Rule::new(
        RuleId::PromiseResolveValueThenSupportsANumber,
        "Promise.resolve(value).then supports a number, string, boolean, null, undefined or a project async call: another value could be a thenable",
    ),
    Rule::new(
        RuleId::PromiseThenCurrentlyRequiresADirectInternal,
        "Promise.then currently requires a direct internal async call",
    ),
    Rule::new(
        RuleId::PromiseThenCurrentlyRequiresAFulfillmentHandler,
        "Promise.then currently requires a fulfillment handler",
    ),
    Rule::new(
        RuleId::PromiseThenRuntimeIsNotSupported,
        "Promise.then runtime is not supported",
    ),
    Rule::new(
        RuleId::ReadonlyFieldCannotBeWrittenAfterConstructorPublication,
        "readonly field cannot be written after constructor publication",
    ),
    Rule::new(RuleId::Refusal, "{refusal}"),
    Rule::new(
        RuleId::ReturnValueDoesNotMatchCallableReturnType,
        "return value does not match callable return type",
    ),
    Rule::new(
        RuleId::RuntimeValueDoesNotFitTheDeclaredStorageType,
        "runtime value does not fit the declared storage type",
    ),
    Rule::new(
        RuleId::RuntimeValueDoesNotFitTheObjectFieldType,
        "runtime value does not fit the object field type",
    ),
    Rule::new(
        RuleId::SignatureIsNotSupportedByTheSelected,
        "{signature} is not supported by the selected target extern capabilities",
    ),
    Rule::new(
        RuleId::SpliceInsertionRequiresTheArrayElementType,
        "splice insertion requires the array element type",
    ),
    Rule::new(
        RuleId::SplitTakesAStringSeparatorAndA,
        "split takes a string separator and a limit",
    ),
    Rule::new(
        RuleId::SplitTakesAStringSeparatorAndA2,
        "split takes a string separator and a number limit",
    ),
    Rule::new(
        RuleId::SpreadingAnArrayThatMayHaveHoles,
        "spreading an array that may have holes is unsupported: Node makes each hole a present undefined element; create the array with its length (`new Array<number>(n).fill(0)`) and store only inside it (`const i = ...; if (Number.isInteger(i) && i >= 0 && i < a.length) a[i] = v`)",
    ),
    Rule::new(
        RuleId::StringCaseConversionRequiresAProvenAscii,
        "string case conversion requires a proven ASCII input: ECMAScript maps other characters by its own tables (ß to SS, a final sigma, İ), which the host's ToUpper and ToLower do not reproduce",
    ),
    Rule::new(
        RuleId::SystemArrayCopyOfPossiblyAbsentElements,
        "System.Array copy of possibly absent elements requires a destination with presence cells",
    ),
    Rule::new(
        RuleId::SystemArrayInitializerOperationRequiresProvedIn,
        "System.Array initializer operation requires proved in-bounds Int32 ranges",
    ),
    Rule::new(
        RuleId::SystemArrayOperationRequiresProvedInBounds,
        "System.Array operation requires proved in-bounds Int32 ranges",
    ),
    Rule::new(
        RuleId::TextConversionRequiresAPrimitiveValueOr,
        "text conversion requires a primitive value, or an object of a program that declares no toString, valueOf or computed member, or a project instance with a proved conversion of its actual class (declares toString(): string with a proved hint order, or a primitive valueOf selected first)",
    ),
    Rule::new(
        RuleId::TextOfAMixedTuple,
        "the text of a tuple whose elements differ in type is unsupported: it is stored as a record, and its text is that of its elements; write the elements, as in `${t[0]},${t[1]}`",
    ),
    Rule::new(
        RuleId::ConcatOfAValueThatMayBeAnArray,
        "whether this `concat` argument is an array is not known from how it is stored (an `unknown`, or a tuple whose elements differ in type, which is stored as a record): an array is copied and any other value appended; write `[value]` to append it, or spread the arrays into a new array",
    ),
    Rule::new(
        RuleId::TheKeysOfAMapOrSet,
        "the keys of a Map or Set whose key may be null are not available as an array of arrays",
    ),
    Rule::new(
        RuleId::TheRequestedScalarIsNotAMember,
        "the requested scalar is not a member of the proven thrown value layout",
    ),
    Rule::new(
        RuleId::TheTextOfACaughtValueRequires,
        "the text of a caught value requires every thrown value to be an Error, a string, a number, a boolean, null or undefined, or an object of a program that declares no `toString`, `valueOf` or computed member: this program also throws another kind of value, whose text a catch cannot recover",
    ),
    Rule::new(
        RuleId::TheTextOfAnArrayOfNumbers,
        "the text of an array of numbers is not supported: write `join` with its separator, which spells each number. A `join` of numbers runs as a loop in front of its statement, so it cannot follow a call or an assignment in the same statement: move it into a statement of its own",
    ),
    Rule::new(
        RuleId::TheTextOfAnOperandThatMay,
        "the text of an operand that may be absent: Node throws on an absent receiver of toString()",
    ),
    Rule::new(
        RuleId::ThisCannotBePassedAsAValue,
        "`this` cannot be passed as a value during construction (in a field initializer, or before the constructor has assigned every field); pass it after every field is assigned",
    ),
    Rule::new(
        RuleId::ThisHasNoObjectToStandForItHere,
        "`this` has no object to stand for it here: a behaviour's `this` is a value only where an interface is expected whose members are public methods of that behaviour, or where the handle of its class is expected",
    ),
    Rule::new(
        RuleId::ThisOperatorOnBigintOperandsIsUnsupported,
        "this operator on BigInt operands is unsupported",
    ),
    Rule::new(
        RuleId::TruthinessOfAPossiblyAbsentVectorList,
        "truthiness of a possibly absent vector, list or dictionary is unsupported: nullable native values are unsupported, so test the index against the array's length instead",
    ),
    Rule::new(
        RuleId::TypedArraySubarrayView,
        "typed array subarray is a view of its source: it is compiled as a copy only when no write can reach the source or the view, and this program may write to one of them",
    ),
    Rule::new(
        RuleId::TypeofCurrentlyRequiresAnOrdinaryPrimitiveOr,
        "typeof currently requires an ordinary primitive or nullish value",
    ),
    Rule::new(
        RuleId::UdonArrayReceiverMustBePresent,
        "UdonArray receiver must be present",
    ),
    Rule::new(
        RuleId::UdonListReceiverMustBePresent,
        "UdonList receiver must be present: a list read from an array needs an index proved in bounds",
    ),
    Rule::new(
        RuleId::UdonarrayIndexingRequiresAProvedInBounds,
        "UdonArray indexing requires a proved in-bounds integer",
    ),
    Rule::new(
        RuleId::UdonarrayLengthRequiresAProvedNonnegativeInt32,
        "UdonArray length requires a proved nonnegative Int32 integer",
    ),
    Rule::new(
        RuleId::UnprovenNumberOperandOfAnImplicitNumber,
        "unproven Number operand of an implicit Number-to-text addition",
    ),
    Rule::new(
        RuleId::UnsupportedBigintInputRepresentation,
        "unsupported BigInt input representation",
    ),
    Rule::new(
        RuleId::UnsupportedScalarBinaryOperatorOrOperandKind,
        "unsupported scalar binary operator or operand kind",
    ),
    Rule::new(
        RuleId::UnsupportedUdonintOperator,
        "unsupported UdonInt operator",
    ),
    Rule::new(
        RuleId::UnsupportedUdonuintOperator,
        "unsupported UdonUInt operator",
    ),
    Rule::new(
        RuleId::UnsupportedUdonulongOperator,
        "unsupported UdonULong operator",
    ),
    Rule::new(
        RuleId::ViewProjectionRequiresAControlFlowShape,
        "view projection requires a control-flow shape certificate: the compiler does not prove that every path to this read leaves the value in the arm TypeScript narrowed it to; test the discriminator again before the read",
    ),
    Rule::new(
        RuleId::WidthSubtyping,
        "an object is passed or stored where a type with a different object layout is declared: a record with more properties than the declared record type (width subtyping), or a class that only has the same shape; declare the exact property set or build the declared type explicitly",
    ),
    Rule::new(
        RuleId::UdonlongOperandsRequireUint64ShiftCounts,
        "UdonULong operations require UInt64 operands and Int32 shift counts",
    ),
    Rule::new(
        RuleId::UdonuintOperandsRequireUint32ShiftCounts,
        "UdonUInt operations require UInt32 operands and Int32 shift counts",
    ),
    Rule::new(
        RuleId::UdonintOperandsMustBothBePresentUdonint,
        "UdonInt operands must both be present UdonInt",
    ),
    Rule::new(
        RuleId::NumberConversionRequiresUdonintUdonfloatOrAbsence,
        "Number conversion requires UdonInt, UdonFloat, null or undefined",
    ),
    Rule::new(
        RuleId::NativeByteScalarRequiresExplicitPromotion,
        "promote native bytes explicitly before scalar operations",
    ),
    Rule::new(
        RuleId::BigintArithmeticRequiresBigintOperands,
        "BigInt arithmetic requires bigint operands: mixing carriers is unsupported",
    ),
    Rule::new(
        RuleId::BigintInt64OperandRequiresIntegerCarrier,
        "BigInt of a value that is neither a Number nor an integer",
    ),
    Rule::new(
        RuleId::NumericOperatorsRequireNumber,
        "numeric operators require Number, null or undefined",
    ),
    Rule::new(
        RuleId::RelativePositionRequiresNumberLength,
        "a relative position requires a Number length",
    ),
    Rule::new(
        RuleId::OperationRequiresNonNullScalar,
        "operation requires a non-null scalar; use ?? first",
    ),
    Rule::new(
        RuleId::DebugLogRequiresScalarOrNullish,
        "Debug.Log requires a scalar or nullish value",
    ),
    Rule::new(
        RuleId::BehaviourCallProducesNoUdonulong,
        "a behaviour call answers no UdonULong: no conversion of an object to an unsigned 64-bit integer is known",
    ),
    Rule::new(RuleId::HostCallRequiresItsDeclaredOperands, "{} {}"),
    Rule::new(
        RuleId::ArraySearchFromIndexRequiresNumberOrUndefined,
        "array search fromIndex requires a number or undefined",
    ),
    Rule::new(
        RuleId::SearchRequiresCompatibleNeedle,
        "a search requires a needle compatible with the element kind",
    ),
    Rule::new(
        RuleId::SliceSupportsAtMostTwoArguments,
        "slice supports at most two arguments",
    ),
    Rule::new(
        RuleId::Int32BackedUint16ArrayHasIndexingAndLengthOnly,
        "an Int32-backed Uint16Array has indexing and length only",
    ),
    Rule::new(
        RuleId::TypedArraySetRequiresPresentSameClassSource,
        "typed array set requires a present source of the same typed array class",
    ),
    Rule::new(
        RuleId::UdonArrayLengthRequiresNonnegativeInt32Integer,
        "UdonArray length requires a nonnegative Int32 integer",
    ),
    Rule::new(
        RuleId::SystemArrayRejectsInt64ByteNativeCarriers,
        "System.Array operations on Int64/Byte native carriers are outside this capability",
    ),
];
// Every typed identity needs a table row; ID uniqueness is checked by the registry test.
const _: () = assert!(RULES.len() == RuleId::COUNT);

impl RuleId {
    /// A refusal whose diagnostic is the table's text.
    pub(crate) fn error(self) -> anyhow::Error {
        reject(self, format_args!("{}", self.rule().text))
    }

    pub(crate) fn rule(self) -> &'static Rule {
        RULES
            .iter()
            .find(|rule| rule.id == self)
            .expect("every RuleId has a table row")
    }
}

/// A refusal whose diagnostic fills the placeholders of the table's text.
pub(crate) fn reject(rule: RuleId, message: std::fmt::Arguments<'_>) -> anyhow::Error {
    debug_assert_eq!(rule.rule().id, rule);
    typeudon_hir::Unsupported::reject(message.to_string())
}

/// A refusal that carries an explicit source origin (the typed-array subarray view analysis).
pub(crate) fn reject_at(rule: RuleId, reason: &str, origin: Origin) -> anyhow::Error {
    debug_assert_eq!(rule.rule().id, rule);
    typeudon_hir::Unsupported {
        shapes: Vec::new(),
        reason: reason.to_owned(),
        ask: None,
        origin,
    }
    .into()
}

/// A refusal that asks the driver to link a compiler helper.
pub(crate) fn ask(rule: RuleId, ask: typeudon_hir::HelperAsk) -> anyhow::Error {
    debug_assert_eq!(rule.rule().id, rule);
    typeudon_hir::Unsupported::ask(ask)
}

/// The width-subtyping refusal, with the record-shape demand.
pub(crate) fn width_subtyping(
    rule: RuleId,
    source: ValueType,
    destination: ValueType,
) -> anyhow::Error {
    debug_assert_eq!(rule.rule().id, rule);
    typeudon_hir::width_subtyping(source, destination)
}
