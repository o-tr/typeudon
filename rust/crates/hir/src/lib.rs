mod index_read;
mod lifted_error;
pub use index_read::{CapturedElements, ElementProof, IndexPresence, IndexRead};
pub use lifted_error::LiftedErrorMember;
mod events;
mod native_catalog;
mod value_types;
pub use native_catalog::{NativeCallAbi, NativeCallContract, abi_getter_property};
pub use value_types::*;
pub mod actions;
pub mod demand;
pub use demand::{Demand, DemandSet};
pub mod behaviour_result;
pub mod budget;
pub mod call_graph;
pub mod catch_mutations;
pub mod caught_text;
pub mod census;
pub mod completion_flow;
pub mod constant;
pub mod cost;
pub mod definitions;
pub mod diagnostics;
pub mod effort;
pub mod flow;
pub mod integer_range;
pub mod literals;
pub mod missed;
pub mod record_order;
pub use record_order::{RecordOrderField, RecordOrderQuery, RecordOrderRequest, RecordOrderResult};
pub mod operators;
pub mod visit;
pub mod visit_mut;
pub mod write;
use anyhow::{Result, bail};
/// Compiler-internal collections: the keys are small ids, so the std SipHash buys nothing.
pub use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use serde::Serialize;

macro_rules! identity {
    ($($name:ident),*) => {$ (#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
        pub struct $name(pub u32);)*};
}
identity!(
    FunctionId,
    ShapeId,
    FieldId,
    BindingId,
    ExprId,
    StmtId,
    ViewId,
    ViewMemberId,
    CatchId
);
/// The header of the objects of a layout: which layout declares it, and whether it is the second
/// one of a layout whose header follows a field value (`ValuedHeaders`). Why not a number: the
/// number an object stores is a matter of the emitted program, which numbers the headers it uses
/// (`HeaderNumbers` in the backend), and a `ShapeId` can be a position in the linked text, which
/// moves when an unrelated declaration changes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct HeaderId {
    layout: ShapeId,
    other: bool,
}
impl HeaderId {
    /// The header of the objects of `layout`, or the first of two for a valued layout.
    pub fn of(layout: ShapeId) -> Self {
        Self {
            layout,
            other: false,
        }
    }
    /// The header of the objects of a valued layout whose discriminator is not the literal of
    /// the layout.
    fn other_of(layout: ShapeId) -> Self {
        Self {
            layout,
            other: true,
        }
    }
    /// The layout that declares the header. A copy of a class keeps the header of the class.
    pub fn layout(self) -> ShapeId {
        self.layout
    }
}
/// The complete header domain of one layout. The primary header comes from the
/// layout's declared identity (which may be that of a copied class). A second
/// header exists exactly when the layout has a valued discriminator.
#[derive(Clone, Copy, Debug)]
pub struct LayoutHeaders<T> {
    primary: HeaderId,
    discriminator: Option<T>,
}
impl<T> LayoutHeaders<T> {
    pub fn new(primary: HeaderId, discriminator: Option<T>) -> Self {
        Self {
            primary,
            discriminator,
        }
    }
    pub fn primary(&self) -> HeaderId {
        self.primary
    }
    pub fn alternate(&self) -> Option<HeaderId> {
        self.discriminator
            .as_ref()
            .map(|_| HeaderId::other_of(self.primary.layout()))
    }
    pub fn members(&self) -> Vec<HeaderId> {
        std::iter::once(self.primary)
            .chain(self.alternate())
            .collect()
    }
    pub fn singleton(&self) -> Option<HeaderId> {
        self.discriminator.is_none().then_some(self.primary)
    }
}
impl<T: PartialEq> LayoutHeaders<T> {
    /// The header this layout supplies to another discriminator arm, if any.
    pub fn alternate_for(&self, discriminator: T) -> Option<HeaderId> {
        self.discriminator
            .as_ref()
            .filter(|own| *own != &discriminator)
            .and_then(|_| self.alternate())
    }
}
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Origin {
    pub start: u32,
    pub end: u32,
}

/// Error context saying which construct a failure came from, as a typed value so a caller can read
/// the span without parsing the message. `what` is "expression" or "statement". The message leaves
/// the span out: it indexes the text the compiler checked, not the author's file.
#[derive(Debug)]
pub struct At {
    pub what: &'static str,
    pub origin: Origin,
}

impl std::fmt::Display for At {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.what)
    }
}

impl std::error::Error for At {}

/// Adds the construct `what` at `origin` as context. A failure propagates outward through the
/// constructs that contain it, and the innermost one is the one that failed, so only the first
/// construct to name the failure adds its context. A construct the normalizers synthesized has no source span (`0..0`); it
/// adds no context, because a typed context with an empty span would hide the enclosing construct
/// that does name a location and print `at 0..0`.
pub fn in_construct(error: anyhow::Error, what: &'static str, origin: Origin) -> anyhow::Error {
    if origin.end <= origin.start {
        return error;
    }
    if error.downcast_ref::<At>().is_some() {
        error
    } else {
        error.context(At { what, origin })
    }
}

/// Places at `origin` a failure that names no construct yet, so that a walk over a program gives
/// every refusal raised under it a position, whether or not the check that raised it holds one.
/// The innermost walk sees the failure first; one that already has a span is left as it is. A
/// rejection takes the span itself, which keeps its reason as the message; any other failure gets
/// the construct `what` as context.
pub fn placed(mut error: anyhow::Error, what: &'static str, origin: Origin) -> anyhow::Error {
    if origin.end <= origin.start || innermost_span(&error).is_some() {
        return error;
    }
    if let Some(rejection) = error.downcast_mut::<Unsupported>() {
        rejection.origin = origin;
        return error;
    }
    in_construct(error, what, origin)
}

/// A rejection of the construct at `origin`, with `reason` as its message. Unlike `in_construct`
/// this is the root cause, so it carries the span itself and a caller finds it with
/// `innermost_span`.
#[derive(Debug)]
pub struct Unsupported {
    /// The records a width-subtyping refusal names, as pairs (the record held, the record
    /// declared); empty for any other refusal.
    pub shapes: Vec<ShapeId>,
    pub reason: String,
    /// The helper whose absence is the refusal; the driver links it and compiles again.
    pub ask: Option<HelperAsk>,
    pub origin: Origin,
}

impl std::fmt::Display for Unsupported {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.reason)
    }
}

impl std::error::Error for Unsupported {}

/// A refusal that asks for several helpers at once; each reason is one that `Unsupported` could
/// carry alone. Why a type and not `Unsupported` in context layers: a context layer does not
/// downcast to its own type, so a search of the chain would find only the innermost reason.
#[derive(Debug)]
pub struct Demands(pub Vec<HelperAsk>);

impl std::fmt::Display for Demands {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for (index, ask) in self.0.iter().enumerate() {
            if index > 0 {
                f.write_str("; ")?;
            }
            f.write_str(ask.message())?;
        }
        Ok(())
    }
}

impl std::error::Error for Demands {}

/// The diagnostic for an object held under a type whose layout differs from its own. The checker
/// gives records of one family a shared layout where it sees a flow; a flow it does not follow ends in this refusal.
pub const WIDTH_SUBTYPING: &str = "an object is passed or stored where a type with a different object layout is declared: a record with more properties than the declared record type (width subtyping), or a class that only has the same shape; declare the exact property set or build the declared type explicitly";
/// The refusal of an object held under a type whose layout differs from its own, with the shapes
/// of both types, which the driver gives a shared layout.
pub fn width_subtyping(source: ValueType, destination: ValueType) -> anyhow::Error {
    let listed = |ty: ValueType| {
        let shapes = std::cell::RefCell::new(Vec::new());
        ty.map_shapes(&|shape| {
            shapes.borrow_mut().push(shape);
            shape
        });
        shapes.into_inner()
    };
    // The shapes of the two types in pairs: each of the first with the one of the second at its
    // place (an object, or the element of an array of the same depth).
    let shapes: Vec<ShapeId> = listed(source)
        .into_iter()
        .zip(listed(destination))
        .flat_map(|(from, to)| [from, to])
        .collect();
    Unsupported {
        shapes,
        reason: WIDTH_SUBTYPING.to_owned(),
        ask: None,
        origin: Origin::default(),
    }
    .into()
}

pub const STRING_NORMALIZE_REFUSED: &str = "String.prototype.normalize is not supported";

/// A helper source the driver links on request.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Helper {
    NumberPrinter,
    BigInt,
    Strings,
}

/// What a construct needs linked before it can be lowered. Typed so the driver reads the demand
/// from the value and never from the text of a diagnostic.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum HelperAsk {
    NumberText,
    NumberIntegerText,
    BigintArithmetic,
    StringChars,
    StringCodePoints,
    StringPad,
    MathComposed,
    ArrayAt,
    ArrayFlat,
    StringReplace,
    StringReplaceAll,
    ObjectIsNumber,
    JsonString,
}

impl HelperAsk {
    pub const fn helper(self) -> Helper {
        match self {
            Self::NumberText | Self::NumberIntegerText => Helper::NumberPrinter,
            Self::BigintArithmetic => Helper::BigInt,
            Self::StringChars
            | Self::StringCodePoints
            | Self::StringPad
            | Self::MathComposed
            | Self::ArrayAt
            | Self::ArrayFlat
            | Self::StringReplace
            | Self::StringReplaceAll
            | Self::ObjectIsNumber
            | Self::JsonString => Helper::Strings,
        }
    }

    pub const fn message(self) -> &'static str {
        match self {
            Self::NumberText => "dynamic Number-to-string conversion is unsupported",
            Self::NumberIntegerText => {
                "dynamic bigint/Number comparison requires exact integer text"
            }
            Self::BigintArithmetic => "BigInt arithmetic requires the compiler's bigint helpers",
            Self::StringChars => "spreading a string requires the compiler's string helper",
            Self::StringCodePoints => {
                "String.fromCodePoint and fromCharCode with a spread require the compiler's string helper"
            }
            Self::StringPad => "padStart and padEnd require the compiler's string helper",
            Self::MathComposed => {
                "cbrt, log2, expm1, log1p, asinh, acosh and atanh require the compiler's math helper"
            }
            Self::ArrayAt => "Array.prototype.at requires the compiler's array helper",
            Self::ArrayFlat => "Array.prototype.flat requires the compiler's array helper",
            Self::StringReplace => "replace requires the compiler's string helper",
            Self::StringReplaceAll => "replaceAll requires the compiler's string helper",
            Self::ObjectIsNumber => "Object.is requires the compiler's number helper",
            Self::JsonString => "JSON.stringify of a string requires the compiler's string helper",
        }
    }
}

pub const DYNAMIC_NUMBER_TEXT: HelperAsk = HelperAsk::NumberText;
pub const DYNAMIC_BIGINT_ARITHMETIC: HelperAsk = HelperAsk::BigintArithmetic;
pub const DYNAMIC_STRING_CHARS: HelperAsk = HelperAsk::StringChars;
pub const DYNAMIC_STRING_CODE_POINTS: HelperAsk = HelperAsk::StringCodePoints;
pub const DYNAMIC_STRING_PAD: HelperAsk = HelperAsk::StringPad;
pub const DYNAMIC_MATH_COMPOSED: HelperAsk = HelperAsk::MathComposed;
pub const DYNAMIC_ARRAY_AT: HelperAsk = HelperAsk::ArrayAt;
pub const DYNAMIC_ARRAY_FLAT: HelperAsk = HelperAsk::ArrayFlat;
pub const DYNAMIC_STRING_REPLACE: HelperAsk = HelperAsk::StringReplace;
pub const DYNAMIC_STRING_REPLACE_ALL: HelperAsk = HelperAsk::StringReplaceAll;
pub const DYNAMIC_OBJECT_IS_NUMBER: HelperAsk = HelperAsk::ObjectIsNumber;
pub const DYNAMIC_JSON_STRING: HelperAsk = HelperAsk::JsonString;

/// A set of helpers to link.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct HelperSet {
    /// The ordinary Number printer entry is needed.
    pub number_printer: bool,
    /// The exact integer entry is an implicit root only when this distinct ask was made.
    pub number_integer_text: bool,
    pub bigint: bool,
    pub strings: bool,
}

impl HelperSet {
    pub fn insert(&mut self, helper: Helper) {
        match helper {
            Helper::NumberPrinter => self.number_printer = true,
            Helper::BigInt => self.bigint = true,
            Helper::Strings => self.strings = true,
        }
    }

    pub fn insert_ask(&mut self, ask: HelperAsk) {
        if ask == HelperAsk::NumberIntegerText {
            self.number_integer_text = true;
        } else {
            self.insert(ask.helper());
        }
    }

    pub fn links_number_source(self) -> bool {
        number_source_needed(self.number_printer, self.number_integer_text)
    }

    /// Whether another attempt needs a new source family or implicit root.
    pub fn merge(&mut self, requested: Self) -> bool {
        let before = *self;
        self.number_printer |= requested.number_printer;
        self.number_integer_text |= requested.number_integer_text;
        self.bigint |= requested.bigint;
        self.strings |= requested.strings;
        before != *self
    }
}

/// The Number helper source contains both independent implicit entries.
pub const fn number_source_needed(printer: bool, integer_text: bool) -> bool {
    printer || integer_text
}

/// The helpers `error` asks to have linked.
pub fn requested_helpers(error: &anyhow::Error) -> HelperSet {
    let mut set = HelperSet::default();
    for layer in error.chain() {
        if let Some(ask) = layer.downcast_ref::<Unsupported>().and_then(|r| r.ask) {
            set.insert_ask(ask);
        }
        if let Some(demands) = layer.downcast_ref::<Demands>() {
            for ask in &demands.0 {
                set.insert_ask(*ask);
            }
        }
    }
    set
}

/// The compiler-owned functions of `frontend::BIGINT_TEXT_SOURCE`, which compute on canonical
/// decimal text.
#[derive(Clone, Copy, Debug)]
pub struct BigIntHelpers {
    pub add: Option<FunctionId>,
    pub sub: Option<FunctionId>,
    pub mul: Option<FunctionId>,
    pub neg: Option<FunctionId>,
    pub div: Option<FunctionId>,
    pub rem: Option<FunctionId>,
    pub pow: Option<FunctionId>,
    pub shl: Option<FunctionId>,
    pub shr: Option<FunctionId>,
    pub not: Option<FunctionId>,
    pub and: Option<FunctionId>,
    pub or: Option<FunctionId>,
    pub xor: Option<FunctionId>,
}

impl BigIntHelpers {
    pub fn functions(self) -> impl Iterator<Item = FunctionId> {
        [
            self.add, self.sub, self.mul, self.neg, self.div, self.rem, self.pow, self.shl,
            self.shr, self.not, self.and, self.or, self.xor,
        ]
        .into_iter()
        .flatten()
    }
}

impl Unsupported {
    /// A rejection raised where the construct's span is not at hand. The enclosing `in_construct`
    /// context names the span, and the message is exactly the reason.
    pub fn reject(reason: impl Into<String>) -> anyhow::Error {
        Self {
            shapes: Vec::new(),
            reason: reason.into(),
            ask: None,
            origin: Origin::default(),
        }
        .into()
    }

    /// A rejection of the construct at `origin`, for a check that holds its span.
    pub fn reject_at(origin: Origin, reason: impl Into<String>) -> anyhow::Error {
        Self {
            shapes: Vec::new(),
            reason: reason.into(),
            ask: None,
            origin,
        }
        .into()
    }

    /// The refusal of a construct that needs `ask`'s helper linked.
    pub fn ask(ask: HelperAsk) -> anyhow::Error {
        Self {
            shapes: Vec::new(),
            reason: ask.message().to_owned(),
            ask: Some(ask),
            origin: Origin::default(),
        }
        .into()
    }
}

/// Context marking a failed compiler invariant, not a refusal of authored source. The error's
/// original cause (including a backend rule identity) stays in the chain.
#[derive(Debug)]
pub struct InternalError;

impl std::fmt::Display for InternalError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("internal compiler invariant failure")
    }
}

impl std::error::Error for InternalError {}

/// A compile request that no change to the source answers, such as a selected method that the
/// class does not have. Typed so that it is not reported as a refusal of the program.
#[derive(Debug)]
pub struct RequestError(pub String);

impl std::fmt::Display for RequestError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for RequestError {}

/// A project the compiler refuses to load for reasons that belong to the project, not to the
/// language: a size limit, a path that leaves the project root, an import that does not resolve, a
/// configuration feature it does not read. Typed so `code_of` can report it as `PROJECT_LIMIT`.
#[derive(Debug)]
pub struct ProjectLimit {
    pub reason: String,
}

impl std::fmt::Display for ProjectLimit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.reason)
    }
}

impl std::error::Error for ProjectLimit {}

impl ProjectLimit {
    pub fn reject(reason: impl Into<String>) -> anyhow::Error {
        Self {
            reason: reason.into(),
        }
        .into()
    }
}

/// `ensure!` for a project the loader refuses; see `ProjectLimit`.
#[macro_export]
macro_rules! ensure_project {
    ($condition:expr, $($message:tt)+) => {
        if !$condition {
            return Err($crate::ProjectLimit::reject(format!($($message)+)));
        }
    };
}

/// `bail!` for a project the loader refuses; see `ProjectLimit`.
#[macro_export]
macro_rules! bail_project {
    ($($message:tt)+) => {
        return Err($crate::ProjectLimit::reject(format!($($message)+)))
    };
}

/// `ensure!` for a source program the compiler rejects on purpose. `anyhow::ensure!` builds an
/// untyped error, which the manifest reports with no `code`; this raises `Unsupported`, which
/// `code_of` classifies.
#[macro_export]
macro_rules! ensure_supported {
    ($condition:expr, $($message:tt)+) => {
        if !$condition {
            return Err($crate::Unsupported::reject(format!($($message)+)));
        }
    };
}

/// `bail!` for a source program the compiler rejects on purpose; see `ensure_supported!`.
#[macro_export]
macro_rules! bail_unsupported {
    ($($message:tt)+) => {
        return Err($crate::Unsupported::reject(format!($($message)+)))
    };
}

/// The span of the innermost construct an error names. A synthesized node has no span of its own
/// (both ends zero) and says nothing about where the failure is.
pub fn innermost_span(error: &anyhow::Error) -> Option<Origin> {
    // A rejection that carries its own span names the construct itself, which is more exact than
    // any construct around it; one raised without a span leaves that to the enclosing context.
    let named = error
        .downcast_ref::<Unsupported>()
        .map(|rejection| rejection.origin)
        .filter(|origin| origin.end > origin.start);
    let origin = named.or_else(|| error.downcast_ref::<At>().map(|at| at.origin))?;
    (origin.end > origin.start).then_some(origin)
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CallableKind {
    InstanceMethod,
    ObjectMethod,
    StaticMethod,
    FreeFunction,
    Constructor,
}
#[derive(Clone, Debug)]
struct CheckedDirectCall {
    function: FunctionId,
    fixed_arguments: Option<Box<[ExprId]>>,
    receiver: Option<CheckedReceiver>,
    entrance: Option<CheckedEntrance>,
}

#[derive(Clone, Copy, Debug)]
pub struct CheckedReceiver {
    pub expression: ExprId,
    pub shape: ShapeId,
}

#[derive(Clone, Copy, Debug)]
pub struct CheckedEntrance {
    pub source_start: u32,
    pub entrances: usize,
}

/// One fact family for direct calls whose checked and lowered declarations agree. Keep free
/// and method anchors disjoint: the ordinary-parameter proof uses only the free-function view.
#[derive(Clone, Debug, Default)]
pub struct CheckedDirectCalls {
    // A generated transport helper is never an ordinary free-function entrance.
    behaviour: HashMap<ExprId, CheckedBehaviourSite>,
    free: HashMap<ExprId, CheckedDirectCall>,
    static_methods: HashMap<ExprId, CheckedDirectCall>,
    instance_methods: HashMap<ExprId, CheckedDirectCall>,
    object_methods: HashMap<ExprId, CheckedDirectCall>,
}

#[derive(Clone, Debug)]
pub enum BehaviourSelection {
    Class(BehaviourCallBinding),
    Interface { prefix: String, member: String },
}

#[derive(Clone, Debug)]
struct CheckedBehaviourSite {
    helper: FunctionId,
    origin: Origin,
    arguments: Vec<ExprId>,
    selection: BehaviourSelection,
    fragment: String,
}

impl CheckedDirectCalls {
    /// Keep the checked selection and supplied operands independent of helper sharing.
    pub fn record_behaviour(
        &mut self,
        site: &Expr,
        helper: FunctionId,
        arguments: &[Expr],
        selection: BehaviourSelection,
        fragment: String,
    ) {
        self.behaviour.insert(
            site.id,
            CheckedBehaviourSite {
                helper,
                origin: site.origin,
                arguments: arguments.iter().map(|arg| arg.id).collect(),
                selection,
                fragment,
            },
        );
    }

    /// Called after live-site validation in the flow index.
    pub fn behaviour_selection(&self, id: ExprId) -> Option<&BehaviourSelection> {
        Some(&self.behaviour.get(&id)?.selection)
    }

    fn matches_behaviour(
        &self,
        site: &Expr,
        program: &Program,
        function: FunctionId,
        arguments: &[Expr],
    ) -> bool {
        let Some(anchor) = self.behaviour.get(&site.id) else {
            return false;
        };
        anchor.helper == function
            && anchor.origin == site.origin
            && anchor
                .arguments
                .iter()
                .copied()
                .eq(arguments.iter().map(|arg| arg.id))
            && program
                .behaviour_call_abis
                .get(&function)
                .is_some_and(|abi| {
                    (match &anchor.selection {
                        BehaviourSelection::Class(binding) => abi.nominal.as_ref() == Some(binding),
                        BehaviourSelection::Interface { prefix, .. } => {
                            abi.nominal.is_none() && abi.target_prefix == *prefix
                        }
                    }) && abi.accepted.as_slice() == std::slice::from_ref(&anchor.fragment)
                })
    }

    fn record_receiverless(
        calls: &mut HashMap<ExprId, CheckedDirectCall>,
        expr: ExprId,
        function: FunctionId,
        entrance: Option<CheckedEntrance>,
    ) {
        calls.insert(
            expr,
            CheckedDirectCall {
                function,
                fixed_arguments: None,
                receiver: None,
                entrance,
            },
        );
    }

    pub fn record_free(&mut self, expr: ExprId, function: FunctionId) {
        Self::record_receiverless(&mut self.free, expr, function, None);
    }

    /// A checked invocation of the current program's own selected instance body.
    /// Other entrances are still checked by the whole-program call graph.
    pub fn record_instance(&mut self, expr: ExprId, function: FunctionId) {
        Self::record_receiverless(&mut self.instance_methods, expr, function, None);
    }

    pub fn record_static_entry(
        &mut self,
        expr: ExprId,
        function: FunctionId,
        entrance: Option<CheckedEntrance>,
    ) {
        Self::record_receiverless(&mut self.static_methods, expr, function, entrance);
    }

    pub fn record_object(
        &mut self,
        expr: ExprId,
        function: FunctionId,
        receiver: CheckedReceiver,
        entrance: CheckedEntrance,
    ) {
        self.object_methods.insert(
            expr,
            CheckedDirectCall {
                function,
                receiver: Some(receiver),
                entrance: Some(entrance),
                fixed_arguments: None,
            },
        );
    }

    pub(crate) fn matches_invocation(
        &self,
        expr: ExprId,
        kind: CallableKind,
        function: FunctionId,
        shape: Option<ShapeId>,
        receiver: Option<ExprId>,
    ) -> bool {
        self.call(expr, kind).is_some_and(|call| {
            call.function == function
                && call.receiver.map(|r| r.expression) == receiver
                && call.receiver.map(|r| r.shape) == shape
        })
    }

    pub(crate) fn covers(&self, function: &Function, sites: &[ExprId]) -> bool {
        let mut sources = HashSet::default();
        sites.iter().all(|site| {
            self.call(*site, function.kind)
                .filter(|call| {
                    call.receiver
                        .is_none_or(|receiver| function.object_shape == Some(receiver.shape))
                })
                .and_then(|call| call.entrance)
                .is_some_and(|receipt| {
                    sites.len() == receipt.entrances && sources.insert(receipt.source_start)
                })
        })
    }

    fn call(&self, expr: ExprId, kind: CallableKind) -> Option<&CheckedDirectCall> {
        match kind {
            CallableKind::FreeFunction => self.free.get(&expr),
            CallableKind::StaticMethod => self.static_methods.get(&expr),
            CallableKind::InstanceMethod => self.instance_methods.get(&expr),
            CallableKind::ObjectMethod => self.object_methods.get(&expr),
            _ => None,
        }
    }

    pub fn target(&self, expr: ExprId, kind: CallableKind) -> Option<FunctionId> {
        self.call(expr, kind).map(|call| call.function)
    }

    /// Refine an existing witness when lowering supplied these exact ordinary arguments without
    /// a rest pack or spread. A later replacement of the call or its operands cannot borrow it.
    pub fn record_fixed_arguments(
        &mut self,
        expr: ExprId,
        kind: CallableKind,
        function: FunctionId,
        arguments: &[Expr],
    ) {
        let calls = match kind {
            CallableKind::FreeFunction => &mut self.free,
            CallableKind::StaticMethod => &mut self.static_methods,
            CallableKind::InstanceMethod => &mut self.instance_methods,
            CallableKind::ObjectMethod => &mut self.object_methods,
            _ => return,
        };
        if let Some(call) = calls
            .get_mut(&expr)
            .filter(|call| call.function == function)
        {
            call.fixed_arguments = Some(arguments.iter().map(|argument| argument.id).collect());
        }
    }

    /// Use after authenticating the actual current call node with the checked HIR index.
    pub fn fixed_arguments_match(
        &self,
        expr: ExprId,
        kind: CallableKind,
        function: FunctionId,
        arguments: &[Expr],
    ) -> bool {
        self.call(expr, kind).is_some_and(|call| {
            call.function == function
                && call.fixed_arguments.as_ref().is_some_and(|original| {
                    original
                        .iter()
                        .copied()
                        .eq(arguments.iter().map(|argument| argument.id))
                })
        })
    }

    /// Every identity a recorded call names.
    pub fn identities(
        &self,
    ) -> impl Iterator<Item = (ExprId, FunctionId, Option<ExprId>, &[ExprId])> {
        self.free
            .iter()
            .chain(&self.static_methods)
            .chain(&self.instance_methods)
            .chain(&self.object_methods)
            .map(|(expr, call)| {
                let arguments = call.fixed_arguments.as_deref().unwrap_or_default();
                (
                    *expr,
                    call.function,
                    call.receiver.map(|r| r.expression),
                    arguments,
                )
            })
            .chain(
                self.behaviour
                    .iter()
                    .map(|(expr, call)| (*expr, call.helper, None, call.arguments.as_slice())),
            )
    }

    pub fn has_free(&self) -> bool {
        !self.free.is_empty()
    }

    pub fn has_direct(&self) -> bool {
        self.has_free()
            || !self.static_methods.is_empty()
            || !self.instance_methods.is_empty()
            || !self.object_methods.is_empty()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReturnKind {
    Void,
    Value(ValueType),
}
#[derive(Clone, Debug)]
pub enum ParameterInit {
    Required,
    Optional,
    Default(Expr),
}
impl Function {
    /// The default values of the parameters, in the order they are evaluated on entry.
    pub fn parameter_defaults_mut(&mut self) -> impl Iterator<Item = &mut Expr> {
        self.parameters
            .iter_mut()
            .filter_map(|parameter| match &mut parameter.initialization {
                ParameterInit::Default(value) => Some(value),
                ParameterInit::Required | ParameterInit::Optional => None,
            })
    }
}

/// How a generated capture parameter obtains its value. An invocation receipt
/// is a source projection proposal, not a fact: analysis must authenticate all
/// actual current direct arguments before relying on it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CaptureEntry {
    Unfollowed,
    Snapshot(u32),
    Invocation,
}

#[derive(Clone, Debug)]
pub struct Parameter {
    pub binding: BindingId,
    pub name: String,
    pub ty: ValueType,
    pub initialization: ParameterInit,
    pub stable_reference: bool,
}
#[derive(Clone, Debug)]
pub struct Binding {
    pub id: BindingId,
    pub name: String,
    pub declared: ValueType,
    pub mutable: bool,
    /// Made by a lowering, not declared in the source. Such a local can be typed as possibly
    /// absent where the construct only reads it once the position is known present.
    pub generated: bool,
    /// A Boolean flag that lowering synthesizes for a labeled break or continue. Why the flag
    /// has an identity of its own: the flow walk carries what the jump proved across the
    /// lowered flag tests instead of treating the flag as an unrelated Boolean local.
    pub label_jump_flag: bool,
}
#[derive(Clone, Debug)]
pub struct Block {
    pub bindings: Vec<Binding>,
    pub statements: Vec<Stmt>,
}
#[derive(Clone, Debug)]
pub struct Function {
    pub id: FunctionId,
    pub is_async: bool,
    pub kind: CallableKind,
    pub parameters: Vec<Parameter>,
    pub return_kind: ReturnKind,
    pub body: Block,
    pub object_shape: Option<ShapeId>,
    pub object_fields: Option<Vec<ObjectField>>,
    /// Locals that the parameter defaults write: a default is no statement, so nothing in front of
    /// it can declare a local it needs to hold a value across its reads.
    pub default_locals: Vec<Binding>,
    /// Declared to return `never`: every call of it ends the path, which lets a call that has no
    /// value stand where a value is read.
    pub never: bool,
}
/// The operation that successfully initializes a checked constructor receiver.
/// This is proof metadata, not a runtime HIR statement kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReceiverInitializationOperation {
    ProjectBase(FunctionId),
    MessageStore,
    Empty,
}

#[derive(Clone, Debug)]
pub struct ReceiverInitializations {
    /// Cell slots whose allocation defaults must never be observed.
    pub pending_fields: Vec<u8>,
    pub receiver: BindingId,
    pub statements: HashMap<StmtId, ReceiverInitializationOperation>,
}

#[derive(Clone, Debug)]
pub struct ObjectField {
    pub identity: FieldId,
    pub ty: ValueType,
    pub initializer: Option<Expr>,
    /// A `!` field proved to be assigned before every read: construction stores nothing in it.
    pub assigned_later: bool,
}
#[derive(Clone, Debug)]
pub enum FieldInitializer {
    Runtime(Box<Expr>),
    ScalarLiteral(ScalarKind, String),
    /// A string field whose UTF-16 code units include a lone surrogate, which a `String` cannot hold.
    LoneSurrogateString(std::sync::Arc<[u16]>),
    Null,
    Undefined,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SyncMode {
    None,
    Linear,
    Smooth,
}
impl SyncMode {
    pub fn directive(self) -> &'static str {
        match self {
            Self::None => "none",
            Self::Linear => "linear",
            Self::Smooth => "smooth",
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BehaviourSyncMode {
    None,
    Continuous,
    Manual,
}
/// What `@UdonBehaviour({ ... })` declares for the component and its generated U# stub.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct BehaviourOptions {
    pub sync_mode: Option<BehaviourSyncMode>,
    /// The C# namespace of the generated stub, already checked by `is_csharp_namespace`.
    pub namespace: Option<String>,
}

/// An injective spelling of one source identifier in the UASM symbol alphabet.
/// Ordinary ASCII names retain their ABI spelling except for the reserved prefix.
/// Encoding the reserved prefix itself keeps literal names disjoint from encoded
/// names; the letter at the start allows the host to raise encoded network events.
pub fn symbol_fragment(name: &str) -> std::borrow::Cow<'_, str> {
    use std::fmt::Write;
    const PREFIX: &str = "typeudonEncoded_";
    if !name.starts_with(PREFIX)
        && name
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
    {
        return std::borrow::Cow::Borrowed(name);
    }
    let mut out = String::with_capacity(PREFIX.len() + name.len() * 2);
    out.push_str(PREFIX);
    for byte in name.bytes() {
        write!(&mut out, "{byte:02x}").expect("writing to String");
    }
    std::borrow::Cow::Owned(out)
}

/// Whether `name` is dot-separated ASCII C# identifiers that are no keywords. Why not accept every
/// Unicode identifier: the importer decides identifier characters by their Unicode category, which
/// Rust's `char` predicates do not reproduce (a combining mark counts as alphabetic here and cannot
/// start a C# identifier), and a namespace the importer refuses would break a compiled program.
/// Why not accept keywords: the importer would have to escape them, and a stub in a namespace
/// named like one is never what an author wants.
pub fn is_csharp_namespace(name: &str) -> bool {
    !name.is_empty()
        && name.len() <= MAX_NAMESPACE_LENGTH
        && name.split('.').all(|segment| {
            let mut bytes = segment.bytes();
            bytes
                .next()
                .is_some_and(|first| first.is_ascii_alphabetic() || first == b'_')
                && bytes.all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
                && !CSHARP_KEYWORDS.contains(&segment)
        })
}

/// The stub file is named after the class and the namespace, and file systems bound a name to 255 bytes.
pub const MAX_NAMESPACE_LENGTH: usize = 100;

const CSHARP_KEYWORDS: &[&str] = &[
    "__arglist",
    "__makeref",
    "__reftype",
    "__refvalue",
    "abstract",
    "as",
    "base",
    "bool",
    "break",
    "byte",
    "case",
    "catch",
    "char",
    "checked",
    "class",
    "const",
    "continue",
    "decimal",
    "default",
    "delegate",
    "do",
    "double",
    "else",
    "enum",
    "event",
    "explicit",
    "extern",
    "false",
    "finally",
    "fixed",
    "float",
    "for",
    "foreach",
    "goto",
    "if",
    "implicit",
    "in",
    "int",
    "interface",
    "internal",
    "is",
    "lock",
    "long",
    "namespace",
    "new",
    "null",
    "object",
    "operator",
    "out",
    "override",
    "params",
    "private",
    "protected",
    "public",
    "readonly",
    "ref",
    "return",
    "sbyte",
    "sealed",
    "short",
    "sizeof",
    "stackalloc",
    "static",
    "string",
    "struct",
    "switch",
    "this",
    "throw",
    "true",
    "try",
    "typeof",
    "uint",
    "ulong",
    "unchecked",
    "unsafe",
    "ushort",
    "using",
    "virtual",
    "void",
    "volatile",
    "while",
];

impl BehaviourSyncMode {
    pub fn name(self) -> &'static str {
        match self {
            Self::None => "None",
            Self::Continuous => "Continuous",
            Self::Manual => "Manual",
        }
    }
}
/// Compiler-private transport for the ordered async sub-behaviour scheduler.
pub const ASYNC_PEER_CONTEXT: FieldId = FieldId(u32::MAX - 0x40000);
pub const ASYNC_PEER_STAGE: FieldId = FieldId(u32::MAX - 0x40001);
pub const ASYNC_PEER_RESULT: FieldId = FieldId(u32::MAX - 0x40002);
pub const ASYNC_PEER_STAGE_SYMBOL: &str = "__typeudon_async_peer_queue";
pub const ASYNC_PEER_RESULT_SYMBOL: &str = "__typeudon_async_peer_promise";
pub const ASYNC_PEER_PREFIX: &str = "__typeudon_async_peer_v1_";

#[derive(Clone, Debug)]
pub struct ChildProgram {
    pub name: String,
    pub type_id_prefix: String,
}
#[derive(Clone, Debug)]
pub struct Field {
    pub identity: FieldId,
    pub serialized_name: Option<String>,
    /// The program name of the child behaviour the importer creates for this field: its class name, followed by `.<namespace>` when the class declares one.
    pub sub_behaviour: Option<ChildProgram>,
    /// The class of the owner the importer fills this field with (`@Owner`).
    pub owner: Option<String>,
    /// The type id prefix of the behaviour class or interface that the Inspector's behaviour, or
    /// each element of its array, has to be. The importer checks what is stored against it.
    pub references: Vec<String>,
    /// The strings an Inspector may store in this field, when its type is a union of string literals.
    pub string_choices: Option<Vec<Vec<u16>>>,
    pub sync_mode: Option<SyncMode>,
    pub ty: ValueType,
    pub initializer: FieldInitializer,
    pub mutable: bool,
}
impl Field {
    /// Whether the Inspector or the network can replace the value, so the program's own stores are
    /// not every writer of it.
    pub fn host_writable(&self) -> bool {
        self.serialized_name.is_some() || self.sync_mode.is_some()
    }
}
#[derive(Clone, Debug)]
pub struct PersistentObject {
    pub identity: FieldId,
    pub shape: ShapeId,
    pub initializer: Option<Expr>,
    /// The generated `@SubBehaviour` slot fields of this object, which the importer fills before
    /// anything runs.
    pub child_slots: Vec<FieldId>,
}
impl PersistentObject {
    /// A retained root whose actual checked initializer allocates its Ready
    /// layout directly, without a constructor result frame or operands.
    /// This is an allocation receipt, not a proof of private use.
    pub fn direct_ready_construction(&self, objects: &Objects) -> Option<&Expr> {
        let initializer = self.initializer.as_ref()?;
        let (target, arguments) = initializer.direct_construction()?;
        (*target == NewTarget::Ready(self.shape)
            && arguments.is_empty()
            && !objects.constructors.contains_key(&self.shape))
        .then_some(initializer)
    }
}
// Not `Field`: that type can carry a serialized name, a sync mode and a run-time initializer, and
// a ready object has none of them, so every consumer would have to handle states that cannot occur
// or assert them away.
#[derive(Clone, Debug)]
pub struct ReadyScalar {
    pub identity: FieldId,
    pub ty: ValueType,
    pub kind: ScalarKind,
    pub literal: String,
    pub mutable: bool,
}
#[derive(Clone, Debug)]
pub enum ReadyField {
    Scalar(ReadyScalar),
    Object(PersistentObject),
    ConstructedValue {
        identity: FieldId,
        ty: ValueType,
        mutable: bool,
    },
}
#[derive(Clone, Debug, Default)]
pub struct Objects {
    /// Order of checked class declarations for emission only. Neither the layout identities
    /// nor the order in which initializers run can be changed to put declarations in order.
    pub declaration_order: HashMap<ShapeId, usize>,
    /// Layouts whose actual instances may be published as owner-bound references.
    /// This is a compiler-internal physical lifetime requirement, not a source
    /// record/shape compatibility rule.
    pub owner_reference_shapes: HashSet<ShapeId>,
    /// Views whose carried instance is the original owner token, never a local descriptor copy.
    pub remote_reference_views: HashSet<ViewId>,
    /// Data fields whose descriptor tag can distinguish an omitted property.
    pub optional_fields: HashSet<(ShapeId, FieldId)>,
    /// Fields of optional slots that some read takes through a type declaring them required,
    /// with their names.
    pub required_fields: HashMap<(ShapeId, FieldId), String>,
    /// The `required_fields` some read of which the lowering did not mark in `asserted_reads`, so
    /// nothing tells which objects it reads from.
    pub unmarked_required_fields: HashSet<(ShapeId, FieldId)>,
    pub views: HashMap<ViewId, View>,
    /// The layouts whose values are arrays in JavaScript: tuples whose elements differ in type. A
    /// record type with the same fields can share the layout, so such a value may be a record too.
    pub array_layouts: HashSet<ShapeId>,
    /// The views that are the call signatures of function values. An object of a class that
    /// implements one is a function to `typeof`.
    pub function_views: HashSet<ViewId>,
    /// The classes `split_instances` made for some of the construction sites of another class,
    /// with the class each copies. A copy takes the header of its original and is not listed by the views
    /// of the original. Why that is sound: every call of a view helper with a copy's instance is a
    /// call of a copy of the helper that names the copy, and a helper that dispatches over other
    /// classes, or a use of the copy the pass cannot follow, leaves the class unsplit.
    pub instance_copies: HashMap<ShapeId, ShapeId>,
    pub shapes: HashMap<ShapeId, Vec<ReadyField>>,
    pub persistent: Vec<PersistentObject>,
    pub constructors: HashMap<ShapeId, FunctionId>,
    /// The helper classes that take part in an inheritance hierarchy the frontend left in place:
    /// every class that extends or is extended. `inherit_members` consumes this table.
    pub classes: HashMap<ShapeId, Class>,
    /// The start of the receiver of each `super.m(...)` call of those classes. Why a source
    /// position: the call runs the base's method on the instance, which no call target says, and
    /// `inherit_members` must send it to the copy of exactly that method.
    pub super_calls: HashSet<u32>,
    /// The text of a `JSON.stringify(this)` in a method of a class that others extend, for each
    /// class below, by the span of the call. The body of the method writes the class's own
    /// properties; `inherit_members` puts the entry of the class it copies the method for in its
    /// place. Why a span: the call writes properties the layout of the class above does not hold,
    /// which no expression says.
    pub json_this: HashMap<(u32, u32), Vec<(ShapeId, ExprKind)>>,
    /// The copies `inherit_members` made of a built base's constructor, which a class below runs
    /// through `super(...)` as a method. Why a set of functions: the copy assigns the readonly
    /// fields of the base on an instance whose layout is already ready, and only these bodies may.
    pub constructor_methods: HashSet<FunctionId>,
    /// The static members of the classes of a kept hierarchy, by class. `static_receivers` reads
    /// it to give a static member that reads `this` a body of its own for each class that is its
    /// receiver.
    pub statics: HashMap<ShapeId, StaticClass>,
    /// The start of each `this` that is the object of a static member read or call, and the class
    /// whose static member holds that code. Why a source position: the member it names depends on
    /// the receiver class the body is made for, which no expression says.
    pub static_this: HashMap<u32, ShapeId>,
    /// The start of each `super` that is the object of a static member access, and its home class
    /// (whose base the lookup starts at). The receiver `this` is the class the call runs for.
    pub static_super: HashMap<u32, ShapeId>,
    /// The sites of `static_this` in a static field initializer or static block, whose receiver
    /// class never varies.
    pub static_initializer_this: HashSet<u32>,
    /// Each `x instanceof this` of a static member that is not in a static initializer, by the
    /// span of the test. `this` there is whichever class the member is called on.
    pub static_this_tests: HashMap<(u32, u32), StaticThisTest>,
    /// The class a call of a static method is reached through, by the start of the call: the named
    /// class, the class of `this`, or the home class of `super`.
    pub static_receivers: HashMap<u32, ShapeId>,
    /// The class a static getter or setter is reached through, by the start of the property
    /// access. Why not with `static_receivers`: a call that starts where the access does (`S.k.m()`
    /// after `S.k`) would take the accessor's class.
    pub static_accessor_receivers: HashMap<u32, ShapeId>,
    /// The class a read of a static field is reached through, by the start of the read: the named
    /// class, the class of `this`, or the home class of `super`.
    pub static_field_reads: HashMap<u32, ShapeId>,
    /// The class a write of a static field (`=`, a compound assignment, `++` or `--`) is reached
    /// through, by the start of the assignment or update.
    pub static_field_writes: HashMap<u32, ShapeId>,
    /// The receiver class of each function `static_receivers` copied for a class other than the
    /// one that declares its body.
    pub static_copies: HashMap<FunctionId, ShapeId>,
    /// The header every object of a layout stores in its first cell. A `ShapeId` names the layout
    /// (static type, field positions, the key of the analyses); the header is what a view reads at
    /// run time to tell which member of a union it holds, so the two are distinct ids even while
    /// each layout has exactly one header.
    pub headers: HashMap<ShapeId, HeaderId>,
    /// The layouts whose objects take their header from the value of a field, not from the layout
    /// alone. Why: a record that declares its discriminator as `boolean` shares the layout of an
    /// arm, and a union tells the two apart by the header only.
    pub valued: HashMap<ShapeId, ValuedHeaders>,
}
impl Objects {
    /// A remotely published object needs its own physical allocation.
    pub fn owner_reference(&self, shape: ShapeId) -> bool {
        self.owner_reference_shapes.contains(&shape)
            || self
                .owner_reference_shapes
                .contains(&self.copied_class(shape))
    }
    pub fn remote_reference_shape(&self, shape: ShapeId) -> bool {
        self.remote_reference_views
            .iter()
            .any(|view| self.views[view].implementations.contains_key(&shape))
    }
    /// The class `shape` is a copy of (`instance_copies`), or `shape` itself.
    pub fn copied_class(&self, shape: ShapeId) -> ShapeId {
        self.instance_copies.get(&shape).copied().unwrap_or(shape)
    }
    /// Whether JavaScript sees a present value of this payload as an array, or `None` where the
    /// payload does not tell. Why not `PayloadKind::Array`: that says how a value is stored, and a
    /// tuple whose elements differ in type is stored as a record.
    pub fn is_js_array(&self, payload: PayloadKind) -> Option<bool> {
        let layout = |shape| self.array_layouts.contains(&self.copied_class(shape));
        match payload {
            PayloadKind::Array(_) => Some(true),
            PayloadKind::Object(shape) => (!layout(shape)).then_some(false),
            PayloadKind::View(view) => self
                .views
                .get(&view)
                .is_some_and(|view| !view.implementations.keys().any(|&shape| layout(shape)))
                .then_some(false),
            PayloadKind::Unknown | PayloadKind::OpaqueNonThenable => None,
            PayloadKind::Builtin(_)
            | PayloadKind::Map(_)
            | PayloadKind::Scalar(_)
            | PayloadKind::TypedArray(_)
            | PayloadKind::NativeArray(_)
            | PayloadKind::List(_)
            | PayloadKind::ExternalArray(..)
            | PayloadKind::Native(_)
            | PayloadKind::Mixed(_) => Some(false),
        }
    }
    /// Every header an object of `shape` may store: the layout's own, and the one an object takes
    /// when its discriminator is not the literal of the layout.
    pub fn layout_headers(&self, shape: ShapeId) -> Vec<HeaderId> {
        self.layout_header_domain(shape).members()
    }
    pub fn layout_header_domain(&self, shape: ShapeId) -> LayoutHeaders<bool> {
        self.declared_header_domain(shape)
            .expect("layout has no declared header")
    }
    fn declared_header_domain(&self, shape: ShapeId) -> Option<LayoutHeaders<bool>> {
        self.headers.get(&shape).map(|&header| {
            LayoutHeaders::new(header, self.valued.get(&shape).map(|valued| valued.own))
        })
    }
    /// The header of an object of the valued layout `shape` whose discriminator is not the literal
    /// of the layout.
    pub fn other_header(&self, shape: ShapeId) -> HeaderId {
        self.layout_header_domain(shape)
            .alternate()
            .expect("valued layout has no alternate header")
    }
    /// The headers a value declared as of `shape` may store, when that declaration bounds them. A
    /// base class that is never created has no layout any more (`inherit_members`): what is
    /// declared as of it holds an object of a class below.
    pub fn declared_headers(&self, shape: ShapeId) -> Option<Vec<HeaderId>> {
        self.declared_header_domain(shape)
            .map(|domain| domain.members())
    }
}
/// What a member of a class answers to: the kind and the name its author wrote, recorded where the
/// member is lowered. Why not the name of the function it became: a setter `v` is written there as
/// `set$v`, which is also a name an author can give a method of another class of the hierarchy.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum MemberName {
    /// A method, a getter or a field of this name, which ECMAScript keeps under one key.
    Property(String),
    /// The setter of the property of this name.
    Setter(String),
    Constructor,
    /// A function the compiler added, which nothing in the source can name.
    Generated(FunctionId),
}
impl MemberName {
    /// The property the member belongs to.
    pub fn property(&self) -> Option<&str> {
        match self {
            Self::Property(name) | Self::Setter(name) => Some(name),
            Self::Constructor | Self::Generated(_) => None,
        }
    }
    pub fn is_property(&self, name: &str) -> bool {
        match self {
            Self::Property(own) => own == name,
            Self::Setter(_) | Self::Constructor | Self::Generated(_) => false,
        }
    }
    pub fn is_setter(&self, name: &str) -> bool {
        match self {
            Self::Setter(own) => own == name,
            Self::Property(_) | Self::Constructor | Self::Generated(_) => false,
        }
    }
}
/// A helper class of an inheritance hierarchy: the class it extends, and the instance methods it
/// declares by name.
#[derive(Clone, Debug, Default)]
pub struct Class {
    pub base: Option<ShapeId>,
    pub methods: Vec<(MemberName, FunctionId)>,
    /// The constructor among `methods`, which a class below runs through `super(...)`.
    pub constructor: Option<FunctionId>,
    /// The fields the class declares under the name of an abstract accessor of a class above it,
    /// by the accessor's name: a call of that getter on an instance of this class (or one
    /// below it) reads the field, a call of that setter stores to it.
    pub field_accessors: Vec<(MemberName, FieldId)>,
    /// The fields of the class layout, by name, with the identity of the slot.
    pub fields: Vec<(String, FieldId)>,
    /// Some `new` builds this class itself: it is an instance shape and not only the base of
    /// others, so it keeps its members and answers the views of the classes above it.
    pub built: bool,
    /// The methods among `methods` declared with the result type `this`: the copy a class below
    /// makes returns that class.
    pub this_results: HashSet<FunctionId>,
}
/// The static members one class of a kept hierarchy declares, by name.
#[derive(Clone, Debug, Default)]
pub struct StaticClass {
    pub base: Option<ShapeId>,
    pub fields: Vec<(String, BindingId)>,
    pub methods: Vec<(MemberName, FunctionId)>,
    /// The getters and setters among `methods`.
    pub accessors: HashSet<FunctionId>,
}
/// What one `x instanceof this` of a static member tests.
#[derive(Clone, Debug)]
pub struct StaticThisTest {
    /// The class that declares the member.
    pub declaring: ShapeId,
    /// For the declaring class and each class that extends it, the headers of the objects that
    /// are instances of it. An empty set proves that no represented object is one; `None` means
    /// the lowered test is not one a copy can give another class.
    pub headers: HashMap<ShapeId, Option<Vec<HeaderId>>>,
}
/// A layout whose header is chosen when the object is built, by the value of its discriminator.
/// Why only a Boolean: its two values are all there are at run time, while a string or number
/// held under a union of literals may be any value an assertion put there.
#[derive(Clone, Debug)]
pub struct ValuedHeaders {
    /// The field of the discriminator.
    pub field: FieldId,
    /// The discriminator of an object that has the header of the layout. The other value gives
    /// `Objects::other_header`.
    pub own: bool,
}
#[derive(Clone, Debug)]
pub struct View {
    pub members: HashMap<ViewMemberId, ViewMember>,
    pub implementations: HashMap<ShapeId, HashMap<ViewMemberId, ViewTarget>>,
}
/// Why the unrestricted setter cannot serve every implementation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ViewWriteBlocker {
    Absent,
    GetterOnly,
}
impl View {
    pub fn write_blocker(&self, member: ViewMemberId) -> Option<ViewWriteBlocker> {
        let mut absent = false;
        let mut getter = false;
        for targets in self.implementations.values() {
            match targets.get(&member) {
                Some(ViewTarget::Absent) => absent = true,
                Some(ViewTarget::Getter(_)) => getter = true,
                _ => {}
            }
        }
        if absent {
            Some(ViewWriteBlocker::Absent)
        } else if getter {
            Some(ViewWriteBlocker::GetterOnly)
        } else {
            None
        }
    }
}
#[derive(Clone, Debug)]
pub enum ViewMember {
    Field {
        ty: ValueType,
        get: FunctionId,
        set: Option<FunctionId>,
        /// Whether a write passes a value that cannot be `undefined`, though the property reads
        /// it: a setter alone of an abstract base takes its parameter's type and reads `undefined`.
        /// The write helper then takes the type without `undefined`, so a call that may pass one
        /// is refused as it is for any parameter of that type.
        defined_writes: bool,
        /// The type a write passes when it differs from the type the property reads: an accessor
        /// pair whose setter takes another type than its getter returns, or a setter alone.
        written: Option<ValueType>,
        /// The concrete receiver layouts of individually authenticated writes where
        /// the full view has an unwritable implementation. No absent field is added.
        selected_writes: Vec<ShapeId>,
    },
    Method {
        parameters: Vec<ValueType>,
        /// Whether the last of `parameters` is a rest parameter: the caller through the view packs
        /// the trailing arguments into that array, as it does for a direct call.
        rest: bool,
        result: ReturnKind,
        function: FunctionId,
        /// Whether the member is the call of a function value (`f(x)` as `f.__Fn(x)`). Its
        /// receiver may be absent, and calling an absent one throws a TypeError after the arguments
        /// are evaluated; any other member's receiver is present, as its call is `receiver.m(...)`
        /// and Node throws on the property read before the arguments run.
        function_value: bool,
        /// For an optional member (`m?()`), the helper that tells whether the receiver's class
        /// declares it, which an optional call tests before it evaluates its arguments.
        present: Option<FunctionId>,
    },
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ViewTarget {
    Field(FieldId),
    Method(FunctionId),
    Getter(FunctionId),
    /// A property the class serves with a setter alone: a read is `undefined`.
    Setter(FunctionId),
    /// A property the class serves with a getter and a setter of its own.
    Accessors {
        getter: FunctionId,
        setter: FunctionId,
    },
    /// A method member the class answers with a function-valued field: the call runs the closure
    /// the field holds, which differs per object.
    FieldCall(FieldId),
    /// An optional member the class does not declare: a read is `undefined`.
    Absent,
}
impl ViewTarget {
    /// Whether this target has an actual storage or setter route. The caller
    /// must still authenticate the field's mutability and the value carrier.
    pub fn writable(&self) -> bool {
        matches!(
            self,
            Self::Field(_) | Self::Setter(_) | Self::Accessors { .. }
        )
    }
}

#[derive(Clone, Debug)]
pub struct Declaration {
    pub binding: Binding,
    pub initializer: Expr,
}
/// A public method of the behaviour class that the program's exported surface leaves out, with the
/// reason, so the author learns at compile time what a caller from another program would only
/// discover by calling it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnexportedMethod {
    /// The method's identity, which orders the warnings by declaration.
    pub identity: u32,
    pub name: String,
    /// The exact own export or interface wrapper label. Used only for batch diagnostics.
    pub export_label: String,
    /// The canonical advertised interface prefix for its wrapper, or none for the
    /// selected class's own method. This is not evidence for another receiver declaration.
    pub interface_prefix: Option<String>,
    pub reason: String,
}
/// Original nominal declaration and exact original source revision, shared by the
/// runtime class and its type-only projection. Linked names are not identities.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BehaviourClassOrigin {
    pub prefix: String,
    pub declaration_start: u32,
    pub revision: [u8; 32],
}

/// The original checked member declaration within that class.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BehaviourMemberOrigin {
    pub class: BehaviourClassOrigin,
    pub key_start: u32,
    pub name: String,
    pub is_static: bool,
}

/// The held class and actual selected declaration's override path, root first.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BehaviourCallBinding {
    pub held: BehaviourClassOrigin,
    pub path: Vec<BehaviourMemberOrigin>,
}

/// The actual exported provider lineage and selected method's override path.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BehaviourExportBinding {
    /// Present only for a wrapper selected by a qualified interface declaration.
    pub interface_prefix: Option<String>,
    /// The actual compiler-local function of the published entry. Never compared across programs.
    pub target: FunctionId,
    pub lineage: Vec<BehaviourClassOrigin>,
    pub path: Vec<BehaviourMemberOrigin>,
}

/// The exact original nominal class view and selected method of an owner-bound
/// allocation. This is not a proof that the receiver is the current Behaviour.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OwnerReferenceMethodBinding {
    pub held: BehaviourClassOrigin,
    pub member: BehaviourMemberOrigin,
}

/// An actual generated owner-reference argument write. Its logical argument and
/// exact owner wire slot are established by the same lowering that writes the token.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OwnerReferenceArgument {
    pub position: usize,
    pub wire: String,
    /// Publication of a local allocation uses the current program; forwarding
    /// must preserve the source token's owner instead.
    pub local_owner: bool,
}

/// The actual exported owner wire field consumed by a generated receive operation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OwnerReferenceInput {
    pub field: FieldId,
    pub wire: String,
}

/// A carried Behaviour-handle parameter read from the exported wire field of the same position.
/// This is the delivery side of a call argument that may carry another program's own handle.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct BehaviourHandleInput {
    pub position: usize,
    pub field: FieldId,
    pub wire: String,
}

/// The nominal receiver identity and the wire signatures a typed cross-behaviour call accepts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BehaviourCallAbi {
    pub owner_arguments: Vec<OwnerReferenceArgument>,
    pub owner_reference: Option<OwnerReferenceMethodBinding>,
    /// Parameter positions lowered with the caller's own Behaviour handle (`this`).
    pub own_handle_arguments: Vec<usize>,
    pub target_prefix: String,
    pub label: String,
    pub accepted: Vec<String>,
    pub nominal: Option<BehaviourCallBinding>,
    /// The exact generated result decoder. Its reconstruction is a host copy
    /// until a batch matches this call to the provider's result guarantee.
    pub scalar_array_reads: Vec<ScalarArrayRead>,
    pub requires_result_presence: bool,
    /// Zero-based declared inputs whose array elements remain writable
    /// through the other program. The caller helper prepends a receiver.
    pub foreign_element_writes: Vec<usize>,
}
/// A typed call of another behaviour whose record and array arguments are handed over only if the
/// caller holds the last reference to them. The lowering emits the copying spelling and names the owning
/// one; an analysis chooses once the uses that follow the call exist.
#[derive(Clone, Debug)]
pub struct HandoverCandidate {
    /// The origin of the call expression, which names it among the calls of `copy`.
    pub origin: Origin,
    pub copy: FunctionId,
    pub owner: FunctionId,
    /// The positions in the call's arguments that must be handed over.
    pub positions: Vec<usize>,
}
/// The final exported wire layout, retaining declaration identities separately from the
/// text that the runtime guard reads. Record field names can contain wire delimiters.
#[derive(Clone, Debug)]
pub struct BehaviourExportAbi {
    /// Provider storage for checked reference inputs, before any calls to the handler.
    pub foreign_inputs: Vec<FieldId>,
    pub own_prefix: String,
    pub ancestors: Vec<String>,
    pub interfaces: Vec<String>,
    pub declared_interfaces: Vec<String>,
    pub methods: Vec<BehaviourMethodAbi>,
    /// Exact own and interface wrapper omission reasons, not part of the wire layout.
    pub omitted_methods: Vec<UnexportedMethod>,
}

/// What a mark of `Program::suspensions` stands at, in a generator written out as a loop. It is
/// the number the statement holds. Why in the statement and not by the block around it: a block
/// that declares nothing may be joined with the one that holds it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SuspensionMark {
    /// Before the whole expansion.
    Begin,
    /// Where the generator has stopped, before the loop's variable takes what it yielded: a
    /// default written there runs on the consumer's side.
    Yielded,
    /// Where a copy of the loop body starts.
    BodyStarts,
    /// Where the copy of the body ends and the generator goes on.
    BodyEnds,
    /// After the whole expansion.
    End,
    /// Where a copy of a `finally` block starts that the expansion is right for only if it cannot
    /// raise, or goes on after the consumer's side.
    QuietStarts,
    /// Where that copy ends, or gives way to the consumer's side.
    QuietEnds,
    /// The end of a `finally` block that a `break` or `continue` of the source leaves through,
    /// where the jump is written as one that ends the `try`.
    JumpedThrough,
    /// The start of a `catch` or `finally` that a throw out of a `catch` of the source may enter,
    /// where the body of that `catch` is written outside its `try`.
    ThrownInto,
}

impl SuspensionMark {
    pub const ALL: [Self; 9] = [
        Self::Begin,
        Self::Yielded,
        Self::BodyStarts,
        Self::BodyEnds,
        Self::End,
        Self::QuietStarts,
        Self::QuietEnds,
        Self::JumpedThrough,
        Self::ThrownInto,
    ];

    pub fn value(self) -> f64 {
        match self {
            Self::Begin => 0.0,
            Self::BodyStarts => 1.0,
            Self::BodyEnds => 2.0,
            Self::End => 3.0,
            Self::Yielded => 4.0,
            Self::QuietStarts => 5.0,
            Self::QuietEnds => 6.0,
            Self::JumpedThrough => 7.0,
            Self::ThrownInto => 8.0,
        }
    }
}

/// The reads of a place declared as a union of literals.
#[derive(Clone, Debug, Default)]
pub struct LiteralReads {
    /// Actual lowered project calls of a checked source store, whose checked
    /// reference is shared with subsequent source reads.
    pub call_stores: HashSet<ExprId>,
    /// Ordinary scalar reads with checked temporal proof and actual lowered declaration value.
    /// A new occurrence must authenticate its own value; semantic copies carry this fact.
    pub ordinary_constants: HashMap<ExprId, constant::Constant>,
    /// Those that rely on the checker's narrowing of the union.
    pub relying: HashSet<ExprId>,
    /// Those of `relying` that are member reads of a fresh constructed record whose actual
    /// checked field value and place identity were proved unchanged since construction.
    pub fresh_record_members: HashSet<ExprId>,
    /// Of `relying`, reads narrowed to a whole value domain by ruling out absence, or to
    /// an exact singleton nullish value. A write of that domain leaves the narrowing true.
    pub narrowed_presence: HashMap<ExprId, ValueType>,
    /// The values in a function for which the checker has a type predicate: the predicate holds
    /// only as far as what is compared with there does.
    pub predicate_values: HashSet<ExprId>,
    /// Checked domains of evaluated operands: explicit test subjects, or the
    /// implicit target of a logical store. Only the latter's completion
    /// transfer consumes a domain keyed by the actual assignment occurrence.
    pub tests: HashMap<ExprId, TestedPlace>,
    /// The tests of such a place whose type already lacks some of them.
    pub narrowed_tests: HashSet<ExprId>,
    /// Of those, the `typeof` subjects, with the kinds their type before the test holds as the whole
    /// primitive.
    pub whole_kind_tests: HashMap<ExprId, Vec<ScalarKind>>,
    /// The compared reads that no test or assignment narrowed, of a type that spells no
    /// literal: what the checker says of the value holds of any value the place may hold.
    pub unnarrowed: HashSet<ExprId>,
    /// For a test run (`--claims`): the values the checker's type of a read leaves it.
    pub claimed: HashMap<ExprId, ClaimedType>,
    /// The reads a refusal of the staleness walk names, each at a narrowing that may no longer
    /// hold. The driver has the checker type them as declared and compiles again.
    pub outdated: Vec<Origin>,
}

/// What the checker's type of a test's subject leaves of its place.
#[derive(Clone, Copy, Debug)]
pub struct TestedPlace {
    /// Whether the place is of a union of literals, whose comparisons say which of them.
    pub literals: bool,
    /// Whether the type holds without a test ruling out `null`.
    pub null: bool,
    /// The same for `undefined`.
    pub undefined: bool,
}

/// Whether the read names the value itself or transports only a dependency on it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReadObservation {
    Value,
    DependencyOnly,
}

/// The values of a type made of primitives alone, for stale-read proof and test observation.
#[derive(Clone, Debug)]
pub struct ClaimedType {
    /// The span of the read the type is of.
    pub origin: (u32, u32),
    /// A storage envelope transports a dependency without observing its contents.
    pub observation: ReadObservation,
    /// The items as the claim of the artifact names them.
    pub values: Box<str>,
    /// Whether the type holds `null` or `undefined`.
    pub absent: bool,
    /// The strings and numbers among the items, for a store to be compared with.
    pub admits: Box<[Admitted]>,
}

impl ClaimedType {
    /// Only an actual value read authorizes a check on the operand it emits.
    pub fn observed_values(&self) -> Option<&str> {
        (self.observation == ReadObservation::Value).then_some(self.values.as_ref())
    }

    /// Transport may retain the source dependency, but cannot turn a
    /// dependency-only receipt back into an observation.
    pub fn transported(mut self, observation: ReadObservation) -> Self {
        if observation == ReadObservation::DependencyOnly {
            self.observation = observation;
        }
        self
    }
}

/// A string or a number, or every one of them.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Admitted {
    AnyString,
    AnyNumber,
    /// The UTF-16 units.
    String(Box<[u16]>),
    /// The bits of the `Double`.
    Number(u64),
}

/// The actual synchronous result serializer, including every paired scalar array leaf.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScalarArrayResult {
    pub wrapper: FunctionId,
    pub handler: FunctionId,
    pub initializer: ExprId,
    pub binding: BindingId,
    pub direct: bool,
    pub pairs: Vec<ScalarArrayResultPair>,
}

/// One exact pair of fields and copy expressions that publish a result array.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ScalarArrayResultPair {
    pub positions: (FieldId, ExprId),
    pub presence: (FieldId, ExprId),
}

/// The paired positions and presence reconstruction after a normal peer completion.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ScalarArrayRead {
    pub allocation: ExprId,
    pub positions: ExprId,
    pub presence: ExprId,
}

#[derive(Clone, Debug)]
pub struct BehaviourMethodAbi {
    pub owner_inputs: Vec<OwnerReferenceInput>,
    pub owner_reference: Option<OwnerReferenceMethodBinding>,
    pub handle_inputs: Vec<BehaviourHandleInput>,
    pub nominal: Option<BehaviourExportBinding>,
    pub label: String,
    pub signature: String,
    pub requires_ownership: bool,
    /// Wire reconstructions and borrowed descriptor reads whose entry
    /// presence can be enforced by this export, including record fields.
    pub received_arrays: Vec<ExprId>,
    pub scalar_array_result: Option<ScalarArrayResult>,
    /// A final published result guarantee, never inferred from the return type.
    pub result_presence: bool,
    /// Zero-based declared inputs whose array elements remain writable
    /// through the other program. The caller helper prepends a receiver.
    pub foreign_element_writes: Vec<usize>,
}

/// A stronger proof than the existing dynamic ABI guard. A missing or
/// ambiguous source receipt must never be taken as successful nominal matching.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NominalExportMatch {
    Matched,
    Mismatch,
    Unproven,
}

impl BehaviourExportAbi {
    /// The public identity the actual provider advertises, independent of the
    /// stronger source-origin proof.
    pub fn advertises_class(&self, prefix: &str) -> bool {
        self.own_prefix == prefix || self.ancestors.iter().any(|known| known == prefix)
    }
}

impl BehaviourExportBinding {
    fn selected_at(&self, held: &BehaviourClassOrigin) -> Option<&[BehaviourMemberOrigin]> {
        let mut prefixes = HashSet::default();
        if !self
            .lineage
            .iter()
            .all(|class| prefixes.insert(class.prefix.as_str()))
        {
            return None;
        }
        let mut positions = self
            .lineage
            .iter()
            .enumerate()
            .filter(|(_, class)| *class == held);
        let (cut, _) = positions.next()?;
        if positions.next().is_some() || self.path.is_empty() {
            return None;
        }
        let mut previous = None;
        let mut selected = 0;
        for (index, member) in self.path.iter().enumerate() {
            let mut origins = self
                .lineage
                .iter()
                .enumerate()
                .filter(|(_, class)| **class == member.class);
            let (position, _) = origins.next()?;
            if origins.next().is_some()
                || previous.is_some_and(|previous| previous >= position)
                || member.is_static
            {
                return None;
            }
            previous = Some(position);
            if position <= cut {
                selected = index + 1;
            }
        }
        (selected > 0).then(|| &self.path[..selected])
    }
}

impl BehaviourCallAbi {
    /// Shared exact typed transport comparison, also consumed by the dynamic ABI guard.
    pub fn accepts_method(&self, method: &BehaviourMethodAbi) -> bool {
        self.accepts_layout(method) && (!self.requires_result_presence || method.result_presence)
    }

    /// The input/ownership/layout test is independent of what the consumer
    /// requires of the result.
    pub fn accepts_layout(&self, method: &BehaviourMethodAbi) -> bool {
        self.accepted.contains(&method.signature)
            && self.owner_reference == method.owner_reference
            && self.foreign_element_writes == method.foreign_element_writes
    }

    /// Compiler-local syntax/receipt identities do not change a published
    /// wire requirement.
    pub fn same_wire_requirement(&self, other: &Self) -> bool {
        self.target_prefix == other.target_prefix
            && self.label == other.label
            && self.accepted == other.accepted
            && self.requires_result_presence == other.requires_result_presence
            && self.foreign_element_writes == other.foreign_element_writes
    }

    /// The one set of wire fragments used by TASM and the batch manifest.
    pub fn wire_requirements(&self) -> Vec<String> {
        if self.requires_result_presence {
            self.accepted
                .iter()
                .map(|signature| result_presence_signature(signature))
                .collect()
        } else {
            self.accepted.clone()
        }
    }

    /// Compare one *actual published method* and its exact transport against the
    /// checked selected/root path. Matching an unrelated label or an ancestor
    /// prefix alone is insufficient. This is evidence for the class-typed route;
    /// it neither identifies a wired allocation nor substitutes a local body.
    pub fn match_nominal_export(&self, provider: &BehaviourExportAbi) -> NominalExportMatch {
        self.nominal_target(provider)
            .map_or_else(|why| why, |_| NominalExportMatch::Matched)
    }

    /// The selected function id belongs to the provider, never the caller.
    pub fn nominal_target(
        &self,
        provider: &BehaviourExportAbi,
    ) -> Result<FunctionId, NominalExportMatch> {
        let method = self.nominal_method(provider)?;
        method
            .nominal
            .as_ref()
            .map(|binding| binding.target)
            .ok_or(NominalExportMatch::Unproven)
    }

    /// The one exact published method of `provider` this call proves, for consumers that need
    /// its delivery metadata as well as its function identity.
    pub fn nominal_method<'a>(
        &self,
        provider: &'a BehaviourExportAbi,
    ) -> Result<&'a BehaviourMethodAbi, NominalExportMatch> {
        let Some(call) = &self.nominal else {
            return Err(NominalExportMatch::Unproven);
        };
        if call.held.prefix != self.target_prefix || call.path.is_empty() {
            return Err(NominalExportMatch::Mismatch);
        }
        if !provider.advertises_class(&call.held.prefix) {
            return Err(NominalExportMatch::Mismatch);
        }
        let (method, binding) = self.published_method(provider)?;
        if binding.interface_prefix.is_some() {
            return Err(NominalExportMatch::Mismatch);
        }
        match binding.selected_at(&call.held) {
            Some(path) if path == call.path => Ok(method),
            Some(_) => Err(NominalExportMatch::Mismatch),
            None => Err(NominalExportMatch::Unproven),
        }
    }

    /// Interface callers select a declaration, not a class path. Authenticate
    /// the wrapper against the actual provider and its selected implementation.
    pub fn interface_method<'a>(
        &self,
        provider: &'a BehaviourExportAbi,
        member: &str,
    ) -> Option<&'a BehaviourMethodAbi> {
        let (method, binding) = self.published_method(provider).ok()?;
        let owner = binding.lineage.last()?;
        let [selected] = binding.selected_at(owner)? else {
            return None;
        };
        (self.nominal.is_none()
            && binding.interface_prefix.as_ref() == Some(&self.target_prefix)
            && provider.interfaces.contains(&self.target_prefix)
            && provider.declared_interfaces.contains(&self.target_prefix)
            && selected.class == *owner
            && selected.name == member
            && !selected.is_static)
            .then_some(method)
    }

    fn published_method<'a>(
        &self,
        provider: &'a BehaviourExportAbi,
    ) -> Result<(&'a BehaviourMethodAbi, &'a BehaviourExportBinding), NominalExportMatch> {
        let mut exact = provider
            .methods
            .iter()
            .filter(|method| method.label == self.label && self.accepts_method(method));
        let Some(method) = exact.next() else {
            return Err(NominalExportMatch::Mismatch);
        };
        if exact.next().is_some() {
            return Err(NominalExportMatch::Unproven);
        }
        let Some(binding) = &method.nominal else {
            return Err(NominalExportMatch::Unproven);
        };
        let Some(actual_provider) = binding.lineage.last() else {
            return Err(NominalExportMatch::Unproven);
        };
        if actual_provider.prefix != provider.own_prefix
            || !binding
                .lineage
                .iter()
                .rev()
                .skip(1)
                .map(|class| &class.prefix)
                .eq(provider.ancestors.iter())
        {
            return Err(NominalExportMatch::Mismatch);
        }
        Ok((method, binding))
    }
}

impl BehaviourCallAbi {
    /// Takes the hole-free form of each signature too: the caller proved its arrays.
    pub fn accept_hole_free(&mut self) {
        let required: Vec<_> = self
            .accepted
            .iter()
            .map(|signature| hole_free_signature(signature))
            .collect();
        self.accepted.extend(required);
    }
}

/// The end of an array of scalars' way through another behaviour's variables that a `NewTarget` is.
/// Why one answer for both ends: the sender's proof covers what the receiver assumes only while
/// the two name the same arrays.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ScalarArrayTransfer {
    /// The copy into the variables.
    Sent,
    /// The array built from them.
    Received,
    /// A tree of positions with one presence array per scalar leaf.
    SentLeaves,
    ReceivedLeaves,
}

impl NewTarget {
    /// The scalar positions copy and whether it is a direct result, rather than a record field.
    pub fn scalar_wire_positions_kind(&self) -> Option<(NativeArrayKind, bool)> {
        match self {
            Self::NativeArrayOfPositions(kind) => Some((*kind, true)),
            Self::NativeArrayOfElements(kind) => Some((*kind, false)),
            Self::TypedArray(_)
            | Self::TypedArrayLiteral(_)
            | Self::NativeArray(_)
            | Self::JoinTexts
            | Self::List(_)
            | Self::ListOf(_)
            | Self::ListFromNative(..)
            | Self::ArrayFromNative(_)
            | Self::ArrayFromNativeNulls
            | Self::NativeArrayOfNulls
            | Self::NativeArrayOfPresence
            | Self::ArrayFromNativeElements(_)
            | Self::BoxedArrayOfElements
            | Self::ArrayFromBoxedElements(_)
            | Self::JaggedPositions
            | Self::JaggedPresence
            | Self::ArrayFromJagged(_)
            | Self::Builtin(..)
            | Self::Map(_)
            | Self::Ready(_)
            | Self::Constructor { .. }
            | Self::Native(_)
            | Self::Array(_) => None,
        }
    }
    pub fn scalar_array_transfer(&self) -> Option<ScalarArrayTransfer> {
        match self {
            Self::JaggedPositions => Some(ScalarArrayTransfer::SentLeaves),
            Self::ArrayFromJagged(_) => Some(ScalarArrayTransfer::ReceivedLeaves),
            Self::NativeArrayOfElements(_) => Some(ScalarArrayTransfer::Sent),
            Self::ArrayFromNativeElements(_) => Some(ScalarArrayTransfer::Received),
            _ => None,
        }
    }
}

/// The variable that holds the id of a behaviour's export layout.
pub const TYPE_ID_SYMBOL: &str = "__typeudon_type_id";

/// The form of an export's signature that admits only a caller which proved that no array of
/// scalars it hands over has a hole.
pub fn hole_free_signature(signature: &str) -> String {
    const END: char = ';';
    format!("{}^{END}", signature.strip_suffix(END).unwrap_or(signature))
}
/// A result capability is an exact token over the same signature, including
/// any input restriction. Hex is injective and does not let a record field's
/// wire delimiters masquerade as a second capability. Ordinary method fragments
/// stay where they were, so callers that don't demand this proof are unchanged.
pub fn result_presence_signature(signature: &str) -> String {
    use std::fmt::Write;
    let mut token = String::from(";!array-result:");
    for byte in signature.bytes() {
        write!(token, "{byte:02x}").expect("writing to String");
    }
    token.push(';');
    token
}

/// Capabilities follow the public layouts, without adding a second exported
/// method to the stub grammar. The terminal separator cannot end a normal type
/// id (those end with a layout ')' or ancestor '(').
pub fn append_result_presence_signatures<'a>(
    type_id: &mut String,
    signatures: impl IntoIterator<Item = &'a str>,
) {
    let mut signatures = signatures.into_iter().peekable();
    if signatures.peek().is_none() {
        return;
    }
    type_id.push_str("|!array-results(");
    for signature in signatures {
        type_id.push_str(&result_presence_signature(signature));
    }
    type_id.push_str(")\u{1e}");
}

/// Where lowering took module state from.
#[derive(Clone, Debug, Default)]
pub struct ModuleOrigins {
    /// The variables and static fields the source declares, each with the offset of its name.
    pub declared: Vec<(BindingId, u32)>,
    /// The functions that hold the statements of a module, which only its evaluation calls.
    pub statements: HashSet<FunctionId>,
    /// The module variables that hold an array Node freezes (the strings of a tagged template),
    /// so that nothing may change it.
    pub frozen: Vec<BindingId>,
}
#[derive(Clone)]
pub struct Program {
    /// What lowering found the program to need; read by the driver instead of a refusal.
    pub demands: DemandSet,
    /// A component declared without the root decorator, usable only through a sub-behaviour field.
    pub sub_behaviour: bool,
    pub behaviour_sync_mode: Option<BehaviourSyncMode>,
    pub behaviour_namespace: Option<String>,
    pub unexported_methods: Vec<UnexportedMethod>,
    /// The stored values (array elements, assigned values, call arguments) whose type, as the
    /// source checker sees it, includes `undefined`.
    pub absent_exprs: HashSet<ExprId>,
    /// Index assignments permuting slots within one array and its private scratch copies.
    /// They can move an unset flag but cannot introduce a stored undefined.
    pub permutation_stores: HashSet<ExprId>,
    /// Direct calls whose checked declaration and actual lowered callee agreed. The index
    /// resolves these anchors to actual, unique call nodes of its own immutable program.
    pub checked_direct_calls: CheckedDirectCalls,
    /// The stored locals whose type, narrowed at the place they are stored, excludes `undefined`
    /// although the binding's declared type includes it (`if (!t) return; list.push(t)`).
    pub present_exprs: HashSet<ExprId>,
    /// Element and field reads the lowering takes as present, such as a regular expression's
    /// capture slots: one that is absent at run time halts the program.
    pub asserted_reads: HashSet<ExprId>,
    /// The `asserted_reads` that the program's construction fills before any use, so they are
    /// read without the test.
    pub filled_reads: HashSet<ExprId>,
    /// The narrowed reads of a variable that a function lowered apart captured: what narrowed
    /// them is in another function.
    pub captured_narrowed_reads: HashSet<ExprId>,
    /// The reads that hand a captured variable to a function lowered apart where it is made,
    /// each by a number for the place in the source.
    pub capture_creations: HashMap<ExprId, u32>,
    /// The checked capture entries: an allocation snapshot, a proposed direct
    /// invocation projection, or a capture with neither proof.
    pub capture_parameters: HashMap<BindingId, CaptureEntry>,
    /// The parameters that stand for no captured variable: the rest of those the source writes.
    /// Why a positive record: a lowering may pass what a function captured as a parameter of
    /// its own, and what is in neither map is not known to be the function's own.
    pub source_parameters: HashSet<BindingId>,
    /// The calls the source writes. The checker narrows no result of one by a test made before
    /// it, so what such a call answers is never chosen again. A call not listed may read an
    /// accessor.
    pub written_calls: HashSet<ExprId>,
    /// The reads under a `MixedNarrow` of a field spelled as an element (`t[0]`, `a["v"]`).
    /// `analysis::stale_narrowings` takes each as the union it is, and uses the wrapper only to
    /// judge whether the value may be of another kind than the checker says.
    pub narrowed_field_reads: HashSet<ExprId>,
    /// The reads of unions of literals that `analysis::stale_narrowings` has to judge.
    pub literals: LiteralReads,
    /// The reads the checker types as a Unity object without `null`.
    pub unity_reads: HashSet<ExprId>,
    /// Those of `unity_reads` in a function that may run later, of a variable declared outside
    /// it: what the code around it tested does not hold there.
    pub captured_unity_reads: HashSet<ExprId>,
    /// The type the checker has for each tested read of a union of primitive kinds before the
    /// test.
    pub tested_types: HashMap<ExprId, ValueType>,
    /// Which reference of the checker each narrowed or tested read is.
    pub read_references: HashMap<ExprId, u64>,
    /// The values after which a generator has stopped, and the functions that go on where one
    /// stopped: other code has run there.
    pub suspensions: HashSet<ExprId>,
    pub resumed_functions: HashSet<FunctionId>,
    /// The index-read operands whose type is a fixed tuple of one element type, with the tuple's
    /// length. The width only: whether an element is missing is the presence analysis's answer.
    /// Empty where another program can resize an array of this one.
    pub tuple_rows: HashMap<ExprId, usize>,
    /// The type, as the source checker sees it, of the operands that a rule of admission reads:
    /// an operand of `+`.
    /// Absent for an operand that has no representation or that no pass kept the id of.
    pub operand_types: HashMap<ExprId, ValueType>,
    /// The type of the place an assignment stores to, by the id of the assignment.
    pub target_types: HashMap<ExprId, ValueType>,
    /// Actual registered ordinary behavior instance methods whose declaration is private and
    /// whose catalog has no event or scheduled host entrance independently of the selected entry.
    /// A name or a copied callable never supplies this receipt.
    pub private_instance_methods: HashSet<FunctionId>,
    // Without alias-sensitive mutation effects, shrinking invalidates all prefix facts.
    pub arrays_may_shrink: bool,
    /// Whether any project class, record or interface declares a member that changes how an object
    /// converts to text (`toString`, `valueOf`, or a computed key such as `[Symbol.toPrimitive]`).
    /// Without one, every object that is no array converts to `[object Object]`.
    pub declares_conversion_members: bool,
    /// The project function that prints a `Number` exactly, present when the program declares it
    /// (see `frontend::NUMBER_TEXT_SOURCE`). A call to it is a Number-to-text conversion.
    pub number_text: Option<FunctionId>,
    /// Exact decimal text of a finite integral Number, rooted only by its own helper ask.
    pub number_integer_text: Option<FunctionId>,
    /// The backend calls the printer where no call expression of the program does (a thrown or
    /// caught number, a number read out of a union), so its parameter takes any value. Why only
    /// then: a program that never prints that way keeps the printer specialised to its written
    /// calls, which is the cheaper body. Set by the backend when it finds such a call.
    pub implicit_number_text: bool,
    /// The functions of the linked Number printer source, the printer and what it calls. The
    /// backend reports whether code outside them called one (`Artifact::number_helpers_called`).
    pub number_helpers: HashSet<FunctionId>,
    /// The project function that implements `Number.prototype.toFixed`, present with the printer.
    pub number_fixed: Option<FunctionId>,
    /// The project functions that implement `toExponential` and `toPrecision`, with the printer.
    pub number_exponential: Option<FunctionId>,
    pub number_precision: Option<FunctionId>,
    /// Explicit radix printer calls whose second operand needs a proved integer range.
    pub number_radix: Option<FunctionId>,
    pub bigint_radix: Option<FunctionId>,
    /// The project functions that add, subtract, multiply and negate bigints, present when the
    /// program declares them (see `frontend::BIGINT_TEXT_SOURCE`).
    pub bigint_helpers: Option<BigIntHelpers>,
    /// The project function that splits a string into its code points (see
    /// `frontend::STRING_TEXT_SOURCE`), present when the program declares it.
    pub string_chars: Option<FunctionId>,
    /// The project function that implements `parseFloat`, present with the printer.
    pub number_parse: Option<FunctionId>,
    /// The project function that implements `Number(text)` and `+text`, present with the printer.
    pub number_from_string: Option<FunctionId>,
    /// Whether the source calls `Number` on a bigint, which the emitter converts through
    /// `number_from_string` without a call expression in the IR.
    pub number_of_bigint: bool,
    /// The functions the frontend generates for a typed call of a method of another behaviour. Each takes the handle of the callee as its first
    /// parameter, so that parameter is never null.
    pub behaviour_call_helpers: HashSet<FunctionId>,
    /// The exact ABI guards emitted by the frontend, indexed by the generated call helper.
    pub behaviour_call_abis: HashMap<FunctionId, BehaviourCallAbi>,
    pub handover_candidates: Vec<HandoverCandidate>,
    pub behaviour_export_abi: Option<BehaviourExportAbi>,
    /// The author's name of each method an entry reaches through an encoded label.
    pub export_names: HashMap<FunctionId, String>,
    /// The start and end of each `throw`, `Promise.reject` and `reject` the author wrote.
    pub authored_raises: HashSet<(u32, u32)>,
    /// Source-declared serialized behaviour fields; unlike synthetic parameter/result cells,
    /// these can be traced back to a scene reference by ABI diagnostics.
    pub behaviour_wiring_fields: HashSet<FieldId>,
    /// The helpers among `behaviour_call_helpers` that answer an empty string or array when the
    /// callee left its result variable null, so what they return is never null.
    pub checked_results: HashSet<FunctionId>,
    /// Synchronous implementation copies called only within budgeted async work.
    pub sliced_callees: HashSet<FunctionId>,
    pub functions: HashMap<FunctionId, Function>,
    pub fields: Vec<Field>,
    pub modules: Vec<Declaration>,
    pub module_origins: ModuleOrigins,
    pub objects: Objects,
    /// The events the program answers; the first is the one every analysis roots at today.
    pub entries: Vec<Entry>,
    pub selection: EntrySelection,
}

/// A place of [`Program::peer_arrays`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PeerArray {
    /// The behaviour field that receives an argument.
    Input(FieldId),
    /// A field of a record that both sides hold.
    Slot(FieldId),
}
impl PeerArray {
    pub fn field(self) -> FieldId {
        match self {
            Self::Input(field) | Self::Slot(field) => field,
        }
    }
}

impl Program {
    /// Whether the text of a present object of this layout is `Object.prototype.toString`'s: it is
    /// no array, whose text is its elements, and no member of the program can replace the text.
    pub fn is_plain_object(&self, shape: ShapeId) -> bool {
        !self.declares_conversion_members
            && self.objects.is_js_array(PayloadKind::Object(shape)) == Some(false)
    }
    /// A descriptor input carries either an ordinary array or its parent record.
    /// Fixed native inputs share elements only.
    pub fn receives_descriptor(&self, field: &Field) -> bool {
        matches!(
            field.ty.payload,
            Some(PayloadKind::Array(_) | PayloadKind::Object(_))
        ) && self
            .behaviour_export_abi
            .as_ref()
            .is_some_and(|abi| abi.foreign_inputs.contains(&field.identity))
    }

    /// Every place whose array a peer can put there itself, so no allocation of this program
    /// names it: the array inputs, and the array slots of shared records. The peer can also
    /// resize such an array. A fixed native input is none of them: only its elements change.
    pub fn peer_arrays(&self) -> impl Iterator<Item = PeerArray> + '_ {
        let inputs = self
            .fields
            .iter()
            .filter(|field| {
                matches!(field.ty.payload, Some(PayloadKind::Array(_)))
                    && self.receives_descriptor(field)
            })
            .map(|field| PeerArray::Input(field.identity));
        let slots = self.shared_record_slots().filter_map(|(_, field)| {
            let (ty, _) = field.writable_value().ok()?;
            matches!(ty.payload, Some(PayloadKind::Array(_)))
                .then_some(PeerArray::Slot(field.identity()))
        });
        inputs.chain(slots)
    }

    /// Checked reference positions on either side expose every child slot
    /// of a shared record to replacement. A helper has an extra receiver.
    fn shared_record_slots(&self) -> impl Iterator<Item = (ShapeId, &ReadyField)> + '_ {
        let inputs = self
            .fields
            .iter()
            .filter(|f| self.receives_descriptor(f))
            .map(|f| f.ty);
        let sent = self.behaviour_call_abis.iter().flat_map(move |(id, abi)| {
            abi.foreign_element_writes.iter().filter_map(move |index| {
                self.functions
                    .get(id)?
                    .parameters
                    .get(index + 1)
                    .map(|p| p.ty)
            })
        });
        inputs
            .chain(sent)
            .filter_map(|ty| match ty.payload {
                Some(PayloadKind::Object(shape)) => Some(shape),
                _ => None,
            })
            .flat_map(|shape| {
                self.objects
                    .shapes
                    .get(&shape)
                    .into_iter()
                    .flatten()
                    .map(move |field| (shape, field))
            })
    }

    pub fn shared_record_fields(&self) -> impl Iterator<Item = (ShapeId, FieldId)> + '_ {
        self.shared_record_slots()
            .map(|(shape, field)| (shape, field.identity()))
    }

    /// Every event method. Analyses whose roots are "where execution starts" iterate these.
    pub fn entry_ids(&self) -> impl Iterator<Item = FunctionId> + '_ {
        self.entries.iter().map(|entry| entry.method)
    }
    pub fn is_entry(&self, function: FunctionId) -> bool {
        self.entry_ids().any(|entry| entry == function)
    }
    /// For analyses and emission that still assume one run from the initial state. Admitting a
    /// second entry must first make each caller handle it;
    /// until then the assertion keeps such a program from reaching them.
    pub fn sole_entry(&self) -> FunctionId {
        assert_eq!(
            self.entries.len(),
            1,
            "this stage handles a single entry only"
        );
        self.entries[0].method
    }
}
/// An exported label and the method that answers it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    pub method: FunctionId,
    pub label: EntryLabel,
}
/// The entry contract, independent of the spelling of an exported code label.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EntryLabel {
    Event(Event),
    Exported(String),
    TypedExport { host: String, transport: String },
    Transport { name: String, async_peer: bool },
}
impl EntryLabel {
    /// The primary exported code label.
    pub fn name(&self) -> &str {
        match self {
            Self::Event(event) => event.label(),
            Self::Exported(name) | Self::Transport { name, .. } => name,
            Self::TypedExport { host, .. } => host,
        }
    }
    /// The behaviour method the host reaches through this label.
    pub fn method_name(&self) -> &str {
        match self {
            Self::Event(event) => event.method_name(),
            _ => self.name(),
        }
    }
    pub fn host_boundary(&self) -> Option<&str> {
        match self {
            Self::Transport { .. } => None,
            _ => Some(self.method_name()),
        }
    }
    pub fn transport_alias(&self) -> Option<&str> {
        match self {
            Self::TypedExport { transport, .. } => Some(transport),
            _ => None,
        }
    }
    pub fn is_async_peer(&self) -> bool {
        matches!(
            self,
            Self::Transport {
                async_peer: true,
                ..
            }
        )
    }
}
/// An entry in the table of Udon events, which `events.rs` holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Event(u16);
impl Event {
    pub const START: Self = Self(0);
    pub const AWAKE: Self = Self(1);
    /// The Udon event label that the VM or host invokes.
    pub fn label(self) -> &'static str {
        events::EVENTS[usize::from(self.0)].label
    }
    /// A number that is unique per event, for naming what the compiler generates for it.
    pub fn index(self) -> u16 {
        self.0
    }
    pub fn method_name(self) -> &'static str {
        events::EVENTS[usize::from(self.0)].method
    }
    /// Whether the host reads a result from the behaviour after the event, from the heap symbol
    /// `__returnValue`.
    pub fn returns_value(self) -> bool {
        self.method_name() == "OnOwnershipRequest"
    }
    /// Whether this event is one a program may answer. The Unity callbacks excluded here have no
    /// Udon event, so a method of that name is refused rather than compiled.
    pub fn forwarded_to_udon(self) -> bool {
        !matches!(
            self.method_name(),
            "Awake" | "Reset" | "OnDrawGizmos" | "OnDrawGizmosSelected" | "OnValidate"
        )
    }
    /// The ways to write a handler of this event, for a diagnostic.
    pub fn signatures(self) -> String {
        let name = self.method_name();
        let result = if self.returns_value() {
            "boolean"
        } else {
            "void"
        };
        let none = format!("`{name}(): {result}`");
        // Why the leading ones: a handler may leave out trailing arguments, so those before
        // the first one a program cannot name are still writable.
        let parameters: Vec<String> = events::EVENTS[usize::from(self.0)]
            .arguments
            .iter()
            .map_while(|&(argument, clr)| {
                // Why only these: the types a program can name, through the language and the
                // published stubs.
                let ty = match clr {
                    "System.Boolean" => "boolean",
                    "System.Int32" => "UdonInt",
                    "System.Single" => "number",
                    "System.String" => "string",
                    "UnityEngine.Collider" => "Collider",
                    "UnityEngine.GameObject" => "GameObject",
                    "VRC.SDKBase.VRCPlayerApi" => "VRCPlayerApi",
                    "VRC.Udon.Common.SerializationResult" => "SerializationResult",
                    _ => return None,
                };
                Some(format!("{argument}: {ty}"))
            })
            .collect();
        if parameters.is_empty() {
            none
        } else {
            format!("`{name}({}): {result}` or {none}", parameters.join(", "))
        }
    }
    /// Every event the catalog lists.
    pub fn all() -> impl Iterator<Item = Self> {
        (0..events::EVENTS.len()).map(|index| Self(index as u16))
    }
    /// The heap symbols the host writes before running the event, with their .NET types.
    pub fn arguments(self) -> impl Iterator<Item = (String, &'static str)> {
        let label = self.label();
        events::EVENTS[usize::from(self.0)]
            .arguments
            .iter()
            .map(move |(name, ty)| {
                let mut symbol = label[1..].to_owned();
                symbol.push_str(&name[..1].to_uppercase());
                symbol.push_str(&name[1..]);
                (symbol, *ty)
            })
    }
    /// Whether a name is one the event contract fixes, so that a field cannot take it.
    pub fn reserves(name: &str) -> bool {
        (0..events::EVENTS.len()).any(|index| {
            let event = Self(index as u16);
            event.forwarded_to_udon()
                && (event.label() == name || event.arguments().any(|(symbol, _)| symbol == name))
        }) || name == "__returnValue"
    }
    /// Whether this sets the behaviour up: the engine raises it once, on its own, and never
    /// from inside a call the program makes.
    pub fn runs_once(self) -> bool {
        self == Self::START || self == Self::AWAKE
    }
    /// The event a behaviour method of this name answers.
    pub fn from_method(name: &str) -> Option<Self> {
        events::EVENTS
            .iter()
            .position(|spec| spec.method == name)
            .map(|index| Self(index as u16))
    }
}
#[derive(Clone, Debug)]
pub struct Stmt {
    pub id: StmtId,
    pub origin: Origin,
    pub kind: StmtKind,
}
#[derive(Clone, Debug)]
pub enum ForInit {
    Declarations(Vec<Declaration>),
    Expression(Expr),
}
#[derive(Clone, Debug)]
pub struct SwitchCase {
    pub test: Option<Expr>,
    pub body: Vec<Stmt>,
}
/// What a walk handing on array elements requires of its source.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WalkPresence {
    AdmitsUndefined,
    RequireNeverLacking,
}

impl WalkPresence {
    pub fn for_elements(admit_undefined: bool) -> Self {
        if admit_undefined {
            Self::AdmitsUndefined
        } else {
            Self::RequireNeverLacking
        }
    }
}

/// The checked reason a source loop can observe a missing element.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IterationObservation {
    Checked,
    ClosedLog,
}

/// How a host operation affects the position of a live Map iterator.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MapIteration {
    Unchanged,
    Sets,
    Removes,
    Unknown,
}

/// Keep the implicit read with the checked binding. Storage can lose the
/// distinction between a nullable element and one admitting undefined.
#[derive(Clone, Debug)]
pub struct ForOfBinding {
    binding: Binding,
    presence: WalkPresence,
    observation: Option<IterationObservation>,
}

impl ForOfBinding {
    pub fn new(binding: Binding) -> Self {
        Self::with_observation(binding, None)
    }

    /// Carry the checked implicit absence observation, distinct from an authored optional binding.
    pub fn with_observation(binding: Binding, observation: Option<IterationObservation>) -> Self {
        let presence = WalkPresence::for_elements(
            binding.declared.admits_undefined()
                && observation != Some(IterationObservation::ClosedLog),
        );
        Self {
            binding,
            presence,
            observation,
        }
    }

    pub fn observation(&self) -> Option<IterationObservation> {
        self.observation
    }

    /// Changing storage representation must not change the source read.
    pub fn storage_mut(&mut self) -> &mut Binding {
        &mut self.binding
    }

    pub fn into_binding(self) -> Binding {
        self.binding
    }

    pub fn presence(&self) -> WalkPresence {
        self.presence
    }
}

impl std::ops::Deref for ForOfBinding {
    type Target = Binding;

    fn deref(&self) -> &Binding {
        &self.binding
    }
}

#[derive(Clone, Debug)]
pub enum StmtKind {
    Block(Block),
    Declare(Vec<Declaration>),
    Eval(Expr),
    Empty,
    If {
        test: Expr,
        yes: Box<Stmt>,
        no: Option<Box<Stmt>>,
    },
    While {
        test: Expr,
        body: Box<Stmt>,
    },
    DoWhile {
        body: Box<Stmt>,
        test: Expr,
    },
    For {
        init: Option<ForInit>,
        test: Option<Expr>,
        update: Option<Expr>,
        body: Box<Stmt>,
    },
    ForOf {
        binding: ForOfBinding,
        iterable: Expr,
        body: Box<Stmt>,
    },
    Switch {
        discriminant: Expr,
        cases: Vec<SwitchCase>,
    },
    Break,
    Continue,
    Return(Option<Expr>),
    Try {
        body: Block,
        catch: Option<Block>,
        catch_binding: Option<CatchId>,
        finalizer: Option<Block>,
    },
    Throw(Expr),
}
impl Stmt {
    /// The expression executed by this exact evaluation statement, not an
    /// expression in a branch, loop, initializer, or return.
    pub fn direct_eval(&self) -> Option<&Expr> {
        match &self.kind {
            StmtKind::Eval(expr) => Some(expr),
            StmtKind::Block(_)
            | StmtKind::Declare(_)
            | StmtKind::Empty
            | StmtKind::If { .. }
            | StmtKind::While { .. }
            | StmtKind::DoWhile { .. }
            | StmtKind::For { .. }
            | StmtKind::ForOf { .. }
            | StmtKind::Switch { .. }
            | StmtKind::Break
            | StmtKind::Continue
            | StmtKind::Return(_)
            | StmtKind::Try { .. }
            | StmtKind::Throw(_) => None,
        }
    }
    /// The explicit declaration, test and step of a counted For header.
    /// Other For forms and nested statements provide no such written header.
    pub fn direct_counted_for_header(&self) -> Option<(&[Declaration], &Expr, &Expr)> {
        match &self.kind {
            StmtKind::For {
                init: Some(ForInit::Declarations(declarations)),
                test: Some(test),
                update: Some(update),
                ..
            } => Some((declarations, test, update)),
            StmtKind::For { .. }
            | StmtKind::Block(_)
            | StmtKind::Declare(_)
            | StmtKind::Eval(_)
            | StmtKind::Empty
            | StmtKind::If { .. }
            | StmtKind::While { .. }
            | StmtKind::DoWhile { .. }
            | StmtKind::ForOf { .. }
            | StmtKind::Switch { .. }
            | StmtKind::Break
            | StmtKind::Continue
            | StmtKind::Return(_)
            | StmtKind::Try { .. }
            | StmtKind::Throw(_) => None,
        }
    }
    /// The test that each round of this exact loop evaluates, not one inside its body.
    pub fn loop_test(&self) -> Option<&Expr> {
        match &self.kind {
            StmtKind::While { test, .. } | StmtKind::DoWhile { test, .. } => Some(test),
            StmtKind::For { test, .. } => test.as_ref(),
            StmtKind::Block(_)
            | StmtKind::Declare(_)
            | StmtKind::Eval(_)
            | StmtKind::Empty
            | StmtKind::If { .. }
            | StmtKind::ForOf { .. }
            | StmtKind::Switch { .. }
            | StmtKind::Break
            | StmtKind::Continue
            | StmtKind::Return(_)
            | StmtKind::Try { .. }
            | StmtKind::Throw(_) => None,
        }
    }
    /// Only the declarations executed by this exact statement; a nested block
    /// or loop header is not a declaration at this position.
    pub fn direct_declarations(&self) -> &[Declaration] {
        match &self.kind {
            StmtKind::Declare(declarations) => declarations,
            StmtKind::Block(_)
            | StmtKind::Eval(_)
            | StmtKind::Empty
            | StmtKind::If { .. }
            | StmtKind::While { .. }
            | StmtKind::DoWhile { .. }
            | StmtKind::For { .. }
            | StmtKind::ForOf { .. }
            | StmtKind::Switch { .. }
            | StmtKind::Break
            | StmtKind::Continue
            | StmtKind::Return(_)
            | StmtKind::Try { .. }
            | StmtKind::Throw(_) => &[],
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnaryOperator {
    UnaryPlus,
    UnaryNegation,
    LogicalNot,
    BitwiseNot,
    Typeof,
    Void,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinaryOperator {
    Addition,
    Subtraction,
    Multiplication,
    Division,
    Remainder,
    Exponential,
    LessThan,
    LessEqualThan,
    GreaterThan,
    GreaterEqualThan,
    Equality,
    Inequality,
    StrictEquality,
    StrictInequality,
    BitwiseAnd,
    BitwiseOR,
    BitwiseXor,
    ShiftLeft,
    ShiftRight,
    ShiftRightZeroFill,
}
impl BinaryOperator {
    pub fn is_strict_equality(self) -> bool {
        matches!(self, Self::StrictEquality | Self::StrictInequality)
    }
    /// `===`, `!==`, `==` or `!=`.
    pub fn is_equality(self) -> bool {
        self.is_strict_equality() || matches!(self, Self::Equality | Self::Inequality)
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LogicalOperator {
    And,
    Or,
    Coalesce,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AssignmentOperator {
    Assign,
    Addition,
    Subtraction,
    Multiplication,
    Division,
    Remainder,
    Exponential,
    BitwiseAnd,
    BitwiseOR,
    BitwiseXor,
    ShiftLeft,
    ShiftRight,
    ShiftRightZeroFill,
    LogicalAnd,
    LogicalOr,
    LogicalNullish,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UpdateOperator {
    Increment,
    Decrement,
}
#[derive(Clone, Debug)]
pub enum Literal {
    Number(f64),
    Boolean(bool),
    String(String),
    /// A string whose UTF-16 code units include a lone surrogate, which a `String` cannot hold.
    LoneSurrogateString(std::sync::Arc<[u16]>),
    Int32(i32),
    Int64(i64),
    UInt32(u32),
    Byte(u8),
    UInt64(u64),
    BigInt(literals::BigIntLiteral),
    Null,
    /// What a variable or a field of this kind starts from where the pass that declares it proves
    /// that no read comes before the first store. It is stored as `null` is.
    // Why not `Null`: the type of the place excludes it, and widening the type would lose what the
    // checker knows of every read.
    Unset(PayloadKind),
    Undefined,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BigIntRepresentation {
    DecimalString,
    NativeInt32,
}
impl BigIntRepresentation {
    pub const fn kind(self) -> ScalarKind {
        match self {
            Self::DecimalString => ScalarKind::BigInt,
            Self::NativeInt32 => ScalarKind::UdonInt,
        }
    }
}
/// `Number.isInteger`, `isNaN`, `isFinite` and `isSafeInteger`: none of them converts its argument,
/// so a value that is not a Number gives `false`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NumberPredicate {
    Integer,
    Nan,
    Finite,
    SafeInteger,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ByteArrayCall {
    Create,
    Get,
    Set,
    Length,
}

/// Who reads a Promise cell, which decides what a cell that is not there gives.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CellRead {
    /// The compiler holds the cell and reads it only once assigned.
    Held,
    /// The program awaits it: an absent cell is `await undefined`, which takes one job.
    Awaited,
    /// An async function returns it: returning `undefined` fulfills at once.
    Returned,
}

/// Who besides the body itself can remove an entry from under a live Map loop.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MapWalk {
    /// Nobody, so the position stays in the frame of the loop.
    Local,
    /// A callee of the body, which has to reach the position at run time.
    Callee,
    /// Whatever runs while the body awaits. Walks then stop nesting: one can be left while a later
    /// one is still open.
    Suspended,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SystemArrayCall {
    CopyNative,
    CopyNativeByte,
    CopyNativeInt32,
    CopyNativeByteInt32,
    Copy,
    CopyRange,
    CopyJs,
    CopyJsRange,
    ConstrainedCopy,
    Clear,
    Reverse,
    ReverseRange,
}
impl SystemArrayCall {
    pub fn arity(self) -> usize {
        match self {
            Self::Copy | Self::CopyJs | Self::Clear | Self::ReverseRange => 3,
            Self::CopyNativeByteInt32
            | Self::CopyNativeInt32
            | Self::CopyNativeByte
            | Self::CopyNative
            | Self::CopyRange
            | Self::CopyJsRange
            | Self::ConstrainedCopy => 5,
            Self::Reverse => 1,
        }
    }
    pub fn array_arguments(self) -> &'static [usize] {
        match self {
            Self::Copy | Self::CopyJs => &[0, 1],
            Self::CopyNativeByteInt32
            | Self::CopyNativeInt32
            | Self::CopyNativeByte
            | Self::CopyNative
            | Self::CopyRange
            | Self::CopyJsRange
            | Self::ConstrainedCopy => &[0, 2],
            Self::Clear | Self::Reverse | Self::ReverseRange => &[0],
        }
    }
    /// The operand whose elements the call replaces: the destination of a copy.
    pub fn written_argument(self) -> usize {
        match self {
            Self::Copy | Self::CopyJs => 1,
            Self::CopyNativeByteInt32
            | Self::CopyNativeInt32
            | Self::CopyNativeByte
            | Self::CopyNative
            | Self::CopyRange
            | Self::CopyJsRange
            | Self::ConstrainedCopy => 2,
            Self::Clear | Self::Reverse | Self::ReverseRange => 0,
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LogLevel {
    Log,
    Warning,
    Error,
}
/// Which logging surface a declaration belongs to, and so how its message reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LogFormat {
    /// `Debug.*` writes its value through Unity's own formatter.
    Unity,
    /// `console.*` writes the text Node prints for primitive values.
    Console,
}
/// An authenticated log-line call and the surface whose formatting it uses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LogMethod {
    pub level: LogLevel,
    pub format: LogFormat,
}
/// Physical carrier of an internal owner-bound allocation reference. The
/// layout/identity receipt, not this ordinary host type, authorizes its use.
pub fn owner_reference_wire_type() -> ValueType {
    ValueType::native(NativeKind::External(ExternalType(&BOXED_ARRAY)))
}

/// A proved local allocation family: either one exact layout or the same
/// ordinary class view that dispatches its selected concrete implementations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OwnerReferenceLayout {
    Shape(ShapeId),
    View(ViewId),
}
impl OwnerReferenceLayout {
    pub const fn local_type(self) -> ValueType {
        match self {
            Self::Shape(shape) => ValueType::object(shape),
            Self::View(view) => ValueType::view(view),
        }
    }
}

/// Actual producer receipt. A thrown cell carries its own physical settlement
/// type independently of the callback's eventual joined result.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RejectionEntry {
    Value(ValueType),
    Started(ValueType),
}

/// The actual checked entry of a synchronous thenable adoption. A view entry
/// names its ordinary checked method helper, never an independent dispatcher.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ThenableDispatch {
    Object { method: FunctionId, shape: ShapeId },
    View { view: ViewId, helper: FunctionId },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HostCall {
    /// An internal owner-bound reference transport, not an authored host method.
    /// The token is the actual object array, authenticated by its private owner
    /// lifetime stamp and its exact local layout.
    OwnerReference {
        layout: OwnerReferenceLayout,
        resolve: bool,
    },
    /// Import the owner's exact token into a transport-only class view.
    OwnerReferenceReceive {
        view: ViewId,
    },
    /// The owning Behaviour stored beside the lifetime stamp on publication.
    OwnerReferenceReadOwner {
        view: ViewId,
        kind: NativeKind,
    },
    /// Preserve the token's reference identity when forwarding a transport view.
    OwnerReferenceReadToken {
        view: ViewId,
    },
    /// `Promise.reject(reason)` outside the forms the backend lowers through jobs: a rejected
    /// settled cell.
    PromiseReject,
    /// `Promise.resolve(value)` of a value that is not a thenable: a fulfilled settled cell. The
    /// forms that await it or give it handlers are lowered through jobs instead. The type is what
    /// the cell has to hold, given where a reader of the cell names it: the value is converted to
    /// it, because the argument's own representation may be narrower.
    PromiseResolve(Option<ValueType>),
    /// The private cell of a synchronous, nonescaping Promise executor. With `may_pend`, the
    /// executor can complete without settling it, so a reader has to wait for it.
    PromiseExecutorCell {
        may_pend: bool,
    },
    /// Settle that cell on the first call only. A rejected argument can be a caught exception
    /// packet, in which case its original payload and tag are retained.
    PromiseExecutorSettle {
        rejected: bool,
        /// The cell may already have waiters, which the settlement queues.
        later: bool,
        /// The type the cell's readers read, where a `resolve` value is converted to it.
        held: Option<ValueType>,
    },
    /// A resolving call with a Promise or thenable: if the executor cell is unsettled, its outcome
    /// is the Promise the argument evaluates to, and later resolving calls are ignored.
    PromiseExecutorAdopt,
    /// Whether no resolving call has settled or locked the executor cell in the receiver yet.
    PromiseExecutorPending,
    /// The Promise of an executor that may have adopted: the adopting Promise, or its own cell.
    PromiseExecutorResult,
    /// The Promise that adopts the Promise cell in the receiver, which settles with the type.
    /// The lifting of Promise handlers replaces it with a started async function. For a resolving
    /// call the last argument is the executor cell: a call that finds it locked adopts nothing.
    PromiseAdopt(ValueType),
    /// The Promise that adopts the thenable object in the one argument, whose class method `then`
    /// receives the checked resolving functions. Replaced like `PromiseAdopt`.
    PromiseAdoptThenable {
        resolvers: usize,
        dispatch: ThenableDispatch,
        /// Checked resolver entrances only fulfill with undefined, in the existing opaque cell.
        /// The method may still reject or never settle.
        empty_fulfillment: bool,
    },
    /// The operand of an `await` that waits for a settled cell, which its receiver evaluates to.
    /// The type is the awaited value: the cell does not carry the element type of `Promise<T>`.
    PromiseCellValue(ValueType, CellRead),
    /// The reason of the rejected cell its receiver evaluates to, only as the operand of a
    /// `throw`, which raises it at once: a wait would run what follows one job late.
    PromiseCellReason,
    /// The actual rejected cell packet as a proved ordinary primitive domain. Generated only
    /// for a writable lexical reason; the resolved cell producer is verified before emission.
    PromiseCellReasonValue(ValueType),
    /// The current rejection packet itself, for proved writable lexical storage.
    PromiseCellReasonPacket(ValueType),
    /// A rejection packet containing an already started cell with this physical settlement.
    PromiseCellStartedReasonPacket(ValueType),
    /// Build or read the same immutable packet as a catch or Promise cell.
    ReasonPacketPack(ValueType),
    ReasonPacketValue(ValueType),
    ReasonPacketIsError,
    ReasonPacketIsPromise,
    ReasonPacketText,

    /// A call of a project async function whose Promise is stored, passed or returned rather than
    /// awaited where it is written: the receiver is the call, which runs to its first wait and
    /// evaluates to a Promise cell that settles when the function does.
    PromiseStart,
    /// `Promise.all` (`race` false) or `Promise.race` over the elements of an array literal, as the
    /// operand of an awaited expression statement. The arguments are the elements, each a direct
    /// call of a project async function that the backend starts in order.
    PromiseCombinator {
        race: bool,
        /// The awaited value is used: `await Promise.race([...])` yields the winner's value.
        results: bool,
        /// The combinator is over an array value instead: the only argument is that array of
        /// Promise cells, the call is the combinator's Promise cell, and this is what it settles
        /// with.
        held: Option<ValueType>,
    },
    /// After `SendCustomEvent` on another behaviour: when its completion is abrupt, consume the
    /// completion state and raise the exception packet it recorded, so the caller throws what the
    /// callee threw. The receiver is the behaviour handle.
    PropagateCompletion,
    /// The scalar a read of an `unknown` value is narrowed to by `typeof`: it checks the kind cell
    /// the boxing wrote and halts when it differs, so no flow proof is needed.
    OpaqueNarrow(ScalarKind),
    /// `OpaqueNarrow` to a function, whose object the box holds: the view of its signature. Both
    /// keep the absence of the value they read (`ValueType::narrowed_to`).
    OpaqueFunction(ViewId),
    Map(MapType, MapMember),
    MapToArray(MapType, MapProjection),
    /// The iterable of a Map or Set `for of`, and who besides the body can move its position.
    MapLoop(MapType, MapProjection, MapWalk),
    MapFirstKey(MapType),
    DebugLog(LogLevel),
    ConsoleLog(LogLevel),
    Math(MathIntrinsic),
    Mathf(MathfIntrinsic),
    MinInt64,
    /// A primitive of `UdonList`; the receiver is the list.
    List(ListOp),
    Convert(ConvertCall),
    BitConverter(ScalarKind),
    SystemString(StringOp),
    SystemByteArray(ByteArrayCall),
    SystemInt32Array(ByteArrayCall),
    SystemInt64Array(ByteArrayCall),
    SystemBooleanArray(ByteArrayCall),
    SystemSingleArray(ByteArrayCall),
    SystemNativeByteArray(ByteArrayCall),
    SystemArray(SystemArrayCall),
    Number,
    NumberPredicate(NumberPredicate),
    /// `String.fromCharCode(...codes)`: each code taken modulo 2^16 as one UTF-16 unit, joined in order.
    StringFromCharCode,
    /// `Date.now()`: the milliseconds since the Unix epoch, as a Number.
    DateNow,
    /// `UdonTypeConverters.numberToUdonLong` (false) and `numberToUdonULong` (true) on a number
    /// whose integer range is proved, so Node's finiteness error cannot occur.
    NumberToLong {
        unsigned: bool,
    },
    BigInt(BigIntRepresentation),
    /// `value as UdonInt` of a `bigint`: the assertion keeps the value, so it is admitted only
    /// where the value is proved to lie in Int32.
    BigIntAsUdonInt,
    UdonConvert(UdonConverter),
    Native(NativeMember),
    StringSlice,
    /// Emits nothing; the backend refuses the program unless the receiver array is proved dense.
    ArrayRequireDense,
    /// Emits nothing; the backend refuses the program unless the receiver array is proved to have
    /// no hole. Unlike `ArrayRequireDense` it admits an array that stores `undefined` elements.
    ArrayRequireHoleFree,
    /// The operation permutes unset slots as one group, after the defined elements.
    ArrayRequireUniformUnset,
    /// Emits nothing; the backend refuses the program unless the receiver array is proved never
    /// to be given an `undefined` element, for a walk that skips absent elements as holes.
    ArrayRequireNoStoredUndefined,
    /// The same for an array whose element type rules `undefined` out, so that only a store of this
    /// program can give it one.
    ArrayRequireNoUndefinedStoredHere,
    /// Read actual own-index occupancy at an ordinary array cursor, independent of its value.
    ArrayIndexOccupied,
    /// Emits nothing; the backend refuses the program unless the receiver array is proved never
    /// to lack an element, for a read whose type rules `undefined` out.
    ArrayRequireNeverLacking,
    /// The positions-only own-key listing requires an array without other own
    /// properties. A layout obligation, not an operation at run time.
    ArrayRequireIndexOnlyKeys,
    /// `text.split(separator)` with a string separator: the fresh array of the pieces.
    StringSplit,
    StringSearch(StringSearch),
    StringTransform(StringTransform),
    StringToString {
        optional_receiver: bool,
    },
    ArrayPush,
    /// Appends the hole that `map` leaves in its result for a source position that has no
    /// element: the receiver is the result and the argument is the source. It appends nothing,
    /// and compiles to nothing, when the source cannot have such a position.
    ArrayPushHole,
    /// `array.unshift(...items)`: inserts the items before the first element.
    ArrayUnshift,
    /// Checks, at compile time, that its one argument is a valid array length, and does nothing
    /// at run time.
    ArrayLengthCheck,
    ArraySlice,
    /// `Array.from(array)`: a copy that makes every hole a present `undefined` element.
    ArrayCopy,
    /// `array.concat(...)`. Bit `i` of `elements` is set when argument `i` is statically a
    /// primitive, which `concat` appends as one element instead of copying it. An argument past
    /// bit 63 is never marked, so an analysis treats it as a possible array.
    ArrayConcat {
        elements: u64,
    },
    ArrayPop,
    /// `array.shift()`: removes and returns the first element, moving the rest down.
    ArrayShift,
    /// Not `SystemArray.IndexOf(Array, object)`: it boxes the needle, and the scan needs only
    /// externs the compiler already emits and checks.
    ArrayIndexOf,
    /// `includes` of a primitive array: the same search, answering whether it found the needle, with
    /// `NaN` equal to `NaN` (SameValueZero) where `indexOf` never finds it.
    ArrayIncludes,
    /// `lastIndexOf` of a primitive array: the same search, from the end.
    ArrayLastIndexOf,
    /// `reverse()` of a regular array: the elements and their presence reversed in place, the
    /// receiver itself as the result.
    ArrayReverse,
    /// `array.copyWithin(target, start, end?)`: copies a range of the array onto another place in it.
    ArrayCopyWithin,
    /// `fill(value)` of a regular array: every logical position, holes included, set to the value;
    /// the receiver itself is the result.
    ArrayFill,
    /// `array.join(separator?)` over numbers, strings or booleans.
    ArrayJoin,
    /// Stores the text of one element in the native string array a number join fills, at a position
    /// its loop keeps below that array's length. Arguments are `[position, text]`.
    JoinStore,
    /// The join of that array, once filled. Arguments are `[separator]`.
    JoinStored,
    ArraySplice,
    /// `target.set(source.subarray(begin, end), offset)` or `target.set(source, offset)` of
    /// `Uint8Array`s. Arguments are `[source, begin, end, offset]`, each `undefined` when not
    /// written. A `subarray` is a view, so it exists only as this fused argument, never as a value.
    TypedArraySet,
    /// `source.subarray(begin, end)` as a value, lowered to a copy of the range. A view shares the
    /// source's bytes and a copy does not, so `typed_array_views` admits only the calls for which no
    /// write to the source or the view is possible; the arguments are `[begin, end]`.
    TypedArraySubarray,
}
/// The primitives of `UdonList`. An index outside `[0, length)`, a fraction or a non-number
/// raises `RangeError`; the backend emits that check and then the unchecked native access, because
/// native indexing needs an index it can prove in bounds and `size` against the capacity is not.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ListOp {
    Length,
    Get,
    Set,
    /// Appends one item and answers the new length. Growth doubles the capacity (at least 4) and
    /// publishes the new items before the new size.
    Push,
    /// Removes and answers the last item; `RangeError` when the list is empty.
    Pop,
    /// Sets the size to 0. The cells keep their items: a cell at or past the size is never read
    /// before a store or a growing `Resize` writes it.
    Clear,
    /// Sets the size to a smaller or equal one; `RangeError` for a larger or invalid one.
    Truncate,
    /// Sets the size; growing fills the new cells with the default of the element kind.
    Resize,
    /// Validates the capacity and changes nothing: the storage is not observable.
    Reserve,
    /// Inserts one item at a position in `[0, size]`, moving the later items up by one.
    Insert,
    /// Removes and answers the item at a position in `[0, size)`, moving the later items down.
    RemoveAt,
    /// Reverses the items below the size in place.
    Reverse,
    /// Orders the items below the size ascending in place and answers the receiver; `NaN` raises `TypeError`.
    Sort,
    /// The first position at or after the start whose item is strictly equal to the value, or -1.
    IndexOf,
    /// Whether an item at or after the start is the value (SameValueZero: `NaN` is found).
    Includes,
    /// Stores the value at every position from the start to the end, and answers the receiver.
    Fill,
    /// A fresh list of the items from the start up to the end; it keeps the receiver's default flag.
    Slice,
    /// A fresh list of the receiver's items followed by the other list's, which supplies the
    /// default flag only when the receiver has none.
    Concat,
    /// A fresh native array of exactly the items below the size. `toArray` is this call under a
    /// native-array-to-array conversion, which is how the array analyses already see such a copy.
    ToNative,
}
impl ListOp {
    /// The name of the `UdonList` member, for diagnostics.
    pub fn source_name(self) -> &'static str {
        match self {
            Self::Length => "length",
            Self::Get => "get",
            Self::Set => "set",
            Self::Push => "push",
            Self::Pop => "pop",
            Self::Clear => "clear",
            Self::Truncate => "truncate",
            Self::Resize => "resize",
            Self::Reserve => "reserve",
            Self::Insert => "insert",
            Self::RemoveAt => "removeAt",
            Self::Reverse => "reverse",
            Self::Sort => "sort",
            Self::IndexOf => "indexOf",
            Self::Includes => "includes",
            Self::Fill => "fill",
            Self::Slice => "slice",
            Self::Concat => "concat",
            Self::ToNative => "toNative",
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CallTarget {
    Project {
        function: FunctionId,
        kind: CallableKind,
        shape: Option<ShapeId>,
    },
    Host(HostCall),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NewTarget {
    TypedArray(TypedArrayKind),
    /// `new Uint16Array([a, b])` and `Uint16Array.of(a, b)`: a typed array holding exactly its
    /// arguments, each converted as an element store converts it.
    TypedArrayLiteral(TypedArrayKind),
    NativeArray(NativeArrayKind),
    /// The native string array, of the length the one argument says, that a number join fills with
    /// `HostCall::JoinStore` and joins.
    JoinTexts,
    /// A `UdonList` of the element kind: empty, or (one argument) of that many default-filled items.
    List(NativeArrayKind),
    /// `UdonList.of(...items)`: a list holding exactly its arguments, in order.
    ListOf(NativeArrayKind),
    /// `UdonList.fromNative(source)`: a list holding a copy of the native array. The flag says
    /// whether the call named the element default, which a later growth needs.
    ListFromNative(NativeArrayKind, bool),
    ArrayFromNative(NativeArrayKind),
    /// A fresh `(string | null)[]` from a native string array: a null element is an unset
    /// presence flag, which reads as `null`.
    ArrayFromNativeNulls,
    /// The native string array of a `(string | null)[]`, an unset presence flag as a null element.
    NativeArrayOfNulls,
    /// The fixed Udon array of the positions of an array that may have holes; a hole's position
    /// holds no meaningful element. `NativeArrayOfPresence` says which positions those are.
    NativeArrayOfElements(NativeArrayKind),
    /// `NativeArrayOfElements` with the element default at every position that holds no element,
    /// for a reader that cannot consult `NativeArrayOfPresence`: an UdonSharp caller reads the
    /// positions alone, and a hole's payload cell may still hold an element that was removed.
    NativeArrayOfPositions(NativeArrayKind),
    /// The fixed Boolean array that says which positions of an array hold an element.
    NativeArrayOfPresence,
    /// A fresh array with the elements and holes that the two arrays above describe.
    ArrayFromNativeElements(NativeArrayKind),
    /// The fixed `SystemObjectArray` of the positions of an array of host references: the
    /// array's own boxed backing, copied. The positions of a hole hold nothing meaningful.
    BoxedArrayOfElements,
    /// A fresh array of host references with the elements that the boxed array of
    /// `BoxedArrayOfElements` holds and the holes that `NativeArrayOfPresence` says.
    ArrayFromBoxedElements(ArrayElementKind),
    /// The `SystemObjectArray` that carries an array of arrays (any depth, scalar leaves): each
    /// element is the fixed Udon array of the positions of the inner array, the default of the
    /// element type at a position that holds none, and a `SystemObjectArray` again above the
    /// innermost level. The elements are copies, never the descriptors of the program's arrays.
    JaggedPositions,
    /// The `SystemObjectArray` of the same shape as `JaggedPositions` whose innermost elements are
    /// the fixed Boolean arrays that say which positions hold an element.
    JaggedPresence,
    /// A fresh array of arrays (its element kind is the argument) from the two `SystemObjectArray`s
    /// above; a missing presence array means every position holds an element.
    ArrayFromJagged(ArrayElementKind),
    Builtin(BuiltinKind, ErrorName),
    Map(MapType),
    Ready(ShapeId),
    Constructor {
        function: FunctionId,
        shape: Option<ShapeId>,
    },
    Native(NativeConstructor),
    Array(ArrayElementKind),
}
/// Why a property-existence cell is used. A checked-delete marker is not a
/// proof by itself: the paired payload clear has to survive on the same place.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PropertyPresenceEffect {
    Ordinary,
    CheckedRecordDelete,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FieldTarget {
    Builtin(BuiltinMember),
    MapSize(MapType),
    Behavior(FieldId),
    Object {
        shape: ShapeId,
        field: FieldId,
    },
    /// Own-property existence, independent of whether its value is undefined.
    ObjectPresence {
        shape: ShapeId,
        field: FieldId,
        effect: PropertyPresenceEffect,
    },
    Native(NativeMember),
    ArrayLength,
    StringLength,
}
#[derive(Clone, Debug)]
pub enum Place {
    Local(BindingId),
    Module(BindingId),
    Field {
        target: FieldTarget,
        receiver: Option<Box<Expr>>,
    },
    Index {
        array: Box<Expr>,
        index: Box<Expr>,
    },
}
impl Place {
    /// The receiver and key evaluated by an indexed store, without
    /// treating a field or local write as an element write.
    pub fn index_operands(&self) -> Option<(&Expr, &Expr)> {
        match self {
            Place::Index { array, index } => Some((array, index)),
            Place::Local(_) | Place::Module(_) | Place::Field { .. } => None,
        }
    }

    /// The exact implicit Behaviour slot, not an object/member receiver.
    pub fn implicit_behaviour_field(&self) -> Option<FieldId> {
        match self {
            Place::Field { target, receiver } => {
                if receiver.is_some() {
                    return None;
                }
                match target {
                    FieldTarget::Behavior(field) => Some(*field),
                    FieldTarget::Builtin(_)
                    | FieldTarget::MapSize(_)
                    | FieldTarget::Object { .. }
                    | FieldTarget::ObjectPresence { .. }
                    | FieldTarget::Native(_)
                    | FieldTarget::ArrayLength
                    | FieldTarget::StringLength => None,
                }
            }
            Place::Local(_) | Place::Module(_) | Place::Index { .. } => None,
        }
    }

    /// The exact local binding written by this place, without following a module or a field.
    pub fn direct_local(&self) -> Option<BindingId> {
        match self {
            Place::Local(binding) => Some(*binding),
            Place::Module(_) | Place::Field { .. } | Place::Index { .. } => None,
        }
    }
}
#[derive(Clone, Debug)]
pub enum ArrayItem {
    Element(Expr),
    Spread(Expr),
    /// One conditional element position carried by a checked ordered array or tuple projection.
    /// Evaluate `test` once; only when its truth equals `when` evaluate `value` and append it
    /// through the enclosing array's literal element conversions for `kind`, which must equal the
    /// enclosing array's element kind. Otherwise append no slot. An executed `undefined` is one
    /// present slot, never a hole.
    Guarded {
        test: Expr,
        when: bool,
        value: Expr,
        kind: ArrayElementKind,
    },
}
#[derive(Clone, Debug)]
pub struct Expr {
    pub id: ExprId,
    pub origin: Origin,
    pub kind: ExprKind,
}
impl Expr {
    /// The expression under the casts to and from a view, which keep the handle: the value and its
    /// presence are those of the result.
    pub fn under_view_casts(&self) -> &Expr {
        let mut expr = self;
        while let ExprKind::ViewUpcast { value, .. } | ExprKind::ViewDowncast { value, .. } =
            &expr.kind
        {
            expr = value;
        }
        expr
    }
    /// The exact local binding read by this node, without following any conversion or alias.
    pub fn direct_local(&self) -> Option<BindingId> {
        match &self.kind {
            ExprKind::Local(binding) => Some(*binding),
            ExprKind::Await(_)
            | ExprKind::PromiseThen { .. }
            | ExprKind::Caught(_)
            | ExprKind::CaughtIsError(_)
            | ExprKind::SetCaughtScalar { .. }
            | ExprKind::ViewUpcast { .. }
            | ExprKind::ViewDowncast { .. }
            | ExprKind::ViewIs { .. }
            | ExprKind::MixedNarrow { .. }
            | ExprKind::NumberText { .. }
            | ExprKind::Literal(_)
            | ExprKind::Module(_)
            | ExprKind::This
            | ExprKind::Unary { .. }
            | ExprKind::Binary { .. }
            | ExprKind::Logical { .. }
            | ExprKind::Conditional { .. }
            | ExprKind::Assign { .. }
            | ExprKind::Update { .. }
            | ExprKind::Call { .. }
            | ExprKind::New { .. }
            | ExprKind::Get { .. }
            | ExprKind::Index(_)
            | ExprKind::Record { .. }
            | ExprKind::Array { .. }
            | ExprKind::Template { .. } => None,
        }
    }
    /// The exact catch binding read by this node, without following any conversion or alias.
    pub fn direct_catch(&self) -> Option<CatchId> {
        match &self.kind {
            ExprKind::Caught(binding) => Some(*binding),
            ExprKind::Await(_)
            | ExprKind::PromiseThen { .. }
            | ExprKind::Local(_)
            | ExprKind::CaughtIsError(_)
            | ExprKind::SetCaughtScalar { .. }
            | ExprKind::ViewUpcast { .. }
            | ExprKind::ViewDowncast { .. }
            | ExprKind::ViewIs { .. }
            | ExprKind::MixedNarrow { .. }
            | ExprKind::NumberText { .. }
            | ExprKind::Literal(_)
            | ExprKind::Module(_)
            | ExprKind::This
            | ExprKind::Unary { .. }
            | ExprKind::Binary { .. }
            | ExprKind::Logical { .. }
            | ExprKind::Conditional { .. }
            | ExprKind::Assign { .. }
            | ExprKind::Update { .. }
            | ExprKind::Call { .. }
            | ExprKind::New { .. }
            | ExprKind::Get { .. }
            | ExprKind::Index(_)
            | ExprKind::Record { .. }
            | ExprKind::Array { .. }
            | ExprKind::Template { .. } => None,
        }
    }
    /// The exact construction target and its evaluated operands, without
    /// following a call, conversion, conditional or holder.
    pub fn direct_construction(&self) -> Option<(&NewTarget, &[Expr])> {
        match &self.kind {
            ExprKind::New { target, arguments } => Some((target, arguments)),
            ExprKind::Await(_)
            | ExprKind::PromiseThen { .. }
            | ExprKind::Caught(_)
            | ExprKind::CaughtIsError(_)
            | ExprKind::SetCaughtScalar { .. }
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
            | ExprKind::Assign { .. }
            | ExprKind::Update { .. }
            | ExprKind::Call { .. }
            | ExprKind::Get { .. }
            | ExprKind::Index(_)
            | ExprKind::Record { .. }
            | ExprKind::Array { .. }
            | ExprKind::Template { .. } => None,
        }
    }
    /// The element kind and ordered items of an exact array literal. Other
    /// expression forms may compute arrays but do not provide their literal items.
    pub fn direct_array_literal(&self) -> Option<(ArrayElementKind, &[ArrayItem])> {
        match &self.kind {
            ExprKind::Array { element, items } => Some((*element, items)),
            ExprKind::Await(_)
            | ExprKind::PromiseThen { .. }
            | ExprKind::Caught(_)
            | ExprKind::CaughtIsError(_)
            | ExprKind::SetCaughtScalar { .. }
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
            | ExprKind::Assign { .. }
            | ExprKind::Update { .. }
            | ExprKind::Call { .. }
            | ExprKind::New { .. }
            | ExprKind::Get { .. }
            | ExprKind::Index(_)
            | ExprKind::Record { .. }
            | ExprKind::Template { .. } => None,
        }
    }
    /// The array and the index of this exact element read.
    pub fn index_operands(&self) -> Option<(&Expr, &Expr)> {
        match &self.kind {
            ExprKind::Index(read) => Some((&read.array, &read.index)),
            ExprKind::Await(_)
            | ExprKind::PromiseThen { .. }
            | ExprKind::Caught(_)
            | ExprKind::CaughtIsError(_)
            | ExprKind::SetCaughtScalar { .. }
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
            | ExprKind::Assign { .. }
            | ExprKind::Update { .. }
            | ExprKind::Call { .. }
            | ExprKind::New { .. }
            | ExprKind::Get { .. }
            | ExprKind::Conditional { .. }
            | ExprKind::Record { .. }
            | ExprKind::Array { .. }
            | ExprKind::Template { .. } => None,
        }
    }

    /// The two result arms of this exact conditional, not its evaluated test.
    pub fn conditional_arms(&self) -> Option<(&Expr, &Expr)> {
        self.conditional_parts().map(|(_, yes, no)| (yes, no))
    }
    /// The evaluated test and two selected result arms of this exact conditional.
    pub fn conditional_parts(&self) -> Option<(&Expr, &Expr, &Expr)> {
        match &self.kind {
            ExprKind::Conditional { test, yes, no } => Some((test, yes, no)),
            ExprKind::Await(_)
            | ExprKind::PromiseThen { .. }
            | ExprKind::Caught(_)
            | ExprKind::CaughtIsError(_)
            | ExprKind::SetCaughtScalar { .. }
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
            | ExprKind::Assign { .. }
            | ExprKind::Update { .. }
            | ExprKind::Call { .. }
            | ExprKind::New { .. }
            | ExprKind::Get { .. }
            | ExprKind::Index(_)
            | ExprKind::Record { .. }
            | ExprKind::Array { .. }
            | ExprKind::Template { .. } => None,
        }
    }

    /// The field target and receiver of this exact read, without following
    /// a call, conversion, conditional, or derived location.
    pub fn direct_field_get(&self) -> Option<(FieldTarget, Option<&Expr>)> {
        match &self.kind {
            ExprKind::Get { target, receiver } => Some((*target, receiver.as_deref())),
            ExprKind::Await(_)
            | ExprKind::PromiseThen { .. }
            | ExprKind::Caught(_)
            | ExprKind::CaughtIsError(_)
            | ExprKind::SetCaughtScalar { .. }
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
            | ExprKind::Assign { .. }
            | ExprKind::Update { .. }
            | ExprKind::Call { .. }
            | ExprKind::New { .. }
            | ExprKind::Index(_)
            | ExprKind::Record { .. }
            | ExprKind::Array { .. }
            | ExprKind::Template { .. } => None,
        }
    }

    /// The literal directly represented by this node, without evaluation or conversion.
    pub fn direct_literal(&self) -> Option<&Literal> {
        match &self.kind {
            ExprKind::Literal(literal) => Some(literal),
            ExprKind::Await(_)
            | ExprKind::PromiseThen { .. }
            | ExprKind::Caught(_)
            | ExprKind::CaughtIsError(_)
            | ExprKind::SetCaughtScalar { .. }
            | ExprKind::ViewUpcast { .. }
            | ExprKind::ViewDowncast { .. }
            | ExprKind::ViewIs { .. }
            | ExprKind::MixedNarrow { .. }
            | ExprKind::NumberText { .. }
            | ExprKind::Local(_)
            | ExprKind::Module(_)
            | ExprKind::This
            | ExprKind::Unary { .. }
            | ExprKind::Binary { .. }
            | ExprKind::Logical { .. }
            | ExprKind::Conditional { .. }
            | ExprKind::Assign { .. }
            | ExprKind::Update { .. }
            | ExprKind::Call { .. }
            | ExprKind::New { .. }
            | ExprKind::Get { .. }
            | ExprKind::Index(_)
            | ExprKind::Record { .. }
            | ExprKind::Array { .. }
            | ExprKind::Template { .. } => None,
        }
    }

    /// The ordered operands of this exact binary operator, without unwrapping other expressions.
    pub fn binary_operands(&self, wanted: BinaryOperator) -> Option<(&Expr, &Expr)> {
        match &self.kind {
            ExprKind::Binary {
                operator,
                left,
                right,
            } => (*operator == wanted).then_some((left.as_ref(), right.as_ref())),
            ExprKind::Await(_)
            | ExprKind::PromiseThen { .. }
            | ExprKind::Caught(_)
            | ExprKind::CaughtIsError(_)
            | ExprKind::SetCaughtScalar { .. }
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
            | ExprKind::Logical { .. }
            | ExprKind::Conditional { .. }
            | ExprKind::Assign { .. }
            | ExprKind::Update { .. }
            | ExprKind::Call { .. }
            | ExprKind::New { .. }
            | ExprKind::Get { .. }
            | ExprKind::Index(_)
            | ExprKind::Record { .. }
            | ExprKind::Array { .. }
            | ExprKind::Template { .. } => None,
        }
    }
    /// The ordered operands of this exact logical operator, without unwrapping other expressions.
    pub fn logical_operands(&self, wanted: LogicalOperator) -> Option<(&Expr, &Expr)> {
        match &self.kind {
            ExprKind::Logical {
                operator,
                left,
                right,
            } => (*operator == wanted).then_some((left.as_ref(), right.as_ref())),
            ExprKind::Await(_)
            | ExprKind::PromiseThen { .. }
            | ExprKind::Caught(_)
            | ExprKind::CaughtIsError(_)
            | ExprKind::SetCaughtScalar { .. }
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
            | ExprKind::Conditional { .. }
            | ExprKind::Assign { .. }
            | ExprKind::Update { .. }
            | ExprKind::Call { .. }
            | ExprKind::New { .. }
            | ExprKind::Get { .. }
            | ExprKind::Index(_)
            | ExprKind::Record { .. }
            | ExprKind::Array { .. }
            | ExprKind::Template { .. } => None,
        }
    }
    /// The operator and the right operand of an assignment.
    pub fn assignment(&self) -> Option<(AssignmentOperator, &Expr)> {
        match &self.kind {
            ExprKind::Assign {
                operator, value, ..
            } => Some((*operator, value)),
            _ => None,
        }
    }
    /// The value a plain `=` stores, which is then all that its target receives.
    pub fn stored_value(&self) -> Option<&Expr> {
        self.assignment()
            .filter(|&(operator, _)| operator == AssignmentOperator::Assign)
            .map(|(_, value)| value)
    }
    /// The place this assignment or update may write, independently of its
    /// evaluated operands or any indirect effects.
    pub fn written_place(&self) -> Option<&Place> {
        match &self.kind {
            ExprKind::Assign { target, .. } | ExprKind::Update { target, .. } => Some(target),
            _ => None,
        }
    }

    /// The read that a narrowing is taken of, where this unboxes it as the narrowed kind: the box
    /// holds that kind only while no write reached it since the test. A caught value is bound once
    /// by its clause and keeps its own stored kind.
    pub fn narrowed_value(&self) -> Option<&Expr> {
        self.narrowed_projection().map(|(value, _)| value)
    }

    /// The exact projected kind of the same authenticated narrowing read.
    /// A generated OpaqueNarrow may not have a separate source operand receipt.
    pub fn narrowed_projection(&self) -> Option<(&Expr, ValueType)> {
        let (value, to, exclude_caught) = match &self.kind {
            ExprKind::MixedNarrow { value, to } => (value, *to, false),
            ExprKind::Call {
                target: CallTarget::Host(HostCall::OpaqueNarrow(wanted)),
                receiver: Some(value),
                ..
            } => (value, ValueType::plain(*wanted), true),
            ExprKind::Call {
                target: CallTarget::Host(HostCall::OpaqueFunction(view)),
                receiver: Some(value),
                ..
            } => (value, ValueType::view(*view), true),
            _ => return None,
        };
        (!exclude_caught || !matches!(value.kind, ExprKind::Caught(_))).then_some((value, to))
    }

    /// The Number read before the implicit text conversion at an enclosing plain addition.
    /// Explicit `String(value)`, templates and a method receiver are not that conversion.
    pub fn implicit_addition_number(&self) -> Option<&Expr> {
        match &self.kind {
            ExprKind::NumberText {
                value,
                present: false,
                usage: NumberTextUsage::AdditionOperand,
            } => Some(value),
            _ => None,
        }
    }
}

/// Where the checked Number conversion is used. A plain addition can choose the
/// numeric path after reading both operands; every other use always converts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NumberTextUsage {
    Value,
    AdditionOperand,
}

/// The plain scalars supported by a synchronous lexical catch write.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CaughtScalarKind {
    String,
    Boolean,
    Number,
}
impl CaughtScalarKind {
    pub fn from_value_type(value: ValueType) -> Option<Self> {
        [Self::String, Self::Boolean, Self::Number]
            .into_iter()
            .find(|kind| value == kind.value_type())
    }

    pub fn scalar(self) -> ScalarKind {
        match self {
            Self::String => ScalarKind::String,
            Self::Boolean => ScalarKind::Boolean,
            Self::Number => ScalarKind::Number,
        }
    }

    pub fn value_type(self) -> ValueType {
        ValueType::plain(self.scalar())
    }
}

#[derive(Clone, Debug)]
pub enum ExprKind {
    Await(Box<Expr>),
    PromiseThen {
        promise: Box<Expr>,
        fulfilled: Option<Box<PromiseHandler>>,
        rejected: Option<Box<PromiseHandler>>,
    },
    Caught(CatchId),
    CaughtIsError(CatchId),
    /// Replace a synchronous catch packet after evaluating a checked plain scalar.
    /// The expression yields the evaluated value, not a later read of the catch.
    SetCaughtScalar {
        binding: CatchId,
        kind: CaughtScalarKind,
        value: Box<Expr>,
    },
    ViewUpcast {
        value: Box<Expr>,
        view: ViewId,
        /// The value is read as a view that holds only some of the shapes of the view it is
        /// stored as (a union-view local TypeScript narrowed to one member). Why it is not an
        /// ordinary upcast: the flow analysis must prove that every shape the value may hold is
        /// one of `view`'s, since the helpers of `view` dispatch over those shapes only.
        narrowing: bool,
    },
    ViewDowncast {
        value: Box<Expr>,
        shape: ShapeId,
    },
    /// Whether the value's header is one of `headers`. A header and not a layout, because a layout
    /// may hold objects of several headers and the proofs that follow this test (`refine`) are
    /// about the header an object has. The operand is evaluated once; an empty membership set
    /// answers false without reading a header.
    ViewIs {
        value: Box<Expr>,
        headers: Vec<HeaderId>,
        /// Whether this stands for the read of a member, as the tag of a union is, which throws
        /// where the value is absent. An `instanceof` answers false there.
        member: bool,
    },
    /// A read of a value of a union of primitive kinds that the checker narrowed to `to`, a
    /// scalar or a smaller union: the value held as that type.
    MixedNarrow {
        value: Box<Expr>,
        to: ValueType,
    },
    /// The text of a Number operand, `String(value)`, as the compiler-owned printer
    /// `Program::number_text` writes it. Why a node and not a call of that function: the
    /// analyses read the operand and the String result, as they read a conversion of any other
    /// kind, and only the backend decides whether the printer is called (it is not when a proof
    /// names the text). The printer's parameter takes the operand's range as it would from a call.
    NumberText {
        value: Box<Expr>,
        /// The operand is a receiver (`toString()`): an absent one throws in Node, so the
        /// emitter refuses a nullable operand instead of spelling "undefined".
        present: bool,
        usage: NumberTextUsage,
    },
    Literal(Literal),
    Local(BindingId),
    Module(BindingId),
    This,
    Unary {
        operator: UnaryOperator,
        argument: Box<Expr>,
    },
    Binary {
        operator: BinaryOperator,
        left: Box<Expr>,
        right: Box<Expr>,
    },
    Logical {
        operator: LogicalOperator,
        left: Box<Expr>,
        right: Box<Expr>,
    },
    Conditional {
        test: Box<Expr>,
        yes: Box<Expr>,
        no: Box<Expr>,
    },
    Assign {
        operator: AssignmentOperator,
        target: Place,
        value: Box<Expr>,
    },
    Update {
        operator: UpdateOperator,
        target: Place,
        prefix: bool,
    },
    Call {
        target: CallTarget,
        receiver: Option<Box<Expr>>,
        arguments: Vec<Expr>,
    },
    New {
        target: NewTarget,
        arguments: Vec<Expr>,
    },
    Get {
        target: FieldTarget,
        receiver: Option<Box<Expr>>,
    },
    Index(IndexRead),
    Record {
        shape: ShapeId,
        fields: Vec<RecordItem>,
    },
    Array {
        element: ArrayElementKind,
        items: Vec<ArrayItem>,
    },
    Template {
        quasis: Vec<literals::StringLiteral>,
        expressions: Vec<Expr>,
    },
}

#[derive(Clone, Debug)]
pub struct PromiseHandler {
    pub parameters: Vec<Binding>,
    // Captures name bindings, not snapshots: writes remain visible to other closures.
    pub captures: Vec<BindingId>,
    /// The captures whose value when the handler is made is the one it observes, although the
    /// binding is assigned: it holds a cell, or one iteration's copy.
    pub snapshots: Vec<BindingId>,
    pub captures_caught: Vec<CatchId>,
    pub captures_this: bool,
    /// Actual source registration proved the program has no candidate thenable objects.
    /// This alone is not a proof about an arbitrary returned value.
    pub thenable_free_source: bool,
    /// For an async arrow, what one call resolves with. The lifting pass makes it a function.
    pub return_kind: ReturnKind,
    /// The locals an async arrow's body declares; `None` for a plain handler. No handler is
    /// still `Some` after `lift_promise_handlers`.
    pub asynchronous: Option<Vec<Binding>>,
    pub body: PromiseHandlerBody,
}
#[derive(Clone, Debug)]
pub enum PromiseHandlerBody {
    Expression(Box<Expr>),
    Block(Block),
}

#[derive(Clone, Debug)]
pub enum RecordItem {
    Field(FieldId, Expr),
    /// Presence of the preceding field, separate from its value.
    Presence(FieldId, Expr),
    Spread {
        value: Expr,
        shape: ShapeId,
        fields: Vec<(FieldId, FieldId)>,
    },
}
impl RecordItem {
    pub fn value(&self) -> &Expr {
        match self {
            Self::Field(_, value) | Self::Presence(_, value) | Self::Spread { value, .. } => value,
        }
    }
    pub fn value_mut(&mut self) -> &mut Expr {
        match self {
            Self::Field(_, value) | Self::Presence(_, value) | Self::Spread { value, .. } => value,
        }
    }
}

impl AssignmentOperator {
    pub fn to_binary_operator(self) -> Option<BinaryOperator> {
        Some(match self {
            Self::Addition => BinaryOperator::Addition,
            Self::Subtraction => BinaryOperator::Subtraction,
            Self::Multiplication => BinaryOperator::Multiplication,
            Self::Division => BinaryOperator::Division,
            Self::Remainder => BinaryOperator::Remainder,
            Self::Exponential => BinaryOperator::Exponential,
            Self::BitwiseAnd => BinaryOperator::BitwiseAnd,
            Self::BitwiseOR => BinaryOperator::BitwiseOR,
            Self::BitwiseXor => BinaryOperator::BitwiseXor,
            Self::ShiftLeft => BinaryOperator::ShiftLeft,
            Self::ShiftRight => BinaryOperator::ShiftRight,
            Self::ShiftRightZeroFill => BinaryOperator::ShiftRightZeroFill,
            _ => return None,
        })
    }
    pub fn to_logical_operator(self) -> Option<LogicalOperator> {
        match self {
            Self::LogicalAnd => Some(LogicalOperator::And),
            Self::LogicalOr => Some(LogicalOperator::Or),
            Self::LogicalNullish => Some(LogicalOperator::Coalesce),
            _ => None,
        }
    }
}

#[derive(Clone, Debug, Serialize, PartialEq, Eq)]
#[serde(rename_all = "camelCase")]
pub struct EntrySelection {
    pub class_name: String,
    pub method_name: String,
    pub entry_point: String,
    pub observe_return: bool,
    pub optimize: bool,
}

// Udon heap and extern names of the value kinds.
impl ScalarKind {
    pub fn udon_type(self) -> &'static str {
        match self {
            Self::Boolean => "SystemBoolean",
            Self::Number => "SystemDouble",
            Self::Single => "SystemSingle",
            Self::UdonInt => "SystemInt32",
            Self::UdonByte => "SystemByte",
            Self::UdonLong => "SystemInt64",
            Self::UdonUInt => "SystemUInt32",
            Self::UdonULong => "SystemUInt64",
            Self::String | Self::BigInt => "SystemString",
        }
    }

    pub fn default_initializer(self) -> String {
        match self {
            Self::Boolean => "false".into(),
            Self::UdonByte
            | Self::UdonInt
            | Self::UdonUInt
            | Self::UdonULong
            | Self::UdonLong
            | Self::BigInt => "0".into(),
            Self::Number => format!("{:016x}", 0f64.to_bits()),
            Self::Single => format!("{:08x}", 0f32.to_bits()),
            Self::String => String::new(),
        }
    }
}
impl NativeKind {
    pub fn udon_type(self) -> &'static str {
        match self {
            Self::Vector3 => "UnityEngineVector3",
            Self::Vector2 => "UnityEngineVector2",
            Self::List => "VRCSDK3DataDataList",
            Self::Dictionary => "VRCSDK3DataDataDictionary",
            Self::Token => "VRCSDK3DataDataToken",
            Self::External(ExternalType(class)) => class.udon,
        }
    }
}

impl ArrayElementKind {
    /// Reference elements are boxed in SystemObjectArray, even though each
    /// object or array descriptor uses a SystemObjectArray heap slot.
    pub fn udon_type(self) -> &'static str {
        match self {
            Self::Scalar(kind) | Self::NullHoles(kind) => kind.udon_type(),
            Self::Int32Number => "SystemInt32",
            Self::Int64BigInt => "SystemInt64",
            // A null element of a nullable array is a null object, which only a reference
            // array can hold: a text array already is one, the others are boxed.
            Self::SparseNullableScalar(ScalarKind::String | ScalarKind::BigInt)
            | Self::NullableScalar(ScalarKind::String | ScalarKind::BigInt) => "SystemString",
            Self::NullOnly
            | Self::SparseNullableScalar(_)
            | Self::NullableScalar(_)
            | Self::Mixed(_)
            | Self::NullableMixed(_)
            | Self::Object(_)
            | Self::View(_)
            | Self::NullableObject(_)
            | Self::UndefinedObject(_)
            | Self::NullableUndefinedObject(_)
            | Self::NullableView(_)
            | Self::External(_)
            | Self::NullableExternal(_)
            | Self::Vector(_)
            | Self::TypedArray(_)
            | Self::List(_)
            | Self::NullableList(_)
            | Self::UndefinedList(_)
            | Self::NullableUndefinedList(_)
            | Self::Promise
            | Self::Array(_) => "SystemObject",
        }
    }
}

impl ReadyField {
    /// The field under another identity.
    pub fn renamed(&self, to: FieldId) -> Self {
        let mut field = self.clone();
        match &mut field {
            Self::Scalar(field) => field.identity = to,
            Self::Object(field) => field.identity = to,
            Self::ConstructedValue { identity, .. } => *identity = to,
        }
        field
    }
    pub fn identity(&self) -> FieldId {
        match self {
            Self::Scalar(field) => field.identity,
            Self::Object(field) => field.identity,
            Self::ConstructedValue { identity, .. } => *identity,
        }
    }
    pub fn writable_value(&self) -> Result<(ValueType, bool)> {
        match self {
            Self::Scalar(field) => Ok((field.ty, field.mutable)),
            Self::ConstructedValue { ty, mutable, .. } => Ok((*ty, *mutable)),
            Self::Object(_) => bail!("object references cannot be reassigned"),
        }
    }
}
