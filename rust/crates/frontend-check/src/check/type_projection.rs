//! Exact printable TypeScript types for generated local-capture parameters.
//! A lowering carrier may deliberately forget literal or structural distinctions. It is
//! not an annotation authority on its own; these receipts come from actual checked types.
pub use super::lexical_type_homes::{RetainedScalarAlias, ScalarDependencyKind};
use super::*;

/// An opaque annotation does not rule out writes through another name.
/// Only a primitive initializer of an immutable local is safe to keep directly.
pub fn unknown_local_storage(
    declaration: P<Node>,
    assigned: &HashSet<P<Node>>,
    initializer: Option<ValueType>,
) -> ValueType {
    initializer
        .filter(|value| {
            value.is_primitive()
                && super::lexical_type_homes::source_immutable_local(declaration, assigned)
        })
        .unwrap_or(ValueType::UNKNOWN)
}

/// The actual checked parameter binding, independent of the incoming call
/// domain: a default can eliminate undefined before the body reads it.
pub fn parameter_projections(
    checker: &mut Checker,
    source: &str,
    declaration: P<Node>,
    arrays: super::arrays::Targets,
) -> HashMap<crate::site::Site<crate::site::Ident>, PrintableType> {
    parameter_projections_with(checker, source, declaration, |checker, _, ty| {
        PrintableType::checked_with_arrays(checker, ty, arrays)
    })
}

/// Registered layout and actual incoming signature for a parameter whose
/// checked source may name a nominal root.
pub struct ParameterLayout<'a> {
    pub arrays: super::arrays::Targets,
    pub records: &'a super::records::Records,
    pub shapes: &'a [(P<Node>, P<Type>, crate::hir::ShapeId)],
    pub source_nodes: &'a HashSet<P<Node>>,
    pub parameters: &'a [ParameterSignature],
}

pub fn parameter_projections_with_layout(
    checker: &mut Checker,
    source: &str,
    declaration: P<Node>,
    layout: ParameterLayout<'_>,
) -> HashMap<crate::site::Site<crate::site::Ident>, PrintableType> {
    parameter_projections_with(checker, source, declaration, |checker, index, ty| {
        let ordinary = PrintableType::checked_with_arrays(checker, ty, layout.arrays);
        let Some(carrier) = layout.parameters.get(index).map(|parameter| parameter.ty) else {
            return ordinary;
        };
        if ordinary
            .as_ref()
            .is_some_and(|projection| projection.compatible_with(carrier))
        {
            return ordinary;
        }
        PrintableType::checked_root_class(checker, source, ty, carrier, layout.shapes)
            .or_else(|| {
                PrintableType::checked_root_interface(
                    checker,
                    source,
                    ty,
                    layout.records,
                    carrier,
                    |node| layout.source_nodes.contains(&node),
                )
            })
            .or(ordinary)
    })
}

/// Use the same checked binding census even when the caller has a registered
/// physical signature and can authenticate an exact source nominal home.
fn parameter_projections_with(
    checker: &mut Checker,
    source: &str,
    declaration: P<Node>,
    mut project: impl FnMut(&mut Checker, usize, P<Type>) -> Option<PrintableType>,
) -> HashMap<crate::site::Site<crate::site::Ident>, PrintableType> {
    declaration
        .parameters()
        .iter()
        .enumerate()
        .filter_map(|(index, parameter)| {
            let name = parameter
                .name()
                .filter(|name| name.kind() == Kind::Identifier)?;
            let site = crate::site::Site::of_tsrs_ident(source, name)?;
            let symbol = super::registration::SymbolAt::symbol_at(checker, name)?;
            let ty = super::element_types::symbol_type(checker, symbol);
            Some((site, project(checker, index, ty)?))
        })
        .collect()
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum PrintableType {
    Number,
    String,
    Boolean,
    BigInt,
    Null,
    Undefined,
    Unknown,
    NumberLiteral(u64),
    StringLiteral(String),
    BooleanLiteral(bool),
    Union(Vec<PrintableType>),
    Record(Vec<PrintableField>),
    Array {
        readonly: bool,
        element: Box<PrintableType>,
    },
    /// The declared required positions of a homogeneous fixed tuple. Its
    /// source width is independent of the erased array element carrier.
    FixedTuple {
        readonly: bool,
        width: u32,
        element: Box<PrintableType>,
    },
    RegisteredRecord(RegisteredRecord),
    RegisteredCallableRecord(RegisteredCallableRecord),
    /// A callable record field whose checked function value is the ordinary
    /// function-tag carrier (`number`), not a structural function spelling.
    TaggedFunction(Box<PrintableFunction>),
    /// The declared function is held by a generated class. Only the actual
    /// closure producer can publish its printable type.
    ClosureField(crate::hir::ViewId, SourceSpan),
    RootInterface(RootInterface),
    RootClass(RootClass),
    RootScalar(RootScalar),
    RootEnum(RootEnum),
    DirectEntry(DirectEntry),
    /// An authenticated default-library collection or constructor instance.
    Reference {
        name: String,
        args: Vec<PrintableType>,
    },
}

/// A direct immutable reader's exact checked full or assignment-reduced domain. The source
/// declaration and initializer are the authority for entry availability; the
/// declared domain is retained only for the directed transport relation.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct DirectEntry {
    source: InitializerSource,
    declared: Box<PrintableType>,
    domain: DirectEntryDomain,
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
enum DirectEntryDomain {
    Declared,
    Reduced(Box<PrintableType>),
}

/// The authored immutable declaration and its entire source annotation proof.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct InitializerSource {
    pub declaration: crate::site::InstancePosition,
    pub annotation: (u32, u32),
    pub initializer: (u32, u32),
    pub aliases: Option<Vec<RetainedScalarAlias>>,
}

impl DirectEntry {
    pub fn declaration(&self) -> crate::site::InstancePosition {
        self.source.declaration
    }
    pub fn annotation(&self) -> SourceSpan {
        SourceSpan {
            start: self.source.annotation.0,
            end: self.source.annotation.1,
        }
    }
    pub fn initializer(&self) -> SourceSpan {
        SourceSpan {
            start: self.source.initializer.0,
            end: self.source.initializer.1,
        }
    }
    pub fn entry(&self) -> &PrintableType {
        match &self.domain {
            DirectEntryDomain::Declared => &self.declared,
            DirectEntryDomain::Reduced(actual) => actual,
        }
    }
    pub fn is_reduced(&self) -> bool {
        matches!(self.domain, DirectEntryDomain::Reduced(_))
    }
    pub fn declared(&self) -> &PrintableType {
        &self.declared
    }

    /// Exact authored alias dependencies when the annotation is an
    /// authenticated scalar source dependency graph.
    pub fn aliases(&self) -> Option<&[RetainedScalarAlias]> {
        self.source.aliases.as_deref()
    }

    /// Both receipts refer to the very same immutable initializer and observed guard entry.
    pub fn accepts_guard_entry(&self, guard: &NarrowedCapture) -> bool {
        self.source.declaration == guard.declaration
            && self.annotation() == guard.annotation
            && self.declared() == &guard.declared
            && self.entry() == &guard.entry
            && self.aliases() == Some(&guard.aliases)
            && if self.is_reduced() {
                Some(self.initializer()) == guard.initializer
            } else {
                guard.initializer.is_none()
            }
    }
}

/// The lexical identity of a source-owned root type, independent of the lowered carrier.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct RootTypeHome {
    name: String,
    start: u32,
    end: u32,
}

impl RootTypeHome {
    pub fn name(&self) -> &str {
        &self.name
    }
    pub fn binding_span(&self) -> (u32, u32) {
        (self.start, self.end)
    }

    pub(super) fn authored(source: &str, name: P<Node>) -> Option<Self> {
        use crate::files::GlobalPosition as _;
        Some(Self {
            name: name.text().to_string(),
            start: crate::site::checker_offset(tsrs_scanner::skip_trivia(
                source,
                name.global_pos()?,
            )),
            end: crate::site::checker_offset(name.global_end()?),
        })
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct RootClass {
    home: RootTypeHome,
    shape: crate::hir::ShapeId,
}

/// A generated parameter has no declaration in a retained method. Keep its
/// checked source owner separate from the runtime storage carrier.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReceiverCapture {
    declaration: InstancePosition,
    storage: ValueType,
    root: Option<RootClass>,
}

impl ReceiverCapture {
    pub fn checked(
        checker: &mut Checker,
        source: &str,
        class: P<Node>,
        declaration: InstancePosition,
        storage: ValueType,
    ) -> Self {
        let root = (|| {
            let name = class.name()?;
            let symbol = super::registration::SymbolAt::symbol_at(checker, name)?;
            let ty = checker.get_declared_type_of_symbol_exported(symbol);
            super::lexical_type_homes::source_root_class(checker, ty, |decl| decl == class)?;
            let home = RootTypeHome::authored(source, name)?;
            Some(RootClass {
                shape: crate::hir::ShapeId(home.start),
                home,
            })
        })();
        Self {
            declaration,
            storage,
            root,
        }
    }

    pub fn retained(&self, capture: &ClosureCapture) -> Option<(ClosureOwner, PrintableType)> {
        if capture.declaration != self.declaration
            || capture.ty != self.storage
            || capture.cell
            || capture.deferred
            || capture.body_guarded
        {
            return None;
        }
        let root = self.root.as_ref()?;
        let owner = ClosureOwner {
            shape: root.shape,
            carrier: ValueType::object(root.shape),
            source: None,
        };
        Some((owner, PrintableType::RootClass(root.clone())))
    }
}

impl RootClass {
    pub fn home(&self) -> &RootTypeHome {
        &self.home
    }

    pub fn shape(&self) -> crate::hir::ShapeId {
        self.shape
    }
}

/// An actual checked source type reference to one registered branded scalar.
/// Its physical kind and retained root binding are independent authorities.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct RootScalar {
    home: RootTypeHome,
    kind: crate::hir::ScalarKind,
    imported: bool,
}

impl RootScalar {
    pub fn home(&self) -> &RootTypeHome {
        &self.home
    }

    pub fn imported(&self) -> bool {
        self.imported
    }
}

/// An actual checked source enum member type with its root declaration and
/// member identifier. The physical scalar kind and both source homes are
/// independent authorities.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct RootEnum {
    home: RootTypeHome,
    member: RootTypeHome,
    kind: crate::hir::ScalarKind,
}

impl RootEnum {
    pub fn home(&self) -> &RootTypeHome {
        &self.home
    }

    pub fn member(&self) -> &RootTypeHome {
        &self.member
    }

    pub fn kind(&self) -> crate::hir::ScalarKind {
        self.kind
    }
}

/// A single actual class instance type plus explicit absence, not a structurally
/// compatible object, alias to an ambient type, generic class or inferred view.
pub(super) struct RootClassCompletion {
    declaration: P<Node>,
    ty: P<Type>,
    null: bool,
    undefined: bool,
}

impl RootClassCompletion {
    /// One source-owned nominal class with optional `null`/`undefined` absence.
    pub(super) fn checked_any(
        checker: &mut Checker,
        ty: P<Type>,
        mut contains: impl FnMut(P<Node>) -> bool,
    ) -> Option<Self> {
        let mut nominal = None;
        let mut null = false;
        let mut undefined = false;
        if ty.flags() == TypeFlags::Union {
            for &member in ty.types() {
                if member == checker.get_null_type() {
                    null = true;
                } else if member == checker.get_undefined_type() {
                    undefined = true;
                } else if nominal.replace(member).is_some() {
                    return None;
                }
            }
        } else {
            nominal = Some(ty);
        }
        let ty = nominal?;
        let declaration = super::lexical_type_homes::source_root_class(checker, ty, &mut contains)?;
        Some(Self {
            declaration,
            ty,
            null,
            undefined,
        })
    }

    pub(super) fn checked(
        checker: &mut Checker,
        ty: P<Type>,
        contains: impl FnMut(P<Node>) -> bool,
    ) -> Option<Self> {
        Self::checked_any(checker, ty, contains).filter(|class| class.null || class.undefined)
    }
}

/// The shared generator completion carrier owner. Both the pre-registration
/// wider-write pass and the registration of the completion projection classify
/// the checked return type through this decision.
#[derive(Clone, Debug)]
pub enum GeneratorCompletion {
    /// An exact plain structural record, present or with only null/undefined
    /// absence, including array-valued and callable (tagged function) fields.
    StructuralRecord(PrintableType),
    /// Existing source projection carriers outside the wider-write completion
    /// channel (for example a nullable array); registration keeps them.
    ExistingProjection(PrintableType),
    /// A present source-owned root nominal class.
    PresentRootClass,
    /// A nullable source-owned root nominal class, admitted only as a directly
    /// tested condition.
    NullableRootClassCondition,
}

impl GeneratorCompletion {
    pub fn checked(
        checker: &mut Checker,
        ty: P<Type>,
        arrays: super::arrays::Targets,
        contains: impl FnMut(P<Node>) -> bool,
    ) -> Option<Self> {
        if let Some(projection) = PrintableType::checked_with_arrays(checker, ty, arrays) {
            if projection.structural_record_completion() {
                return Some(Self::StructuralRecord(projection));
            }
            return Some(Self::ExistingProjection(projection));
        }
        let class = RootClassCompletion::checked_any(checker, ty, contains)?;
        Some(if class.null || class.undefined {
            Self::NullableRootClassCondition
        } else {
            Self::PresentRootClass
        })
    }

    /// Whether the ordinary wider-write completion channel admits this carrier
    /// at a directly tested condition or any used-result site.
    pub(in crate::check) fn admitted(&self, condition: bool) -> bool {
        match self {
            Self::StructuralRecord(_) | Self::PresentRootClass => true,
            Self::NullableRootClassCondition => condition,
            Self::ExistingProjection(_) => false,
        }
    }
}

/// The exact single source-only, non-generic interface whose root binding can
/// remain in place when an entry parameter or cell constructor is generated.
/// A view carrier alone is not permission to name an interface.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct RootInterface {
    home: RootTypeHome,
    view: crate::hir::ViewId,
}

impl RootInterface {
    pub fn home(&self) -> &RootTypeHome {
        &self.home
    }
    pub fn name(&self) -> &str {
        self.home.name()
    }
    pub fn binding_span(&self) -> (u32, u32) {
        self.home.binding_span()
    }
}

/// The checked source and registered layout that proved its fields.
/// Only the checker can issue this receipt; a bare object carrier cannot.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct RegisteredRecord {
    source: Box<PrintableType>,
    storage: RecordStorage,
    shape: crate::hir::ShapeId,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
enum RecordStorage {
    Value,
    ArrayElement,
}

impl RecordStorage {
    fn carrier(self, shape: crate::hir::ShapeId) -> ValueType {
        match self {
            Self::Value => ValueType::object(shape),
            Self::ArrayElement => ValueType::array(crate::hir::ArrayElementKind::Object(shape)),
        }
    }
}

impl RegisteredRecord {
    pub fn source(&self) -> &PrintableType {
        &self.source
    }
}

#[derive(Clone, Debug)]
pub struct RecordInput {
    pub call: SourceSpan,
    pub argument: SourceSpan,
    pub binding: Option<SourceSpan>,
}

#[derive(Clone, Debug)]
pub struct RecordEntry {
    pub owner: InstancePosition,
    pub ordinal: usize,
    pub arguments: Vec<RecordInput>,
    pub result: Option<PrintableType>,
}

pub struct CallableRecordProjection<'a> {
    pub closure_fields: bool,
    pub records: &'a super::records::Records,
    pub arrays: super::arrays::Targets,
    pub udon_int: Option<P<Type>>,
    pub source: &'a str,
    pub accessors: &'a AccessorFacts,
    pub source_shapes: &'a [(P<Node>, P<Type>, crate::hir::ShapeId)],
}

/// An exact method-owning source literal at its registered shape, not a
/// structural conversion manufactured from an erased record carrier.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct RegisteredCallableRecord {
    shape: crate::hir::ShapeId,
    fields: Vec<PrintableField>,
    methods: Vec<PrintableMethod>,
}
impl RegisteredCallableRecord {
    pub fn fields(&self) -> &[PrintableField] {
        &self.fields
    }
    pub fn methods(&self) -> &[PrintableMethod] {
        &self.methods
    }
    pub fn accessor_members(&self) -> Vec<(usize, SourceOffset)> {
        self.methods()
            .iter()
            .enumerate()
            .filter(|(_, method)| method.kind != PrintableMethodKind::Method)
            .map(|(index, method)| (self.fields().len() + index, self.method_identity(method)))
            .collect()
    }
    /// The member's actual copied declaration uses the same checked shape
    /// identity that ordinary record calls use.
    pub fn method_identity(&self, method: &PrintableMethod) -> SourceOffset {
        SourceOffset(super::shape_member(self.shape, method.authored.0))
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct PrintableMethod {
    pub name: String,
    pub kind: PrintableMethodKind,
    pub authored: SourceOffset,
    pub parameters: Vec<PrintableParameter>,
    pub returned: Option<PrintableType>,
}
/// One checked callable value stored as the ordinary function tag number.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct PrintableFunction {
    pub parameters: Vec<PrintableParameter>,
    pub returned: Option<Box<PrintableType>>,
}
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct PrintableParameter {
    pub ty: PrintableType,
    pub optional: bool,
    pub rest: bool,
}
pub use super::records::CallableKind as PrintableMethodKind;

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct PrintableField {
    pub name: String,
    pub readonly: bool,
    pub optional: bool,
    pub ty: PrintableType,
}

/// The exact authored return domain of a checked callable. The physical
/// return carrier is a compatibility check, never the annotation authority.
#[derive(Clone, Debug)]
pub enum PrintableReturn {
    Value(PrintableType),
    Unknown,
    Void,
    Never,
}

impl PrintableReturn {
    pub fn compatible_with(&self, signature: &MethodSignature) -> bool {
        match (self, signature.return_kind) {
            (Self::Value(projection), ReturnKind::Value(carrier)) => {
                !signature.never && projection.compatible_with(carrier)
            }
            (Self::Unknown, ReturnKind::Value(carrier)) => {
                !signature.never && carrier == ValueType::UNKNOWN
            }
            (Self::Void, ReturnKind::Void) => !signature.never,
            (Self::Never, ReturnKind::Void) => signature.never,
            _ => false,
        }
    }
}

#[derive(Clone, Debug)]
pub struct WrittenReturn {
    pub annotation: SourceSpan,
    pub projection: PrintableReturn,
}

/// Resolve the actual declared callable signature and its written return type.
/// An inferred return, imprecise source shape or mismatching representation
/// cannot issue an annotation receipt.
pub fn written_callable_return(
    checker: &mut Checker,
    source: &str,
    function: P<Node>,
    signature: &MethodSignature,
    arrays: super::arrays::Targets,
) -> Option<WrittenReturn> {
    use crate::files::GlobalPosition as _;
    let annotation = function.type_node()?;
    let declared = checker.get_signature_from_declaration_exported(function);
    let actual = checker.get_return_type_of_signature_exported(declared);
    let written = checker.get_type_from_type_node_exported(annotation);
    let projection = if written.flags() == TypeFlags::Void && actual.flags() == TypeFlags::Void {
        PrintableReturn::Void
    } else if written.flags() == TypeFlags::Never && actual.flags() == TypeFlags::Never {
        PrintableReturn::Never
    } else if annotation.kind() == Kind::UnknownKeyword
        && declared.declaration() == Some(function)
        && written == checker.get_unknown_type()
        && actual == written
    {
        PrintableReturn::Unknown
    } else {
        let ReturnKind::Value(carrier) = signature.return_kind else {
            return None;
        };
        let projection = PrintableType::authored_union_simplified_to_unknown(
            checker, function, annotation, written, actual, carrier, arrays,
        )
        .or_else(|| PrintableType::same_checked_type(checker, written, actual, carrier, arrays))?;
        PrintableReturn::Value(projection)
    };
    if !projection.compatible_with(signature) {
        return None;
    }
    Some(WrittenReturn {
        annotation: SourceSpan {
            start: tsrs_scanner::skip_trivia(source, annotation.global_pos()?),
            end: annotation.global_end()?,
        },
        projection,
    })
}

/// A returned closure reads its enclosing parameter at its exact written type.
#[derive(Clone, Debug)]
pub struct ReturnedParameter {
    pub declaration: crate::site::InstancePosition,
    pub annotation: SourceSpan,
    pub projection: PrintableType,
}

/// An immutable local whose exact initializer/read domain is transported to
/// an actual retained allocation. Delayed placement also needs this receipt.
#[derive(Clone, Debug)]
pub struct InitializedCapture {
    pub declaration: crate::site::InstancePosition,
    pub annotation: Option<SourceSpan>,
    pub initializer: SourceSpan,
    pub projection: PrintableType,
}

/// An actual checker-backed narrowed source read. The immutable entry and
/// its direct invocation or closure allocation are checked again against the retained AST.
#[derive(Clone, Debug)]
pub struct NarrowedCapture {
    pub declaration: crate::site::InstancePosition,
    /// Actual checked declared type accepting this narrowed read.
    pub declared: PrintableType,
    /// The actual checked source domain observed at the entrance to this guard.
    pub entry: PrintableType,
    pub aliases: Vec<RetainedScalarAlias>,
    pub projection: PrintableType,
    pub annotation: SourceSpan,
    /// Required when the initializer narrows the entry before the guard.
    pub initializer: Option<SourceSpan>,
    pub guard: SourceSpan,
    /// Each condition occurrence and its lexical declaration, in source order.
    pub guard_reads: Vec<(SourceSpan, crate::site::InstancePosition)>,
    pub branch: SourceSpan,
    pub truth: bool,
    /// Exact direct invocation sites, empty only in the separate allocation receipt inventory.
    pub calls: Vec<SourceSpan>,
    /// A subset of the exact direct calls whose full-domain caller independently
    /// reestablishes this narrower source read in its own body. Transport still
    /// has to authenticate the actual retained caller and argument.
    pub guarded_calls: Vec<GuardedCaptureCall>,
    /// Checker-proven home invocation sites for a capture reached via selected callers.
    pub home_calls: Option<Vec<SourceSpan>>,
}

/// Exact authored caller home and the actual narrowed argument call reference.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct GuardedCaptureCall {
    pub caller: crate::site::InstanceSpan,
    pub call: SourceSpan,
}

/// A closed local component whose callable values are already checked as one
/// generated closure view. Only an actual retained component can print the
/// represented classes instead of the authored function-value annotations.
/// The exact typed callable carrier in a closed local array component.
/// Stored values and every holder come from the same connected allocation census.
#[derive(Clone, Debug)]
pub struct CallableArrayStorage {
    pub bindings: Vec<CallableArrayBinding>,
    pub allocations: Vec<SourceSpan>,
    pub stores: Vec<CallableArrayStore>,
    pub reads: Vec<SourceSpan>,
    pub callbacks: Vec<(SourceSpan, SourceSpan)>,
    pub origins: Vec<SourceSpan>,
    pub element_bindings: Vec<CallableElementBinding>,
}

#[derive(Clone, Copy, Debug)]
pub struct CallableElementAnnotation {
    pub annotation: SourceSpan,
    pub null: bool,
    pub undefined: bool,
}

#[derive(Clone, Debug)]
pub struct CallableElementBinding {
    pub declaration: SourceSpan,
    pub annotation: CallableElementAnnotation,
    pub initializer: SourceSpan,
    pub references: Vec<SourceSpan>,
}

#[derive(Clone, Debug)]
pub struct ClosureArrayStorage {
    pub signature: usize,
    pub storage: CallableArrayStorage,
}

#[derive(Clone, Debug)]
pub struct CallableArrayBinding {
    pub declaration: SourceSpan,
    pub annotation: Option<SourceSpan>,
    pub initializer: SourceSpan,
    pub readonly: bool,
    pub references: Vec<SourceSpan>,
    /// Exact lexical target and incoming value of every retained direct rebind.
    pub rebinds: Vec<(SourceSpan, SourceSpan)>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CallableArrayStore {
    pub value: SourceSpan,
    pub destination: SourceSpan,
    pub argument: Option<usize>,
}

#[derive(Clone, Debug)]
pub struct ClosureStorageComponent {
    /// Direct calls whose complete entrance set uses a wider view.
    pub forwards: Vec<SourceSpan>,
    /// Closed arrays fed entirely by immutable reads of this component.
    pub arrays: Vec<ClosureArrayStorage>,
    pub signature: usize,
    pub bindings: Vec<ClosureStorageBinding>,
    pub origins: Vec<SourceSpan>,
    pub expressions: Vec<SourceSpan>,
    pub assignments: Vec<(SourceSpan, SourceSpan)>,
    pub undefined_reads: Vec<SourceSpan>,
    pub queries: Vec<ClosureStorageQuery>,
    pub ordered: Option<ClosureStorageOrdered>,
}

/// Direct statement envelopes and actual stored/query-time closure origins.
#[derive(Clone, Debug)]
pub struct ClosureStorageOrdered {
    pub statements: Vec<SourceSpan>,
    pub binding_origins: Vec<ClosureStorageBindingOrigins>,
    pub query_origins: Vec<(SourceSpan, Vec<SourceSpan>)>,
}

#[derive(Clone, Debug)]
pub struct ClosureStorageBindingOrigins {
    pub declaration: SourceSpan,
    pub origins: Vec<SourceSpan>,
    /// A retained inferred declaration has the exact checked callable type but
    /// more than one actual assigned closure class; print that representation.
    pub materialize: bool,
}

#[derive(Clone, Debug)]
pub struct ClosureStorageQuery {
    pub query: SourceSpan,
    pub operand: SourceSpan,
    pub binding: SourceSpan,
    pub aliases: Vec<ClosureStorageTypeAlias>,
    pub annotations: Vec<SourceSpan>,
    /// Complete argument occurrences reached by this query or its aliases.
    pub argument_uses: Vec<SourceSpan>,
}

#[derive(Clone, Debug)]
pub struct ClosureStorageTypeAlias {
    pub declaration: SourceSpan,
    pub type_node: SourceSpan,
    pub references: Vec<SourceSpan>,
    pub parameters: Vec<ClosureStorageTypeParameter>,
    pub instantiations: Vec<ClosureStorageTypeInstantiation>,
    pub conditional: Option<Box<ClosureStorageConditional>>,
}

/// The selected branch is the query chain. All other operands retain
/// independent authored types and must keep their lexical dependencies.
#[derive(Clone, Debug)]
pub struct ClosureStorageConditional {
    pub check: ClosureStorageTypeArgument,
    pub extends: ClosureStorageTypeArgument,
    pub alternative: ClosureStorageTypeArgument,
    pub selected: SourceSpan,
}

/// An actual authored generic parameter; the uses are the complete references
/// to its checker symbol in the alias declaration.
#[derive(Clone, Debug)]
pub struct ClosureStorageTypeParameter {
    pub declaration: SourceSpan,
    pub binding: SourceSpan,
    pub constraint: Option<ClosureStorageTypeArgument>,
    pub default: Option<ClosureStorageTypeArgument>,
    pub references: Vec<SourceSpan>,
}

/// A retained complete type reference whose actual checked instantiated type
/// is identical to the callable queried by its alias chain.
#[derive(Clone, Debug)]
pub struct ClosureStorageTypeInstantiation {
    pub node: SourceSpan,
    pub name: SourceSpan,
    pub arguments: Vec<ClosureStorageTypeArgument>,
}

/// A retained checked type argument and every actual authored type dependency,
/// including alias-parameter occurrences nested inside its type structure.
#[derive(Clone, Debug)]
pub struct ClosureStorageTypeArgument {
    pub span: SourceSpan,
    pub dependencies: Vec<ClosureStorageTypeDependency>,
    /// Authored queries reached through the actual source declaration graph.
    pub queries: Vec<SourceSpan>,
}

/// The source identity authority used by an individual retained type reference.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ClosureStorageTypeDependencyKind {
    AliasParameter,
    TypeHome,
}

/// One source type reference and its exact declaration binding.
#[derive(Clone, Debug)]
pub struct ClosureStorageTypeDependency {
    pub reference: SourceSpan,
    pub binding: SourceSpan,
    pub kind: ClosureStorageTypeDependencyKind,
}

#[derive(Clone, Debug)]
pub struct ClosureStorageBinding {
    /// A complete selected ordinary method result and its actual entrances.
    pub method: Option<ClosedMethodResult>,
    /// Exact nested field annotation in the retained record type.
    pub property: Option<SourceSpan>,
    /// Actually omitted optional siblings of the same checked callable view.
    /// They have no runtime closure origin.
    pub omitted_properties: Vec<SourceSpan>,
    /// Calls and selected arguments for an immutable formal, empty for locals.
    pub arguments: Vec<(SourceSpan, SourceSpan)>,
    /// When set, the authored callable home that owns this annotation site.
    pub home: Option<SourceSpan>,
    pub declaration: SourceSpan,
    pub annotation: Option<SourceSpan>,
    pub initializer: Option<SourceSpan>,
    pub constant: bool,
    pub null: bool,
    pub undefined: bool,
    pub uses: Vec<ClosureStorageUse>,
    /// Closure creation sites that reach this binding alone.
    pub origins: Vec<SourceSpan>,
    /// Actual immutable reads transported into generated capture storage.
    pub capture_reads: Vec<SourceSpan>,
    /// A checked inferred holder of an allocation requiring generated projection.
    pub inferred_holder: bool,
}

#[derive(Clone, Debug)]
pub struct ClosedMethodResult {
    pub class: SourceSpan,
    pub static_method: bool,
    pub calls: Vec<SourceSpan>,
}

#[derive(Clone, Copy, Debug)]
pub struct ClosureStorageUse {
    pub span: SourceSpan,
    pub write: bool,
    pub type_query: bool,
}

impl PrintableType {
    /// Exact registered record data and retained callable members. A source
    /// annotation may consume this only for its authenticated actual holder.
    pub fn registered_record_members(&self) -> Option<(&[PrintableField], &[PrintableMethod])> {
        match self {
            Self::RegisteredRecord(receipt) => {
                let Self::Record(fields) = receipt.source() else {
                    return None;
                };
                Some((fields, &[]))
            }
            Self::RegisteredCallableRecord(receipt) => Some((receipt.fields(), receipt.methods())),
            _ => None,
        }
    }

    /// The tagged declaration describes the source signature, never the
    /// physical representation of a retained method. Require the whole view
    /// to agree before using the actual declaration in a completion slot.
    pub fn matches_retained_view(&self, view: &Self) -> bool {
        let (Self::RegisteredCallableRecord(actual), Self::Record(fields)) = (self, view) else {
            return false;
        };
        !actual.methods.is_empty()
            && fields.len() == actual.fields.len() + actual.methods.len()
            && actual.fields.iter().all(|field| fields.contains(field))
            && actual.methods.iter().all(|method| {
                method.kind == PrintableMethodKind::Method
                    && fields.iter().any(|field| {
                        field.name == method.name
                            && !field.optional
                            && matches!(&field.ty, Self::TaggedFunction(signature)
                            if signature.parameters == method.parameters &&
                               signature.returned.as_deref() == method.returned.as_ref())
                    })
            })
    }

    pub fn retains_ordinary_method(
        &self,
        shape: crate::hir::ShapeId,
        authored: SourceOffset,
    ) -> bool {
        matches!(self, Self::RegisteredCallableRecord(receipt)
            if receipt.shape == shape && receipt.methods.iter().any(|method|
                method.kind == PrintableMethodKind::Method && method.authored == authored))
    }

    pub fn carries_record_tags(&self) -> bool {
        self.registered_record_members().is_some_and(|(fields, _)| {
            fields
                .iter()
                .any(|field| matches!(field.ty, Self::TaggedFunction(_)))
        })
    }

    /// The entire ordinary scalar domain, rather than a literal subset,
    /// nullable union, nominal type or a carrier spelling.
    pub fn full_scalar_domain(&self) -> Option<ValueType> {
        use crate::hir::ScalarKind;
        let kind = match self {
            Self::Number => ScalarKind::Number,
            Self::String => ScalarKind::String,
            Self::Boolean => ScalarKind::Boolean,
            Self::BigInt => ScalarKind::BigInt,
            _ => return None,
        };
        Some(ValueType::plain(kind))
    }

    /// An exact checked present source domain may be a literal subset
    /// of its ordinary physical scalar carrier. This nominates a guarded
    /// entry for actual call-flow proof, not a claim that storage is present.
    pub fn present_ordinary_scalar_projection(&self, carrier: ValueType) -> bool {
        !carrier.nullable()
            && carrier.ordinary_capture_payload()
            && self.nonnullable_scalar_domain()
            && self.compatible_with(carrier)
    }

    pub fn checked(checker: &mut Checker, ty: P<Type>) -> Option<Self> {
        Self::of(checker, ty, super::arrays::Targets::default(), 0, &mut 128)
    }

    /// Source array projections require the authenticated canonical host
    /// targets. Callers without that authority keep the existing boundary.
    pub fn checked_with_arrays(
        checker: &mut Checker,
        ty: P<Type>,
        arrays: super::arrays::Targets,
    ) -> Option<Self> {
        Self::of(checker, ty, arrays, 0, &mut 128)
    }

    /// A fixed homogeneous tuple source retains its actual declared width
    /// and element domain. Runtime density and mutation stay with the
    /// existing tuple/storage and capture authorities.
    pub fn checked_fixed_tuple(
        checker: &mut Checker,
        ty: P<Type>,
        storage: ValueType,
    ) -> Option<Self> {
        let width = super::tuple_rows::fixed_length(checker, ty)?;
        let item = super::arrays::fixed_tuple_element(checker, ty)?;
        let element = Self::checked(checker, item)?;
        if !element.nonnullable_scalar_domain() {
            return None;
        }
        let projection = Self::FixedTuple {
            readonly: ty.target()?.as_tuple_type().is_readonly(),
            width,
            element: Box::new(element),
        };
        projection.compatible_with(storage).then_some(projection)
    }

    /// Meet exact source receipts for one shared storage domain. Different
    /// retained alias homes of the same canonical registered scalar describe
    /// the same checked type, so choose one deterministic actual home. A
    /// carrier alone, unknown receipt or different source domain does not agree.
    pub fn common_storage_source(&self, other: &Self) -> Option<Self> {
        if self == other {
            return Some(self.clone());
        }
        match (self, other) {
            (Self::RootScalar(left), Self::RootScalar(right)) if left.kind == right.kind => {
                Some(self.min(other).clone())
            }
            _ => None,
        }
    }

    /// Retain a real source root type binding whose checked type is the
    /// canonical registered scalar. No printed brand or import-name guess.
    pub fn checked_root_scalar(
        checker: &mut Checker,
        source: &str,
        annotation: P<Node>,
        ty: P<Type>,
        kind: crate::hir::ScalarKind,
        carrier: ValueType,
        contains: impl FnMut(P<Node>) -> bool,
    ) -> Option<Self> {
        if carrier != ValueType::plain(kind) {
            return None;
        }
        let (binding, imported) = super::lexical_type_homes::source_root_type_reference(
            checker, annotation, ty, contains,
        )?;
        Some(Self::RootScalar(RootScalar {
            home: RootTypeHome::authored(source, binding)?,
            kind,
            imported,
        }))
    }

    /// Retain an actual checked inferred enum-member source type through its
    /// root enum declaration and member identifier. No scalar widening or
    /// spelling of the enum name stands in for this proof.
    pub fn checked_root_enum(
        checker: &mut Checker,
        source: &str,
        ty: P<Type>,
        carrier: ValueType,
        contains: impl FnMut(P<Node>) -> bool,
    ) -> Option<Self> {
        let (binding, member, kind) =
            super::lexical_type_homes::source_root_enum_member(checker, ty, contains)?;
        if carrier != ValueType::plain(kind) {
            return None;
        }
        Some(Self::RootEnum(RootEnum {
            home: RootTypeHome::authored(source, binding)?,
            member: RootTypeHome::authored(source, member)?,
            kind,
        }))
    }

    /// An ordinary actual read of the same registered interface may keep its
    /// source declaration home. Do not mint a nominal reference from a view id,
    /// from a generic/merged/foreign declaration, or from a narrowed read.
    pub fn checked_root_interface(
        checker: &mut Checker,
        source: &str,
        ty: P<Type>,
        records: &super::records::Records,
        carrier: ValueType,
        contains: impl FnMut(P<Node>) -> bool,
    ) -> Option<Self> {
        let Some(crate::hir::PayloadKind::View(view)) = carrier.payload else {
            return None;
        };
        if carrier.nullable() || records.view_type(ty) != Some(carrier) {
            return None;
        }
        let symbol = ty.symbol()?;
        let declaration = super::lexical_type_homes::source_type_only(symbol, contains)?;
        if symbol.declarations() != [declaration]
            || declaration.kind() != Kind::InterfaceDeclaration
            || declaration.parent()?.kind() != Kind::SourceFile
            || !declaration.type_parameters().is_empty()
            || checker.get_declared_type_of_symbol_exported(symbol) != ty
        {
            return None;
        }
        let name = declaration.name()?;
        if name.kind() != Kind::Identifier
            || super::registration::SymbolAt::symbol_at(checker, name) != Some(symbol)
        {
            return None;
        }
        Some(Self::RootInterface(RootInterface {
            home: RootTypeHome::authored(source, name)?,
            view,
        }))
    }

    fn root_class_receipt(
        source: &str,
        declaration: P<Node>,
        ty: P<Type>,
        shapes: &[(P<Node>, P<Type>, crate::hir::ShapeId)],
    ) -> Option<RootClass> {
        let (_, _, shape) = *shapes
            .iter()
            .find(|(node, actual, _)| *node == declaration && *actual == ty)?;
        Some(RootClass {
            home: RootTypeHome::authored(source, declaration.name()?)?,
            shape,
        })
    }

    pub fn source_class(
        checker: &mut Checker,
        source: &str,
        ty: P<Type>,
        shapes: &[(P<Node>, P<Type>, crate::hir::ShapeId)],
    ) -> Option<Self> {
        let declaration =
            super::lexical_type_homes::source_root_class(checker, ty, |declaration| {
                shapes.iter().any(|(node, _, _)| *node == declaration)
            })?;
        Self::root_class_receipt(source, declaration, ty, shapes).map(Self::RootClass)
    }

    /// An actual concrete ordinary root class, not a shape or structural
    /// equality alone. The same lexical and storage identity names a
    /// generated capture and the present part of a nullable completion.
    pub fn checked_root_class(
        checker: &mut Checker,
        source: &str,
        ty: P<Type>,
        carrier: ValueType,
        shapes: &[(P<Node>, P<Type>, crate::hir::ShapeId)],
    ) -> Option<Self> {
        Self::source_class(checker, source, ty, shapes)
            .filter(|projection| !carrier.nullable() && projection.compatible_with(carrier))
    }

    /// The normalizer has authenticated the actual relocated generic
    /// template declaration against its copy plan and origin. Retain its
    /// unique real root class binding for this checked ordinary owner.
    pub fn retained_generic_owner(
        owner: super::ClosureOwner,
        class: &oxc_ast::ast::Class<'_>,
        scoping: &oxc_semantic::Scoping,
    ) -> Option<Self> {
        let id = class.id.as_ref()?;
        let (instance, _) = crate::site::InstancePosition::decode_span(id.span.start, id.span.end)?;
        if instance == 0
            || owner.source.is_some()
            || owner.carrier != ValueType::object(owner.shape)
            || owner.shape.0 != id.span.start
            || class.type_parameters.is_some()
        {
            return None;
        }
        let symbol = id.symbol_id.get()?;
        if scoping.symbol_scope_id(symbol) != scoping.root_scope_id()
            || scoping.get_binding(scoping.root_scope_id(), id.name) != Some(symbol)
            || scoping.symbol_span(symbol) != id.span
            || !scoping
                .symbol_flags(symbol)
                .contains(oxc_semantic::SymbolFlags::Class)
            || scoping.symbol_declarations(symbol).count() != 1
        {
            return None;
        }
        Some(Self::RootClass(RootClass {
            home: RootTypeHome {
                name: id.name.to_string(),
                start: id.span.start,
                end: id.span.end,
            },
            shape: owner.shape,
        }))
    }

    /// A nominal nullable completion may be named only from its actual root
    /// declaration and physical class layout. A shape or structural equality
    /// alone cannot supply the source name.
    pub fn checked_root_class_completion(
        checker: &mut Checker,
        source: &str,
        ty: P<Type>,
        carrier: ValueType,
        shapes: &[(P<Node>, P<Type>, crate::hir::ShapeId)],
    ) -> Option<Self> {
        let nominal = RootClassCompletion::checked(checker, ty, |declaration| {
            shapes.iter().any(|(node, _, _)| *node == declaration)
        })?;
        let root = Self::root_class_receipt(source, nominal.declaration, nominal.ty, shapes)?;
        if carrier.payload != Some(crate::hir::PayloadKind::Object(root.shape))
            || carrier.null != nominal.null
            || carrier.undefined != nominal.undefined
        {
            return None;
        }
        let mut parts = vec![Self::RootClass(root)];
        if nominal.null {
            parts.push(Self::Null);
        }
        if nominal.undefined {
            parts.push(Self::Undefined);
        }
        Some(Self::Union(parts))
    }

    /// One checked source and registered field layout authority for direct
    /// record captures and array element captures, including cell initializers.
    pub fn authenticate_storage(
        self,
        checker: &mut Checker,
        ty: P<Type>,
        records: &super::records::Records,
        udon_int: Option<P<Type>>,
        storage: ValueType,
    ) -> Option<Self> {
        self.authenticate_storage_domain(checker, ty, records, udon_int, storage, false)
    }

    /// A caller with the exact actual emitted ordinary record initializer
    /// receipt may project that direct storage, not an unrelated capture
    /// whose named source domain has not been established at its new home.
    pub(super) fn authenticate_plain_record_storage(
        self,
        checker: &mut Checker,
        ty: P<Type>,
        records: &super::records::Records,
        udon_int: Option<P<Type>>,
        storage: ValueType,
    ) -> Option<Self> {
        if !matches!(self, Self::Record(_)) {
            return None;
        }
        self.authenticate_storage_domain(checker, ty, records, udon_int, storage, true)
    }

    fn authenticate_storage_domain(
        self,
        checker: &mut Checker,
        ty: P<Type>,
        records: &super::records::Records,
        udon_int: Option<P<Type>>,
        storage: ValueType,
        exact_direct_record: bool,
    ) -> Option<Self> {
        use crate::hir::{ArrayElementKind, PayloadKind};
        let (fields, item, shape, kind) = match (&self, storage.payload) {
            (
                Self::Array { element, .. },
                Some(PayloadKind::Array(ArrayElementKind::Object(shape))),
            ) => {
                let Self::Record(fields) = element.as_ref() else {
                    return None;
                };
                (
                    fields,
                    super::arrays::array_item_type(checker, ty)?,
                    shape,
                    RecordStorage::ArrayElement,
                )
            }
            (Self::Record(fields), Some(PayloadKind::Object(shape))) => {
                // Retain the existing array-bearing capture eligibility.
                // Plain direct storage needs its own exact source occurrence.
                if !exact_direct_record
                    && !fields
                        .iter()
                        .any(|field| matches!(field.ty, Self::Array { .. }))
                {
                    return None;
                }
                (fields, ty, shape, RecordStorage::Value)
            }
            (Self::Array { .. }, _) => return self.compatible_with(storage).then_some(self),
            _ => return None,
        };
        if storage != kind.carrier(shape)
            || !records.matches_plain_record(checker, item, udon_int, shape)
            || !Self::record_fields_match(fields, records.shapes.get(&shape)?)
        {
            return None;
        }
        Some(Self::RegisteredRecord(RegisteredRecord {
            source: Box::new(self),
            storage: kind,
            shape,
        }))
    }

    /// Print an ordinary source record's own callable members from their
    /// checked declarations, independently of the physical data slots. The
    /// exact type-to-shape mapping preserves the literal's callable identity.
    pub fn registered_callable_record(
        checker: &mut Checker,
        ty: P<Type>,
        context: &CallableRecordProjection<'_>,
        storage: ValueType,
        literal_owner: Option<P<Node>>,
    ) -> Option<Self> {
        Self::callable_record(
            checker,
            ty,
            context,
            storage,
            (literal_owner, None),
            0,
            &mut 128,
        )
    }

    fn callable_record(
        checker: &mut Checker,
        ty: P<Type>,
        context: &CallableRecordProjection<'_>,
        storage: ValueType,
        (literal_owner, presence): (Option<P<Node>>, Option<&OptionalRecordTags>),
        depth: usize,
        remaining: &mut usize,
    ) -> Option<Self> {
        if depth > 4 || *remaining == 0 {
            return None;
        }
        *remaining -= 1;
        let CallableRecordProjection {
            records,
            udon_int,
            accessors,
            ..
        } = context;
        use tsrs_ast::Kind;
        let literal = literal_owner.filter(|owner| owner.kind() == Kind::ObjectLiteralExpression);
        let Some(crate::hir::PayloadKind::Object(shape)) = storage.payload else {
            return None;
        };
        let owner = literal.or_else(|| super::records::object_literal(ty))?;
        let literal_type = literal.map(|node| super::element_types::type_at(checker, node));
        if storage.nullable() {
            return None;
        }
        if literal.is_none() && records.shape(checker, ty, *udon_int) != Some(shape) {
            return None;
        }
        let layout = records.shapes.get(&shape)?;
        let properties = checker.get_properties_of_type_exported(ty).to_vec();
        if properties.is_empty() || properties.len() > 32 {
            return None;
        }
        let mut fields = Vec::new();
        let mut methods = Vec::new();
        for property in properties {
            let declarations = property.declarations();
            if declarations.is_empty() {
                return None;
            }
            let name = property.name().to_string();
            if !super::literal_reads::exact_literal_string(&name) {
                return None;
            }
            // An annotation can supply a signature without a body. The initializer's
            // own symbol supplies the actual declarations, including both halves of
            // an accessor pair, which share a name but not an authored position.
            let optional_tag = presence.and_then(|proof| proof.fields.get(&name));
            let selected = match literal_type {
                Some(ty) => checker.get_property_of_type_exported(ty, &name),
                None => Some(property),
            };
            let omitted = optional_tag.is_some_and(|slot| slot.producer.is_none());
            let declarations = match (selected, omitted) {
                (None, true) => &[][..],
                (Some(actual), false) => actual.declarations(),
                _ => return None,
            };
            if layout.field_named(&name).is_some()
                && (literal.is_none()
                    || !declarations.iter().any(|&member| {
                        super::records::retained_callable_kind(checker, member).is_some()
                    }))
            {
                let slot = layout.field_named(&name)?;
                let mut field = Self::record_field_with(
                    checker,
                    property,
                    context.arrays,
                    depth,
                    remaining,
                    optional_tag.is_some(),
                    |checker, field_ty, next_depth, remaining| {
                        Self::record_domain(
                            checker,
                            field_ty,
                            context,
                            Some(slot.ty),
                            next_depth,
                            remaining,
                        )
                    },
                )?;
                if context.closure_fields
                    && depth == 0
                    && let Some(crate::hir::PayloadKind::View(view)) = slot.ty.payload
                    && matches!(field.ty, Self::TaggedFunction(_))
                {
                    let [declaration] = declarations else {
                        return None;
                    };
                    if declaration.parent() != Some(owner) {
                        return None;
                    }
                    let producer = if declaration.kind() == Kind::MethodDeclaration {
                        *declaration
                    } else {
                        declaration.initializer()?
                    };
                    field.ty = Self::ClosureField(
                        view,
                        super::value_methods::function_span(checker, context.source, producer)?.1,
                    );
                }
                fields.push(field);
                continue;
            }
            // Methods/accessors cannot stand for an inherited or foreign member.
            if property.flags().intersects(SymbolFlags::Optional) {
                return None;
            }
            if declarations.is_empty() {
                return None;
            }
            for &declaration in declarations {
                if declaration.parent() != Some(owner) {
                    return None;
                }
                if declaration
                    .name()
                    .and_then(super::shared_writes::flow::member_name)
                    .as_deref()
                    != Some(name.as_str())
                {
                    return None;
                }
                let method = Self::printable_method(
                    checker,
                    declaration,
                    name.clone(),
                    context,
                    depth + 1,
                    remaining,
                )?;
                if depth != 0 && method.kind != PrintableMethodKind::Method {
                    return None;
                }
                let method_shape = accessors.literal_methods.get(&method.authored);
                if literal.is_some() && method.kind == PrintableMethodKind::Method {
                    method_shape?;
                } else if method_shape != Some(&shape)
                    || method.kind != PrintableMethodKind::Method
                        && !accessors.literal_accessors.contains(&method.authored)
                {
                    return None;
                }
                methods.push(method);
            }
        }
        let slots_match = if literal.is_some() {
            Self::annotated_record_slots_match(&fields, &methods, layout)
        } else {
            Self::record_slots_match(&fields, layout, |_, _| true)
        };
        let callable_fields = fields.iter().any(|field| {
            matches!(
                field.ty,
                Self::RegisteredCallableRecord(_)
                    | Self::TaggedFunction(_)
                    | Self::ClosureField(..)
            )
        });
        if (methods.is_empty() && !callable_fields) || !slots_match {
            return None;
        }
        fields.sort_by(|a, b| a.name.cmp(&b.name));
        methods.sort();
        Some(Self::RegisteredCallableRecord(RegisteredCallableRecord {
            shape,
            fields,
            methods,
        }))
    }

    fn printable_method(
        checker: &mut Checker,
        declaration: P<Node>,
        name: String,
        context: &CallableRecordProjection<'_>,
        depth: usize,
        remaining: &mut usize,
    ) -> Option<PrintableMethod> {
        use crate::files::GlobalPosition as _;
        let kind = super::records::callable_kind(declaration)?;
        let authored = SourceOffset(tsrs_scanner::skip_trivia(
            context.source,
            declaration.name()?.global_pos()?,
        ));
        let signature = checker.get_signature_from_declaration_exported(declaration);
        if signature.declaration() != Some(declaration)
            || !signature.type_parameters().is_empty()
            || signature.this_parameter().is_some()
            || checker
                .get_type_predicate_of_signature_exported(signature)
                .is_some()
        {
            return None;
        }
        let mut parameters = Vec::new();
        for index in 0..signature.parameters().len() {
            let rest = signature.has_rest_parameter() && index + 1 == signature.parameters().len();
            let ty = if rest {
                checker.get_type_of_symbol_exported(signature.parameters()[index])
            } else {
                checker.get_type_at_position_exported(signature, index)
            };
            if rest
                && let Some(parameter) = signature.parameters()[index].value_declaration()
                && declaration.parameters().last() == Some(&parameter)
                && let Some(positions) =
                    super::rest_tuples::printable_positions(checker, parameter, ty)
            {
                for (position, optional) in positions {
                    parameters.push(PrintableParameter {
                        ty: Self::record_domain(
                            checker, position, context, None, depth, remaining,
                        )?,
                        optional,
                        rest: false,
                    });
                }
                continue;
            }
            let projection = Self::record_domain(checker, ty, context, None, depth, remaining)?;
            if rest && !matches!(projection, Self::Array { .. }) {
                return None;
            }
            parameters.push(PrintableParameter {
                ty: projection,
                optional: !rest && index >= signature.min_argument_count(),
                rest,
            });
        }
        let actual = checker.get_return_type_of_signature_exported(signature);
        let returned = if actual.flags() == TypeFlags::Void {
            None
        } else {
            Some(Self::record_domain(
                checker, actual, context, None, depth, remaining,
            )?)
        };
        Some(PrintableMethod {
            name,
            kind,
            authored,
            parameters,
            returned,
        })
    }

    /// The exact checked nominal or nested literal domain must agree with the
    /// registered shape, not merely its structural carrier. For signature
    /// positions without a pre-selected slot, resolve the same checked layout.
    fn record_domain(
        checker: &mut Checker,
        ty: P<Type>,
        context: &CallableRecordProjection<'_>,
        carrier: Option<ValueType>,
        depth: usize,
        remaining: &mut usize,
    ) -> Option<Self> {
        if depth > 4 || *remaining == 0 {
            return None;
        }
        if ty.flags() == TypeFlags::Object {
            let exact = carrier.or_else(|| {
                super::types::stored_type(
                    checker,
                    ty,
                    super::types::Position::Signature,
                    context.udon_int,
                    context.arrays,
                    context.source_shapes,
                    context.records,
                )
                .ok()
            });
            if let Some(exact) = exact {
                if let Some(nominal) = Self::checked_root_class(
                    checker,
                    context.source,
                    ty,
                    exact,
                    context.source_shapes,
                ) {
                    *remaining -= 1;
                    return Some(nominal);
                }
                // A nested literal must be the actual recorded owner, rather
                // than a type-only declaration or a carrier-spelling guess.
                let mut attempted = *remaining;
                if let Some(record) = Self::callable_record(
                    checker,
                    ty,
                    context,
                    exact,
                    (None, None),
                    depth,
                    &mut attempted,
                ) {
                    *remaining = attempted;
                    return Some(record);
                }
            }
        }
        Self::of(checker, ty, context.arrays, depth, remaining)
    }

    /// A field is authenticated against its own registered slot, independent
    /// of whether the containing record is held directly or in an array.
    fn record_fields_match(
        fields: &[PrintableField],
        layout: &super::records::RecordShape,
    ) -> bool {
        Self::record_slots_match(fields, layout, |field, slot| {
            !slot.ty.nullable()
                && (field.ty.nonnullable_scalar_domain() || matches!(field.ty, Self::Array { .. }))
        })
    }

    /// The exact checked source layout owns the field identity. Callers may
    /// narrow the supported source domain, but not invent a storage member.
    fn record_slots_match(
        fields: &[PrintableField],
        layout: &super::records::RecordShape,
        domain: impl Fn(&PrintableField, &super::records::RecordField) -> bool,
    ) -> bool {
        fields.len() == layout.fields.len()
            && fields.iter().all(|field| {
                layout.field_named(&field.name).is_some_and(|slot| {
                    !field.optional
                        && !slot.may_be_absent()
                        && field.readonly != slot.mutable
                        && field.ty.compatible_with(slot.ty)
                        && domain(field, slot)
                })
            })
    }

    fn of(
        checker: &mut Checker,
        ty: P<Type>,
        arrays: super::arrays::Targets,
        depth: usize,
        remaining: &mut usize,
    ) -> Option<Self> {
        if depth > 4 || *remaining == 0 {
            return None;
        }
        *remaining -= 1;
        // Exact canonical primitive types. No display-name test, enum or brand widening.
        for (canonical, primitive) in [
            (checker.get_number_type(), Self::Number),
            (checker.get_string_type(), Self::String),
            (checker.get_boolean_type(), Self::Boolean),
            (checker.get_big_int_type(), Self::BigInt),
            (checker.get_null_type(), Self::Null),
            (checker.get_undefined_type(), Self::Undefined),
        ] {
            if ty == canonical {
                return Some(primitive);
            }
        }
        let flags = ty.flags();
        match flags {
            TypeFlags::Number => Some(Self::Number),
            TypeFlags::String => Some(Self::String),
            TypeFlags::Boolean => Some(Self::Boolean),
            TypeFlags::BigInt => Some(Self::BigInt),
            TypeFlags::Null => Some(Self::Null),
            TypeFlags::Undefined => Some(Self::Undefined),
            TypeFlags::NumberLiteral => {
                let LiteralValue::Number(value) = ty.as_literal_type().value()? else {
                    return None;
                };
                if !value.0.is_finite() {
                    return None;
                }
                Some(Self::NumberLiteral(if value.0 == 0.0 {
                    0
                } else {
                    value.0.to_bits()
                }))
            }
            TypeFlags::StringLiteral => {
                let LiteralValue::String(value) = ty.as_literal_type().value()? else {
                    return None;
                };
                super::literal_reads::exact_literal_string(value)
                    .then(|| Self::StringLiteral(value.to_string()))
            }
            TypeFlags::BooleanLiteral => {
                let LiteralValue::Boolean(value) = ty.as_literal_type().value()? else {
                    return None;
                };
                Some(Self::BooleanLiteral(value))
            }
            TypeFlags::Union => {
                let members = ty.types();
                if members.len() > 32 {
                    return None;
                }
                let mut parts = members
                    .iter()
                    .map(|member| Self::of(checker, *member, arrays, depth + 1, remaining))
                    .collect::<Option<Vec<_>>>()?;
                parts.sort();
                parts.dedup();
                if parts.len() == 1 {
                    parts.pop()
                } else if parts.is_empty() {
                    None
                } else {
                    Some(Self::Union(parts))
                }
            }
            TypeFlags::Object => {
                if let Some(readonly) = arrays.reference_readonly(ty) {
                    let element = super::arrays::array_item_type(checker, ty)?;
                    Some(Self::Array {
                        readonly,
                        element: Box::new(Self::of(
                            checker,
                            element,
                            arrays,
                            depth + 1,
                            remaining,
                        )?),
                    })
                } else if super::function_tags::written_structural_type(checker, ty) {
                    Self::record(checker, ty, arrays, depth, remaining)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn record(
        checker: &mut Checker,
        ty: P<Type>,
        arrays: super::arrays::Targets,
        depth: usize,
        remaining: &mut usize,
    ) -> Option<Self> {
        let properties = checker.get_properties_of_type_exported(ty).to_vec();
        if properties.is_empty() || properties.len() > 32 {
            return None;
        }
        let mut fields = Vec::new();
        for property in properties {
            fields.push(Self::record_field(
                checker, property, arrays, depth, remaining,
            )?);
        }
        fields.sort_by(|a, b| a.name.cmp(&b.name));
        Some(Self::Record(fields))
    }

    /// A method-signature or function-valued record field is stored as the
    /// ordinary function-tag number. Its exact checked signature is retained
    /// in the projection, while the normalized type prints the tag carrier.
    fn tagged_function(
        checker: &mut Checker,
        ty: P<Type>,
        arrays: super::arrays::Targets,
        depth: usize,
        remaining: &mut usize,
    ) -> Option<Self> {
        let signatures = checker
            .get_signatures_of_type_exported(ty, SignatureKind::Call)
            .to_vec();
        let [signature] = signatures.as_slice() else {
            return None;
        };
        let signature = *signature;
        if !signature.type_parameters().is_empty()
            || signature.this_parameter().is_some()
            || checker
                .get_type_predicate_of_signature_exported(signature)
                .is_some()
        {
            return None;
        }
        let mut parameters = Vec::new();
        for index in 0..signature.parameters().len() {
            let rest = signature.has_rest_parameter() && index + 1 == signature.parameters().len();
            let ty = if rest {
                checker.get_type_of_symbol_exported(signature.parameters()[index])
            } else {
                checker.get_type_at_position_exported(signature, index)
            };
            let projection = Self::of(checker, ty, arrays, depth + 1, remaining)?;
            if rest && !matches!(projection, Self::Array { .. }) {
                return None;
            }
            parameters.push(PrintableParameter {
                ty: projection,
                optional: !rest && index >= signature.min_argument_count(),
                rest,
            });
        }
        let actual = checker.get_return_type_of_signature_exported(signature);
        let returned = if actual.flags() == TypeFlags::Void {
            None
        } else {
            Some(Box::new(Self::of(
                checker,
                actual,
                arrays,
                depth + 1,
                remaining,
            )?))
        };
        Some(Self::TaggedFunction(Box::new(PrintableFunction {
            parameters,
            returned,
        })))
    }

    fn record_field(
        checker: &mut Checker,
        property: P<Symbol>,
        arrays: super::arrays::Targets,
        depth: usize,
        remaining: &mut usize,
    ) -> Option<PrintableField> {
        Self::record_field_with(
            checker,
            property,
            arrays,
            depth,
            remaining,
            false,
            |checker, ty, next_depth, remaining| {
                Self::of(checker, ty, arrays, next_depth, remaining)
            },
        )
    }

    fn record_field_with(
        checker: &mut Checker,
        property: P<Symbol>,
        arrays: super::arrays::Targets,
        depth: usize,
        remaining: &mut usize,
        optional_tag: bool,
        project: impl FnOnce(&mut Checker, P<Type>, usize, &mut usize) -> Option<Self>,
    ) -> Option<PrintableField> {
        let flags = property.flags();
        let name = property.name().to_string();
        if !super::literal_reads::exact_literal_string(&name)
            || property.declarations().is_empty()
            || !property.declarations().iter().all(|declaration| {
                declaration
                    .name()
                    .and_then(super::shared_writes::flow::member_name)
                    .as_deref()
                    == Some(name.as_str())
            })
        {
            return None;
        }
        let optional = flags.intersects(SymbolFlags::Optional);
        let property_type = if optional {
            Self::written_optional_property(checker, property)?
        } else {
            super::element_types::symbol_type(checker, property)
        };
        let present_property = checker.get_non_nullable_type(property_type);
        let callable = super::function_tags::is_function_value_type(checker, present_property);
        if !flags.contains(SymbolFlags::Property) && !callable {
            return None;
        }
        if (optional && callable) != optional_tag
            || optional_tag && present_property != property_type
        {
            return None;
        }
        let ty = if callable {
            Self::tagged_function(checker, property_type, arrays, depth + 1, remaining)?
        } else {
            project(checker, property_type, depth + 1, remaining)?
        };
        Some(PrintableField {
            name,
            readonly: checker.is_readonly_symbol_exported(property),
            optional,
            ty,
        })
    }

    /// An actual optional data-property declaration specifies its written value type,
    /// not just the read's union with absence. Keep the question mark separate; a
    /// source that explicitly includes undefined must differ from one that omits it
    /// under exact optional-property checking. The real checker symbol must agree
    /// with that written type (or its ordinary union with undefined).
    fn written_optional_property(checker: &mut Checker, symbol: P<Symbol>) -> Option<P<Type>> {
        let [declaration] = symbol.declarations() else {
            return None;
        };
        if !tsrs_ast::has_question_token(*declaration) {
            return None;
        }
        let written = checker.get_type_from_type_node_exported(declaration.type_node()?);
        let actual = checker.get_non_missing_type_of_symbol_exported(symbol);
        let read = checker.get_union_type_exported(&[written, checker.get_undefined_type()]);
        (actual == written || actual == read).then_some(written)
    }

    /// One plain structural record completion, optionally absent, with the
    /// exact printed fields already matched to the completion carrier. Union
    /// record views remain the separate wider-type owner.
    pub fn structural_record_completion(&self) -> bool {
        match self {
            Self::Record(_) => true,
            Self::Union(parts) => {
                let mut record = false;
                for part in parts {
                    match part {
                        Self::Record(_) if !record => record = true,
                        Self::Null | Self::Undefined => {}
                        _ => return false,
                    }
                }
                record
            }
            _ => false,
        }
    }

    /// Validate a generator completion source projection against the actual
    /// registered physical layout before publishing its receipt.
    pub fn completion_layout_matches(
        &self,
        carrier: ValueType,
        records: &super::records::Records,
    ) -> bool {
        self.compatible_with(carrier) && self.completion_layout_matches_inner(carrier, records, 0)
    }

    fn completion_layout_matches_inner(
        &self,
        carrier: ValueType,
        records: &super::records::Records,
        depth: usize,
    ) -> bool {
        if depth > 32 {
            return false;
        }
        match self {
            Self::Record(fields) => match carrier.payload {
                Some(crate::hir::PayloadKind::Object(shape)) => {
                    let Some(layout) = records.shapes.get(&shape) else {
                        return false;
                    };
                    if fields.len() != layout.fields.len() {
                        return false;
                    }
                    fields.iter().all(|field| {
                        layout.field_named(&field.name).is_some_and(|slot| {
                            slot.role == super::records::FieldRole::Declared
                                && field.optional == slot.optional
                                && field.readonly == !slot.mutable
                                && field.ty.compatible_with(slot.ty)
                                && field.ty.completion_layout_matches_inner(
                                    slot.ty,
                                    records,
                                    depth + 1,
                                )
                        })
                    })
                }
                _ => false,
            },
            Self::Union(parts) => {
                let mut record = 0;
                for part in parts {
                    if matches!(part, Self::Record(_)) {
                        record += 1;
                        if record > 1 {
                            return false;
                        }
                    }
                    if !part.completion_layout_matches_inner(carrier, records, depth + 1) {
                        return false;
                    }
                }
                true
            }
            Self::TaggedFunction(_) => {
                carrier.payload
                    == Some(crate::hir::PayloadKind::Scalar(
                        crate::hir::ScalarKind::Number,
                    ))
                    && !carrier.nullable()
            }
            _ => true,
        }
    }

    pub fn compatible_with(&self, carrier: ValueType) -> bool {
        if carrier == ValueType::UNKNOWN {
            return matches!(self, Self::Union(parts) if parts.iter().any(|part| matches!(part, Self::Unknown)));
        }
        match self {
            Self::Number | Self::NumberLiteral(_) => {
                carrier.accepts(ValueType::plain(crate::hir::ScalarKind::Number))
            }
            Self::String | Self::StringLiteral(_) => {
                carrier.accepts(ValueType::plain(crate::hir::ScalarKind::String))
            }
            Self::Boolean | Self::BooleanLiteral(_) => {
                carrier.accepts(ValueType::plain(crate::hir::ScalarKind::Boolean))
            }
            Self::BigInt => carrier.accepts(ValueType::plain(crate::hir::ScalarKind::BigInt)),
            Self::RootScalar(receipt) => carrier == ValueType::plain(receipt.kind),
            Self::RootEnum(receipt) => carrier == ValueType::plain(receipt.kind),
            Self::Null => carrier.null,
            Self::Undefined => carrier.undefined,
            Self::Unknown => false,
            Self::Union(parts) => parts.iter().all(|part| part.compatible_with(carrier)),
            Self::Record(_) => matches!(carrier.payload, Some(crate::hir::PayloadKind::Object(_))),
            Self::TaggedFunction(_) => {
                carrier.payload
                    == Some(crate::hir::PayloadKind::Scalar(
                        crate::hir::ScalarKind::Number,
                    ))
                    && !carrier.null
                    && !carrier.undefined
            }
            Self::ClosureField(view, _) => {
                !carrier.nullable() && carrier.payload == Some(crate::hir::PayloadKind::View(*view))
            }
            Self::RegisteredRecord(receipt) => carrier == receipt.storage.carrier(receipt.shape),
            Self::RegisteredCallableRecord(receipt) => carrier == ValueType::object(receipt.shape),
            Self::DirectEntry(receipt) => receipt.entry().compatible_with(carrier),
            Self::RootInterface(receipt) => {
                carrier.payload == Some(crate::hir::PayloadKind::View(receipt.view))
                    && !carrier.nullable()
            }
            Self::RootClass(receipt) => {
                carrier.payload == Some(crate::hir::PayloadKind::Object(receipt.shape))
            }
            Self::FixedTuple { element, .. } if !carrier.nullable() => match carrier.payload {
                Some(crate::hir::PayloadKind::Array(kind)) => {
                    element.compatible_array_element(kind)
                }
                _ => false,
            },
            Self::FixedTuple { .. } => false,
            Self::Array { element, .. } => match carrier.payload {
                Some(crate::hir::PayloadKind::Array(kind)) => {
                    element.compatible_array_element(kind)
                }
                _ => false,
            },
            Self::Reference { .. } => {
                matches!(carrier.payload, Some(crate::hir::PayloadKind::Map(_)))
            }
        }
    }

    /// A printable element must agree with the actual supported homogeneous
    /// or mixed primitive layout (including nested arrays). The authored
    /// domain still decides null/undefined, not the erased backing carrier.
    /// No record/view/native or absent-only type is inferred here.
    fn compatible_array_element(&self, kind: crate::hir::ArrayElementKind) -> bool {
        use crate::hir::ArrayElementKind as A;
        match kind {
            A::Scalar(_)
            | A::Mixed(_)
            | A::NullHoles(_)
            | A::SparseNullableScalar(_)
            | A::NullableScalar(_)
            | A::NullableMixed(_) => {
                let Some((present, null)) = self.primitive_array_source_domain() else {
                    return false;
                };
                let mut storage = kind.value_type();
                // The same semantic storage distinction used by element
                // reads/stores: null can be holes or a present null payload,
                // undefined can be stored only by its own permitted path.
                storage.null = kind.null_holes() || kind.null_payload();
                storage.undefined = kind.admits_undefined();
                present && null == storage.null && self.compatible_with(storage)
            }
            A::Int32Number | A::Int64BigInt => {
                self.nonnullable_scalar_domain() && self.compatible_with(kind.value_type())
            }
            A::Array(_) => {
                let Some((present, null)) = self.primitive_array_source_domain() else {
                    return false;
                };
                let mut storage = kind.value_type();
                storage.null = kind.null_payload();
                storage.undefined = kind.admits_undefined();
                present && null == storage.null && self.compatible_with(storage)
            }
            _ => false,
        }
    }

    /// Whether a checked source primitive element domain contains an actual
    /// payload and explicit null. Undefined remains a separate member and
    /// is checked against the storage's existing undefined-store authority.
    /// Reuse the ordinary primitive leaf classifier, not a new scalar list.
    fn primitive_array_source_domain(&self) -> Option<(bool, bool)> {
        match self {
            Self::Null => Some((false, true)),
            Self::Undefined => Some((false, false)),
            Self::Array { .. } => Some((true, false)),
            Self::Union(parts) => parts
                .iter()
                .try_fold((false, false), |(present, null), part| {
                    let (part_present, part_null) = part.primitive_array_source_domain()?;
                    Some((present || part_present, null || part_null))
                }),
            _ if self.nonnullable_scalar_domain() => Some((true, false)),
            _ => None,
        }
    }

    /// Exact source scalar domains, including finite literal subsets. This
    /// deliberately excludes absence, structural and nominal types.
    pub fn nonnullable_scalar_domain(&self) -> bool {
        self.scalar_domain(false)
    }

    pub fn scalar_domain(&self, allow_null: bool) -> bool {
        self.scalar_domain_with_absence(allow_null, false)
    }

    fn scalar_domain_with_absence(&self, allow_null: bool, allow_undefined: bool) -> bool {
        match self {
            Self::Number
            | Self::String
            | Self::Boolean
            | Self::BigInt
            | Self::NumberLiteral(_)
            | Self::StringLiteral(_)
            | Self::BooleanLiteral(_) => true,
            Self::Null => allow_null,
            Self::Undefined => allow_undefined,
            Self::Union(parts) => parts
                .iter()
                .all(|part| part.scalar_domain_with_absence(allow_null, allow_undefined)),
            _ => false,
        }
    }

    /// Set inclusion between exact printable, non-nullable scalar domains.
    /// Carrier compatibility alone cannot distinguish a literal from its
    /// full scalar domain, or two different literals of the same carrier.
    pub fn scalar_subset_of(&self, declared: &Self) -> bool {
        self.scalar_subset_of_with_null(declared, false)
    }

    /// The same exact source scalar inclusion, optionally including explicit
    /// null. Undefined retains its separate capture boundary.
    pub fn scalar_subset_of_with_null(&self, declared: &Self, allow_null: bool) -> bool {
        self.scalar_subset_of_with_absence(declared, allow_null, false)
    }

    fn scalar_subset_of_with_absence(
        &self,
        declared: &Self,
        allow_null: bool,
        allow_undefined: bool,
    ) -> bool {
        if !self.scalar_domain_with_absence(allow_null, allow_undefined)
            || !declared.scalar_domain_with_absence(allow_null, allow_undefined)
        {
            return false;
        }
        match (self, declared) {
            (Self::Union(parts), _) => parts.iter().all(|part| {
                part.scalar_subset_of_with_absence(declared, allow_null, allow_undefined)
            }),
            // A checker union can flatten Boolean into its two exhaustive
            // literal members (for example, nullable Boolean). One member
            // alone is never the full Boolean domain.
            (Self::Boolean, Self::Union(parts)) => [false, true].into_iter().all(|value| {
                parts.iter().any(|part| {
                    Self::BooleanLiteral(value).scalar_subset_of_with_absence(
                        part,
                        allow_null,
                        allow_undefined,
                    )
                })
            }),
            (_, Self::Union(parts)) => parts
                .iter()
                .any(|part| self.scalar_subset_of_with_absence(part, allow_null, allow_undefined)),
            _ => {
                self == declared
                    || declared
                        .full_scalar_domain()
                        .is_some_and(|domain| self.compatible_with(domain))
            }
        }
    }

    pub fn same_capture(
        checker: &mut Checker,
        declaration: P<Type>,
        read: P<Type>,
        carrier: ValueType,
    ) -> Option<Self> {
        Self::same_checked_type(
            checker,
            declaration,
            read,
            carrier,
            super::arrays::Targets::default(),
        )
    }

    /// Mint only the actual checked initialized entry type of one immutable
    /// authored declaration, independently of folded values or runtime carriers.
    pub fn initialized_entry(
        checker: &mut Checker,
        source: InitializerSource,
        written: P<Type>,
        reduced: P<Type>,
        carrier: ValueType,
    ) -> Option<Self> {
        let declared = Self::checked(checker, written)?;
        let projected = Self::checked(checker, reduced)?;
        if source.declaration.instance != 0
            || !projected.scalar_subset_of_with_absence(&declared, carrier.null, carrier.undefined)
            || !projected.compatible_with(carrier)
            || !declared.compatible_with(carrier)
        {
            return None;
        }
        let domain = if projected == declared {
            // A full source entry is a distinct proof, never a fabricated
            // initializer reduction. Keep the existing nonnullable policy.
            if !carrier.nullable() || source.aliases.is_none() {
                return None;
            }
            DirectEntryDomain::Declared
        } else {
            DirectEntryDomain::Reduced(Box::new(projected))
        };
        Some(Self::DirectEntry(DirectEntry {
            source,
            declared: Box::new(declared),
            domain,
        }))
    }

    /// One declaration/actual-use source projection, independently checked
    /// against the exact physical carrier. Array names need canonical targets.
    fn same_checked_type(
        checker: &mut Checker,
        declaration: P<Type>,
        read: P<Type>,
        carrier: ValueType,
        arrays: super::arrays::Targets,
    ) -> Option<Self> {
        let projected = Self::checked_with_arrays(checker, declaration, arrays)?;
        (projected.compatible_with(carrier)
            && Self::checked_with_arrays(checker, read, arrays).as_ref() == Some(&projected))
        .then_some(projected)
    }

    /// Exact authored type-node projection for generated held storage.
    pub(super) fn authored_type_annotation(
        checker: &mut Checker,
        annotation: P<Node>,
        arrays: super::arrays::Targets,
    ) -> Option<Self> {
        Self::printable_annotation_type(checker, annotation, arrays)
    }

    pub(super) fn opaque_unknown_storage() -> Self {
        Self::Union(vec![Self::Unknown])
    }

    fn map_value_kind(kind: crate::hir::MapValueKind) -> Option<Self> {
        use crate::hir::{MapValueKind, ScalarKind};
        match kind {
            MapValueKind::Scalar(ScalarKind::Number | ScalarKind::UdonInt) => Some(Self::Number),
            MapValueKind::Scalar(ScalarKind::String) => Some(Self::String),
            MapValueKind::Scalar(ScalarKind::Boolean) => Some(Self::Boolean),
            MapValueKind::Scalar(ScalarKind::BigInt | ScalarKind::UdonLong) => Some(Self::BigInt),
            MapValueKind::Unknown => Some(Self::opaque_unknown_storage()),
            _ => None,
        }
    }

    pub(super) fn checked_map_reference(
        checker: &mut Checker,
        ty: P<Type>,
        records: &super::records::Records,
        _arrays: super::arrays::Targets,
        carrier: ValueType,
    ) -> Option<Self> {
        use crate::hir::PayloadKind;
        let map = records.map_type(checker, ty)?;
        let Some(PayloadKind::Map(stored)) = carrier.payload else {
            return None;
        };
        if map != stored {
            return None;
        }
        let key = Self::map_value_kind(map.key)?;
        let value = Self::map_value_kind(map.value)?;
        Some(Self::Reference {
            name: "Map".to_owned(),
            args: vec![key, value],
        })
    }

    fn annotated_record_slots_match(
        fields: &[PrintableField],
        methods: &[PrintableMethod],
        layout: &super::records::RecordShape,
    ) -> bool {
        let method_names: HashSet<&str> =
            methods.iter().map(|method| method.name.as_str()).collect();
        let data_slots: Vec<_> = layout
            .fields
            .iter()
            .filter(|slot| !method_names.contains(slot.name.as_str()))
            .collect();
        data_slots.len() == fields.len()
            && fields.iter().all(|field| {
                data_slots.iter().any(|slot| {
                    slot.name == field.name
                        && field.readonly != slot.mutable
                        && if field.optional {
                            matches!(field.ty, Self::TaggedFunction(_))
                                && slot.role == super::records::FieldRole::Declared
                                && slot.optional
                                && slot.ty.undefined
                                && field.ty.compatible_with(ValueType {
                                    undefined: false,
                                    ..slot.ty
                                })
                        } else {
                            !slot.may_be_absent() && field.ty.compatible_with(slot.ty)
                        }
                })
            })
    }

    pub fn object_literal_initializer(mut init: P<Node>) -> Option<P<Node>> {
        use tsrs_ast::Kind;
        while init.kind() == Kind::ParenthesizedExpression {
            init = init.expression()?;
        }
        (init.kind() == Kind::ObjectLiteralExpression).then_some(init)
    }

    fn local_evaluation_empty_instance_init(
        checker: &mut Checker,
        node: P<Node>,
        source: &str,
        checked: &CheckedSource,
    ) -> Option<P<Node>> {
        use tsrs_ast::Kind;
        let init = Self::object_literal_initializer(node.initializer()?)?;
        let start =
            tsrs_scanner::skip_trivia(source, crate::files::GlobalPosition::global_pos(&*init)?);
        if !checked.generated.empty_instance_literals.contains(&start) {
            return None;
        }
        // The rewrite wrote this literal with the evaluation as its only property.
        let mut value = init.properties().iter().next()?.initializer()?;
        while value.kind() == Kind::ParenthesizedExpression {
            value = value.expression()?;
        }
        if value.kind() != Kind::Identifier {
            return None;
        }
        let environment_site = super::registration::SymbolAt::symbol_at(checker, value)
            .and_then(|symbol| symbol.value_declaration())
            .and_then(|declaration| declaration.name())
            .and_then(|name| crate::site::Site::of_tsrs_ident(source, name))?;
        checked
            .locals
            .local_evaluation_environments
            .contains_key(&environment_site)
            .then_some(init)
    }

    /// Physical carrier of a checked empty local class instance wrapper
    /// object. The binding may still be typed as a fieldless class instance.
    #[allow(clippy::too_many_arguments)]
    pub fn local_evaluation_empty_instance_carrier(
        checker: &mut Checker,
        node: P<Node>,
        source: &str,
        checked: &CheckedSource,
        udon_int: Option<P<Type>>,
    ) -> Option<ValueType> {
        let init = Self::local_evaluation_empty_instance_init(checker, node, source, checked)?;
        let init_ty = super::element_types::type_at(checker, init);
        super::types::value_type(init_ty, udon_int).ok()
    }

    /// The checked wrapper object that records the chosen local class
    /// evaluation on an otherwise fieldless instance.
    #[allow(clippy::too_many_arguments)]
    fn local_evaluation_empty_instance_storage(
        checker: &mut Checker,
        node: P<Node>,
        source: &str,
        _declared_ty: P<Type>,
        carrier: ValueType,
        records: &super::records::Records,
        arrays: super::arrays::Targets,
        udon_int: Option<P<Type>>,
        checked: &CheckedSource,
    ) -> Option<Self> {
        let init = Self::local_evaluation_empty_instance_init(checker, node, source, checked)?;
        let init_ty = super::element_types::type_at(checker, init);
        let projection = Self::checked_with_arrays(checker, init_ty, arrays)?;
        let PrintableType::Record(ref fields) = projection else {
            return None;
        };
        if let Some(authenticated) = projection
            .clone()
            .authenticate_plain_record_storage(checker, init_ty, records, udon_int, carrier)
        {
            return Some(authenticated);
        }
        let shape = records.shape_at_object_literal(checker, init, udon_int)?;
        let Some(crate::hir::PayloadKind::Object(carrier_shape)) = carrier.payload else {
            return None;
        };
        if shape != carrier_shape || carrier != RecordStorage::Value.carrier(shape) {
            return None;
        }
        let layout = records.shapes.get(&shape)?;
        Self::record_slots_match(fields, layout, |_, _| true).then(|| {
            Self::RegisteredRecord(RegisteredRecord {
                source: Box::new(projection),
                storage: RecordStorage::Value,
                shape,
            })
        })
    }

    /// Printable record storage for a closed incoming object argument at a
    /// parameter boundary. The argument expression is the literal authority.
    pub fn record_storage_projection_for_argument(
        checker: &mut Checker,
        argument: P<Node>,
        declared_ty: P<Type>,
        carrier: ValueType,
        context: &CallableRecordProjection<'_>,
        nodes: &[P<Node>],
    ) -> Option<(Self, P<Node>)> {
        let literal = argument_object_literal(checker, nodes, argument)?;
        let literal_owner = Some(literal);
        let projection =
            Self::registered_callable_record(checker, declared_ty, context, carrier, literal_owner)
                .or_else(|| {
                    let init_ty = super::element_types::type_at(checker, literal);
                    Self::registered_callable_record(
                        checker,
                        init_ty,
                        context,
                        carrier,
                        literal_owner,
                    )
                })?;
        Some((projection, literal))
    }

    /// An actual ordinary method alias needs its authored literal owner
    /// for the same checked physical record projection. Numeric tag storage
    /// still requires its independent selected producer/component receipt.
    pub fn ordinary_retained_alias(
        checker: &mut Checker,
        declared_ty: P<Type>,
        carrier: ValueType,
        context: &CallableRecordProjection<'_>,
        literal: P<Node>,
        checked: &CheckedSource,
    ) -> Option<Self> {
        let Some(crate::hir::PayloadKind::Object(shape)) = carrier.payload else {
            return None;
        };
        let site = crate::site::Site::of_tsrs_expr(context.source, literal)?;
        if checked.object_facts.record_literals.get(&site) != Some(&shape) {
            return None;
        }
        let projection = Self::registered_callable_record(
            checker,
            declared_ty,
            context,
            carrier,
            Some(literal),
        )?;
        let (_, methods) = projection.registered_record_members()?;
        (!methods.is_empty() && !projection.carries_record_tags()).then_some(projection)
    }

    pub fn record_storage_projection(
        checker: &mut Checker,
        (node, literal_owner): (P<Node>, Option<P<Node>>),
        declared_ty: P<Type>,
        carrier: ValueType,
        context: &CallableRecordProjection<'_>,
        exact_local_evaluation: bool,
        checked: &CheckedSource,
    ) -> Option<Self> {
        use crate::hir::PayloadKind;
        let CallableRecordProjection {
            records,
            arrays,
            udon_int,
            ..
        } = *context;
        if let Some(PayloadKind::Object(_)) = carrier.payload {
            let literal_owner = literal_owner.or_else(|| {
                node.initializer()
                    .and_then(Self::object_literal_initializer)
            });
            let presence = node
                .name()
                .and_then(|name| super::mixed_reads::span(name, context.source))
                .and_then(|name| {
                    checked
                        .function_tags
                        .optional_record_tags
                        .get(&InstancePosition::authored(name.start))
                });
            if let Some(projection) = Self::callable_record(
                checker,
                declared_ty,
                context,
                carrier,
                (literal_owner, presence),
                0,
                &mut 128,
            ) {
                return Some(projection);
            }
            if let Some(initializer) = node.initializer() {
                let init_ty = super::element_types::type_at(checker, initializer);
                if let Some(projection) = Self::registered_callable_record(
                    checker,
                    init_ty,
                    context,
                    carrier,
                    literal_owner,
                ) && {
                    records.shape(checker, declared_ty, udon_int)
                        == records.shape(checker, init_ty, udon_int)
                        || node.type_node().is_some()
                } {
                    return Some(projection);
                }
            }
            if let Some(projection) = Self::local_evaluation_empty_instance_storage(
                checker,
                node,
                context.source,
                declared_ty,
                carrier,
                records,
                arrays,
                udon_int,
                checked,
            ) {
                return Some(projection);
            }
            if exact_local_evaluation {
                let Some(PayloadKind::Object(shape)) = carrier.payload else {
                    return None;
                };
                if carrier.nullable() || records.class_type(shape).is_some() {
                    return None;
                }
                let projection = Self::checked_with_arrays(checker, declared_ty, arrays)?;
                if matches!(projection, Self::Record(_)) {
                    return projection.authenticate_plain_record_storage(
                        checker,
                        declared_ty,
                        records,
                        udon_int,
                        carrier,
                    );
                }
            }
            if declared_ty.flags() == TypeFlags::Unknown {
                if let Some(projection) = Self::opaque_declared_record_initializer(
                    checker,
                    context.source,
                    node,
                    declared_ty,
                    carrier,
                    records,
                    udon_int,
                ) {
                    return Some(projection);
                }
                return node
                    .type_node()
                    .and_then(|annotation| {
                        Self::authored_type_annotation(checker, annotation, arrays)
                    })
                    .or(Some(Self::Unknown));
            }
        }
        if carrier == ValueType::UNKNOWN && declared_ty.flags() == TypeFlags::Unknown {
            return Some(Self::opaque_unknown_storage());
        }
        if matches!(carrier.payload, Some(PayloadKind::Map(_))) {
            return Self::checked_map_reference(checker, declared_ty, records, arrays, carrier);
        }
        None
    }

    /// Retain the actual anonymous record initializer under an explicit opaque
    /// declaration for held storage materialization and generated field typing.
    fn opaque_declared_record_initializer(
        checker: &mut Checker,
        source: &str,
        node: P<Node>,
        declared_ty: P<Type>,
        carrier: ValueType,
        records: &super::records::Records,
        udon_int: Option<P<Type>>,
    ) -> Option<Self> {
        use tsrs_ast::Kind;
        let initializer = node.initializer()?;
        if initializer.kind() != Kind::ObjectLiteralExpression {
            return None;
        }
        let assigned = super::element_types::type_at(checker, initializer);
        let reduced = Self::checked(checker, assigned)?;
        if !matches!(reduced, Self::Record(_))
            || records.shape(checker, assigned, udon_int).is_none()
        {
            return None;
        }
        if carrier != ValueType::UNKNOWN
            && !matches!(carrier.payload, Some(crate::hir::PayloadKind::Object(_)))
            && !reduced.compatible_with(carrier)
        {
            return None;
        }
        let declared = Self::checked(checker, declared_ty)?;
        let name = node.name()?;
        let identity = crate::site::InstancePosition::of_checker(tsrs_scanner::skip_trivia(
            source,
            name.global_pos()?,
        ));
        let annotation = node.type_node()?;
        let init_span = SourceSpan {
            start: tsrs_scanner::skip_trivia(source, initializer.global_pos()?),
            end: initializer.global_end()?,
        };
        let ann_span = SourceSpan {
            start: tsrs_scanner::skip_trivia(source, annotation.global_pos()?),
            end: annotation.global_end()?,
        };
        Some(Self::DirectEntry(DirectEntry {
            source: InitializerSource {
                declaration: identity,
                annotation: (ann_span.start, ann_span.end),
                initializer: (init_span.start, init_span.end),
                aliases: None,
            },
            declared: Box::new(declared),
            domain: DirectEntryDomain::Reduced(Box::new(reduced)),
        }))
    }

    /// The checker may simplify an authored union with `unknown` to top `unknown`
    /// while the source annotation still names every member.
    fn authored_union_simplified_to_unknown(
        checker: &mut Checker,
        function: P<Node>,
        annotation: P<Node>,
        written: P<Type>,
        actual: P<Type>,
        carrier: ValueType,
        arrays: super::arrays::Targets,
    ) -> Option<Self> {
        let declared = checker.get_signature_from_declaration_exported(function);
        let unknown = checker.get_unknown_type();
        if carrier != ValueType::UNKNOWN
            || actual != unknown
            || written != unknown
            || declared.declaration() != Some(function)
        {
            return None;
        }
        let projected = Self::printable_annotation_type(checker, annotation, arrays)?;
        match projected {
            Self::Union(parts) if parts.iter().any(|part| matches!(part, Self::Unknown)) => {
                Some(Self::Union(parts))
            }
            _ => None,
        }
    }

    fn printable_annotation_type(
        checker: &mut Checker,
        node: P<Node>,
        arrays: super::arrays::Targets,
    ) -> Option<Self> {
        let node = tsrs_ast::skip_type_parentheses(node);
        if node.kind() == Kind::UnknownKeyword {
            return Some(Self::Unknown);
        }
        if node.kind() != Kind::UnionType {
            let ty = checker.get_type_from_type_node_exported(node);
            return Self::checked_with_arrays(checker, ty, arrays);
        }
        let mut parts = Vec::new();
        for member in node.as_union_type_node().types().nodes() {
            match Self::printable_annotation_type(checker, *member, arrays)? {
                Self::Union(inner) => parts.extend(inner),
                part => parts.push(part),
            }
        }
        parts.sort();
        parts.dedup();
        match parts.len() {
            0 => None,
            1 => parts.pop(),
            _ => Some(Self::Union(parts)),
        }
    }
}

fn argument_object_literal(
    checker: &mut Checker,
    nodes: &[P<Node>],
    argument: P<Node>,
) -> Option<P<Node>> {
    use tsrs_ast::Kind;
    let value = super::wrappers::skip_outer_expressions(argument, super::wrappers::PARENTHESES);
    if value.kind() == Kind::ObjectLiteralExpression {
        return Some(value);
    }
    if value.kind() != Kind::Identifier {
        return None;
    }
    let symbol = checker.get_symbol_at_location_exported(value)?;
    let declaration = symbol.value_declaration()?;
    if declaration.kind() != Kind::VariableDeclaration || !tsrs_ast::is_var_const(declaration) {
        return None;
    }
    if !crate::check::module_evaluation::module_owned_declaration(declaration)
        && !super::shared_writes::flow::whole::private_binding(
            checker,
            nodes,
            &mut super::shared_writes::flow::whole::Names::default(),
            symbol,
        )
    {
        return None;
    }
    let init = super::wrappers::skip_outer_expressions(
        declaration.initializer()?,
        super::wrappers::PARENTHESES,
    );
    if init.kind() != Kind::ObjectLiteralExpression {
        return None;
    }
    if !super::shared_writes::flow::whole::const_binding_is_closed_argument(checker, nodes, symbol)
    {
        return None;
    }
    Some(init)
}
