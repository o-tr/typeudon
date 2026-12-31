use super::*;
use crate::check::SourceOffset;
use crate::check::{Resolution, resolve};
pub use crate::hir::CallableKind;
use typeudon_frontend_registration::behaviour_names::ExportLayout;
use typeudon_frontend_registration::site::InstancePosition;
use typeudon_frontend_support::definite_assignment::ClassIndexes;
use typeudon_frontend_support::literal_constructor::literal_constructor;
use typeudon_hir::symbol_fragment;
use typeudon_semantics::property_name::property_name;
pub enum ParameterInit<'a, 'b> {
    Required,
    Optional,
    Default(&'b Expression<'a>),
}
pub struct Parameter<'a, 'b> {
    pub name: &'b str,
    pub initialization: ParameterInit<'a, 'b>,
    /// The rest parameter `...name`, which the caller fills with an array of its extra arguments.
    pub rest: bool,
}
pub struct Callable<'a, 'b> {
    pub body: &'b FunctionBody<'a>,
    pub parameters: Vec<Parameter<'a, 'b>>,
    pub signature: &'b check::MethodSignature,
    /// Parameters after the declared ones that no body reads: those of the method an override
    /// replaces and leaves out, which its callers still pass.
    pub padding: Vec<check::ParameterSignature>,
    pub kind: CallableKind,
    /// The catalog's exact ordinary private behavior member, with no host label.
    pub private_instance_method: bool,
    pub object_fields: Option<Vec<ObjectField<'a, 'b>>>,
    pub object_shape: Option<h::ShapeId>,
}
pub struct ObjectField<'a, 'b> {
    pub identity: u32,
    pub ty: h::ValueType,
    pub initializer: Option<&'b Expression<'a>>,
    pub assigned_later: bool,
}
pub enum FieldInitializer<'a, 'b> {
    Runtime(&'b Expression<'a>, h::ValueType),
    ScalarLiteral(h::ScalarKind, String),
    LoneSurrogateString(std::sync::Arc<[u16]>),
    Null,
    Undefined,
}
impl FieldInitializer<'_, '_> {
    pub fn value_type(&self) -> h::ValueType {
        match self {
            Self::Runtime(_, ty) => *ty,
            Self::ScalarLiteral(k, _) => h::ValueType::plain(*k),
            Self::LoneSurrogateString(_) => h::ValueType::plain(h::ScalarKind::String),
            Self::Null => h::ValueType::NULL,
            Self::Undefined => h::ValueType::UNDEFINED,
        }
    }
}
pub struct Field<'a, 'b> {
    pub identity: u32,
    pub serialized_name: Option<String>,
    pub sub_behaviour: Option<String>,
    /// The class an `@Owner` field is typed as.
    pub owner: Option<String>,
    pub string_choices: Option<Vec<Vec<u16>>>,
    pub sync_mode: Option<h::SyncMode>,
    pub ty: h::ValueType,
    pub initializer: FieldInitializer<'a, 'b>,
    /// The selected declaration itself starts this slot, rather than a constructor store,
    /// an aliased redeclaration or a synthetic default.
    pub declaration_initialized: bool,
    pub mutable: bool,
}
impl Field<'_, '_> {
    pub fn synced_array_kind(&self) -> Option<h::NativeArrayKind> {
        self.sync_mode.and_then(|_| synced_array_kind(self.ty))
    }
}

fn synced_array_kind(ty: h::ValueType) -> Option<h::NativeArrayKind> {
    if ty == h::ValueType::array(h::ArrayElementKind::Scalar(h::ScalarKind::Number)) {
        Some(h::NativeArrayKind::Number)
    } else if ty == h::ValueType::array(h::ArrayElementKind::Scalar(h::ScalarKind::Boolean)) {
        Some(h::NativeArrayKind::Boolean)
    } else if ty == h::ValueType::array(h::ArrayElementKind::NullHoles(h::ScalarKind::String)) {
        // Why null holes and not strings: a received `string[]` can hold CLR null, which is the
        // unset flag of this array and reads as `null`.
        Some(h::NativeArrayKind::String)
    } else {
        None
    }
}
pub struct PersistentObject<'a, 'b> {
    pub identity: u32,
    pub shape: crate::hir::ShapeId,
    pub initializer: Option<&'b Expression<'a>>,
}
pub enum ReadyField<'a, 'b> {
    Scalar(Field<'a, 'b>),
    Object(PersistentObject<'a, 'b>),
    ConstructedValue {
        identity: u32,
        ty: h::ValueType,
        mutable: bool,
    },
}
#[derive(Default)]
pub struct ObjectProgram<'a, 'b> {
    pub shapes: HashMap<h::ShapeId, Vec<ReadyField<'a, 'b>>>,
    pub persistent: Vec<PersistentObject<'a, 'b>>,
    pub constructors: HashMap<h::ShapeId, h::FunctionId>,
    pub construction_edges: HashMap<h::ShapeId, Vec<h::ShapeId>>,
    /// The instance methods of each helper class, in declaration order, by name.
    pub members: HashMap<h::ShapeId, Vec<(h::MemberName, h::FunctionId)>>,
    /// The constructor of a class that others extend, which the classes below run through `super(...)`.
    pub constructor_members: HashMap<h::ShapeId, h::FunctionId>,
    /// The methods declared with the result type `this`.
    pub this_results: HashSet<h::FunctionId>,
}
impl ObjectProgram<'_, '_> {
    pub fn validate(&self) -> Result<()> {
        fn visit(
            p: &ObjectProgram<'_, '_>,
            id: h::ShapeId,
            active: &mut HashSet<h::ShapeId>,
            done: &mut HashSet<h::ShapeId>,
        ) -> Result<()> {
            if done.contains(&id) {
                return Ok(());
            }
            typeudon_hir::ensure_supported!(
                active.insert(id),
                "cyclic object field construction is unsupported"
            );
            for f in p.shapes.get(&id).ok_or_else(|| {
                typeudon_hir::Unsupported::reject("unsupported Ready shape".to_string())
            })? {
                if let ReadyField::Object(o) = f {
                    visit(p, o.shape, active, done)?
                }
            }
            for child in p.construction_edges.get(&id).into_iter().flatten() {
                visit(p, *child, active, done)?;
            }
            active.remove(&id);
            done.insert(id);
            Ok(())
        }
        let mut a = HashSet::default();
        let mut d = HashSet::default();
        for id in self.shapes.keys() {
            visit(self, *id, &mut a, &mut d)?
        }
        for o in &self.persistent {
            visit(self, o.shape, &mut a, &mut d)?
        }
        Ok(())
    }
}
#[derive(Clone, Debug)]
struct NominalExportPlan {
    expected: Vec<h::BehaviourMemberOrigin>,
    binding: h::BehaviourExportBinding,
}

/// A public method of the selected class that other behaviours run by name. The names follow
/// UdonSharp's layout rule: a method without parameters keeps its name, and one with parameters,
/// every parameter and every result take `__<n>_<name>` where `n` counts earlier uses of the name
/// in the class, so a caller derives them from the declaration alone.
#[derive(Clone)]
pub(super) struct ExportedMethod {
    pub(super) owner_reference: Option<h::OwnerReferenceMethodBinding>,
    nominal: Option<NominalExportPlan>,
    /// The interface (`<package name>:<module path>#<name>`) whose layout names it, when it is
    /// one of the interface wrappers and not part of the class's own layout.
    pub interface: Option<String>,
    /// The method's name in the source, which the warning for a left-out method names.
    pub name: String,
    pub label: String,
    pub method: u32,
    /// The exported variable of each parameter, in order; `None` when a parameter is not a plain
    /// identifier, which has no single variable to carry it.
    pub parameters: Option<Vec<String>>,
    /// The exposed declaration's wire types, in the same order as its parameter names.
    /// Retargeting the entry to an override does not change this layout.
    pub wire_types: Vec<h::ValueType>,
    pub result: Option<String>,
    pub async_root: bool,
    pub async_peer: bool,
}
impl ExportedMethod {
    pub(super) fn owner_reference_export(
        binding: h::OwnerReferenceMethodBinding,
        segment: String,
        layout: check::BehaviourLayout,
        function: &h::Function,
    ) -> Self {
        Self {
            owner_reference: Some(binding.clone()),
            nominal: None,
            interface: Some(segment),
            name: binding.member.name,
            label: layout.label,
            method: function.id.0,
            parameters: Some(layout.parameters),
            wire_types: function
                .parameters
                .iter()
                .map(|parameter| parameter.ty)
                .collect(),
            result: layout.result,
            async_root: false,
            async_peer: false,
        }
    }
    /// What the export's wrapper takes from `handler` to its variables. Why not an async method's
    /// value: the wrapper only starts it, or publishes the promise itself, so nothing is copied.
    pub(super) fn copied_result(&self, handler: &h::Function) -> Option<h::ValueType> {
        if self.async_root || self.async_peer {
            return None;
        }
        match handler.return_kind {
            h::ReturnKind::Void => None,
            h::ReturnKind::Value(ty) => Some(ty),
        }
    }
    pub(super) fn nominal_binding(&self) -> Option<h::BehaviourExportBinding> {
        let plan = self.nominal.as_ref()?;
        (plan.expected == plan.binding.path && plan.binding.target.0 == self.method).then(|| {
            let mut binding = plan.binding.clone();
            binding.interface_prefix = self
                .interface
                .as_deref()
                .map(super::assembly::interface_prefix);
            binding
        })
    }
    /// Generated wrappers already have a private transport entry. An ordinary synchronous
    /// export must retain its public host label as well as its typed entry.
    pub fn typed_alias(&self) -> Option<String> {
        (!self.async_root && !self.async_peer && self.interface.is_none())
            .then(|| abi::typed_label(&self.label))
    }
    pub fn entry_label(&self, typed: bool) -> h::EntryLabel {
        if let Some(transport) = self.typed_alias() {
            if !typed {
                return h::EntryLabel::Exported(self.label.clone());
            }
            h::EntryLabel::TypedExport {
                host: self.label.clone(),
                transport,
            }
        } else if self.async_root {
            h::EntryLabel::Exported(self.label.clone())
        } else {
            h::EntryLabel::Transport {
                name: self.label.clone(),
                async_peer: self.async_peer,
            }
        }
    }
    /// Whether the host can raise the label as it is, with nothing written first: the selection
    /// protocol carries no arguments, and Node would call the method with `undefined` where the
    /// parameter variable holds its initial value. Only such an export can be a program's entry;
    /// its label is the method's own name. Scheduled events additionally require a
    /// synchronous export.
    pub fn selectable(&self) -> bool {
        self.interface.is_none()
            && !self.async_peer
            && self.result.is_none()
            && self
                .parameters
                .as_ref()
                .is_some_and(|parameters| parameters.is_empty())
    }
}
/// Whether a method of the selected class can stand behind an interface's wrapper.
pub(super) enum Offer {
    /// Its signature is carried by the exported variables: the method's identity, the exposed
    /// declaration's wire types and whether it returns a value.
    Carried {
        method: u32,
        wire_types: Vec<h::ValueType>,
        returns: bool,
        defaulted: bool,
    },
    /// It is a public synchronous method, but a parameter or the result is a value no exported
    /// variable carries, so a member of an interface that it implements is not admitted.
    Uncarried,
}

pub(super) struct ClassInventory<'a, 'b> {
    pub methods: HashMap<h::FunctionId, Callable<'a, 'b>>,
    pub fields: Vec<Field<'a, 'b>>,
    pub objects: ObjectProgram<'a, 'b>,
    pub start: Option<u32>,
    pub events: Vec<(h::Event, u32)>,
    /// The selected class's methods that other behaviours may run by name through
    /// `SendCustomEvent`: those it declares `public`, which UdonSharp also exports.
    pub exports: Vec<ExportedMethod>,
    /// The public methods of the selected class that the exported surface leaves out because a
    /// parameter or the result is a value no exported variable carries.
    pub unexported: Vec<h::UnexportedMethod>,
    /// The interfaces whose wrappers the class emits whenever it is compiled with all its events,
    /// which a call that hands over its own handle for one must find.
    pub interface_identities: HashSet<String>,
    /// Every method of the selected class that `SendCustomEvent` on `this` can run as a call:
    /// plain instance methods that take no arguments and return nothing.
    pub callable_by_name: HashMap<String, u32>,
    /// The constructors of the selected class and the classes above it, base first, which run once
    /// before the first entry.
    pub construct: Vec<(u32, bool)>,
    /// The fields with a starting value that a class below a constructor body declares: the
    /// initializers run before that body here, and Node runs them after it.
    pub below_body: Vec<h::FieldId>,
    /// The fields that hold nothing until a behaviour constructor assigns them.
    pub construct_assigned: Vec<(h::FieldId, String)>,
    /// The fields whose assignment is proved by reading their class, with the class's text.
    pub asserted: Vec<(h::FieldId, h::Origin, String)>,
    /// A method of a class above the selected one that a class below it overrides, and the
    /// method that runs in its place wherever the base's code calls it.
    pub overrides: HashMap<h::FunctionId, h::FunctionId>,
    pub field_aliases: HashMap<h::FieldId, h::FieldId>,
    /// The accessors of a class above the selected one whose property a class below it declares
    /// with the other half only, which JavaScript leaves undefined.
    pub undefined_halves: HashSet<h::FunctionId>,
}

/// Mutable state and inputs shared by the member scans of one class.
struct ClassScan<'s, 'a, 'b> {
    current_class: &'b Class<'a>,
    /// What has been read of the classes, shared by the fields.
    indexes: &'s ClassIndexes<'b, 'a>,
    class: &'b Class<'a>,
    checked: &'b check::CheckedSource,
    generated: &'s crate::tsnormalize::Bindings,
    ready_shape: Option<h::ShapeId>,
    has_constructor: bool,
    /// The class has the constructor of the behaviour itself, which runs before the first entry.
    behaviour_constructor: bool,
    /// The literals a constructor of only literal stores gives its fields, by field name.
    stored: &'s HashMap<&'b str, &'b Expression<'a>>,
    /// The method the program was asked to start from, which the host calls directly.
    selected_entry: Option<&'s str>,
    /// The names of the fields that a `declare` field of the chain restates without `readonly`: a
    /// class below may write them, whatever the class that declared them wrote.
    released: &'s HashSet<&'b str>,
    names: &'s mut HashSet<h::MemberName>,
    /// The identity the field is stored under when it stands in the slot of a field of a base that
    /// it declares again: the layout has one slot for the name, in the base's place.
    slot: Option<u32>,
    construct_assigned: &'s mut Vec<(h::FieldId, String)>,
    asserted: &'s mut Vec<(h::FieldId, h::Origin, String)>,
    fields: &'s mut Vec<Field<'a, 'b>>,
    ready_fields: &'s mut Vec<ReadyField<'a, 'b>>,
    object_fields: &'s mut Vec<ObjectField<'a, 'b>>,
    objects: &'s mut ObjectProgram<'a, 'b>,
}

/// The exported variable that carries a parameter or result, when one variable does and the
/// value means the same in a copy: a present scalar or string, or a reference to a Unity object,
/// whose null is its own. The variable's type, its initial value, and whether a reader must turn
/// an absent value into a present one.
///
/// An exported string is a nullable payload whatever its declared type, because anything that
/// writes the variable can leave it null and the program cannot tell (`serialized_strings`), so
/// the variable is `string | null`. The caller this layout serves never writes null; a reader
/// supplies the empty string for it, which no correct caller reaches.
pub(super) fn carried(ty: h::ValueType) -> Option<(h::ValueType, h::FieldInitializer, bool)> {
    match ty.payload {
        Some(h::PayloadKind::Scalar(h::ScalarKind::String)) if !ty.nullable() => Some((
            h::ValueType { null: true, ..ty },
            h::FieldInitializer::Null,
            true,
        )),
        Some(h::PayloadKind::Scalar(kind)) if !ty.nullable() => Some((
            ty,
            h::FieldInitializer::ScalarLiteral(kind, kind.default_initializer()),
            false,
        )),
        Some(h::PayloadKind::Native(h::NativeKind::External(class)))
            if !ty.undefined && class.0.unity_object && !class.0.struct_storage.is_some() =>
        {
            Some((ty, h::FieldInitializer::Null, false))
        }
        _ => None,
    }
}

/// Whether the one variable of a `ty` holds null where the callee never wrote it, though the type
/// has no null: a Unity object, which has no value to stand in.
pub(super) fn breaks_when_unwritten(ty: h::ValueType) -> bool {
    !ty.nullable()
        && !ty.undefined
        && matches!(
            ty.payload,
            Some(h::PayloadKind::Native(h::NativeKind::External(class)))
                if class.0.unity_object && !class.0.struct_storage.is_some()
        )
}

/// How a parameter of an exported method travels. A parameter that may be null cannot use one
/// variable of its scalar type, which cannot hold null, so it uses two: the value and a flag that
/// says whether it is present.
#[derive(Clone)]
pub(super) enum ParameterCarrier {
    /// One variable, as `carried` describes it.
    One(h::ValueType, h::FieldInitializer, bool),
    /// A nullable scalar in two variables: the value, with the literal it holds while absent, and
    /// the flag.
    Presence(h::ScalarKind, h::Literal),
}

/// The suffix of the variable that says whether a nullable scalar parameter is present.
pub(super) const PRESENCE_SUFFIX: &str = "__typeudon_present";

/// The suffix of the variable that says which positions of an array field of a record hold an
/// element: the others are holes.
pub(super) const ELEMENTS_SUFFIX: &str = "__typeudon_elements";

/// The suffix of the column that holds how many elements each record of an array of records
/// has in an array leaf: the leaf's own variables carry all the arrays end to end.
pub(super) const COUNTS_SUFFIX: &str = "__typeudon_counts";

/// The scalars whose default has a literal that a caller can write while the value is absent.
pub(super) fn default_literal(kind: h::ScalarKind) -> Option<h::Literal> {
    Some(match kind {
        h::ScalarKind::Number => h::Literal::Number(0.0),
        h::ScalarKind::Boolean => h::Literal::Boolean(false),
        h::ScalarKind::UdonInt => h::Literal::Int32(0),
        h::ScalarKind::UdonLong => h::Literal::Int64(0),
        h::ScalarKind::UdonUInt => h::Literal::UInt32(0),
        h::ScalarKind::UdonULong => h::Literal::UInt64(0),
        h::ScalarKind::UdonByte => h::Literal::Byte(0),
        _ => return None,
    })
}

/// The variables that carry a parameter, or `None` when the value has no copy that means the same:
/// what `carried` accepts, a string that may be null (its variable is nullable already, so a
/// reader keeps the null), and a scalar that may be null, which takes a value and a presence
/// variable.
pub(super) fn carried_parameter(ty: h::ValueType) -> Option<ParameterCarrier> {
    if let Some((variable, initializer, present)) = carried(ty) {
        return Some(ParameterCarrier::One(variable, initializer, present));
    }
    match ty.payload {
        Some(h::PayloadKind::Scalar(h::ScalarKind::String)) if ty.nullable() && !ty.undefined => {
            Some(ParameterCarrier::One(ty, h::FieldInitializer::Null, false))
        }
        Some(h::PayloadKind::Scalar(kind)) if ty.nullable() && !ty.undefined => {
            default_literal(kind).map(|absent| ParameterCarrier::Presence(kind, absent))
        }
        _ => None,
    }
}

/// The fixed Udon array that crosses a behaviour boundary as the reference itself: both programs
/// then hold one object, as two holders do in Node. Why not `carried`: that also admits record
/// fields and hand-written UdonSharp members, whose exported types do not say that a reference is
/// shared. Why `number` only: the other element kinds have no evidence for this wire, and those
/// with a canonical nullable form publish their absence another way. Whether a null is admitted
/// depends on the direction, so the caller decides it.
pub(super) fn carried_reference(ty: h::ValueType) -> Option<h::NativeArrayKind> {
    match ty.payload {
        Some(h::PayloadKind::NativeArray(kind @ h::NativeArrayKind::Number)) if !ty.undefined => {
            Some(kind)
        }
        _ => None,
    }
}

/// The variables of a scalar or string that may be undefined and is never null (an optional
/// parameter, an optional field of a record): the variable of the present value as `carried`
/// describes it, and the literal it holds while the value is undefined. A presence flag
/// (`PRESENCE_SUFFIX`) says which it is. Why a string does not use its variable's null for this,
/// as a string that may be null does: the two would then be one wire for two meanings.
pub(super) fn carried_optional(
    ty: h::ValueType,
) -> Option<(h::ValueType, h::FieldInitializer, bool, h::Literal)> {
    if !ty.undefined || ty.null {
        return None;
    }
    let present = h::ValueType {
        undefined: false,
        ..ty
    };
    let absent = match present.payload {
        Some(h::PayloadKind::Scalar(h::ScalarKind::String)) => h::Literal::String(String::new()),
        Some(h::PayloadKind::Scalar(kind)) => default_literal(kind)?,
        // A Unity reference has no literal to hold while it is undefined.
        _ => return None,
    };
    let (variable, initializer, coalesce) = carried(present)?;
    Some((variable, initializer, coalesce, absent))
}

/// The type a parameter has on the wire: a defaulted parameter arrives as `undefined` when the
/// caller leaves it out, exactly as a parameter declared optional does, and the method's default
/// then runs.
pub(super) fn wire_type(ty: h::ValueType, defaulted: bool) -> h::ValueType {
    h::ValueType {
        undefined: ty.undefined || defaulted,
        ..ty
    }
}

/// What carries a present JavaScript array across a behaviour boundary: a fixed Udon array of
/// scalars, or the boxed array of host references.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum CarriedArray {
    Scalars(h::NativeArrayKind),
    /// The elements are the array's own boxed backing, copied.
    References(h::ArrayElementKind),
    /// An array of arrays, of any depth: a boxed array of the fixed arrays of the inner arrays'
    /// positions, as UdonSharp types `T[][]`. The element kind is the outer array's.
    Jagged(h::ArrayElementKind),
}

impl CarriedArray {
    /// The element kind of the JavaScript array.
    pub(super) fn element(self) -> h::ArrayElementKind {
        match self {
            Self::Scalars(kind) => h::ArrayElementKind::Scalar(kind.element()),
            Self::References(element) | Self::Jagged(element) => element,
        }
    }
    /// The type of the exported variable of the positions.
    pub(super) fn wire(self) -> h::ValueType {
        match self {
            Self::Scalars(kind) => h::ValueType::native_array(kind),
            Self::References(_) | Self::Jagged(_) => {
                h::ValueType::native(h::NativeKind::External(h::ExternalType(&h::BOXED_ARRAY)))
            }
        }
    }
    /// The type of the exported variable that says which positions hold an element.
    pub(super) fn presence_wire(self) -> h::ValueType {
        match self {
            // `null` where every position holds an element.
            Self::Scalars(_) | Self::References(_) => h::ValueType {
                null: true,
                ..h::ValueType::native_array(h::NativeArrayKind::Boolean)
            },
            // Why never null: the copy of an array of arrays always builds the outer array.
            Self::Jagged(_) => self.wire(),
        }
    }
    /// The copy of a JavaScript array into the presence variable.
    pub(super) fn presence_target(self) -> h::NewTarget {
        match self {
            Self::Scalars(_) | Self::References(_) => h::NewTarget::NativeArrayOfPresence,
            Self::Jagged(_) => h::NewTarget::JaggedPresence,
        }
    }
    /// The copy of a JavaScript array into the positions variable.
    pub(super) fn copy_target(self) -> h::NewTarget {
        match self {
            Self::Scalars(kind) => h::NewTarget::NativeArrayOfElements(kind),
            Self::References(_) => h::NewTarget::BoxedArrayOfElements,
            Self::Jagged(_) => h::NewTarget::JaggedPositions,
        }
    }
    /// The copy of a JavaScript array into the positions variable of a result, read by callers
    /// that may not consult the presence variable.
    pub(super) fn result_target(self) -> h::NewTarget {
        match self {
            Self::Scalars(kind) => h::NewTarget::NativeArrayOfPositions(kind),
            Self::References(_) => h::NewTarget::BoxedArrayOfElements,
            Self::Jagged(_) => h::NewTarget::JaggedPositions,
        }
    }
    /// The fresh JavaScript array built from the positions and presence variables.
    pub(super) fn build_target(self) -> h::NewTarget {
        match self {
            Self::Scalars(kind) => h::NewTarget::ArrayFromNativeElements(kind),
            Self::References(element) => h::NewTarget::ArrayFromBoxedElements(element),
            Self::Jagged(element) => h::NewTarget::ArrayFromJagged(element),
        }
    }
}

/// The variables that carry a present JavaScript array across a behaviour boundary. The kinds
/// are those whose copy in both directions is emitted.
pub(super) fn carried_array(ty: h::ValueType) -> Option<CarriedArray> {
    if ty.nullable() || ty.undefined {
        return None;
    }
    let Some(h::PayloadKind::Array(element)) = ty.payload else {
        return None;
    };
    let kind = match element {
        h::ArrayElementKind::External(_) | h::ArrayElementKind::NullableExternal(_) => {
            return Some(CarriedArray::References(element));
        }
        h::ArrayElementKind::Array(nested) => {
            if nested.has_null_levels() {
                return None;
            }
            let mut inner = nested.element();
            while let h::ArrayElementKind::Array(next) = inner {
                if next.has_null_levels() {
                    return None;
                }
                inner = next.element();
            }
            // The leaves are those a flat array carries.
            let h::ArrayElementKind::Scalar(leaf) = inner else {
                return None;
            };
            return carried_scalars(leaf).map(|_| CarriedArray::Jagged(element));
        }
        h::ArrayElementKind::Scalar(kind) => kind,
        _ => return None,
    };
    carried_scalars(kind).map(CarriedArray::Scalars)
}

/// The fixed Udon array that carries the elements of a scalar kind.
fn carried_scalars(kind: h::ScalarKind) -> Option<h::NativeArrayKind> {
    match kind {
        h::ScalarKind::Number => Some(h::NativeArrayKind::Number),
        h::ScalarKind::Boolean => Some(h::NativeArrayKind::Boolean),
        h::ScalarKind::String => Some(h::NativeArrayKind::String),
        h::ScalarKind::BigInt => Some(h::NativeArrayKind::BigInt),
        h::ScalarKind::UdonInt => Some(h::NativeArrayKind::Int32),
        _ => None,
    }
}

/// The arrays that a record's field may be: an array of arrays is carried as a parameter or a
/// result only, because its copy is not a column of an array of records and a field's leaf has
/// one variable of positions and one of flags, not a tree of them.
pub(super) fn carried_flat_array(ty: h::ValueType) -> Option<CarriedArray> {
    carried_array(ty).filter(|kind| !matches!(kind, CarriedArray::Jagged(_)))
}

/// The name of every parameter that has one, and whether all of them are plain identifiers,
/// which is what the exported variables can carry. A defaulted parameter is carried as an
/// optional one (a presence flag, `carried_optional`) and the entry hands the method `undefined`
/// for it, so the method's own default runs; a rest parameter is carried as its array. Each named
/// parameter advances the layout counters whether or not the method is carried, because the
/// generated names of later methods depend on them.
fn parameter_names<'a>(parameters: &'a FormalParameters<'_>) -> (Vec<&'a str>, bool) {
    let mut names = Vec::new();
    let mut plain = true;
    for parameter in &parameters.items {
        match &parameter.pattern {
            BindingPattern::BindingIdentifier(id) => names.push(id.name.as_str()),
            _ => plain = false,
        }
    }
    if let Some(rest) = &parameters.rest {
        match &rest.rest.argument {
            BindingPattern::BindingIdentifier(id) => names.push(id.name.as_str()),
            _ => plain = false,
        }
    }
    (names, plain)
}

/// An erased root still owns the address. Walk only this receiver's path:
/// the first concrete definition supplies storage, while a constructor store
/// cannot supply a layout start or replace one established above it. A
/// constructed helper can allocate a slot with no initial value when the
/// first concrete definition has an authenticated moved initializer.
fn inherited_storage<'a, 'b>(
    field: &'b PropertyDefinition<'a>,
    chain: &[&'b Class<'a>],
    checked: &check::CheckedSource,
    generated: &crate::tsnormalize::Bindings,
    constructed: bool,
) -> Result<Option<(&'b PropertyDefinition<'a>, &'b Class<'a>)>> {
    let PropertyKey::StaticIdentifier(name) = &field.key else {
        return Ok(Some((field, chain[0])));
    };
    let mut start =
        (field.r#type == PropertyDefinitionType::PropertyDefinition).then_some((field, chain[0]));
    let mut implemented = start.is_some();
    let mut pending = None;
    for &owner in &chain[1..] {
        for member in &owner.body.body {
            let ClassElement::PropertyDefinition(again) = member else {
                continue;
            };
            let PropertyKey::StaticIdentifier(key) = &again.key else {
                continue;
            };
            if again.r#static || key.name != name.name {
                continue;
            }
            let concrete = again.r#type == PropertyDefinitionType::PropertyDefinition;
            let site = SourceOffset(key.span.start);
            if !implemented
                && concrete
                && again.value.is_none()
                && owner
                    .id
                    .as_ref()
                    .is_some_and(|id| generated.moved_initializer(h::ShapeId(id.span.start), site))
            {
                pending = Some((again.as_ref(), owner));
            }
            implemented |= concrete;
            if !checked
                .object_facts
                .parameter_properties
                .contains_key(&site)
                && !generated.parameter_fields.contains_key(&site)
            {
                start = (again.r#type == PropertyDefinitionType::PropertyDefinition)
                    .then_some((again.as_ref(), owner));
            }
            break;
        }
    }
    let storage = start.or_else(|| constructed.then_some(pending).flatten());
    typeudon_hir::ensure_supported!(
        !implemented || storage.is_some(),
        "only literal initialized ordinary instance fields are supported; an abstract field has to be declared by the class that is built"
    );
    Ok(storage)
}

fn scan_field<'a, 'b>(
    scan: ClassScan<'_, 'a, 'b>,
    field: &'b PropertyDefinition<'a>,
) -> Result<()> {
    let ClassScan {
        current_class,
        indexes,
        class,
        checked,
        generated,
        ready_shape,
        has_constructor,
        behaviour_constructor,
        stored,
        selected_entry,
        released,
        names,
        slot,
        construct_assigned,
        asserted,
        fields,
        ready_fields,
        object_fields,
        objects,
    } = scan;
    typeudon_hir::ensure_supported!(
        !field.computed
            && !field.declare
            && !field.r#override
            && field.r#type == PropertyDefinitionType::PropertyDefinition,
        "only literal initialized ordinary instance fields are supported; an abstract field has to be declared by the class that is built"
    );
    let PropertyKey::StaticIdentifier(name) = &field.key else {
        bail!("expected an identifier field name");
    };
    // A constructor that only stores literals is dropped and its literals start the fields.
    let stored_value = stored.get(name.name.as_str()).copied();
    let value: Option<&'b Expression<'a>> = stored_value.or(field.value.as_ref());
    let definite = field.definite && stored_value.is_none();
    let (serialized_name, sync_mode, inspector, sub_behaviour, owner) =
        match serialized_field_name(field, checked)? {
            Some(field) => (
                Some(field.name),
                field.sync_mode,
                field.inspector,
                field.sub_behaviour,
                field.owner,
            ),
            None => (None, None, false, false, false),
        };
    let owner = owner.then(|| owner_class(field)).transpose()?;
    let sub_behaviour = sub_behaviour
        .then(|| sub_behaviour_class(field))
        .transpose()?;
    // The Inspector cannot inject null into such a field: the importer's build validation refuses a stored
    // value that is not one of the choices, so the field keeps its non-null union type.
    let string_choices = checked
        .object_facts
        .field_string_unions
        .get(&SourceOffset(name.span.start))
        .filter(|_| inspector && sync_mode.is_none())
        .cloned();
    typeudon_hir::ensure_supported!(
        !definite || value.is_none(),
        "only literal initialized ordinary instance fields are supported; a definite-assignment assertion cannot have an initializer"
    );
    // An ordinary field that asserts it is assigned first starts from its type's default, which is
    // sound only where no read can come before the assignment (`definite_assignment`), and
    // `JSON.stringify` reads every field it writes.
    // A `!` array or list field arrives here already started from its empty value, and is
    // observed the same way.
    let emptied = generated
        .default_fields
        .contains_key(&SourceOffset(name.span.start));
    let declaration_initialized =
        field.value.is_some() && stored_value.is_none() && slot.is_none() && !definite && !emptied;
    let assigned_first = (definite || emptied)
        && serialized_name.is_none()
        && !current_class.id.as_ref().is_some_and(|id| {
            let shape = h::ShapeId(id.span.start);
            checked.object_facts.json_written_shapes.contains(&shape)
        })
        // The input policy has proved every such field. It did not know the entry the host
        // runs, which the class's own methods do not call.
        && selected_entry
            .filter(|_| in_chain(current_class, class, checked))
            .is_none_or(|entry| {
                crate::definite_assignment::proven_field(indexes, current_class, field, Some(entry))
            });
    typeudon_hir::ensure_supported!(
        !(definite || emptied) || serialized_name.is_some() || assigned_first,
        "only literal initialized ordinary instance fields are supported; a definite-assignment assertion on an ordinary field needs a private field that every method assigns before it reads it, of a class `JSON.stringify` does not write"
    );
    if assigned_first {
        asserted.push((
            h::FieldId(slot.unwrap_or(name.span.start)),
            h::Origin {
                start: current_class.span.start,
                end: current_class.span.end,
            },
            name.name.to_string(),
        ));
    }
    if serialized_name.is_some() {
        check_serialized_field(
            current_class,
            class,
            checked,
            ready_shape,
            has_constructor,
            SourceOffset(name.span.start),
            sync_mode,
            inspector,
            string_choices.is_none(),
            value.is_some(),
        )?;
    }
    if field.r#static {
        typeudon_hir::ensure_supported!(
            value.is_some(),
            "static fields require explicit initializers"
        );
        return Ok(());
    }
    names.insert(h::MemberName::Property(name.name.to_string()));
    let slot = slot.unwrap_or(name.span.start);
    if let Some(parent) = ready_shape
        && matches!(value, Some(Expression::NewExpression(_)))
        && let Some(child) = checked
            .object_facts
            .object_field_shapes
            .get(&SourceOffset(name.span.start))
    {
        objects
            .construction_edges
            .entry(parent)
            .or_default()
            .push(*child);
    }
    // Explicit constructors initialize reference fields through the same
    // checked value slots and Ready transition as other field types.
    // Only implicit children belong to the persistent bootstrap path.
    if !has_constructor
        && !(behaviour_constructor && value.is_none())
        // A `!` field holds a reference that the program assigns, not a child that is built here.
        && !(definite && serialized_name.is_none())
        && let Some(shape) = checked
            .object_facts
            .object_field_shapes
            .get(&SourceOffset(name.span.start))
    {
        persistent_object_field(
            current_class,
            class,
            checked,
            generated,
            ready_shape,
            *shape,
            value,
            slot,
            ready_fields,
            objects,
        )?;
        return Ok(());
    }
    let ty = field_value_type(checked, generated, SourceOffset(name.span.start))
        .ok_or_else(|| anyhow::anyhow!("field lacks a checked value type"))?;
    if has_constructor {
        if ready_shape.is_some() {
            ready_fields.push(catalog::ReadyField::ConstructedValue {
                identity: slot,
                ty,
                mutable: assignable(field, name, released, current_class, checked),
            });
        }
        object_fields.push(catalog::ObjectField {
            identity: slot,
            ty,
            initializer: value,
            assigned_later: definite
                && matches!(
                    ty.payload,
                    Some(h::PayloadKind::Object(_) | h::PayloadKind::View(_))
                ),
        });
        return Ok(());
    }
    let initializer = starting_value(StartingValue {
        class,
        field,
        checked,
        generated,
        value,
        ty,
        slot,
        definite,
        serialized: serialized_name.is_some(),
        behaviour_constructor,
        construct_assigned: &mut *construct_assigned,
    })?;
    // An exact literal enters Single storage unchanged whether or not the Inspector can replace it.
    let initializer = if ty == h::ValueType::plain(h::ScalarKind::Single) {
        serialized_single_default(initializer)?
    } else {
        initializer
    };
    check_field_initializer(
        &initializer,
        ty,
        serialized_name.is_some(),
        definite
            || construct_assigned
                .last()
                .is_some_and(|(field, _)| field.0 == slot),
        sync_mode,
        &string_choices,
    )?;
    let mutable = assignable(field, name, released, current_class, checked)
        || sub_behaviour.is_some()
        || owner.is_some();
    let lowered_field = catalog::Field {
        identity: slot,
        serialized_name,
        sub_behaviour,
        owner,
        string_choices,
        sync_mode,
        ty,
        initializer,
        declaration_initialized,
        mutable,
    };
    if ready_shape.is_some() {
        typeudon_hir::ensure_supported!(
            !ty.nullable()
                && matches!(
                    lowered_field.initializer,
                    catalog::FieldInitializer::ScalarLiteral(_, _)
                ),
            "ready object fields require plain primitive literal initializers"
        );
        ready_fields.push(catalog::ReadyField::Scalar(lowered_field));
    } else {
        fields.push(lowered_field);
    }
    Ok(())
}

/// The type of the value a field holds.
fn field_value_type(
    checked: &check::CheckedSource,
    generated: &crate::tsnormalize::Bindings,
    name: SourceOffset,
) -> Option<h::ValueType> {
    // A `!` field started from an empty value carries the type the normalization recorded.
    generated
        .default_fields
        .get(&name)
        .copied()
        .or_else(|| checked.object_facts.field_types.get(&name).copied())
        .or_else(|| {
            checked
                .object_facts
                .object_field_shapes
                .get(&name)
                .map(|shape| crate::hir::ValueType::object(*shape))
        })
}

/// Whether the field `name` of `class` can start from `value`: the answer of the lowering of a
/// field that declares that value.
fn holds_starting_value<'a, 'b>(
    class: &Class<'_>,
    checked: &check::CheckedSource,
    generated: &crate::tsnormalize::Bindings,
    name: &str,
    value: &'b Expression<'a>,
    preserve_declared_start: bool,
) -> bool {
    class.body.body.iter().any(|element| {
        let ClassElement::PropertyDefinition(field) = element else {
            return false;
        };
        let PropertyKey::StaticIdentifier(key) = &field.key else {
            return false;
        };
        let offset = SourceOffset(key.span.start);
        // Why not a field that holds a project object: it starts from a construction
        // (`persistent_object_field`), which no constant is.
        key.name == name
            && (!preserve_declared_start || field.value.is_none())
            && !checked
                .object_facts
                .object_field_shapes
                .contains_key(&offset)
            && field_value_type(checked, generated, offset)
                .is_some_and(|ty| field_initializer(value, checked, ty, generated).is_ok())
    })
}

/// What `starting_value` reads of a field.
struct StartingValue<'s, 'a, 'b> {
    class: &'b Class<'a>,
    field: &'b PropertyDefinition<'a>,
    checked: &'b check::CheckedSource,
    generated: &'s crate::tsnormalize::Bindings,
    value: Option<&'b Expression<'a>>,
    ty: h::ValueType,
    slot: u32,
    definite: bool,
    serialized: bool,
    behaviour_constructor: bool,
    construct_assigned: &'s mut Vec<(h::FieldId, String)>,
}

/// The value the slot of a field of the behaviour holds before the program runs.
fn starting_value<'a, 'b>(
    start: StartingValue<'_, 'a, 'b>,
) -> Result<catalog::FieldInitializer<'a, 'b>> {
    let StartingValue {
        class,
        field,
        checked,
        generated,
        value,
        ty,
        slot,
        definite,
        serialized,
        behaviour_constructor,
        construct_assigned,
    } = start;
    let PropertyKey::StaticIdentifier(name) = &field.key else {
        bail!("expected an identifier field name");
    };
    Ok(match value {
        // The `[]` or list the normalization wrote is evaluated as a runtime initializer.
        Some(expression)
            if generated
                .default_fields
                .contains_key(&SourceOffset(name.span.start)) =>
        {
            catalog::FieldInitializer::Runtime(expression, ty)
        }
        Some(expression) => {
            check_this_read(class, expression, checked, ty)?;
            field_initializer(expression, checked, ty, generated)?
        }
        // A field the constructor assigns starts from the zero of its type: the original type-checked,
        // so the body (which runs before the first event) assigns it before anything reads it.
        // A reference the constructor assigns has no zero. Its slot starts as `null`, and the
        // stage after lowering proves that nothing reads it before the store.
        None if behaviour_constructor
            && !field.r#static
            && !field.declare
            && !field.optional
            && !definite
            && field.decorators.is_empty()
            && matches!(
                field.accessibility,
                Some(TSAccessibility::Private | TSAccessibility::Protected)
            )
            // A class is held as an object, a view of one, or a handle of a behaviour.
            && matches!(
                ty.payload,
                Some(
                    h::PayloadKind::Object(_) | h::PayloadKind::View(_) | h::PayloadKind::Native(_)
                )
            )
            && !ty.null
            && !ty.undefined =>
        {
            construct_assigned.push((h::FieldId(slot), name.name.to_string()));
            catalog::FieldInitializer::Null
        }
        None if behaviour_constructor
            && !field.r#static
            && !field.declare
            && !field.optional
            && !definite
            && field.decorators.is_empty() =>
        {
            typeudon_hir::ensure_supported!(
                checked
                    .object_facts
                    .zero_start_fields
                    .contains(&SourceOffset(name.span.start)),
                "a behaviour constructor leaves `{}` without a starting value, and its type has none to start from: give the field one in its declaration",
                name.name
            );
            match inspector_default(ty)? {
                // The field is read as a string wherever the constructor has not assigned it.
                catalog::FieldInitializer::Null => {
                    catalog::FieldInitializer::ScalarLiteral(h::ScalarKind::String, String::new())
                }
                zero => zero,
            }
        }
        // A reference the program assigns before anything reads it: its slot starts as `null`,
        // which nothing observes.
        None if definite
            && !serialized
            && matches!(
                ty.payload,
                Some(h::PayloadKind::Object(_) | h::PayloadKind::View(_))
            ) =>
        {
            catalog::FieldInitializer::Null
        }
        None if definite => {
            let default = inspector_default(ty)?;
            // The default of an ordinary field is never read, so a scalar literal or the null of a
            // string, a typed array or a Unity object stands in for the missing value.
            typeudon_hir::ensure_supported!(
                serialized
                    || matches!(
                        default,
                        catalog::FieldInitializer::ScalarLiteral(_, _)
                            | catalog::FieldInitializer::Null
                    ),
                "a definite-assignment assertion on an ordinary field is supported for a number, boolean, integer, string, typed array or Unity object field"
            );
            default
        }
        None => catalog::FieldInitializer::Undefined,
    })
}

/// A field that holds a nested object the behaviour keeps: its construction and where it is listed.
#[allow(clippy::too_many_arguments)]
fn persistent_object_field<'a, 'b>(
    current_class: &Class<'_>,
    class: &Class<'_>,
    checked: &check::CheckedSource,
    generated: &crate::tsnormalize::Bindings,
    ready_shape: Option<h::ShapeId>,
    shape: h::ShapeId,
    value: Option<&'b Expression<'a>>,
    identity: u32,
    ready_fields: &mut Vec<ReadyField<'a, 'b>>,
    objects: &mut ObjectProgram<'a, 'b>,
) -> Result<()> {
    typeudon_hir::ensure_supported!(
        in_chain(current_class, class, checked) || ready_shape.is_some(),
        "nested objects require a Ready helper layout"
    );
    let initializer = match value {
        Some(Expression::NewExpression(new)) => {
            typeudon_hir::ensure_supported!(
                new.type_arguments.is_none()
                    && ((new.arguments.is_empty()
                        && checked
                            .object_facts
                            .object_new_shapes
                            .get(&InstancePosition::from_oxc(new.span.start))
                            == Some(&shape))
                        || (in_chain(current_class, class, checked)
                            && checked.project_calls.constructor_calls.contains_key(
                                &typeudon_frontend_registration::site::Site::of_oxc_new(new)
                            ))),
                "object field requires its exact constructor"
            );
            // The retained root has its actual checked construction even when
            // the constructor is the implicit Ready layout.
            (ready_shape.is_none()
                || checked
                    .project_calls
                    .constructor_calls
                    .contains_key(&typeudon_frontend_registration::site::Site::of_oxc_new(new))
                || generated.default_constructors.contains(&shape))
            .then_some(value.unwrap())
        }
        Some(value)
            if ready_shape.is_none()
                && checked
                    .erased
                    .early_owner_fields
                    .get(&h::FieldId(identity))
                    .is_some_and(|root| {
                        root.helper == shape
                            && root.factory.is_some()
                            && class
                                .id
                                .as_ref()
                                .is_some_and(|id| root.owner == h::ShapeId(id.span.start))
                    }) =>
        {
            // Preserve the actual certified factory invocation for the same
            // lowered persistent construction proof; this is not a Ready layout.
            Some(value)
        }
        _ => typeudon_hir::bail_unsupported!("object fields require direct construction"),
    };
    let object = catalog::PersistentObject {
        identity,
        shape,
        initializer,
    };
    if ready_shape.is_some() {
        ready_fields.push(catalog::ReadyField::Object(object));
    } else {
        objects.persistent.push(object);
    }
    Ok(())
}

/// The rules for a serialized (Inspector or synced) field's type and storage.
#[allow(clippy::too_many_arguments)]
fn check_serialized_field(
    current_class: &Class<'_>,
    class: &Class<'_>,
    checked: &check::CheckedSource,
    ready_shape: Option<h::ShapeId>,
    has_constructor: bool,
    offset: SourceOffset,
    sync_mode: Option<h::SyncMode>,
    inspector: bool,
    no_choices: bool,
    has_value: bool,
) -> Result<()> {
    typeudon_hir::ensure_supported!(
        in_chain(current_class, class, checked) && ready_shape.is_none() && !has_constructor,
        "serialized fields require the behavior instance without a constructor"
    );
    let serialized_ty = checked
        .object_facts
        .field_types
        .get(&offset)
        .copied()
        .ok_or_else(|| {
            typeudon_hir::Unsupported::reject(
                "serialized field type has no supported Inspector storage representation"
                    .to_string(),
            )
        })?;
    typeudon_hir::ensure_supported!(
        !matches!(serialized_ty.payload, Some(h::PayloadKind::Mixed(_))),
        "a field of a union of primitive kinds cannot be shown in the Inspector: the Inspector holds one primitive type per field; declare it `private` or use one kind"
    );
    typeudon_hir::ensure_supported!(
        !(no_choices && checked.object_facts.narrowed_fields.contains(&offset)),
        "a serialized or synced field cannot be typed as a literal, a union of literals or an enum, because its exported variable can be set to any value of the storage type; declare it `number`, `string` (`string | null` with @SerializeField) or `boolean` and check the value in code. Only a `private` or `protected` unsynced @SerializeField typed as a non-null union of string literals is exported with its choices"
    );
    let synced_native_array = sync_mode.is_some()
        && matches!(serialized_ty.payload, Some(h::PayloadKind::NativeArray(_)));
    let synced_array = sync_mode.is_some() && synced_array_kind(serialized_ty).is_some();
    typeudon_hir::ensure_supported!(
        !(sync_mode.is_some() && matches!(serialized_ty.payload, Some(h::PayloadKind::Array(_))))
            || synced_array,
        "synced JavaScript arrays require a non-null, defined number, boolean or string array"
    );
    typeudon_hir::ensure_supported!(
        !synced_array || (!inspector && has_value),
        "synced JavaScript arrays require an initializer and cannot use @SerializeField"
    );
    typeudon_hir::ensure_supported!(
        !synced_array || sync_mode == Some(h::SyncMode::None),
        "synced JavaScript arrays cannot use scalar interpolation modes"
    );
    typeudon_hir::ensure_supported!(
        !(synced_native_array && (serialized_ty.nullable() || serialized_ty.undefined)),
        "synced native arrays require a non-null, defined array type",
    );
    typeudon_hir::ensure_supported!(
        !(synced_native_array && inspector),
        "a native array has no Inspector storage; drop @SerializeField and let the program create it"
    );
    typeudon_hir::ensure_supported!(
        !synced_native_array,
        "synced native arrays cannot preserve incoming values during initialization"
    );
    if !synced_array {
        serialized_field_type(serialized_ty, inspector && no_choices)?;
    }
    typeudon_hir::ensure_supported!(
        sync_mode.is_none()
            || !matches!(serialized_ty.payload, Some(h::PayloadKind::TypedArray(_))),
        "serialized byte arrays cannot be synced"
    );
    typeudon_hir::ensure_supported!(
        sync_mode.is_none()
            || !matches!(
                serialized_ty.payload,
                Some(
                    h::PayloadKind::Native(h::NativeKind::External(_))
                        | h::PayloadKind::ExternalArray(..)
                )
            ),
        "Unity object references cannot be synced"
    );
    Ok(())
}

/// A field initializer that reads `this.<field>` reads a field of the same type. Which fields it
/// may read is `check_runtime_field_calls`'s to decide, on the lowered program.
fn check_this_read(
    class: &Class<'_>,
    expression: &Expression<'_>,
    checked: &check::CheckedSource,
    ty: h::ValueType,
) -> Result<()> {
    if let Some(member) = this_member(expression) {
        let declared = class.body.body.iter().find_map(|element| match element {
            ClassElement::PropertyDefinition(property)
                if !property.r#static
                    && property_name(&property.key)
                        .is_some_and(|name| name == member.property.name) =>
            {
                Some(property)
            }
            _ => None,
        });
        // A name that is no field of the class is a host member, which its own
        // initializer rules decide.
        if let Some(source) = declared {
            let source_type = checked
                .object_facts
                .field_types
                .get(&SourceOffset(source.key.span().start))
                .copied()
                .or_else(|| {
                    checked
                        .object_facts
                        .object_field_shapes
                        .get(&SourceOffset(source.key.span().start))
                        .map(|shape| crate::hir::ValueType::object(*shape))
                });
            // Why the shapes are compared: a source of another shape would be read through
            // the layout of this field's record.
            typeudon_hir::ensure_supported!(
                source_type.is_some_and(|source_type| source_type.payload == ty.payload
                    && (!source_type.null || ty.null)
                    && (!source_type.undefined || ty.undefined)),
                "a field initializer reads `this.{}` only for a field of the same record type",
                member.property.name
            );
        }
    }
    Ok(())
}

/// The checks on the initializer a field ended with, against its type and storage.
fn check_field_initializer(
    initializer: &catalog::FieldInitializer<'_, '_>,
    ty: h::ValueType,
    serialized: bool,
    definite: bool,
    sync_mode: Option<h::SyncMode>,
    string_choices: &Option<Vec<Vec<u16>>>,
) -> Result<()> {
    // A Unity object field's null! initializer is a placeholder for the inspector's assignment.
    let inspector_object = serialized
        && matches!(initializer, catalog::FieldInitializer::Null)
        && matches!(
            ty.payload,
            Some(
                h::PayloadKind::Native(h::NativeKind::External(_))
                    | h::PayloadKind::ExternalArray(..)
            )
        );
    // The null of an ordinary field that is assigned before it is read is never observed either.
    let assigned_placeholder =
        definite && !serialized && matches!(initializer, catalog::FieldInitializer::Null);
    typeudon_hir::ensure_supported!(
        inspector_object || assigned_placeholder || ty.accepts(initializer.value_type()),
        "field initializer does not match its checked scalar type"
    );
    if serialized && !(sync_mode.is_some() && synced_array_kind(ty).is_some()) {
        typeudon_hir::ensure_supported!(
            matches!(
                initializer,
                catalog::FieldInitializer::ScalarLiteral(_, _)
                    | catalog::FieldInitializer::LoneSurrogateString(_)
                    | catalog::FieldInitializer::Null
            ),
            "serialized fields require an explicit literal or null initializer"
        );
    }
    // A string-union field starts only from one of its literals.
    if let Some(choices) = &string_choices {
        typeudon_hir::ensure_supported!(
            matches!(
                &initializer,
                catalog::FieldInitializer::ScalarLiteral(h::ScalarKind::String, text)
                    if choices.contains(&text.encode_utf16().collect::<Vec<_>>())
            ),
            "a string-union field needs a default that is one of its choices"
        );
    }
    Ok(())
}

/// Whether a store to the field is allowed once the object is built, which a readonly field
/// allows only where the class releases it, a mutable interface member reaches it or the class
/// is part of a hierarchy (see `in_a_hierarchy`).
fn assignable(
    field: &PropertyDefinition<'_>,
    name: &IdentifierName<'_>,
    released: &HashSet<&str>,
    class: &Class<'_>,
    checked: &check::CheckedSource,
) -> bool {
    !field.readonly
        || released.contains(name.name.as_str())
        || checked
            .view_facts
            .view_written
            .contains(&SourceOffset(name.span.start))
        || in_a_hierarchy(class, checked)
}

/// Whether the class that declares a field is a base or has one.
///
/// Why a readonly field of such a class is written as mutable: its constructor runs as a method
/// of the class below, or after the call of the base's constructor, on an object that already
/// has the layout of the class that is built, and a store to a readonly place is refused there.
/// TypeScript has already accepted the store, which it allows in the constructor only.
fn in_a_hierarchy(class: &Class<'_>, checked: &check::CheckedSource) -> bool {
    class.id.as_ref().is_some_and(|id| {
        let shape = crate::hir::ShapeId(id.span.start);
        checked.object_facts.class_extends.contains_key(&shape)
            || checked
                .object_facts
                .class_extends
                .values()
                .any(|base| *base == shape)
    })
}

/// Whether `current` is the selected class or a class above it in its chain: the members of both
/// make up the one behaviour that runs.
fn in_chain(current: &Class<'_>, class: &Class<'_>, checked: &check::CheckedSource) -> bool {
    std::ptr::eq(current, class)
        || current.id.as_ref().is_some_and(|id| {
            checked
                .object_facts
                .chain_bases
                .get(&h::ShapeId(id.span.start))
                .is_some_and(|leaf| {
                    class
                        .id
                        .as_ref()
                        .is_some_and(|own| leaf.0 == own.span.start)
                })
        })
}

#[derive(Clone, Copy)]
struct MethodExposure {
    public: bool,
    scheduled: bool,
    private_without_host_entry: bool,
}
impl MethodExposure {
    fn of(
        method: &MethodDefinition<'_>,
        name: &IdentifierName<'_>,
        scheduled: &HashSet<String>,
    ) -> Self {
        // An omitted modifier is public, and a private member can still have a host
        // entry when it answers an event or is scheduled by its own name.
        let public = matches!(method.accessibility, None | Some(TSAccessibility::Public));
        let scheduled = scheduled.contains(name.name.as_str());
        let private_without_host_entry =
            matches!(method.accessibility, Some(TSAccessibility::Private))
                && !scheduled
                && h::Event::from_method(name.name.as_str()).is_none();
        Self {
            public,
            scheduled,
            private_without_host_entry,
        }
    }
}

/// The wrapper names, offers and exports of one method of the selected class: what the host and
/// the interfaces see of it.
#[allow(clippy::too_many_arguments)]
fn expose_method(
    class: &Class<'_>,
    checked: &check::CheckedSource,
    options: &CompileOptions<'_>,
    generated: &crate::tsnormalize::Bindings,
    exposure: MethodExposure,
    method: &MethodDefinition<'_>,
    name: &IdentifierName<'_>,
    identity: u32,
    signature: &check::MethodSignature,
    erased: bool,
    has_event: bool,
    layout: &mut ExportLayout,
    offers: &mut HashMap<h::MemberName, Offer>,
    unexported: &mut Vec<h::UnexportedMethod>,
    exports: &mut Vec<catalog::ExportedMethod>,
) -> Result<()> {
    let original = checked
        .object_facts
        .original_parameter_names
        .get(&SourceOffset(identity));
    let (names, plain) = match original {
        // A method that lost a parameter of its own type is never an entry.
        Some(names) => (names.iter().map(String::as_str).collect(), false),
        None => parameter_names(&method.value.params),
    };
    let exported = layout
        .get(method.r#static, name.name.as_str())
        .cloned()
        .unwrap_or_else(|| {
            layout.count(
                name.name.as_str(),
                !signature.parameters.is_empty() || original.is_some(),
                names.iter().copied(),
                signature.return_kind != check::ReturnKind::Void,
            )
        });
    let label = exported.label;
    let mut parameters = exported.parameters;
    for position in exported.patterns {
        if plain && position <= parameters.len() && position < names.len() {
            parameters.insert(position, layout.parameter(names[position]));
        }
    }
    let named = (plain && parameters.len() == names.len()).then_some(parameters);
    let result = exported.result;
    // Only a method whose every parameter and result one variable carries has an
    // entry; the others are not candidates, so they cannot be the only entry of a
    // program or a target that a scheduled event may name.
    let wire_types: Vec<_> = signature
        .parameters
        .iter()
        .zip(
            method
                .value
                .params
                .items
                .iter()
                .map(|parameter| parameter.initializer.is_some())
                .chain(std::iter::repeat(false)),
        )
        .map(|(parameter, defaulted)| wire_type(parameter.ty, defaulted))
        .collect();
    let carried_signature = named.is_some()
        && wire_types
            .iter()
            .all(|ty| record_arguments::layout(&checked.object_facts, *ty).is_some())
        && match signature.return_kind {
            check::ReturnKind::Void => true,
            check::ReturnKind::Value(ty) => {
                record_arguments::result_layout(&checked.object_facts, ty).is_some()
            }
            check::ReturnKind::Async(None) => true,
            // An async root drops the value, so only a sub-behaviour's result is carried.
            check::ReturnKind::Async(Some(ty)) => {
                !host::is_sub_behaviour(class, checked)
                    || matches!(ty.payload, None | Some(h::PayloadKind::Scalar(_)))
            }
        };
    // A required interface input never requests the handler's default. Keep the
    // presence-aware class wire above intact, including for omitted direct calls.
    let defaulted = method
        .value
        .params
        .items
        .iter()
        .any(|p| p.initializer.is_some());
    let plain_signature = named.is_some()
        && !matches!(signature.return_kind, check::ReturnKind::Async(_))
        && method.value.params.rest.is_none()
        && (!defaulted
            || (signature.return_kind == check::ReturnKind::Void
                && super::number_slots::number_inputs(signature)));
    // TypeScript leaves a method public unless it says otherwise, and Node lets any
    // caller call it, so a method without a modifier is exported like `public`.
    let public = exposure.public;
    // A label that starts with an underscore would be taken for an Udon event, and
    // one that is an event's name already has its own entry.
    let named_candidate = !method.r#static
        && (h::Event::from_method(name.name.as_str()).is_none()
            || (name.name != "Start" && !has_event))
        && !name.name.starts_with('_')
        && !generated.getter_methods.contains(&SourceOffset(identity));
    // A method that is not public stays unexported, so no other program can name
    // it, unless this class schedules it by name.
    // Why an async root carries no result: the host gets no value from a call that completes
    // later, so the wrapper reports only how the Promise settled and drops what it holds.
    // Compiled callers call the method itself and await its value.
    let async_root = named_candidate
        && public
        && !host::is_sub_behaviour(class, checked)
        && matches!(signature.return_kind, check::ReturnKind::Async(_))
        && carried_signature
        && signature
            .parameters
            .iter()
            .all(|p| matches!(p.ty.payload, None | Some(h::PayloadKind::Scalar(_))));
    let async_peer = named_candidate
        && public
        && host::is_sub_behaviour(class, checked)
        && matches!(signature.return_kind, check::ReturnKind::Async(_))
        && carried_signature
        && method.value.params.rest.is_none()
        && signature
            .parameters
            .iter()
            .all(|p| matches!(p.ty.payload, None | Some(h::PayloadKind::Scalar(_))));
    let candidate = named_candidate
        && (public || exposure.scheduled)
        && (!method.value.r#async || async_root || async_peer);
    let offerable = candidate && !erased;
    // Why the options are not part of what a method offers: a call that hands the
    // program's own handle over asks whether the wrappers would exist, in every
    // compilation of the class.
    let exportable = options.all_events && options.method_name.is_none() && offerable;
    let reportable = options.all_events && options.method_name.is_none() && candidate;
    if offerable && plain_signature {
        offers.insert(
            generated.member_name(name),
            if carried_signature {
                Offer::Carried {
                    method: identity,
                    wire_types: if defaulted {
                        signature.parameters.iter().map(|p| p.ty).collect()
                    } else {
                        wire_types.clone()
                    },
                    returns: signature.return_kind != check::ReturnKind::Void,
                    defaulted,
                }
            } else {
                Offer::Uncarried
            },
        );
    }
    if reportable
        && !carried_signature
        && !matches!(signature.return_kind, check::ReturnKind::Async(_))
    {
        let reason = match &named {
            None if erased => {
                "a parameter has the behaviour's own type, which no exported variable carries"
                    .to_owned()
            }
            None => {
                "a parameter is not a plain identifier, which has no single variable to carry it"
                    .to_owned()
            }
            Some(_) => wire_types
                .iter()
                .enumerate()
                .find(|(_, ty)| record_arguments::layout(&checked.object_facts, **ty).is_none())
                .map_or_else(
                    || "its result type is not carried by an exported variable".to_owned(),
                    |(index, _)| {
                        format!(
                            "parameter `{}` has a type no exported variable carries",
                            names[index]
                        )
                    },
                ),
        };
        unexported.push(h::UnexportedMethod {
            identity,
            name: name.name.to_string(),
            export_label: label.clone(),
            interface_prefix: None,
            reason,
        });
    }
    if exportable && carried_signature {
        exports.push(catalog::ExportedMethod {
            owner_reference: None,
            nominal: None,
            interface: None,
            name: name.name.to_string(),
            label: if async_peer {
                format!("{}{label}", h::ASYNC_PEER_PREFIX)
            } else {
                label
            },
            method: identity,
            parameters: named,
            wire_types,
            result: if async_root { None } else { result },
            async_root,
            async_peer,
        });
    }
    Ok(())
}

/// The classes `current_class` extends, outermost first: their fields come first in its layout.
fn inherited_bases<'a, 'b>(
    program: &'b Program<'a>,
    current_class: &Class<'_>,
    checked: &check::CheckedSource,
) -> Result<Vec<&'b Class<'a>>> {
    let mut inherited_fields: Vec<&Class<'a>> = Vec::new();
    let mut inherited = current_class
        .id
        .as_ref()
        .map(|id| h::ShapeId(id.span.start));
    while let Some(base) =
        inherited.and_then(|shape| checked.object_facts.class_extends.get(&shape).copied())
    {
        let Some(base_class) = program.body.iter().find_map(|statement| match statement {
            Statement::ClassDeclaration(candidate)
                if candidate
                    .id
                    .as_ref()
                    .is_some_and(|id| h::ShapeId(id.span.start) == base) =>
            {
                Some(candidate.as_ref())
            }
            _ => None,
        }) else {
            bail!("the base class of a helper class is declared in the program");
        };
        inherited_fields.insert(0, base_class);
        inherited = Some(base);
    }
    Ok(inherited_fields)
}

/// Whether the selected class declares a synced array field.
fn has_synced_array(
    current_class: &Class<'_>,
    class: &Class<'_>,
    checked: &check::CheckedSource,
) -> bool {
    in_chain(current_class, class, checked)
        && current_class.body.body.iter().any(|member| {
            let ClassElement::PropertyDefinition(field) = member else {
                return false;
            };
            let PropertyKey::StaticIdentifier(name) = &field.key else {
                return false;
            };
            matches!(
                serialized_field_name(field, checked),
                Ok(Some(SerializedField {
                    sync_mode: Some(_),
                    ..
                }))
            ) && checked
                .object_facts
                .field_types
                .get(&SourceOffset(name.span.start))
                .is_some_and(|ty| synced_array_kind(*ty).is_some())
        })
}

/// The names of the events the classes of the chain schedule.
fn scheduled_names(
    program: &Program<'_>,
    class: &Class<'_>,
    checked: &check::CheckedSource,
) -> HashSet<String> {
    let mut scheduled = HashSet::default();
    for statement in &program.body {
        if let Statement::ClassDeclaration(current) = statement
            && in_chain(current, class, checked)
        {
            scheduled.extend(super::calls::events::scheduled_event_names(
                current, checked,
            ));
        }
    }
    scheduled
}

/// The `declare` fields of the chain that its subclasses release.
fn released_fields<'b>(
    program: &'b Program<'_>,
    class: &Class<'_>,
    checked: &check::CheckedSource,
) -> HashSet<&'b str> {
    program
        .body
        .iter()
        .filter_map(|statement| match statement {
            Statement::ClassDeclaration(candidate) if in_chain(candidate, class, checked) => {
                Some(candidate.as_ref())
            }
            _ => None,
        })
        .flat_map(|chain_class| &chain_class.body.body)
        .filter_map(|member| match member {
            ClassElement::PropertyDefinition(field)
                if field.declare && !field.readonly && !field.r#static =>
            {
                match &field.key {
                    PropertyKey::StaticIdentifier(name) => Some(name.name.as_str()),
                    _ => None,
                }
            }
            _ => None,
        })
        .collect()
}

/// What the classes of a chain have contributed so far, in the order `collect_classes` reads them.
struct Collected<'a, 'b> {
    inventory: ClassInventory<'a, 'b>,
    offers: HashMap<h::MemberName, Offer>,
    layout: ExportLayout,
    body_above: bool,
    declared: HashMap<h::MemberName, u32>,
    layout_parameters: HashMap<u32, (Vec<check::ParameterSignature>, Vec<bool>)>,
    field_roots: HashMap<String, u32>,
}

/// What one class of the chain accumulates while its members are read.
struct ClassState<'a, 'b> {
    ready_fields: Vec<ReadyField<'a, 'b>>,
    names: HashSet<h::MemberName>,
    /// The slot of each field a base declares, by name: a field of this class that declares one
    /// again stands in it.
    slots: HashMap<&'a str, u32>,
    object_fields: Vec<ObjectField<'a, 'b>>,
    constructor_identity: Option<u32>,
}

/// What reading a member of one class of the chain depends on.
#[derive(Clone, Copy)]
struct MemberCtx<'s, 'a, 'b> {
    class: &'b Class<'a>,
    checked: &'b check::CheckedSource,
    options: &'s CompileOptions<'s>,
    optional_parameters: &'s HashSet<SourceOffset>,
    generated: &'b crate::tsnormalize::Bindings,
    default_signature: &'b check::MethodSignature,
    released: &'s HashSet<&'b str>,
    scheduled: &'s HashSet<String>,
    current_class: &'b Class<'a>,
    indexes: &'s ClassIndexes<'b, 'a>,
    statics_only: bool,
    ready_shape: Option<h::ShapeId>,
    has_constructor: bool,
    behaviour_constructor: bool,
    literal_stores: bool,
    stored: &'s HashMap<&'b str, &'b Expression<'a>>,
    has_synced_array: bool,
}

/// One member of a class of the chain: a field, a constructor or a method.
fn collect_member<'a, 'b>(
    acc: &mut Collected<'a, 'b>,
    st: &mut ClassState<'a, 'b>,
    ctx: &MemberCtx<'_, 'a, 'b>,
    member: &'b ClassElement<'a>,
) -> Result<()> {
    // Why only a plain instance member is passed over: a static block, a computed name
    // and a decorator run when the class is declared, instance or not, so they go on to
    // the checks below.
    if ctx.statics_only
        && match member {
            ClassElement::MethodDefinition(method) => {
                !method.r#static && !method.computed && method.decorators.is_empty()
            }
            ClassElement::PropertyDefinition(field) => {
                !field.r#static && !field.computed && field.decorators.is_empty()
            }
            _ => false,
        }
    {
        return Ok(());
    }
    if let ClassElement::PropertyDefinition(field) = member {
        // Why an abstract field has no slot: the class that implements it declares the field.
        if field.r#type == PropertyDefinitionType::TSAbstractPropertyDefinition {
            return Ok(());
        }
        return collect_field(acc, st, ctx, field);
    }
    let ClassElement::MethodDefinition(method) = member else {
        typeudon_hir::bail_unsupported!(
            "{}",
            match member {
                ClassElement::AccessorProperty(_) =>
                    "`accessor` fields are unsupported: declare an ordinary field, or write `get` and `set` methods",
                ClassElement::StaticBlock(_) =>
                    "`static {}` blocks are unsupported: initialize the value where the static field is declared",
                ClassElement::TSIndexSignature(_) =>
                    "index signatures in a class are unsupported: keep the entries in a `Map` or a record field",
                _ => "this class member is unsupported: declare a field or a method",
            }
        );
    };
    if method.kind == MethodDefinitionKind::Constructor {
        return collect_constructor(acc, st, ctx, method);
    }
    collect_method(acc, st, ctx, method)
        .map_err(|error| super::located(error, "method", method.span))
}

fn collect_field<'a, 'b>(
    acc: &mut Collected<'a, 'b>,
    st: &mut ClassState<'a, 'b>,
    ctx: &MemberCtx<'_, 'a, 'b>,
    field: &'b PropertyDefinition<'a>,
) -> Result<()> {
    let MemberCtx {
        class,
        checked,
        options,
        generated,
        released,
        current_class,
        indexes,
        ready_shape,
        has_constructor,
        behaviour_constructor,
        stored,
        ..
    } = *ctx;
    let body_above = acc.body_above;
    let Collected {
        inventory:
            ClassInventory {
                fields,
                objects,
                below_body,
                construct_assigned,
                asserted,
                field_aliases,
                ..
            },
        field_roots,
        ..
    } = acc;
    let ClassState {
        ready_fields,
        names,
        slots,
        object_fields,
        ..
    } = st;
    {
        // A field that declares one of a base again stands in the base's slot, whose starting
        // value the scan of the base took from this declaration.
        if !field.r#static
            && let PropertyKey::StaticIdentifier(name) = &field.key
            && let Some(&root) = slots.get(name.name.as_str())
        {
            field_aliases.insert(h::FieldId(name.span.start), h::FieldId(root));
            return Ok(());
        }
        // The classes of a chain come base first: a `declare` field stands for the field
        // of that name that the classes above it declared.
        if body_above
            && !field.r#static
            && !field.declare
            && field.value.is_some()
            && in_chain(current_class, class, checked)
            && let PropertyKey::StaticIdentifier(name) = &field.key
        {
            below_body.push(h::FieldId(name.span.start));
        }
        if !field.r#static
            && !field.computed
            && in_chain(current_class, class, checked)
            && let PropertyKey::StaticIdentifier(name) = &field.key
        {
            match field_roots.get(name.name.as_str()) {
                // It stores nothing: the declaration above owns the slot.
                Some(&root)
                    if field.declare && field.value.is_none() && field.decorators.is_empty() =>
                {
                    field_aliases.insert(h::FieldId(name.span.start), h::FieldId(root));
                    return Ok(());
                }
                Some(_) => {}
                None if !field.declare => {
                    field_roots.insert(name.name.to_string(), name.span.start);
                }
                None => {}
            }
        }
        // An arrow property that is only called has become a method by now, so a function
        // left in a field is stored, and the host runs no stored value by its name. Why not the
        // initializer's shape: the function tagging has rewritten it to a number by now.
        if checked
            .function_tags
            .stored_function_fields
            .contains(&SourceOffset(field.key.span().start))
            && in_chain(current_class, class, checked)
            && let PropertyKey::StaticIdentifier(name) = &field.key
            && let Some(event) =
                h::Event::from_method(name.name.as_str()).filter(|event| event.forwarded_to_udon())
        {
            typeudon_hir::bail_unsupported!(
                "the field {:?} has the name of an event, so the event would never run what it \
                 holds: write the method {}, or give the field another name",
                name.name.as_str(),
                event.signatures()
            )
        }
        scan_field(
            ClassScan {
                current_class,
                indexes,
                class,
                checked,
                generated,
                ready_shape,
                has_constructor,
                behaviour_constructor,
                stored,
                selected_entry: options.method_name,
                released,
                names: &mut *names,
                slot: None,
                construct_assigned,
                asserted,
                fields: &mut *fields,
                ready_fields: &mut *ready_fields,
                object_fields: &mut *object_fields,
                objects: &mut *objects,
            },
            field,
        )?;
        Ok(())
    }
}

fn collect_constructor<'a, 'b>(
    acc: &mut Collected<'a, 'b>,
    st: &mut ClassState<'a, 'b>,
    ctx: &MemberCtx<'_, 'a, 'b>,
    method: &'b MethodDefinition<'a>,
) -> Result<()> {
    let MemberCtx {
        class,
        checked,
        optional_parameters,
        generated,
        default_signature,
        current_class,
        ready_shape,
        behaviour_constructor,
        literal_stores,
        ..
    } = *ctx;
    let Collected {
        inventory:
            ClassInventory {
                methods,
                objects,
                construct,
                ..
            },
        ..
    } = acc;
    let ClassState {
        constructor_identity,
        ..
    } = st;
    if method.kind == MethodDefinitionKind::Constructor && literal_stores {
        return Ok(());
    }
    if method.kind == MethodDefinitionKind::Constructor && behaviour_constructor {
        let identity = method.span.start;
        let signature = checked
            .project_calls
            .constructor_signatures
            .get(&SourceOffset(identity))
            .unwrap_or(default_signature);
        methods.insert(
            h::FunctionId(identity),
            callable(
                &method.value,
                optional_parameters,
                signature,
                catalog::CallableKind::InstanceMethod,
            )?,
        );
        construct.push((identity, !std::ptr::eq(current_class, class)));
        return Ok(());
    }
    // The constructor of a class that others extend is a method the classes below run on
    // their instance through `super(...)`: nothing builds this class itself. A class that a
    // `new` builds keeps its constructor as the constructor of its own layout, and the classes
    // below run a copy of it as a method (`inherit_members`).
    if method.kind == MethodDefinitionKind::Constructor
        && let Some(shape) = ready_shape
        && !checked
            .object_facts
            .source_constructed_shapes
            .contains(&shape)
        && checked
            .project_calls
            .constructor_signatures
            .contains_key(&SourceOffset(method.span.start))
        && checked
            .object_facts
            .class_extends
            .values()
            .any(|base| *base == shape)
    {
        let identity = method.span.start;
        let signature = checked
            .project_calls
            .constructor_signatures
            .get(&SourceOffset(identity))
            .ok_or_else(|| anyhow::anyhow!("constructor lacks a checked signature"))?;
        methods.insert(
            h::FunctionId(identity),
            callable(
                &method.value,
                optional_parameters,
                signature,
                catalog::CallableKind::ObjectMethod,
            )?,
        );
        methods
            .get_mut(&h::FunctionId(identity))
            .unwrap()
            .object_shape = Some(shape);
        objects
            .members
            .entry(shape)
            .or_default()
            .push((h::MemberName::Constructor, h::FunctionId(identity)));
        objects
            .constructor_members
            .insert(shape, h::FunctionId(identity));
        return Ok(());
    }
    if method.kind == MethodDefinitionKind::Constructor {
        typeudon_hir::ensure_supported!(
            (ready_shape.is_some() || host::is_constructor_helper(current_class, checked))
                && !method.computed
                && !method.optional
                && !method.r#override
                && method.decorators.is_empty(),
            "constructors require an ordinary constructor-only helper class"
        );
        typeudon_hir::ensure_supported!(
            !constructor_returns_value(&method.value),
            "a constructor cannot return a value: its instance is the class it constructs"
        );
        let identity = method.span.start;
        *constructor_identity = Some(identity);
        // A built base that others extend: the classes below name its constructor through
        // `super(...)`, which the class table answers with the member.
        if let Some(shape) = ready_shape
            && checked
                .object_facts
                .class_extends
                .values()
                .any(|base| *base == shape)
        {
            objects
                .members
                .entry(shape)
                .or_default()
                .push((h::MemberName::Constructor, h::FunctionId(identity)));
            objects
                .constructor_members
                .insert(shape, h::FunctionId(identity));
        }
        let signature = checked
            .project_calls
            .constructor_signatures
            .get(&SourceOffset(identity))
            .or_else(|| {
                generated
                    .default_constructors
                    .contains(&h::ShapeId(identity))
                    .then_some(default_signature)
            })
            .ok_or_else(|| anyhow::anyhow!("constructor lacks a checked signature"))?;
        methods.insert(
            h::FunctionId(identity),
            callable(
                &method.value,
                optional_parameters,
                signature,
                catalog::CallableKind::Constructor,
            )?,
        );
        methods
            .get_mut(&h::FunctionId(identity))
            .unwrap()
            .object_shape = current_class
            .id
            .as_ref()
            .map(|id| h::ShapeId(id.span.start));
        return Ok(());
    }
    Ok(())
}

/// Records the parameter layout of a method and returns the parameters of the method it replaces
/// that the override leaves out.
#[allow(clippy::too_many_arguments)]
fn layout_padding(
    checked: &check::CheckedSource,
    layout_parameters: &mut HashMap<u32, (Vec<check::ParameterSignature>, Vec<bool>)>,
    method: &MethodDefinition<'_>,
    name: &str,
    identity: u32,
    signature: &check::MethodSignature,
    overridden: Option<u32>,
) -> Result<Vec<check::ParameterSignature>> {
    let mut padding = Vec::new();
    if let Some(previous) = overridden {
        // The override runs where the root's entry and the calls written against the
        // root hand it values, which carry the root's types by position. Why not a
        // conversion: the two are the same value only where they lower to one type.
        let root = checked
            .project_calls
            .method_signatures
            .get(&SourceOffset(previous));
        let Some(root) = root else {
            bail!("method lacks a tsrs-resolved scalar signature");
        };
        // The parameters and defaults of the root's layout: what the nearest class above
        // recorded, which also holds an abstract declaration that has no body.
        let (mut root_parameters, root_defaulted) = layout_parameters
            .get(&previous)
            .cloned()
            .unwrap_or_else(|| (root.parameters.clone(), vec![false; root.parameters.len()]));
        let own_defaulted: Vec<bool> = method
            .value
            .params
            .items
            .iter()
            .map(|parameter| parameter.initializer.is_some())
            .collect();
        typeudon_hir::ensure_supported!(
            override_fits(
                root,
                &root_parameters,
                &root_defaulted,
                signature,
                &own_defaulted
            ),
            "the override of {:?} takes other parameter or result types than the method it replaces (a default the root lacks changes how the entry carries the parameter); write them as the root declaration does",
            name
        );
        // A rest parameter the root does not have collects arguments no caller of the
        // root passes.
        typeudon_hir::ensure_supported!(
            method.value.params.rest.is_none()
                || signature.parameters.len() <= root_parameters.len(),
            "the override of {:?} adds a rest parameter to the method it replaces",
            name
        );
        layout_parameters.insert(identity, (root_parameters.clone(), root_defaulted));
        padding = root_parameters.split_off(signature.parameters.len().min(root_parameters.len()));
    } else {
        layout_parameters.insert(
            identity,
            (
                signature.parameters.clone(),
                method
                    .value
                    .params
                    .items
                    .iter()
                    .map(|parameter| parameter.initializer.is_some())
                    .chain(std::iter::repeat(false))
                    .take(signature.parameters.len())
                    .collect(),
            ),
        );
    }
    Ok(padding)
}

/// A method that overrides one above it takes over its entry, event, offer and export.
#[allow(clippy::too_many_arguments)]
fn replace_overridden(
    events: &mut Vec<(h::Event, u32)>,
    exports: &mut [catalog::ExportedMethod],
    unexported: &mut Vec<h::UnexportedMethod>,
    overrides: &mut HashMap<h::FunctionId, h::FunctionId>,
    undefined_halves: &mut HashSet<h::FunctionId>,
    offers: &mut HashMap<h::MemberName, Offer>,
    generated: &crate::tsnormalize::Bindings,
    member: &h::MemberName,
    previous: u32,
    identity: u32,
) {
    for target in overrides.values_mut() {
        if target.0 == previous {
            *target = h::FunctionId(identity);
        }
    }
    overrides.insert(h::FunctionId(previous), h::FunctionId(identity));
    // An accessor that stands for half of a pair, replaced by one that does not,
    // takes the other half of the pair with it.
    if let Some(&other) = generated.accessor_partners.get(&SourceOffset(previous))
        && !generated
            .accessor_partners
            .contains_key(&SourceOffset(identity))
    {
        // A class between the two may have replaced the other half already.
        let other = h::FunctionId(other.0);
        undefined_halves.insert(other);
        if let Some(current) = overrides.get(&other) {
            undefined_halves.insert(*current);
        }
    }
    events.retain(|(_, event)| *event != previous);
    if let Some(entry) = exports.iter_mut().find(|entry| entry.method == previous) {
        entry.method = identity;
    }
    if let Some(Offer::Carried { method, .. }) = offers.get_mut(member) {
        *method = identity;
    }
    unexported.retain(|method| method.identity != previous);
}

fn collect_method<'a, 'b>(
    acc: &mut Collected<'a, 'b>,
    st: &mut ClassState<'a, 'b>,
    ctx: &MemberCtx<'_, 'a, 'b>,
    method: &'b MethodDefinition<'a>,
) -> Result<()> {
    let MemberCtx {
        class,
        checked,
        options,
        optional_parameters,
        generated,
        scheduled,
        current_class,
        ready_shape,
        has_synced_array,
        ..
    } = *ctx;
    let Collected {
        inventory:
            ClassInventory {
                methods,
                objects,
                start,
                events,
                exports,
                unexported,
                callable_by_name,
                overrides,
                undefined_halves,
                ..
            },
        offers,
        layout,
        declared,
        layout_parameters,
        ..
    } = acc;
    let ClassState { names, .. } = st;
    let view_getter = method.kind == MethodDefinitionKind::Get
        && matches!(&method.key, PropertyKey::StaticIdentifier(name)
            if checked.view_facts.view_getters.contains(&SourceOffset(name.span.start)));
    typeudon_hir::ensure_supported!(
        !method.computed
            && !method.optional
            // Only the host base declares methods to override, and it declares events.
            && (!method.r#override
                || current_class.heritage.is_some()
                || matches!(&method.key, PropertyKey::StaticIdentifier(name)
                    if h::Event::from_method(name.name.as_str()).is_some()))
            && (method.kind == MethodDefinitionKind::Method || view_getter)
            && method.decorators.is_empty(),
        "only ordinary methods are supported"
    );
    let PropertyKey::StaticIdentifier(name) = &method.key else {
        bail!("expected an identifier method name");
    };
    let identity = name.span.start;
    let member = generated.member_name(name);
    typeudon_hir::ensure_supported!(
        names.insert(member.clone()),
        "duplicate methods are unsupported"
    );
    let signature = crate::tsnormalize::runtime_method_signature(checked, method)?;
    let overridden = if !method.r#static
        && method.kind == MethodDefinitionKind::Method
        && in_chain(current_class, class, checked)
    {
        declared.insert(member.clone(), identity)
    } else {
        None
    };
    if let Some(previous) = overridden {
        replace_overridden(
            events,
            exports,
            unexported,
            overrides,
            undefined_halves,
            offers,
            generated,
            &member,
            previous,
            identity,
        );
    }
    // The parameters of the method it replaces that an override leaves out: a caller
    // written against the root passes them, and the root's entry fills their variables.
    let padding = layout_padding(
        checked,
        layout_parameters,
        method,
        name.name.as_str(),
        identity,
        signature,
        overridden,
    )?;
    // The host would call such a method without the argument the source requires, so it
    // is never an entry, an event or an exported label.
    let erased = checked
        .object_facts
        .erased_parameter_methods
        .contains(&SourceOffset(identity));
    let accessor = method.kind != MethodDefinitionKind::Method
        || view_getter
        || generated.getter_methods.contains(&SourceOffset(identity));
    let plain = !accessor && !erased;
    // Why not an ordinary method as without `override`: the author says this is the event's
    // handler. TypeScript holds it to the base declaration, but lets it return a value over
    // `void`, which the host would never read.
    if method.r#override
        && in_chain(current_class, class, checked)
        && let Some(event) = h::Event::from_method(name.name.as_str())
    {
        typeudon_hir::ensure_supported!(
            resolve(event, plain, signature) == Resolution::Event,
            "an override of the event {:?} must be a method that takes the event's arguments and returns what the event does",
            name.name.as_str()
        );
    }
    // The host never calls a static method, so an event's name on one is a handler that never
    // runs like any other.
    if method.r#static
        && !accessor
        && in_chain(current_class, class, checked)
        && let Some(event) =
            h::Event::from_method(name.name.as_str()).filter(|event| event.forwarded_to_udon())
    {
        typeudon_hir::bail_unsupported!(
            "the static method {:?} has the name of an event, so the event would never run it: \
             write {} without `static`, or give the method another name",
            name.name.as_str(),
            event.signatures()
        )
    }
    let event = if in_chain(current_class, class, checked) && !method.r#static {
        answered_event(
            options,
            has_synced_array,
            name.name.as_str(),
            plain,
            accessor,
            method.value.r#async,
            signature,
        )?
    } else {
        None
    };
    let exposure = MethodExposure::of(method, name, scheduled);
    let externally_callable = in_chain(current_class, class, checked)
        && !method.r#static
        && (name.name == options.method_name.unwrap_or("Start") || event.is_some());
    // A handler may be `async`: its entry starts it and does not wait. A method selected by
    // another name is run for its completion, which a Promise would leave unfinished.
    let starts_handler = event.is_some()
        || (h::Event::from_method(name.name.as_str()) == Some(h::Event::START)
            && signature.return_kind == check::ReturnKind::Async(None));
    typeudon_hir::ensure_supported!(
        !externally_callable || !method.value.r#async || starts_handler,
        "externally callable methods cannot be async"
    );
    // An abstract method has no body to lower: the class below runs its override, and the
    // declaration only stands for it in the layout the root gives.
    if method.r#type != MethodDefinitionType::TSAbstractMethodDefinition {
        methods.insert(
            h::FunctionId(identity),
            callable(
                &method.value,
                optional_parameters,
                signature,
                if method.r#static {
                    catalog::CallableKind::StaticMethod
                } else if ready_shape.is_some() {
                    catalog::CallableKind::ObjectMethod
                } else {
                    catalog::CallableKind::InstanceMethod
                },
            )?,
        );
        let registered = methods.get_mut(&h::FunctionId(identity)).unwrap();
        registered.padding = padding;
        registered.private_instance_method = registered.kind == CallableKind::InstanceMethod
            && in_chain(current_class, class, checked)
            && exposure.private_without_host_entry
            && !method.value.r#async
            && method.kind == MethodDefinitionKind::Method
            && !view_getter
            && !generated.getter_methods.contains(&SourceOffset(identity))
            && overridden.is_none();
        methods
            .get_mut(&h::FunctionId(identity))
            .unwrap()
            .object_shape = if method.r#static { None } else { ready_shape };
        if let Some(shape) = ready_shape
            && !method.r#static
        {
            objects
                .members
                .entry(shape)
                .or_default()
                .push((member, h::FunctionId(identity)));
            if method.value.return_type.as_ref().is_some_and(|result| {
                matches!(result.type_annotation, oxc_ast::ast::TSType::TSThisType(_))
            }) {
                objects.this_results.insert(h::FunctionId(identity));
            }
        }
    }
    if in_chain(current_class, class, checked)
        && !method.r#static
        && name.name == options.method_name.unwrap_or("Start")
    {
        if generated.getter_methods.contains(&SourceOffset(identity)) || view_getter {
            let reason = "getter cannot be selected as an entry method";
            // Only the source's own `Start` is the program author's to fix.
            return Err(if options.method_name.is_none() {
                typeudon_hir::Unsupported::reject(reason)
            } else {
                typeudon_hir::RequestError(reason.to_owned()).into()
            });
        }
        typeudon_hir::ensure_supported!(
            signature.parameters.is_empty() && !erased,
            "selected method requires no arguments"
        );
        typeudon_hir::ensure_supported!(
            options.method_name.is_some()
                || matches!(
                    signature.return_kind,
                    check::ReturnKind::Void | check::ReturnKind::Async(None)
                ),
            "default Start requires a void return type"
        );
        *start = Some(identity);
    }
    if in_chain(current_class, class, checked)
        && !method.r#static
        && method.kind == MethodDefinitionKind::Method
        && !view_getter
        && !generated.getter_methods.contains(&SourceOffset(identity))
        && signature.parameters.is_empty()
        && !erased
        && signature.return_kind == check::ReturnKind::Void
        && !method.value.r#async
    {
        callable_by_name.insert(name.name.to_string(), identity);
    }
    if in_chain(current_class, class, checked)
        // Only the static methods of the selected class are counted.
        && (!method.r#static || std::ptr::eq(current_class, class))
        && overridden.is_none()
        && method.kind == MethodDefinitionKind::Method
        && !view_getter
        && event.is_none()
    {
        expose_method(
            class,
            checked,
            options,
            generated,
            exposure,
            method,
            name,
            identity,
            signature,
            erased,
            event.is_some(),
            layout,
            offers,
            unexported,
            exports,
        )?;
    }
    let actual_export = if overridden.is_some() {
        exports.iter_mut().find(|export| export.method == identity)
    } else {
        // The only new export of this declaration, if one was exposed, is last.
        exports
            .last_mut()
            .filter(|export| export.method == identity)
    };
    if let Some(export) = actual_export {
        let origin = checked_member_origin(current_class, name.name.as_str(), checked, layout);
        record_export_origin(export, layout, origin, overridden.is_some());
    }
    if let Some(event) = event {
        typeudon_hir::ensure_supported!(
            !generated.getter_methods.contains(&SourceOffset(identity)) && !view_getter,
            "getter cannot be an event method"
        );
        events.push((event, identity));
    }
    Ok(())
}

/// Actual current checked class declaration plus its original unique authored member.
fn checked_member_origin(
    class: &Class<'_>,
    name: &str,
    checked: &check::CheckedSource,
    layout: &ExportLayout,
) -> Option<h::BehaviourMemberOrigin> {
    let linked = class.id.as_ref()?.name.as_str();
    let actual = checked
        .nominal_behaviours
        .declarations
        .iter()
        .find(|class| class.linked_name == linked)?;
    layout.authenticated_path_member(actual, name).cloned()
}

/// This runs on the actual exposed entry, after the existing override/signature
/// checks. Never reconstruct a missing export from the written layout alone.
fn record_export_origin(
    export: &mut ExportedMethod,
    layout: &ExportLayout,
    origin: Option<h::BehaviourMemberOrigin>,
    replacing: bool,
) {
    if export.interface.is_some() || export.async_root || export.async_peer {
        export.nominal = None;
        return;
    }
    let Some(origin) = origin else {
        export.nominal = None;
        return;
    };
    if replacing {
        if let Some(plan) = &mut export.nominal
            && plan.expected.get(plan.binding.path.len()) == Some(&origin)
        {
            plan.binding.path.push(origin);
            plan.binding.target = h::FunctionId(export.method);
        } else {
            export.nominal = None;
        }
        return;
    }
    export.nominal = layout.nominal_lineage.as_ref().and_then(|lineage| {
        let expected = layout.get(false, &export.name)?.nominal_path.as_ref()?;
        (expected.first() == Some(&origin)).then(|| NominalExportPlan {
            expected: expected.clone(),
            binding: h::BehaviourExportBinding {
                interface_prefix: None,
                target: h::FunctionId(export.method),
                lineage: lineage.clone(),
                path: vec![origin],
            },
        })
    });
}

/// The exported names of the selected class's chain, asked of the one function that callers of
/// the behaviour ask too, over the same record of the written methods.
fn export_layout<'a>(
    program: &Program<'a>,
    class: &Class<'a>,
    checked: &check::CheckedSource,
    options: &CompileOptions<'_>,
) -> Result<ExportLayout> {
    // In program order, which puts a base before the classes that extend it, as the classes are
    // collected.
    let mut written = Vec::new();
    let mut complete = true;
    for statement in &program.body {
        let Statement::ClassDeclaration(current) = statement else {
            continue;
        };
        if !in_chain(current, class, checked) {
            continue;
        }
        let Some(id) = current.id.as_ref() else {
            complete = false;
            continue;
        };
        let mut records = options
            .behaviour_classes
            .iter()
            .filter(|written| written.name == id.name.as_str());
        let Some(record) = records.next() else {
            complete = false;
            continue;
        };
        complete &= records.next().is_none()
            && checked
                .nominal_behaviours
                .declarations
                .iter()
                .find(|actual| actual.linked_name == record.name)
                .and_then(|actual| {
                    typeudon_frontend_registration::behaviour_names::authenticated_class(
                        record, actual,
                    )
                })
                .is_some();
        written.push(record);
    }
    ExportLayout::of_classes(&written, complete).ok_or_else(|| {
        typeudon_hir::Unsupported::reject(
            "the authored method result layout lacks a checked result".to_owned(),
        )
    })
}

pub(super) fn collect_classes<'a, 'b>(
    program: &'b Program<'a>,
    class: &'b Class<'a>,
    checked: &'b check::CheckedSource,
    options: &CompileOptions<'_>,
    optional_parameters: &HashSet<SourceOffset>,
    generated: &'b crate::tsnormalize::Bindings,
    default_signature: &'b check::MethodSignature,
) -> Result<ClassInventory<'a, 'b>> {
    let indexes = ClassIndexes::default();
    let mut acc = Collected {
        inventory: ClassInventory {
            methods: HashMap::default(),
            fields: Vec::new(),
            objects: catalog::ObjectProgram::default(),
            start: None,
            events: Vec::new(),
            exports: Vec::new(),
            unexported: Vec::new(),
            interface_identities: HashSet::default(),
            callable_by_name: HashMap::default(),
            construct: Vec::new(),
            below_body: Vec::new(),
            construct_assigned: Vec::new(),
            asserted: Vec::new(),
            overrides: HashMap::default(),
            field_aliases: HashMap::default(),
            undefined_halves: HashSet::default(),
        },
        offers: HashMap::default(),
        layout: export_layout(program, class, checked, options)?,
        body_above: false,
        // The instance methods of the chain by name, and for each method that a later class of the
        // chain overrides, the declaration that runs in its place.
        declared: HashMap::default(),
        layout_parameters: HashMap::default(),
        field_roots: HashMap::default(),
    };
    let released = released_fields(program, class, checked);
    // A private method is exported when the class raises it by name, because the host looks the
    // name up among the exported labels.
    let scheduled = scheduled_names(program, class, checked);
    for statement in &program.body {
        let Statement::ClassDeclaration(current_class) = statement else {
            continue;
        };
        let current_class = current_class.as_ref();
        typeudon_hir::ensure_supported!(
            !current_class.declare
                // A base of the chain may be abstract: the selected class is the concrete one.
                && (!current_class.r#abstract
                    || (in_chain(current_class, class, checked)
                        && !std::ptr::eq(current_class, class))
                    // A helper hierarchy keeps its abstract classes: no `new` builds one, and
                    // the leaves that extend it carry its members.
                    || current_class.id.as_ref().is_some_and(|id| {
                        let shape = crate::hir::ShapeId(id.span.start);
                        checked.object_facts.class_extends.contains_key(&shape)
                            || checked
                                .object_facts
                                .class_extends
                                .values()
                                .any(|base| *base == shape)
                    }))
                && (current_class.heritage.is_none()
                    || in_chain(current_class, class, checked)
                    || current_class.id.as_ref().is_some_and(|id| {
                        checked
                            .object_facts
                            .class_extends
                            .contains_key(&crate::hir::ShapeId(id.span.start))
                    }))
                && current_class.decorators.is_empty()
                && current_class.type_parameters.is_none(),
            "a declared, abstract, extending, decorated or generic class cannot be emitted here"
        );
        // An undecorated class that nothing uses as a value or a type has no layout to give. A
        // base class that is only extended is one: the subclass is written out with its members,
        // so no program reaches the base's instance members. Its static members belong to the
        // class and not to an instance, and are reached by the class's name all the same.
        let statics_only = !in_chain(current_class, class, checked)
            && !host::is_declared_behaviour(current_class, checked)
            && !host::is_object_helper(current_class, checked)
            && !host::is_constructor_helper(current_class, checked)
            && current_class.id.as_ref().is_some_and(|id| {
                !generated
                    .default_constructors
                    .contains(&h::ShapeId(id.span.start))
            });
        let has_constructor = current_class.body.body.iter().any(|member| matches!(member,
            ClassElement::MethodDefinition(method) if method.kind == MethodDefinitionKind::Constructor));
        let ready_shape = (host::is_object_helper(current_class, checked)
            || current_class.id.as_ref().is_some_and(|id| {
                generated
                    .default_constructors
                    .contains(&h::ShapeId(id.span.start))
            }))
        .then(|| h::ShapeId(current_class.id.as_ref().unwrap().span.start));
        // The constructor of the behaviour itself is a function that runs before its first entry,
        // not the construction of a record.
        let behaviour_constructor = has_constructor
            && in_chain(current_class, class, checked)
            && ready_shape.is_none()
            && !host::is_constructor_helper(current_class, checked)
            && current_class.id.as_ref().is_some_and(|id| {
                options
                    .constructed_classes
                    .iter()
                    .any(|name| name == id.name.as_str())
            });
        // A constructor of only constant stores whose values the fields can start from is those
        // starting values: nothing runs. Any other one runs as a body.
        let has_early_observer = class.id.as_ref().is_some_and(|id| {
            let owner = h::ShapeId(id.span.start);
            checked
                .erased
                .early_owner_fields
                .values()
                .any(|root| root.owner == owner)
        });
        // Before its first event an actual checked owner call can observe
        // declaration values before the behaviour constructor runs. Keep
        // stores replacing authored declaration values in their constructor rather than
        // preload later values. A field with no authored start still lacks readiness.
        let literal = behaviour_constructor
            .then(|| literal_constructor(current_class))
            .flatten()
            .filter(|literal| {
                literal.stores.iter().all(|&(name, value)| {
                    holds_starting_value(
                        current_class,
                        checked,
                        generated,
                        name,
                        value,
                        has_early_observer,
                    )
                })
            });
        let stored: HashMap<&str, &Expression<'_>> = literal
            .as_ref()
            .map(|literal| literal.stores.iter().copied().collect())
            .unwrap_or_default();
        let has_constructor = has_constructor && !behaviour_constructor;
        let has_synced_array = has_synced_array(current_class, class, checked);
        let mut ready_fields = Vec::new();
        let mut names = HashSet::default();
        let mut slots: HashMap<&str, u32> = HashMap::default();
        let mut object_fields = Vec::new();
        let constructor_identity = None;
        // The fields of the classes this one extends come first in its layout, outermost class
        // first, so that a member lowered once for a base reads the same field in every subclass.
        let inherited_fields = inherited_bases(program, current_class, checked)?;
        // The classes whose fields make the layout, base first: a field that a class declares
        // again has one slot, in the place of the outermost declaration, with the starting value of
        // the innermost layout declaration. Parameter properties and moved
        // field initializers assign during construction, so they never
        // replace an inherited start.
        let layout_chain: Vec<&Class<'_>> = inherited_fields
            .iter()
            .copied()
            .chain(std::iter::once(current_class))
            .collect();
        for (index, base_class) in inherited_fields.iter().copied().enumerate() {
            for member in &base_class.body.body {
                if let ClassElement::PropertyDefinition(field) = member
                    && !field.r#static
                {
                    let (declaration, owner, slot) = match &field.key {
                        PropertyKey::StaticIdentifier(name) if !field.computed => {
                            if slots.contains_key(name.name.as_str()) {
                                // A declaration of the same name came first and owns the slot.
                                acc.inventory.field_aliases.insert(
                                    h::FieldId(name.span.start),
                                    h::FieldId(slots[name.name.as_str()]),
                                );
                                continue;
                            }
                            let Some((declaration, owner)) = inherited_storage(
                                field,
                                &layout_chain[index..],
                                checked,
                                generated,
                                has_constructor && ready_shape.is_some(),
                            )?
                            else {
                                continue;
                            };
                            slots.insert(name.name.as_str(), name.span.start);
                            let slot = if let PropertyKey::StaticIdentifier(key) = &declaration.key
                                && key.span.start != name.span.start
                            {
                                acc.inventory.field_aliases.insert(
                                    h::FieldId(key.span.start),
                                    h::FieldId(name.span.start),
                                );
                                Some(name.span.start)
                            } else {
                                None
                            };
                            (declaration, owner, slot)
                        }
                        _ => (field.as_ref(), base_class, None),
                    };
                    scan_field(
                        ClassScan {
                            current_class: owner,
                            indexes: &indexes,
                            class,
                            checked,
                            generated,
                            ready_shape,
                            has_constructor,
                            selected_entry: options.method_name,
                            released: &released,
                            names: &mut names,
                            slot,
                            behaviour_constructor: false,
                            stored: &HashMap::default(),
                            construct_assigned: &mut acc.inventory.construct_assigned,
                            asserted: &mut acc.inventory.asserted,
                            fields: &mut acc.inventory.fields,
                            ready_fields: &mut ready_fields,
                            object_fields: &mut object_fields,
                            objects: &mut acc.inventory.objects,
                        },
                        declaration,
                    )?;
                }
            }
        }
        let ctx = MemberCtx {
            class,
            checked,
            options,
            optional_parameters,
            generated,
            default_signature,
            released: &released,
            scheduled: &scheduled,
            current_class,
            indexes: &indexes,
            statics_only,
            ready_shape,
            has_constructor,
            behaviour_constructor,
            literal_stores: literal.is_some(),
            stored: &stored,
            has_synced_array,
        };
        let mut state = ClassState {
            ready_fields,
            names,
            slots,
            object_fields,
            constructor_identity,
        };
        for member in &current_class.body.body {
            collect_member(&mut acc, &mut state, &ctx, member)?;
        }
        let ClassState {
            ready_fields,
            constructor_identity,
            object_fields,
            ..
        } = state;
        acc.body_above |= behaviour_constructor && literal.is_none();
        if let Some(shape) = ready_shape {
            acc.inventory.objects.shapes.insert(shape, ready_fields);
        }
        if let Some(identity) = constructor_identity {
            if let Some(shape) = ready_shape {
                typeudon_hir::ensure_supported!(
                    acc.inventory.objects.shapes[&shape]
                        .iter()
                        .all(|field| matches!(field, catalog::ReadyField::ConstructedValue { .. })),
                    "explicit Ready constructors cannot initialize nested object fields"
                );
                acc.inventory
                    .objects
                    .constructors
                    .insert(shape, h::FunctionId(identity));
            }
            acc.inventory
                .methods
                .get_mut(&h::FunctionId(identity))
                .unwrap()
                .object_fields = Some(object_fields);
        }
    }
    let Collected {
        inventory, offers, ..
    } = acc;
    Ok(with_interface_wrappers(inventory, &offers, class, options))
}

/// Records the interfaces the selected class is offered through, and exports their wrappers
/// when the whole class is built.
fn with_interface_wrappers<'a, 'b>(
    mut inventory: ClassInventory<'a, 'b>,
    offers: &HashMap<h::MemberName, Offer>,
    class: &Class<'a>,
    options: &CompileOptions<'_>,
) -> ClassInventory<'a, 'b> {
    let interface_wrappers = class
        .id
        .as_ref()
        .and_then(|id| {
            options
                .interface_exports
                .iter()
                .find(|(class_name, _)| class_name == id.name.as_str())
        })
        .map(|(_, interfaces)| interface_wrappers(interfaces, offers, &inventory.exports))
        .unwrap_or_default();
    inventory.interface_identities = interface_wrappers
        .iter()
        .filter_map(|wrapper| wrapper.interface.clone())
        .collect();
    if options.all_events && options.method_name.is_none() {
        inventory.exports.extend(interface_wrappers);
    }
    inventory
}

/// The event, the variable of each parameter and the variable of the result of a method of an
/// interface. The caller and the callee both write the names here, so neither can spell one
/// the other does not.
pub(super) fn interface_names(
    interface_identity: &str,
    method: &str,
    parameters: &[String],
    returns: bool,
) -> (String, Vec<String>, Option<String>) {
    let interface = symbol_fragment(interface_identity);
    let method = symbol_fragment(method);
    let label = format!(
        "__if{}_{interface}_{}_{method}",
        interface.len(),
        method.len()
    );
    let parameters = parameters
        .iter()
        .map(|parameter| {
            let parameter = symbol_fragment(parameter);
            format!("{label}_{}_{parameter}__param", parameter.len())
        })
        .collect();
    let result = returns.then(|| format!("{label}__ret"));
    (label, parameters, result)
}

/// One wrapper entry per admitted method of each interface the class implements. The names
/// come from the interface's qualified declaration identity alone: the event is `__if<|I|>_<I>_<|m|>_<m>`, a parameter
/// `<event>_<|p|>_<p>__param` and the result `<event>__ret`, where `|x|` counts the encoded ASCII fragment's length,
/// so the join is unambiguous and no counter is involved. A member whose signature no exported
/// variable carries is left out; an interface one of whose methods the class does not offer as a
/// plain public method (an `async` one, a private one, one with another parameter count) is not
/// exported at all, because the caller's check of its segment then fails with a message that names
/// it. Why not a compile error: a program that implements an interface only as a type compiled
/// before and must keep compiling. A member whose signature crosses but whose export is refused
/// (`assembly::plan_exports`) is left out the same way, with the interface still advertised.
fn interface_wrappers(
    interfaces: &[crate::InterfaceExport],
    offers: &HashMap<h::MemberName, Offer>,
    exports: &[ExportedMethod],
) -> Vec<ExportedMethod> {
    let mut wrappers = Vec::new();
    'interfaces: for interface in interfaces {
        let mut own = Vec::new();
        for member in &interface.members {
            match offers.get(&h::MemberName::Property(member.name.clone())) {
                Some(Offer::Carried {
                    method,
                    wire_types,
                    returns,
                    defaulted,
                }) if wire_types.len() == member.parameters.len()
                    && (!defaulted || member.required_numbers_void) =>
                {
                    let (label, parameters, result) = interface_names(
                        &interface.identity,
                        &member.name,
                        &member.parameters,
                        *returns,
                    );
                    let nominal = exports
                        .iter()
                        .find(|export| {
                            export.method == *method
                                && export.name == member.name
                                && export.nominal_binding().is_some()
                        })
                        .and_then(|export| export.nominal.clone());
                    if *defaulted && nominal.is_none() {
                        continue 'interfaces;
                    }
                    own.push(ExportedMethod {
                        owner_reference: None,
                        nominal,
                        interface: Some(interface.identity.clone()),
                        name: member.name.clone(),
                        method: *method,
                        parameters: Some(parameters),
                        wire_types: wire_types.clone(),
                        result,
                        label,
                        async_root: false,
                        async_peer: false,
                    });
                }
                Some(Offer::Uncarried) => {}
                _ => continue 'interfaces,
            }
        }
        wrappers.extend(own);
    }
    wrappers
}

/// The event a method of the selected class answers. A method that is not the event stays an
/// ordinary method that others may call, so only a program that exports its events holds it to the
/// contract, and one with a synced array its two serialization hooks, which the copy code wraps.
fn answered_event(
    options: &CompileOptions<'_>,
    has_synced_array: bool,
    name: &str,
    plain: bool,
    accessor: bool,
    is_async: bool,
    signature: &check::MethodSignature,
) -> Result<Option<h::Event>> {
    let Some(event) = h::Event::from_method(name).filter(|event| *event != h::Event::START) else {
        return Ok(None);
    };
    let requested = has_synced_array && matches!(name, "OnPreSerialization" | "OnDeserialization");
    let wanted = requested || (options.all_events && options.method_name.is_none());
    // Checked before the argument count: a callback with no Udon event (`Awake`, `Reset`, ...) would
    // otherwise read as an ordinary method whenever the program writes its parameter.
    if wanted
        && !event.forwarded_to_udon()
        && plain
        && !is_async
        && signature.return_kind == check::ReturnKind::Void
    {
        typeudon_hir::bail_unsupported!(
            "event method {name:?} has no recorded Udon event, so it is not supported"
        );
    }
    match resolve(event, plain, signature) {
        // A callback the host never forwards is no entry, `async` or not.
        Resolution::Event if wanted && event.forwarded_to_udon() => {
            if signature
                .parameters
                .iter()
                .zip(event.arguments())
                .any(|(_, (_, argument))| argument.ends_with("[]"))
            {
                typeudon_hir::bail_unsupported!(
                    "event method {name:?} has an array argument whose Unity ABI is not supported"
                );
            }
            Ok(Some(event))
        }
        Resolution::Unproven if wanted => typeudon_hir::bail_unsupported!(
            "event method {name:?} takes arguments that cannot be shown to match the event's, \
             or that are not delivered yet"
        ),
        _ if requested => {
            typeudon_hir::bail_unsupported!(
                "event method {name:?} must return void and take the event's arguments"
            )
        }
        // Why not an ordinary method: the host calls the event by its name alone, so a method
        // whose signature differs looks like the handler and never runs.
        // A callback the host never forwards cannot be expected to run, whatever its signature.
        // An accessor is a property, which TypeScript does not let stand for a method.
        Resolution::Ordinary if wanted && !accessor && event.forwarded_to_udon() => {
            typeudon_hir::bail_unsupported!(
                "the method {name:?} has the name of an event but not its signature, so the event \
                 would never run it: write {}, or give the method another name",
                event.signatures()
            )
        }
        _ => Ok(None),
    }
}

/// Whether the constructor body has a `return` with an argument. Why not leave it to the backend,
/// which refuses it only as a mismatched return type: analyses that read a local's declared class
/// as the class of its handle (`refine`'s variants) rely on this refusal at ingress.
use oxc_ast_visit::Visit;
fn constructor_returns_value(function: &oxc_ast::ast::Function<'_>) -> bool {
    #[derive(Default)]
    struct Returns(bool);
    impl<'a> Visit<'a> for Returns {
        fn visit_return_statement(&mut self, statement: &oxc_ast::ast::ReturnStatement<'a>) {
            self.0 |= statement.argument.is_some();
        }
        // A `return` of a nested function ends that function, not the constructor.
        fn visit_function(&mut self, _: &oxc_ast::ast::Function<'a>, _: oxc_semantic::ScopeFlags) {}
        fn visit_arrow_function_expression(
            &mut self,
            _: &oxc_ast::ast::ArrowFunctionExpression<'a>,
        ) {
        }
    }
    let mut returns = Returns::default();
    if let Some(body) = &function.body {
        returns.visit_function_body(body);
    }
    returns.0
}

/// The `this.name` read that an initializer is, looking through parentheses and assertions.
fn this_member<'a, 'b>(expression: &'b Expression<'a>) -> Option<&'b StaticMemberExpression<'a>> {
    match expression.get_inner_expression() {
        Expression::StaticMemberExpression(member)
            if matches!(member.object, Expression::ThisExpression(_)) =>
        {
            Some(member)
        }
        _ => None,
    }
}

/// The annotation of an importer-assigned field without its `| null`: the behaviour is a Unity
/// object, which reads as `null` once destroyed.
fn handle_annotation<'a, 'b>(field: &'b PropertyDefinition<'a>) -> Option<&'b TSType<'a>> {
    let mut annotation = &field.type_annotation.as_ref()?.type_annotation;
    while let TSType::TSParenthesizedType(inner) = annotation {
        annotation = &inner.type_annotation;
    }
    match annotation {
        TSType::TSUnionType(union) => match union.types.as_slice() {
            [value, TSType::TSNullKeyword(_)] | [TSType::TSNullKeyword(_), value] => Some(value),
            _ => None,
        },
        ty => Some(ty),
    }
}

/// The class a `@SubBehaviour` field names: a reference to a class, alone or `| null`, with no
/// initializer: the project loader turned `= new Class()` into the definite-assignment form, because
/// the importer assigns the child and nothing in the program can build one.
fn sub_behaviour_class(field: &PropertyDefinition<'_>) -> Result<String> {
    typeudon_hir::ensure_supported!(
        field.value.is_none() && field.definite,
        "a @SubBehaviour field is built with new: declare it `@SubBehaviour private readonly child = new Class();`"
    );
    typeudon_hir::ensure_supported!(
        matches!(field.accessibility, Some(TSAccessibility::Private)),
        "a @SubBehaviour field must be private"
    );
    let annotated = handle_annotation(field);
    let Some(TSType::TSTypeReference(reference)) = annotated else {
        typeudon_hir::bail_unsupported!(
            "a @SubBehaviour field must be typed as one behaviour class, alone or `| null`"
        );
    };
    let TSTypeName::IdentifierReference(name) = &reference.type_name else {
        typeudon_hir::bail_unsupported!("a @SubBehaviour field must name its class directly");
    };
    typeudon_hir::ensure_supported!(
        reference.type_arguments.is_none(),
        "a @SubBehaviour field's class cannot take type arguments"
    );
    Ok(name.name.to_string())
}

/// An `@Owner` field is a private reference to the owner's class, `| null`, that the importer assigns:
/// `@Owner private readonly parent!: Parent | null;`. Why no initializer: nothing in the program can name
/// the owner's component, and a value written here would be overwritten by the importer.
fn owner_class(field: &PropertyDefinition<'_>) -> Result<String> {
    typeudon_hir::ensure_supported!(
        field.readonly,
        "an @Owner field must be readonly: the program overwriting it would lose its owner"
    );
    typeudon_hir::ensure_supported!(
        field.value.is_none() && field.definite,
        "an @Owner field is assigned by the importer: declare it `@Owner private readonly parent!: Parent | null;`"
    );
    typeudon_hir::ensure_supported!(
        matches!(field.accessibility, Some(TSAccessibility::Private)),
        "an @Owner field must be private"
    );
    let Some(TSType::TSTypeReference(reference)) = handle_annotation(field) else {
        typeudon_hir::bail_unsupported!(
            "an @Owner field must be typed as one behaviour class, alone or `| null`"
        );
    };
    let TSTypeName::IdentifierReference(name) = &reference.type_name else {
        typeudon_hir::bail_unsupported!("an @Owner field must name its class directly");
    };
    typeudon_hir::ensure_supported!(
        reference.type_arguments.is_none(),
        "an @Owner field's class cannot take type arguments"
    );
    Ok(name.name.to_string())
}

/// Whether an override runs on what the method it replaces is given: each parameter it shares
/// with the root is carried as the root's is (a parameter it adds is one the root's callers leave
/// out, as the checker holds), and it returns the root's type. A default gives the parameter the
/// type of its value, so it stands for the root's optional one.
fn override_fits(
    root: &check::MethodSignature,
    root_parameters: &[check::ParameterSignature],
    root_defaulted: &[bool],
    own: &check::MethodSignature,
    own_defaulted: &[bool],
) -> bool {
    check::serves(
        root_parameters.iter().map(|parameter| parameter.ty),
        root.return_kind,
        own.parameters.iter().map(|parameter| parameter.ty),
        own.return_kind,
        check::Difference::Carried {
            call_defaulted: root_defaulted,
            body_defaulted: own_defaulted,
        },
    )
}
