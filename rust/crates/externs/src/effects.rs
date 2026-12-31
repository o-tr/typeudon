//! Extern effects are registered contracts, not properties inferred from a namespace, member
//! prefix, or the types of the operands. The ABI is decoded only when importing a registered
//! implementation declaration. A call that has no contract keeps the conservative row.
use crate::{Class, Comparison, Element, ExternId, KnownExtern, NamedType, Purity, Scalar, Ty};
use rustc_hash::FxHashMap as HashMap;
use std::sync::{Arc, OnceLock, RwLock};
use typeudon_fold_vm::abi::ExternAbi as Abi;

/// The integer types every value of which a Double holds exactly, with their Convert method.
pub const EXACT: [(&str, &str); 6] = [
    ("SystemByte", "ToByte"),
    ("SystemSByte", "ToSByte"),
    ("SystemInt16", "ToInt16"),
    ("SystemUInt16", "ToUInt16"),
    ("SystemInt32", "ToInt32"),
    ("SystemUInt32", "ToUInt32"),
];

/// Leading operands known not to be overwritten. A void call can mutate its receiver or
/// arguments; the result type alone is not a cell-write contract.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Reads {
    All,
    ResultOnly,
    None,
}

/// Whether running the extern can fault.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Faults {
    Never,
    Narrowing,
    May,
}

#[derive(Clone, Copy, Debug)]
pub struct Effect {
    pub reads: Reads,
    /// Can invoke code of the program (including another Udon behaviour).
    pub reentrant: bool,
    /// A contained call, which can neither invoke project code nor change arbitrary storage.
    pub leaf: bool,
    pub allocates: bool,
    pub leaves_object_arrays: bool,
    /// The call leaves the entries of every dictionary as they are.
    pub leaves_dictionaries: bool,
    pub faults: Faults,
    pub widening: Option<Ty>,
    /// Running it has no effect and cannot fault, so it may be removed when nothing reads its
    /// result. Why apart from `faults`: a pass moves and repeats a `Never` extern, which a test of
    /// a Unity object does not allow, since a `Destroy` between changes its answer.
    pub discardable: bool,
    pub returns: bool,
    pub array_store: bool,
    /// A native length getter, total for a present receiver of this element type.
    pub array_length: Option<Element>,
    /// Memory effect; even a cell-preserving void operation can write referenced storage.
    pub memory: Purity,
    /// The call cannot fault while its receiver is present. A handle the host has invalidated is
    /// still present; only a null receiver faults.
    pub present_receiver_total: bool,
    /// The call writes to the console and nothing the program reads back, so a fold may record it
    /// and the start replays it with the logged operand.
    pub console_log: bool,
    /// The result may be written directly into the destination of a following copy: same
    /// observable result and fault behaviour as the unoptimized sequence.
    pub result_coalescible: bool,
}

impl Effect {
    const UNKNOWN: Self = Self {
        reads: Reads::None,
        reentrant: true,
        leaf: false,
        allocates: false,
        leaves_object_arrays: false,
        leaves_dictionaries: false,
        faults: Faults::May,
        widening: None,
        discardable: false,
        returns: false,
        array_store: false,
        array_length: None,
        memory: Purity::Writes,
        present_receiver_total: false,
        console_log: false,
        result_coalescible: false,
    };

    /// An explicitly recorded operand layout at the emission boundary takes precedence.
    /// Without that independent evidence, only catalog contracts can prove cell writes.
    pub fn inputs(&self, recorded: Option<usize>, count: usize) -> usize {
        if let Some(inputs) = recorded {
            return inputs.min(count);
        }
        match self.reads {
            Reads::All => count,
            Reads::ResultOnly => count.saturating_sub(1),
            Reads::None => 0,
        }
    }

    pub fn writes_known(&self, recorded: bool) -> bool {
        recorded || self.reads != Reads::None
    }

    /// A receiver or a by-reference argument may be overwritten.
    pub fn writes_input_operand(&self) -> bool {
        self.reads == Reads::None
    }

    pub fn cannot_run_project_code(&self) -> bool {
        !self.reentrant
    }

    pub fn pure_scalar(&self) -> bool {
        self.faults == Faults::Never
    }
}

/// The canonical identity of an extern signature. The registry below owns the spelling, the
/// registered catalog row and the `KnownExtern` identity of every id, so an instruction stores
/// only this number and keeps no signature string of its own.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SignatureId(u32);

impl SignatureId {
    /// The identity of the empty signature, also the default value of a `Signature`.
    pub const EMPTY: Self = Self(0);

    pub const fn get(self) -> u32 {
        self.0
    }

    pub(crate) fn from_index(index: usize) -> Self {
        Self(u32::try_from(index).expect("signature id space exhausted"))
    }

    fn index(self) -> usize {
        self.0 as usize
    }
}

struct SignatureEntry {
    name: Arc<str>,
    known: Option<KnownExtern>,
    catalog: Option<CatalogEntry>,
}

#[derive(Default)]
struct DynamicSignatures {
    names: Vec<&'static str>,
    by_name: HashMap<&'static str, SignatureId>,
}

struct SignatureRegistry {
    /// Sorted by spelling, so registered ids are deterministic across runs. The empty signature
    /// is first and has id 0 (`SignatureId::EMPTY`), the default value of `SignatureId`.
    entries: Vec<SignatureEntry>,
    by_name: HashMap<Arc<str>, SignatureId>,
    /// Signatures outside the closed registered catalog. Their text is retained for the process
    /// lifetime, so reads can return a stable reference without holding the lock.
    dynamic: RwLock<DynamicSignatures>,
}

fn registry() -> &'static SignatureRegistry {
    static REGISTRY: OnceLock<SignatureRegistry> = OnceLock::new();
    REGISTRY.get_or_init(build_registry)
}

fn build_registry() -> SignatureRegistry {
    let effects = build_catalog();
    let mut names: Vec<String> = effects
        .keys()
        .filter(|name| ExternId::from_registered(name).is_some())
        .cloned()
        .collect();
    names.extend(
        KnownExtern::ALL
            .iter()
            .map(|known| known.signature().to_owned()),
    );
    names.push(String::new());
    names.sort_unstable();
    names.dedup();

    let mut entries = Vec::with_capacity(names.len());
    let mut by_name = HashMap::with_capacity_and_hasher(names.len(), Default::default());
    for name in names {
        let known = KnownExtern::lookup_builtin(&name);
        let catalog = effects.get(name.as_str()).and_then(|&effect| {
            let id = ExternId::from_registered(&name)?;
            Some(CatalogEntry {
                id,
                effect,
                inverse: None,
            })
        });
        let name: Arc<str> = Arc::from(name);
        let id = SignatureId::from_index(entries.len());
        by_name.insert(name.clone(), id);
        entries.push(SignatureEntry {
            name,
            known,
            catalog,
        });
    }

    let mut inverses = Vec::new();
    for (index, entry) in entries.iter().enumerate() {
        let Some(catalog) = &entry.catalog else {
            continue;
        };
        let Some(inverse) = inverse_comparison_id(&catalog.id) else {
            continue;
        };
        let inverse = inverse.signature();
        if let Some(target) = by_name.get(inverse.as_str())
            && entries[target.index()].catalog.is_some()
        {
            inverses.push((index, Arc::clone(&entries[target.index()].name)));
        }
    }
    for (index, inverse) in inverses {
        entries[index]
            .catalog
            .as_mut()
            .expect("catalog row")
            .inverse = Some(inverse);
    }
    SignatureRegistry {
        entries,
        by_name,
        dynamic: RwLock::new(DynamicSignatures::default()),
    }
}

/// Returns the canonical identity of `signature`, recording a signature outside the closed
/// registered catalog once for the process. Why not keep an unknown string per instruction: the
/// call admits an unknown spelling, and all instructions that spell it still share one identity.
pub fn intern_signature(signature: &str) -> SignatureId {
    let registry = registry();
    if let Some(&id) = registry.by_name.get(signature) {
        return id;
    }
    let mut dynamic = registry
        .dynamic
        .write()
        .expect("signature registry lock poisoned");
    if let Some(&id) = dynamic.by_name.get(signature) {
        return id;
    }
    let id = dynamic_id(registry, &dynamic);
    let name: &'static str = Box::leak(Box::<str>::from(signature));
    dynamic.names.push(name);
    dynamic.by_name.insert(name, id);
    id
}

/// [`intern_signature`] taking ownership of the spelling so an unknown name is not allocated twice.
pub fn intern_owned_signature(signature: String) -> SignatureId {
    let registry = registry();
    if let Some(&id) = registry.by_name.get(signature.as_str()) {
        return id;
    }
    let mut dynamic = registry
        .dynamic
        .write()
        .expect("signature registry lock poisoned");
    if let Some(&id) = dynamic.by_name.get(signature.as_str()) {
        return id;
    }
    let id = dynamic_id(registry, &dynamic);
    let name: &'static str = Box::leak(signature.into_boxed_str());
    dynamic.names.push(name);
    dynamic.by_name.insert(name, id);
    id
}

fn dynamic_id(registry: &SignatureRegistry, dynamic: &DynamicSignatures) -> SignatureId {
    SignatureId::from_index(registry.entries.len() + dynamic.names.len())
}

/// The exact spelling owned by the canonical signature id.
pub fn signature_text(id: SignatureId) -> &'static str {
    let registry = registry();
    if let Some(entry) = registry.entries.get(id.index()) {
        return &entry.name;
    }
    let dynamic = registry
        .dynamic
        .read()
        .expect("signature registry lock poisoned");
    let offset = id
        .index()
        .checked_sub(registry.entries.len())
        .expect("signature id");
    dynamic.names.get(offset).copied().expect("signature id")
}

/// The `KnownExtern` identity of a canonical signature id, when it is one of the variants.
pub fn signature_known(id: SignatureId) -> Option<KnownExtern> {
    registry()
        .entries
        .get(id.index())
        .and_then(|entry| entry.known)
}

/// Lookup is exact even for unknown signatures that happen to have a familiar type or member.
pub fn effect(signature: &str) -> Effect {
    entry(signature).map_or(Effect::UNKNOWN, |row| row.effect)
}

/// The registered ABI identity and effect contract. Unknown calls have no identity in
/// this table, even when they use a recognized class and parameter spelling.
#[derive(Clone, Debug)]
pub struct CatalogEntry {
    pub id: ExternId,
    pub effect: Effect,
    /// The comparison this call negates exactly, when it has one.
    pub inverse: Option<Arc<str>>,
}

pub fn entry(signature: &str) -> Option<&'static CatalogEntry> {
    let registry = registry();
    let id = *registry.by_name.get(signature)?;
    registry
        .entries
        .get(id.index())
        .and_then(|entry| entry.catalog.as_ref())
}

/// The registered `KnownExtern` identity a spelling names, without interning unknown spellings.
pub(crate) fn known_extern(signature: &str) -> Option<KnownExtern> {
    let registry = registry();
    let id = *registry.by_name.get(signature)?;
    registry.entries.get(id.index())?.known
}

/// Shares the exact spelling already owned by this finite catalog. Unknown signatures are not
/// returned here; their canonical spelling is owned by [`intern_signature`].
pub fn interned_signature(signature: &str) -> Option<Arc<str>> {
    let registry = registry();
    let id = *registry.by_name.get(signature)?;
    let entry = registry.entries.get(id.index())?;
    entry.catalog.as_ref()?;
    Some(Arc::clone(&entry.name))
}

pub fn inputs(extern_inputs: &HashMap<String, usize>, signature: &str, count: usize) -> usize {
    effect(signature).inputs(extern_inputs.get(signature).copied(), count)
}

/// The comparison an admitted comparison call negates exactly, when one is declared.
///
/// Integer comparisons form a closed set of complements. Floating equality and inequality are
/// complements even for NaN, but floating orderings are not (`!(a < b)` also holds for NaN), so
/// those keep no inverse. String and Boolean equality and inequality are complements.
pub fn inverse_comparison(signature: &str) -> Option<&'static str> {
    entry(signature)?.inverse.as_deref()
}

/// The identity that computes the exact logical negation of `id`, when the ABI defines one.
fn inverse_comparison_id(id: &ExternId) -> Option<ExternId> {
    use Comparison::*;
    match id.class() {
        Class::Scalar(scalar) => {
            let (_, operator) = id.scalar_comparison()?;
            let complement = match operator {
                Equality => Inequality,
                Inequality => Equality,
                LessThan => GreaterThanOrEqual,
                LessThanOrEqual => GreaterThan,
                GreaterThan => LessThanOrEqual,
                GreaterThanOrEqual => LessThan,
            };
            if matches!(scalar, Scalar::Single | Scalar::Double)
                && matches!(
                    operator,
                    LessThan | LessThanOrEqual | GreaterThan | GreaterThanOrEqual
                )
            {
                return None;
            }
            Some(ExternId::operator(
                complement.operator(),
                scalar,
                scalar,
                Scalar::Boolean,
            ))
        }
        Class::String => {
            let parameters = [Ty::String, Ty::String];
            let result = Ty::Scalar(Scalar::Boolean);
            let equality = ExternId::string_member("op_Equality", &parameters, result);
            let inequality = ExternId::string_member("op_Inequality", &parameters, result);
            if id == &equality {
                Some(inequality)
            } else if id == &inequality {
                Some(equality)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Import only the declared read-only contract, not a guess about a method that happens
/// to have a scalar result. In particular, a Ref operand cannot be treated as result-only.
fn declared_read_only(signature: &str, memory: Purity) -> Option<Effect> {
    if !memory.leaves_state_intact() {
        return None;
    }
    let abi = Abi::parse(signature)?;
    if abi.has_reference() {
        return None;
    }
    let returns = abi.returns();
    Some(Effect {
        reads: if returns {
            Reads::ResultOnly
        } else {
            Reads::All
        },
        returns,
        memory,
        reentrant: false,
        leaf: true,
        leaves_object_arrays: true,
        ..Effect::UNKNOWN
    })
}

fn cell_preserving(returns: bool, leaf: bool) -> Effect {
    Effect {
        reads: if returns {
            Reads::ResultOnly
        } else {
            Reads::All
        },
        returns,
        reentrant: !leaf,
        leaf,
        leaves_object_arrays: leaf,
        ..Effect::UNKNOWN
    }
}

fn build_catalog() -> HashMap<String, Effect> {
    let mut rows = HashMap::default();
    // These declarations are the same contracts the folding host reads; no separate
    // list of scalar operand type spellings can silently broaden them.
    for (&signature, &memory) in crate::table() {
        if let Some(row) = declared_read_only(signature, memory) {
            rows.insert(signature.to_owned(), row);
        }
    }
    for signature in CELL_PRESERVING_RESULTS
        .iter()
        .map(|known| known.signature())
    {
        rows.entry(signature.to_owned())
            .or_insert_with(|| cell_preserving(true, false));
    }
    for signature in VOID_WITH_UNCHANGED_CELLS
        .iter()
        .map(|known| known.signature())
    {
        rows.entry(signature.to_owned())
            .or_insert_with(|| cell_preserving(false, false));
    }
    for signature in PLAYER_GETTERS.iter().map(|known| known.signature()) {
        rows.entry(signature.to_owned())
            .or_insert(Effect::UNKNOWN)
            .present_receiver_total = true;
    }
    for signature in CONSOLE_LOGS.iter().map(|known| known.signature()) {
        rows.entry(signature.to_owned())
            .or_insert_with(|| cell_preserving(false, false))
            .console_log = true;
    }
    // The previously reviewed non-reentrant calls include both reads and mutations of
    // referenced memory. An explicit row decides cell writes separately.
    for signature in NON_REENTRANT_SIGNATURES
        .iter()
        .map(|known| known.signature())
    {
        let Some(abi) = Abi::parse(signature) else {
            continue;
        };
        let row = rows
            .entry(signature.to_owned())
            .or_insert_with(|| cell_preserving(abi.returns(), true));
        row.reentrant = false;
        row.leaf = true;
        row.leaves_object_arrays = !matches!(
            KnownExtern::lookup_builtin(signature),
            Some(
                KnownExtern::ArrayCopyArrayInt64ArrayInt64Int64
                    | KnownExtern::ArrayCopyArrayArrayInt32
                    | KnownExtern::ArrayCopyOffsets
                    | KnownExtern::ObjectSet
                    | KnownExtern::ObjectCtor
            )
        );
    }
    // No class-name or parameter-name heuristic: these four exact overloads are the
    // array operation contract for each supported element type.
    for element in Scalar::ALL
        .into_iter()
        .map(Element::Scalar)
        .chain([Element::String, Element::Object])
    {
        let mut get = cell_preserving(true, true);
        get.memory = Purity::Reads;
        let mut set = cell_preserving(false, true);
        set.array_store = true;
        set.leaves_object_arrays = element != Element::Object;
        let mut new = cell_preserving(true, true);
        new.allocates = true;
        new.leaves_object_arrays = element != Element::Object;
        rows.insert(ExternId::array_get(element).signature(), get);
        rows.insert(ExternId::array_set(element).signature(), set);
        rows.insert(ExternId::array_new(element).signature(), new);
        rows.insert(
            ExternId::new(Class::Array(element), "get_Length", &[], Ty::INT32).signature(),
            Effect {
                array_length: Some(element),
                ..get
            },
        );
    }
    // The frontend's admitted Inspector element and host array types have an exact
    // registered Length overload. Unlike guessing from the suffix Array, this does
    // not confer a read-only contract on an unregistered external type.
    for ty in std::iter::once(NamedType::SystemArray).chain(NamedType::ARRAY_TYPES.iter().copied())
    {
        let mut length = cell_preserving(true, true);
        length.memory = Purity::Reads;
        rows.insert(
            ExternId::new(Class::Named(ty), "get_Length", &[], Ty::INT32).signature(),
            length,
        );
    }
    for known in [KnownExtern::DataDictionaryCtor, KnownExtern::DataListCtor] {
        let row = rows
            .entry(known.signature().to_owned())
            .or_insert_with(|| cell_preserving(true, true));
        row.allocates = true;
    }
    for signature in CONTAINED_RESULTS.iter().map(|known| known.signature()) {
        let row = rows
            .entry(signature.to_owned())
            .or_insert_with(|| cell_preserving(true, true));
        row.reentrant = false;
        row.leaf = true;
        row.leaves_object_arrays = true;
    }
    for signature in CONTAINED_VOID.iter().map(|known| known.signature()) {
        let row = rows
            .entry(signature.to_owned())
            .or_insert_with(|| cell_preserving(false, true));
        row.reentrant = false;
        // These operations can modify object array storage.
    }

    // The types, operand directions and result of these rows are fixed by construction;
    // a newly introduced operator or overload does not inherit an infallibility proof.
    use Scalar::{Boolean, Double, Int32};
    for scalar in [Int32, Double] {
        for operator in ["Addition", "Subtraction", "Multiplication"] {
            infallible(
                &mut rows,
                ExternId::operator(operator, scalar, scalar, scalar),
            );
        }
        for operator in [
            "LessThan",
            "LessThanOrEqual",
            "GreaterThan",
            "GreaterThanOrEqual",
            "Equality",
            "Inequality",
        ] {
            infallible(
                &mut rows,
                ExternId::operator(operator, scalar, scalar, Boolean),
            );
        }
    }
    for operator in [
        "LogicalAnd",
        "LogicalOr",
        "LogicalXor",
        "LeftShift",
        "RightShift",
    ] {
        infallible(&mut rows, ExternId::operator(operator, Int32, Int32, Int32));
    }
    infallible(
        &mut rows,
        ExternId::operator("Division", Double, Double, Double),
    );
    // `convert` takes the target first. Int32 to Double never faults; Double to Int32 throws for
    // NaN and out of range.
    infallible(&mut rows, ExternId::convert(Ty::DOUBLE, Ty::INT32));
    rows.entry(ExternId::convert(Ty::INT32, Ty::DOUBLE).signature())
        .or_insert_with(|| cell_preserving(true, true))
        .faults = Faults::Narrowing;
    for (name, _) in EXACT {
        let ty = Ty::from_heap_name(name).expect("exact scalar");
        let row = rows
            .entry(ExternId::convert(Ty::DOUBLE, ty).signature())
            .or_insert_with(|| cell_preserving(true, true));
        row.widening = Some(ty);
        row.discardable = true;
    }
    // Comparing references reads both, a destroyed object included.
    for known in [KnownExtern::ObjectEquality, KnownExtern::ReferenceEquals] {
        rows.entry(known.signature().to_owned())
            .or_insert_with(|| cell_preserving(true, true))
            .discardable = true;
    }
    // Byte equality and inequality are target operations even without a fold implementation.
    for operator in ["Equality", "Inequality"] {
        rows.entry(ExternId::operator(operator, Scalar::Byte, Scalar::Byte, Boolean).signature())
            .or_insert_with(|| cell_preserving(true, true));
    }
    for (&signature, &memory) in crate::table() {
        rows.entry(signature.to_owned())
            .or_insert(Effect::UNKNOWN)
            .memory = memory;
    }
    // A length is read from the array and nothing is stored.
    rows.entry(KnownExtern::ObjectLength.signature().to_owned())
        .or_insert_with(|| cell_preserving(true, true))
        .leaves_object_arrays = true;
    for row in rows.values_mut() {
        row.leaves_dictionaries = row.memory.leaves_state_intact();
    }
    // These write something other than a dictionary. A program never holds a `DataToken`, only the
    // value read back from it.
    for known in [
        KnownExtern::DataListAdd,
        KnownExtern::ObjectSet,
        KnownExtern::DataTokenCtorDouble,
        KnownExtern::DataTokenCtorBoolean,
        KnownExtern::DataTokenCtorInt32,
        KnownExtern::DataTokenCtorString,
        // The documented property retrieves the stored string or error message.
        // This says nothing about allocation or faults on other kinds.
        // https://creators.vrchat.com/worlds/udon/data-containers/data-tokens/
        KnownExtern::DataTokenGetString,
    ] {
        rows.entry(known.signature().to_owned())
            .or_insert(Effect::UNKNOWN)
            .leaves_dictionaries = true;
    }
    for signature in RESULT_COALESCIBLE.iter().map(|known| known.signature()) {
        rows.entry(signature.to_owned())
            .or_insert(Effect::UNKNOWN)
            .result_coalescible = true;
    }
    rows
}

fn infallible(rows: &mut HashMap<String, Effect>, id: ExternId) {
    let row = rows
        .entry(id.signature())
        .or_insert_with(|| cell_preserving(true, true));
    row.faults = Faults::Never;
}

/// Signatures verified through public APIs whose result may be written straight into the slot a
/// following copy would move it to (`instruction::result_coalesce`). Part of that optimization's
/// admission contract; `catalog_tests` requires every entry to have a catalog row.
const RESULT_COALESCIBLE: &[KnownExtern] = &[
    KnownExtern::ArrayGetLength,
    KnownExtern::BooleanArrayGet,
    KnownExtern::BooleanArrayCtor,
    KnownExtern::BooleanArrayGetLength,
    KnownExtern::ByteParse,
    KnownExtern::ByteEquality,
    KnownExtern::ByteGet,
    KnownExtern::ByteArrayCtor,
    KnownExtern::ByteLength,
    KnownExtern::CharToString,
    KnownExtern::CharArrayGet,
    KnownExtern::CharArrayGetLength,
    KnownExtern::DoubleToByte,
    KnownExtern::ConvertToChar,
    KnownExtern::ByteToDouble,
    KnownExtern::IntToDouble,
    KnownExtern::ConvertToDoubleInt64,
    KnownExtern::ConvertToDoubleSingle,
    KnownExtern::ConvertToDoubleUInt32,
    KnownExtern::ByteToInt,
    KnownExtern::ConvertToInt32Char,
    KnownExtern::DoubleToInt,
    KnownExtern::ConvertToInt32Int64,
    KnownExtern::ConvertToInt64Byte,
    KnownExtern::ConvertToInt64Double,
    KnownExtern::ToInt64,
    KnownExtern::ConvertToInt64UInt32,
    KnownExtern::ConvertToSingle,
    KnownExtern::ConvertToUInt32Double,
    KnownExtern::ConvertToUInt64Double,
    KnownExtern::DoubleAddition,
    KnownExtern::DoubleLess,
    KnownExtern::DoubleMul,
    KnownExtern::DoubleRemainder,
    KnownExtern::Int32Parse,
    KnownExtern::Int32ToString,
    KnownExtern::IntAdd,
    KnownExtern::IntEq,
    KnownExtern::IntGreaterEqual,
    KnownExtern::IntGreater,
    KnownExtern::IntNe,
    KnownExtern::IntShiftLeft,
    KnownExtern::IntLess,
    KnownExtern::IntAnd,
    KnownExtern::IntOr,
    KnownExtern::IntRemainder,
    KnownExtern::IntShiftRight,
    KnownExtern::IntSub,
    KnownExtern::Int32ArrayGet,
    KnownExtern::Int32ArrayGetLength,
    KnownExtern::Int64Parse,
    KnownExtern::Int64Addition,
    KnownExtern::Int64Division,
    KnownExtern::Int64LessThan,
    KnownExtern::Int64Sub,
    KnownExtern::MathAbsDouble,
    KnownExtern::MathCeiling,
    KnownExtern::MathFloor,
    KnownExtern::MathMax,
    KnownExtern::MathMin,
    KnownExtern::MathMinInt64Int64,
    KnownExtern::MathPow,
    KnownExtern::MathSqrt,
    KnownExtern::Truncate,
    KnownExtern::ReferenceEquals,
    KnownExtern::ObjectGet,
    KnownExtern::ObjectCtor,
    KnownExtern::ObjectLength,
    KnownExtern::SingleAddition,
    KnownExtern::SingleDivision,
    KnownExtern::SingleGreaterThanOrEqual,
    KnownExtern::SingleGreaterThan,
    KnownExtern::SingleLessThanOrEqual,
    KnownExtern::SingleLessThan,
    KnownExtern::SingleMultiplication,
    KnownExtern::SingleSubtraction,
    KnownExtern::SingleArrayGet,
    KnownExtern::SingleArrayGetLength,
    KnownExtern::StringCompareOrdinal,
    KnownExtern::StringConcat,
    KnownExtern::StringIndexOfComparison,
    KnownExtern::StringReplace,
    KnownExtern::StringSubstring,
    KnownExtern::StringToCharArray,
    KnownExtern::StringToCharArrayInt32Int32,
    KnownExtern::StringGetLength,
    KnownExtern::StringArrayGet,
    KnownExtern::StringArrayGetLength,
    KnownExtern::UInt32Parse,
    KnownExtern::UIntEq,
    KnownExtern::UInt32LogicalAnd,
    KnownExtern::UInt32RightShift,
    KnownExtern::UIntArrayGet,
    KnownExtern::UIntArrayNew,
    KnownExtern::UInt32ArrayGetLength,
    KnownExtern::UInt64Parse,
    KnownExtern::MathfAbsInt32,
    KnownExtern::MathfAbsSingle,
    KnownExtern::MathfAcos,
    KnownExtern::MathfApproximately,
    KnownExtern::MathfAsin,
    KnownExtern::MathfAtan2,
    KnownExtern::MathfAtan,
    KnownExtern::MathfCeilToInt,
    KnownExtern::MathfCeil,
    KnownExtern::MathfClamp01,
    KnownExtern::MathfClampInt32Int32Int32,
    KnownExtern::MathfClampSingleSingleSingle,
    KnownExtern::MathfClosestPowerOfTwo,
    KnownExtern::MathfCos,
    KnownExtern::MathfDeltaAngle,
    KnownExtern::MathfExp,
    KnownExtern::MathfFloorToInt,
    KnownExtern::MathfFloor,
    KnownExtern::MathfGammaToLinearSpace,
    KnownExtern::MathfInverseLerp,
    KnownExtern::MathfIsPowerOfTwo,
    KnownExtern::MathfLerpAngle,
    KnownExtern::MathfLerpUnclamped,
    KnownExtern::MathfLerp,
    KnownExtern::MathfLinearToGammaSpace,
    KnownExtern::MathfLog10,
    KnownExtern::MathfLogSingleSingle,
    KnownExtern::MathfLogSingle,
    KnownExtern::MathfMax,
    KnownExtern::MathfMaxSingleSingle,
    KnownExtern::IntMin,
    KnownExtern::MathfMin,
    KnownExtern::MathfMoveTowardsAngle,
    KnownExtern::MathfMoveTowards,
    KnownExtern::MathfNextPowerOfTwo,
    KnownExtern::MathfPerlinNoise1D,
    KnownExtern::MathfPerlinNoise,
    KnownExtern::MathfPingPong,
    KnownExtern::MathfPow,
    KnownExtern::MathfRepeat,
    KnownExtern::MathfRoundToInt,
    KnownExtern::MathfRound,
    KnownExtern::MathfSign,
    KnownExtern::MathfSin,
    KnownExtern::MathfSmoothStep,
    KnownExtern::MathfSqrt,
    KnownExtern::MathfTan,
    KnownExtern::Vector2Angle,
    KnownExtern::Vector2ClampMagnitude,
    KnownExtern::Vector2Distance,
    KnownExtern::Vector2Dot,
    KnownExtern::Vector2LerpUnclamped,
    KnownExtern::Vector2Lerp,
    KnownExtern::Vector2Max,
    KnownExtern::Vector2Min,
    KnownExtern::Vector2MoveTowards,
    KnownExtern::Vector2Perpendicular,
    KnownExtern::Vector2Reflect,
    KnownExtern::Vector2Scale,
    KnownExtern::Vector2SignedAngle,
    KnownExtern::Vector2Ctor,
    KnownExtern::Vector2GetMagnitude,
    KnownExtern::Vector2GetNormalized,
    KnownExtern::Vector2GetSqrMagnitude,
    KnownExtern::Vector2GetX,
    KnownExtern::Vector2GetY,
    KnownExtern::Vector2Addition,
    KnownExtern::Vector2Multiply,
    KnownExtern::Vector2Subtraction,
    KnownExtern::Vector3Angle,
    KnownExtern::Vector3ClampMagnitude,
    KnownExtern::Vector3Cross,
    KnownExtern::Vector3Distance,
    KnownExtern::Vector3Dot,
    KnownExtern::Vector3LerpUnclamped,
    KnownExtern::Vector3Lerp,
    KnownExtern::Vector3Max,
    KnownExtern::Vector3Min,
    KnownExtern::Vector3MoveTowards,
    KnownExtern::Vector3ProjectOnPlane,
    KnownExtern::Vector3Project,
    KnownExtern::Vector3Reflect,
    KnownExtern::Vector3Scale,
    KnownExtern::Vector3SignedAngle,
    KnownExtern::Vector3Ctor,
    KnownExtern::Vector3GetMagnitude,
    KnownExtern::Vector3GetNormalized,
    KnownExtern::Vector3GetSqrMagnitude,
    KnownExtern::Vector3GetX,
    KnownExtern::Vector3GetY,
    KnownExtern::Vector3GetZ,
    KnownExtern::Vector3Addition,
    KnownExtern::Vector3Division,
    KnownExtern::Vector3Multiply,
    KnownExtern::Vector3Subtraction,
];

/// The `VRCPlayerApi` getters admitted for a non-null handle, including an invalid one. Do not
/// assume other getters have this contract; their fault behaviour is not established.
const PLAYER_GETTERS: &[KnownExtern] = &[
    KnownExtern::VRCPlayerApiGetPlayerId,
    KnownExtern::VRCPlayerApiGetDisplayName,
    KnownExtern::VRCPlayerApiGetIsLocal,
    KnownExtern::VRCPlayerApiGetIsMaster,
];

const CONSOLE_LOGS: &[KnownExtern] = &[
    KnownExtern::DebugLog,
    KnownExtern::DebugLogWarning,
    KnownExtern::DebugLogError,
];

const VOID_WITH_UNCHANGED_CELLS: &[KnownExtern] = &[
    KnownExtern::ArrayClear,
    KnownExtern::ArrayConstrainedCopy,
    KnownExtern::ArrayCopyArrayArrayInt32,
    KnownExtern::ArrayCopyOffsets,
    KnownExtern::ArrayCopyArrayInt64ArrayInt64Int64,
    KnownExtern::ArrayReverseArray,
    KnownExtern::ArrayReverseArrayInt32Int32,
    KnownExtern::DebugLog,
    KnownExtern::DebugLogWarning,
    KnownExtern::DebugLogError,
    KnownExtern::ObjectDestroy,
    KnownExtern::DataDictionaryClear,
    KnownExtern::DataDictionarySetValue,
    KnownExtern::DataDictionarySetItem,
    KnownExtern::DataListAdd,
    KnownExtern::DataListClear,
    KnownExtern::DataListInsert,
    KnownExtern::DataListRemoveAt,
    KnownExtern::DataListSort,
    KnownExtern::DataListSetItem,
    KnownExtern::VRCPlayerApiArraySet,
    KnownExtern::InterfacesIUdonEventReceiverSendCustomEvent,
    KnownExtern::InterfacesIUdonEventReceiverSendCustomEventDelayedSeconds,
    KnownExtern::InterfacesIUdonEventReceiverSendCustomEventDelayedFrames,
    KnownExtern::InterfacesIUdonEventReceiverSetProgramVariable,
];

const NON_REENTRANT_SIGNATURES: &[KnownExtern] = &[
    // A pose setter. Unity documents no message that it sends before it returns: the transform
    // messages answer changes of the hierarchy, and physics ones wait for its own step.
    KnownExtern::TransformSetPosition,
    KnownExtern::TransformSetLocalPosition,
    KnownExtern::TransformSetRotation,
    KnownExtern::TransformSetLocalRotation,
    KnownExtern::TransformSetLocalScale,
    KnownExtern::TransformSetEulerAngles,
    KnownExtern::TransformSetLocalEulerAngles,
    KnownExtern::MathfSin,
    KnownExtern::MathfCos,
    KnownExtern::MathfTan,
    KnownExtern::MathfAtan2,
    KnownExtern::MathfAtan,
    KnownExtern::MathfAsin,
    KnownExtern::MathfAcos,
    KnownExtern::MathfLogSingle,
    KnownExtern::MathfLog10,
    KnownExtern::MathfExp,
    KnownExtern::MathfPow,
    KnownExtern::Int32ToString,
    KnownExtern::ArrayGetLength,
    KnownExtern::StringToCharArrayInt32Int32,
    KnownExtern::DataListGetCount,
    KnownExtern::DataDictionaryGetCount,
    KnownExtern::DataDictionaryGetItem,
    KnownExtern::DataDictionaryContainsKey,
    KnownExtern::DataDictionarySetValue,
    KnownExtern::DataListGetItem,
    KnownExtern::DataListAdd,
    KnownExtern::DataTokenCtorDouble,
    KnownExtern::DataTokenGetDouble,
    KnownExtern::ArrayCopyArrayInt64ArrayInt64Int64,
    KnownExtern::ArrayCopyArrayArrayInt32,
    KnownExtern::ArrayCopyOffsets,
    KnownExtern::StringArrayGet,
    KnownExtern::StringArraySet,
    KnownExtern::StringArrayGetLength,
    KnownExtern::ObjectLength,
    KnownExtern::ObjectGet,
    // Why these allocations and stores are leaves: an array constructor and an element store run
    // no project code, and neither does the construction of a native dictionary.
    KnownExtern::ObjectSet,
    KnownExtern::ObjectCtor,
    KnownExtern::DataDictionaryCtor,
    KnownExtern::DataTokenGetBoolean,
    KnownExtern::DataTokenGetString,
    KnownExtern::ReferenceEquals,
    KnownExtern::ObjectEquality,
    KnownExtern::ConvertToString,
    KnownExtern::ConvertToInt32Object,
    KnownExtern::ConvertToDoubleObject,
    KnownExtern::ConvertToBoolean,
];

// The remaining cell-preserving results are explicit contracts even when the call is not
// foldable (environment state, a new reference, or a mutation of the referenced object).
const CELL_PRESERVING_RESULTS: &[KnownExtern] = &[
    // The static, by-value overload may call ToString on its arguments, but cannot
    // replace the operand cells themselves. Keep its memory and reentrancy barriers.
    KnownExtern::StringConcatObjectObject,
    KnownExtern::RandomRangeInt32Int32,
    KnownExtern::RandomRangeSingleSingle,
    KnownExtern::RandomGetInsideUnitCircle,
    KnownExtern::RandomGetInsideUnitSphere,
    KnownExtern::RandomGetOnUnitSphere,
    KnownExtern::RandomGetRotationUniform,
    KnownExtern::RandomGetRotation,
    KnownExtern::RandomGetValue,
    KnownExtern::VRCPlayerApiGetPlayers,
    KnownExtern::VRCPlayerApiGetDisplayName,
    KnownExtern::VRCPlayerApiArrayCtor,
    KnownExtern::InterfacesIUdonEventReceiverGetProgramVariableStringToObject,
];

const CONTAINED_RESULTS: &[KnownExtern] = &[
    // Reads a variable of a program; no program runs.
    KnownExtern::InterfacesIUdonEventReceiverGetProgramVariableStringToObject,
    KnownExtern::InterfacesIUdonEventReceiverGetProgramVariableType,
    KnownExtern::ByteParse,
    KnownExtern::CharToString,
    KnownExtern::DateTimeGetUtcNow,
    KnownExtern::Clock,
    // Why the other `Time` getters too: each only reads the engine clock and raises no event.
    KnownExtern::TimeDeltaTime,
    KnownExtern::TimeFixedDeltaTime,
    KnownExtern::TimeFixedTime,
    KnownExtern::TimeFixedTimeAsDouble,
    KnownExtern::TimeFixedUnscaledDeltaTime,
    KnownExtern::TimeFixedUnscaledTime,
    KnownExtern::TimeFixedUnscaledTimeAsDouble,
    KnownExtern::TimeFrameCount,
    KnownExtern::TimeInFixedTimeStep,
    KnownExtern::TimeRealtimeSinceStartup,
    KnownExtern::TimeSmoothDeltaTime,
    KnownExtern::TimeTime,
    KnownExtern::TimeTimeAsDouble,
    KnownExtern::TimeTimeSinceLevelLoad,
    KnownExtern::TimeTimeSinceLevelLoadAsDouble,
    KnownExtern::TimeUnscaledDeltaTime,
    KnownExtern::TimeUnscaledTime,
    KnownExtern::TimeUnscaledTimeAsDouble,
    KnownExtern::GuidNewGuid,
    KnownExtern::Int32ToStringIFormatProvider,
    KnownExtern::Int32ToString,
    KnownExtern::Int32ToStringString,
    KnownExtern::Int64ToStringIFormatProvider,
    KnownExtern::Int64ToString,
    KnownExtern::Int64ToStringString,
    KnownExtern::UInt32ToStringIFormatProvider,
    KnownExtern::UInt32ToString,
    KnownExtern::UInt32ToStringString,
    KnownExtern::UInt64ToStringIFormatProvider,
    KnownExtern::UInt64ToString,
    KnownExtern::UInt64ToStringString,
    KnownExtern::StringConcat,
    KnownExtern::StringJoin,
    KnownExtern::StringReplace,
    KnownExtern::StringSubstring,
    KnownExtern::StringToCharArray,
    KnownExtern::StringToCharArrayInt32Int32,
    KnownExtern::StringToLowerInvariant,
    KnownExtern::StringToUpperInvariant,
    KnownExtern::StringTrimEnd,
    KnownExtern::StringTrimStart,
    KnownExtern::StringTrim,
    KnownExtern::DataDictionaryGetKeys,
    KnownExtern::DataDictionaryGetValues,
    KnownExtern::DataDictionaryRemove,
    KnownExtern::DataDictionaryShallowClone,
    KnownExtern::DataListGetRange,
    KnownExtern::DataListRemove,
    KnownExtern::DataTokenCtorBoolean,
    KnownExtern::DataTokenCtorByte,
    KnownExtern::DataTokenCtorDouble,
    KnownExtern::DataTokenCtorInt16,
    KnownExtern::DataTokenCtorInt32,
    KnownExtern::DataTokenCtorInt64,
    KnownExtern::DataTokenCtor,
    KnownExtern::DataTokenCtorSByte,
    KnownExtern::DataTokenCtorSingle,
    KnownExtern::DataTokenCtorString,
    KnownExtern::DataTokenCtorUInt16,
    KnownExtern::DataTokenCtorUInt32,
    KnownExtern::DataTokenCtorUInt64,
    KnownExtern::DataTokenCtorDataDictionary,
    KnownExtern::DataTokenCtorDataError,
    KnownExtern::DataTokenCtorDataList,
    KnownExtern::DataTokenImplicitBoolean,
    KnownExtern::DataTokenImplicitByte,
    KnownExtern::DataTokenImplicitDouble,
    KnownExtern::DataTokenImplicitInt16,
    KnownExtern::DataTokenImplicitInt32,
    KnownExtern::DataTokenImplicitInt64,
    KnownExtern::DataTokenImplicitSByte,
    KnownExtern::DataTokenImplicitSingle,
    KnownExtern::DataTokenImplicitString,
    KnownExtern::DataTokenImplicitUInt16,
    KnownExtern::DataTokenImplicitUInt32,
    KnownExtern::DataTokenImplicitUInt64,
    KnownExtern::DataTokenImplicitObject,
    KnownExtern::DataTokenImplicitDataDictionary,
    KnownExtern::DataTokenImplicitDataError,
    KnownExtern::DataTokenImplicitDataList,
];

const CONTAINED_VOID: &[KnownExtern] = &[
    KnownExtern::ArrayClear,
    KnownExtern::ArrayConstrainedCopy,
    KnownExtern::ArrayReverseArray,
    KnownExtern::ArrayReverseArrayInt32Int32,
];

/// Value types that can be stored without a reference to another object.
pub const SCALAR_TYPES: &[&str] = &[
    "SystemBoolean",
    "SystemByte",
    "SystemSByte",
    "SystemInt16",
    "SystemUInt16",
    "SystemChar",
    "SystemInt32",
    "SystemUInt32",
    "SystemInt64",
    "SystemUInt64",
    "SystemSingle",
    "SystemDouble",
    "UnityEngineVector2",
    "UnityEngineVector3",
    "UnityEngineVector4",
    "UnityEngineQuaternion",
    "UnityEngineColor",
];
