//! Names and option types the layers of the frontend share: the reserved names of the helper
//! functions, the interface types the project loader hands the lowering and `CompileOptions`.

/// Internal key for a field of one linked helper binding. Both parts are identifiers,
/// so the dot is unambiguous and no direct/serialized slot can use this key.
pub fn helper_program_key(owner: &str, field: &str) -> String {
    format!(".{owner}.{field}")
}

/// The `STRING_TEXT_SOURCE` function whose calls are the backend's relative position of an index.
pub const RELATIVE_POSITION_NAME: &str = "__typeudon_relative_position";

/// The functions of `STRING_TEXT_SOURCE` behind `Array.prototype.at`, by element kind.
pub const ARRAY_AT_NAMES: [&str; 9] = [
    "__typeudon_array_at_numbers",
    "__typeudon_array_at_strings",
    "__typeudon_array_at_booleans",
    "__typeudon_array_at_null_numbers",
    "__typeudon_array_at_null_strings",
    "__typeudon_array_at_null_booleans",
    "__typeudon_array_at_nullable_numbers",
    "__typeudon_array_at_nullable_strings",
    "__typeudon_array_at_nullable_booleans",
];

/// The `ARRAY_AT_NAMES` function that reads an array of this element representation: a helper's
/// parameter type has to be the receiver's own representation.
pub fn array_at_name(element: crate::hir::ArrayElementKind) -> Option<&'static str> {
    use crate::hir::{ArrayElementKind as E, ScalarKind as K};
    let (representation, kind) = match element {
        E::Scalar(kind) => (0, kind),
        E::NullHoles(kind) => (3, kind),
        E::NullableScalar(kind) => (6, kind),
        _ => return None,
    };
    let offset = match kind {
        K::Number => 0,
        K::String => 1,
        K::Boolean => 2,
        _ => return None,
    };
    Some(ARRAY_AT_NAMES[representation + offset])
}

/// The reserved name of the function that prints a Number exactly. The driver appends
/// `NUMBER_TEXT_SOURCE` to a program the backend could not print, and the lowering then routes
/// every Number-to-text conversion through it.
pub const NUMBER_TEXT_NAME: &str = "__typeudon_number_text";
/// The exact finite integer text of NUMBER_TEXT_SOURCE, not shortest Number formatting.
pub const NUMBER_INTEGER_TEXT_NAME: &str = "__typeudon_number_integer_text";
/// The function of `NUMBER_TEXT_SOURCE` that implements `Number.prototype.toFixed`.
pub const NUMBER_FIXED_NAME: &str = "__typeudon_number_fixed";
/// The functions of `NUMBER_TEXT_SOURCE` that implement `toExponential` and `toPrecision`.
pub const NUMBER_EXPONENTIAL_NAME: &str = "__typeudon_number_exponential";
pub const NUMBER_PRECISION_NAME: &str = "__typeudon_number_precision";
/// The function of `NUMBER_TEXT_SOURCE` that implements `parseInt(text, radix)` for a power of two.
pub const NUMBER_PARSE_INT_NAME: &str = "__typeudon_number_parse_int";
/// The function of `NUMBER_TEXT_SOURCE` that implements `Number.prototype.toString(radix)`.
pub const NUMBER_RADIX_NAME: &str = "__typeudon_number_radix";
/// The function of `NUMBER_TEXT_SOURCE` that implements `BigInt.prototype.toString(radix)`.
pub const BIGINT_RADIX_NAME: &str = "__typeudon_bigint_radix";
/// The function of `NUMBER_TEXT_SOURCE` that implements `parseFloat`.
pub const NUMBER_PARSE_NAME: &str = "__typeudon_number_parse";
/// The function of `NUMBER_TEXT_SOURCE` that implements `Number(text)` and `+text`.
pub const NUMBER_FROM_STRING_NAME: &str = "__typeudon_number_from_string";
/// The functions of `BIGINT_TEXT_SOURCE` that add, subtract, multiply and negate bigints.
pub const BIGINT_ADD_NAME: &str = "__typeudon_bigint_add";
pub const BIGINT_SUB_NAME: &str = "__typeudon_bigint_sub";
pub const BIGINT_MUL_NAME: &str = "__typeudon_bigint_mul";
pub const BIGINT_NEG_NAME: &str = "__typeudon_bigint_neg";
pub const BIGINT_DIV_NAME: &str = "__typeudon_bigint_div";
pub const BIGINT_REM_NAME: &str = "__typeudon_bigint_rem";
pub const BIGINT_POW_NAME: &str = "__typeudon_bigint_pow";
pub const BIGINT_SHL_NAME: &str = "__typeudon_bigint_shl";
pub const BIGINT_SHR_NAME: &str = "__typeudon_bigint_shr";
pub const BIGINT_NOT_NAME: &str = "__typeudon_bigint_not";
pub const BIGINT_AND_NAME: &str = "__typeudon_bigint_and";
pub const BIGINT_OR_NAME: &str = "__typeudon_bigint_or";
pub const BIGINT_XOR_NAME: &str = "__typeudon_bigint_xor";
/// The function of `STRING_TEXT_SOURCE` that splits a string into its code points.
pub const STRING_CHARS_NAME: &str = "__typeudon_string_chars";
/// The function of `STRING_TEXT_SOURCE` behind `padStart` and `padEnd`.
pub const STRING_PAD_NAME: &str = "__typeudon_string_pad";
/// The functions of `STRING_TEXT_SOURCE` behind `String.fromCodePoint(code)` and the sole-spread
/// `String.fromCharCode(...codes)`.
pub const STRING_CODE_POINT_NAME: &str = "__typeudon_string_from_code_point";
pub const STRING_CHAR_CODES_NAME: &str = "__typeudon_string_from_char_codes";
/// The function of `STRING_TEXT_SOURCE` behind `replace` of two strings.
pub const STRING_REPLACE_NAME: &str = "__typeudon_string_replace";
/// The function of `STRING_TEXT_SOURCE` behind `Object.is` of two numbers.
pub const OBJECT_IS_NUMBER_NAME: &str = "__typeudon_object_is_number";
/// The function of `STRING_TEXT_SOURCE` behind `replaceAll` of two strings.
pub const STRING_REPLACE_ALL_NAME: &str = "__typeudon_string_replace_all";
/// The functions of `STRING_TEXT_SOURCE` behind `Array.prototype.flat`, by element kind.
pub const ARRAY_FLAT_NUMBERS_NAME: &str = "__typeudon_array_flat_numbers";
pub const ARRAY_FLAT_STRINGS_NAME: &str = "__typeudon_array_flat_strings";
pub const ARRAY_FLAT_BOOLEANS_NAME: &str = "__typeudon_array_flat_booleans";
/// The function of `STRING_TEXT_SOURCE` that writes a string as a JSON string literal.
pub const JSON_STRING_NAME: &str = "__typeudon_json_string";
/// The functions of `STRING_TEXT_SOURCE` that write an array of booleans or of strings as JSON.
pub const JSON_BOOLEANS_NAME: &str = "__typeudon_json_booleans";
pub const JSON_STRINGS_NAME: &str = "__typeudon_json_strings";
/// The function of `NUMBER_TEXT_SOURCE` that writes an array of numbers as JSON.
pub const JSON_NUMBERS_NAME: &str = "__typeudon_json_numbers";
/// The functions that write an array of numbers, booleans or strings that may hold `null`.
pub const JSON_NUMBERS_OR_NULL_NAME: &str = "__typeudon_json_numbers_or_null";
pub const JSON_BOOLEANS_OR_NULL_NAME: &str = "__typeudon_json_booleans_or_null";
pub const JSON_STRINGS_OR_NULL_NAME: &str = "__typeudon_json_strings_or_null";
/// The same for an array whose elements may also be `undefined`, which is another representation.
pub const JSON_NUMBERS_NULLABLE_NAME: &str = "__typeudon_json_numbers_nullable";
pub const JSON_BOOLEANS_NULLABLE_NAME: &str = "__typeudon_json_booleans_nullable";
pub const JSON_STRINGS_NULLABLE_NAME: &str = "__typeudon_json_strings_nullable";
/// The same for an array whose elements may be `undefined` and never `null`.
pub const JSON_NUMBERS_UNDEFINED_NAME: &str = "__typeudon_json_numbers_undefined";
pub const JSON_BOOLEANS_UNDEFINED_NAME: &str = "__typeudon_json_booleans_undefined";
pub const JSON_STRINGS_UNDEFINED_NAME: &str = "__typeudon_json_strings_undefined";
/// The functions that write an array of arrays of numbers, booleans or strings as JSON.
pub const JSON_NUMBER_ROWS_NAME: &str = "__typeudon_json_number_rows";
pub const JSON_BOOLEAN_ROWS_NAME: &str = "__typeudon_json_boolean_rows";
pub const JSON_STRING_ROWS_NAME: &str = "__typeudon_json_string_rows";
pub const JSON_NUMBER_CUBES_NAME: &str = "__typeudon_json_number_cubes";
pub const JSON_BOOLEAN_CUBES_NAME: &str = "__typeudon_json_boolean_cubes";
pub const JSON_STRING_CUBES_NAME: &str = "__typeudon_json_string_cubes";
pub const JSON_NUMBER_HYPERCUBES_NAME: &str = "__typeudon_json_number_hypercubes";
pub const JSON_BOOLEAN_HYPERCUBES_NAME: &str = "__typeudon_json_boolean_hypercubes";
pub const JSON_STRING_HYPERCUBES_NAME: &str = "__typeudon_json_string_hypercubes";

/// The mark the `private_names` normalization keeps at the start of the name of a member that was
/// written `#name`. Why a mark and not a recorded set: later stages rewrite the text, and no
/// author-written identifier can start with it, so the name itself is the identity.
pub const PRIVATE_NAME_MARK: char = '#';

/// The ordinary member name the `private_names` normalization gives `#name`.
pub fn renamed_private_name(name: &str) -> String {
    format!("{PRIVATE_NAME_MARK}{name}")
}

/// Whether `name` is the result of `renamed_private_name`.
pub fn is_renamed_private_name(name: &str) -> bool {
    name.starts_with(PRIVATE_NAME_MARK)
}

/// What a type id prefix names, as the step that wrote the prefix knew it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TypeIdKind {
    /// A hand-written UdonSharp behaviour, which exports no type id.
    HandWritten,
    /// An interface a serialized field holds: its segment is `&<identity>#<Name>(`.
    Interface,
    /// A class of the project: `<identity>#<Name>(`.
    Class,
}

/// The type id a class or interface exports, kept as the parts the linking step had when it wrote
/// it, so that no consumer has to parse the text back.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeIdPrefix {
    pub kind: TypeIdKind,
    /// `<package name>:<module path>`; empty for a hand-written behaviour.
    pub identity: String,
    /// The name as the class or interface was written in its own file.
    pub name: String,
    /// The text of each interface that this one extends, directly or not: a handle of this one
    /// may be called through any of them.
    pub bases: Vec<String>,
}

/// Nominal declaration identity within the module identity issued by the linker.
pub fn qualified_type_identity(module: &str, name: &str) -> String {
    format!("{module}#{name}")
}

impl TypeIdPrefix {
    pub fn qualified_identity(&self) -> String {
        qualified_type_identity(&self.identity, &self.name)
    }

    /// The text the type id of the class begins with, which the program exports and compares.
    pub fn text(&self) -> String {
        match self.kind {
            TypeIdKind::HandWritten => format!("!{}", self.name),
            TypeIdKind::Interface => format!("&{}(", self.qualified_identity()),
            TypeIdKind::Class => format!("{}(", self.qualified_identity()),
        }
    }
}

/// The original checked class declaration, independent of whether linking keeps its body.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OriginalClassDeclaration {
    /// The unique current top-level binding, only a lookup key, never the nominal identity.
    pub linked_name: String,
    pub prefix: TypeIdPrefix,
    pub declaration_start: u32,
    /// For a runtime entry, the original declarations whose public prefixes it exports.
    pub published_as: Vec<TypeIdPrefix>,
    /// A type-only declaration may be projected to an interface by linking.
    pub projected: bool,
}

/// An interface a behaviour class exports one wrapper per method for, so that a caller that holds
/// only the interface can run any implementer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InterfaceExport {
    /// `<package name>:<module path>#<interface name>`, the interface's own identity.
    pub identity: String,
    /// The methods of the interface and of those it extends that a call can admit, sorted by
    /// name in UTF-16 code-unit order.
    pub members: Vec<InterfaceMember>,
}

/// A method of an interface as its declaration names it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InterfaceMember {
    /// Only this checked contract can supply every input of a defaulted Number handler.
    pub required_numbers_void: bool,
    pub name: String,
    pub parameters: Vec<String>,
}

#[derive(Clone, Copy)]
pub struct CompileOptions<'a> {
    pub slice_budget: Option<u32>,
    /// `--slice-time-ms`: a slice ends once this much time has passed since its event began;
    /// `slice_budget` is then how many instructions run between two readings of the clock.
    pub slice_time_ms: Option<u32>,
    /// Whether a synchronous helper under an async function is made suspendable as well
    /// (`--slice-callees`), without adding a Promise reaction to the source execution order.
    pub slice_callees: bool,
    /// `--slice-fallback` (batch): a program that cannot be sliced is compiled atomically, with a
    /// `SLICING_UNAVAILABLE` warning, instead of failing. Nothing outside the batch driver reads it.
    pub slice_fallback: bool,
    /// The entry file's name without `.ts`. The program is the class of that name that carries the
    /// authenticated `@UdonBehaviour()` and extends `TypeUdonBehaviour`; a file without one is a
    /// helper. Why not choose among the classes: which one is a program must follow from the
    /// declarations, so that a batch, the CLI and an importer agree on it. A source compiled
    /// in memory without a name has no file to be named after, so its program is its one class
    /// that carries both.
    pub entry_name: Option<&'a str>,
    /// The text of the entry file when it is not the file's own: the file entry points read it
    /// in place of the file (`project::link_text`). Why not a source given as text: the project
    /// around the file still has to resolve from its directory.
    pub entry_text: Option<&'a str>,
    pub method_name: Option<&'a str>,
    /// Not a list of event names: the host raises whatever events a behaviour declares, so a
    /// caller that had to spell them out could ship a program that never answers one it forgot.
    pub all_events: bool,
    pub observe_return: bool,
    pub optimize: bool,
    /// Optional predicate supplied by the caller for a particular target's extern capabilities.
    /// It does not change the compiler's language or effect contracts.
    pub extern_supported: Option<fn(&str) -> bool>,
    /// Compile without folding any call or `_start`; see `EmitOptions::no_fold`.
    pub no_fold: bool,
    /// How hard the range solve searches the loops at first; absent means `Effort::Innermost`,
    /// and a refused emission that skipped a loop search gets one `Effort::Full` retry. See
    /// `EmitOptions::relation_effort`.
    pub relation_effort: Option<typeudon_hir::effort::Effort>,
    /// `<package name>:<module path>` of the entry: the declaration's own identity, which the
    /// program exports as its type id. A project without a
    /// name has none, and its programs export no type id.
    pub identity: Option<&'a str>,
    /// The `<identity>#<Class>(` that the type id of each class reached only as a type begins with.
    pub type_id_prefixes: &'a [(String, TypeIdPrefix)],
    /// Original module boundaries may have been erased for these linker bindings.
    pub module_renames: &'a [(String, String)],
    pub original_classes: &'a [OriginalClassDeclaration],
    /// The classes reached only as a type that carry `@UdonBehaviour`, by the linker's name.
    pub root_classes: &'a [String],
    /// The behaviour classes whose constructor the link scanned and left where the source wrote it,
    /// by the linker's name: lowering runs it once before the first entry. Any other behaviour
    /// constructor was not shown to be movable and is refused.
    pub constructed_classes: &'a [String],
    /// The program each `@SubBehaviour` field holds, by the field's name and the class it builds:
    /// the class itself, or the program derived for the arguments it is built with.
    pub sub_programs: &'a [(String, String, String)],
    /// For each class the entry declares, the type-id prefixes of the classes it extends.
    pub ancestor_prefixes: &'a [(String, Vec<String>)],
    /// For each class the entry declares, the interfaces it exports a name set for.
    pub interface_exports: &'a [(String, Vec<InterfaceExport>)],
    /// The classes the entry module declares itself, when the linked program also holds the
    /// classes of the modules it imports (which carry generated names). `None` when there is one
    /// module: every class is then the entry's. Why not an empty list for that: an entry that
    /// declares no class would then own every imported one.
    pub entry_classes: Option<&'a [String]>,
    /// The linked names of declarations whose values are behaviour handles, as the linker
    /// recorded them.
    pub behaviour_handles: &'a [String],
    /// The methods each class of the program's files writes, by the class's linked name.
    pub behaviour_classes: &'a [BehaviourClass],
    /// Checked source return requests, only supplied by authored source validation.
    pub deferred_reason_claims: &'a [crate::unsafe_assertions::DeferredReasonClaim],
    /// The ordinary Number printer entry. Either Number selector links `NUMBER_TEXT_SOURCE`;
    /// the source given to `lower_source` must not hold it. Why not recognise the printer by its
    /// name alone: a project's own function of that name would be replaced by it.
    pub number_printer: bool,
    /// A separately requested implicit root of the same source for exact integer text.
    pub number_integer_text: bool,
    /// `lower_source` links `BIGINT_TEXT_SOURCE` after the program, for the same reason.
    pub bigint_helpers: bool,
    /// `lower_source` links `STRING_TEXT_SOURCE` after the program, for the same reason.
    pub string_helpers: bool,
    /// A member read through an array element that may be absent throws a TypeError, as in
    /// ECMAScript. Why not always: the check is a call in the element's loop, which the range and
    /// array proofs of that loop do not look through, so a program the plain compilation accepts
    /// would lose them; the driver asks for it when the plain compilation was refused.
    /// The lowering asks for the Number printer when the checker recorded an operand of a
    /// number-to-text conversion and the printer is not linked. Why before the backend: whether a
    /// proof names the text is decided by the backend after its pre-analysis, and a refusal there
    /// discards that whole attempt; the call the lowering wraps the operand in is elided where a
    /// proof names the text, and the driver reports a printer nothing called (see
    /// `Artifact::number_helpers_called`).
    pub ask_printer_for_conversions: bool,
    /// The normalized TypeScript and the JavaScript Node runs for a behaviour whose class is
    /// erased are printed from a second type check of the text before the erasure, about a fifth
    /// of the time of an attempt. Why not always: the batch and the single-file command without
    /// `--emit-normalized-ts` write neither, and only the tests and that flag read them; when
    /// it is off the two come back empty for such a behaviour.
    pub reference_outputs: bool,
    /// The allowance of the whole compilation, retries and helper attempts included; a pass that
    /// would exceed it is refused or skipped as `typeudon_hir::budget` describes. Why a reference:
    /// every attempt of one compile must draw on the same counters.
    pub budget: &'a typeudon_hir::budget::CompilationBudget,
    /// `--why`: the compile collects the optimizations it declined (`Compilation::missed`).
    pub why: bool,
    /// `--census`: the compile counts which module put each Number locus in which cell
    /// (`Compilation::census`); it needs a build with the `census` feature.
    pub census: bool,
    /// `--claims`, for test runs: the artifact also lists what the range analysis proved of
    /// cells its calls use (`Artifact::claims`), which the test VM checks. The program itself
    /// is the same with and without.
    pub claims: bool,
}

/// Original module snapshots for type resolution. The checker alone sees these files.
/// The linked input remains the entire executable inventory.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RemoteModules {
    pub type_imports: std::collections::BTreeSet<String>,
    pub entry: String,
    pub files: Vec<(String, String)>,
    pub classes: Vec<(String, u32, String, Vec<String>)>,
    /// Retained declarations and real interfaces reached by an imported signature.
    /// These bindings supply storage only, never another executable declaration.
    pub storage: Vec<(String, u32, String)>,
    pub paths: Vec<(String, Vec<String>)>,
    pub base: String,
}

/// The methods one class of the project writes, recorded by the linker from the file as written,
/// before any step changes it. The program of a behaviour and the programs that call it link the
/// same files, so both name the exported variables from this (`behaviour_names`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BehaviourClass {
    /// Relative order of linked declaration homes. It confers no public identity.
    pub declaration_order: Option<usize>,
    pub modules: Option<std::sync::Arc<RemoteModules>>,
    /// Even a declaration file or a nameless package has a checked source
    /// occurrence. Only an authenticated public prefix grants nominal identity.
    pub site: BehaviourClassSite,
    pub origin: Option<crate::hir::BehaviourClassOrigin>,
    /// The unique linked binding of the class.
    pub name: String,
    pub methods: Vec<WrittenMethod>,
    /// Linked member and call ends, both outside the receiver's renamed identifiers.
    pub selections: crate::hir::HashMap<(u32, u32), BehaviourSelection>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BehaviourClassSite {
    pub declaration_start: u32,
    pub revision: [u8; 32],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BehaviourSelection {
    pub lineage: Vec<(
        String,
        BehaviourClassSite,
        Option<crate::hir::BehaviourClassOrigin>,
    )>,
    pub owner: String,
    pub checked_start: u32,
    pub key_start: u32,
    pub name: String,
    pub overloaded: bool,
}

/// An ordinary method as written. Accessors, generators and overload signatures are none.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WrittenMethod {
    pub key_start: u32,
    pub origin: Option<crate::hir::BehaviourMemberOrigin>,
    pub name: String,
    pub is_static: bool,
    pub invocation: Option<crate::check::InvocationContract>,
    /// Result-slot disposition of the original checked declaration, not the projected signature.
    /// Absent only if the authored checker did not supply the fact; never infer it from lowered text.
    pub result_slot: Option<bool>,
    /// The name of each parameter that is a plain identifier, in order; `this` is none.
    pub parameters: Vec<Option<String>>,
    /// A parameter has a default.
    pub defaulted: bool,
    pub rest: bool,
}

impl CompileOptions<'_> {
    /// Either independent implicit entry needs the same checked Number helper source.
    pub fn links_number_source(&self) -> bool {
        typeudon_hir::number_source_needed(self.number_printer, self.number_integer_text)
    }
}

impl Default for CompileOptions<'_> {
    fn default() -> Self {
        Self {
            slice_budget: None,
            slice_time_ms: None,
            slice_callees: false,
            slice_fallback: false,
            entry_name: None,
            entry_text: None,
            method_name: None,
            all_events: false,
            observe_return: false,
            optimize: true,
            extern_supported: None,
            no_fold: false,
            relation_effort: None,
            identity: None,
            type_id_prefixes: &[],
            original_classes: &[],
            module_renames: &[],
            root_classes: &[],
            constructed_classes: &[],
            sub_programs: &[],
            ancestor_prefixes: &[],
            interface_exports: &[],
            entry_classes: None,
            behaviour_handles: &[],
            behaviour_classes: &[],
            deferred_reason_claims: &[],
            number_printer: false,
            number_integer_text: false,
            bigint_helpers: false,
            string_helpers: false,
            ask_printer_for_conversions: false,
            reference_outputs: true,
            budget: typeudon_hir::budget::CompilationBudget::unlimited(),
            why: false,
            census: false,
            claims: false,
        }
    }
}

/// Context on a failure while lowering source that an earlier stage had reprinted. Its spans index
/// that reprinted text, not the author's file, so a caller must not report one as a position. It
/// is added beside the error rather than replacing it, which keeps every typed cause readable.
#[derive(Debug)]
pub struct Reprinted {
    /// The reprinted text the spans index.
    pub text: std::sync::Arc<str>,
    /// A construct whose origin was already resolved into that text by the producing stage.
    pub origin: Option<crate::hir::Origin>,
}

impl std::fmt::Display for Reprinted {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("in source an earlier stage reprinted")
    }
}

impl std::error::Error for Reprinted {}

/// The construct `error` names, quoted from `source`, the text its span indexes. A text that a
/// stage reprinted has no position in the author's file, so the quoted construct is the only thing
/// a diagnostic can show to say where the failure came from.
pub fn quote_construct(error: &anyhow::Error, source: &str) -> Option<String> {
    quote_origin(crate::hir::innermost_span(error)?, source)
}

fn quote_origin(origin: crate::hir::Origin, source: &str) -> Option<String> {
    let text = source.get(origin.start as usize..origin.end as usize)?;
    let text = text.split_whitespace().collect::<Vec<_>>().join(" ");
    let text = match text.char_indices().nth(120) {
        Some((cut, _)) => format!("{}...", &text[..cut]),
        None => text,
    };
    Some(format!("in the reprinted construct `{text}`"))
}

/// Marks `error` as indexing reprinted text, with the construct it names quoted from `source`.
pub fn in_reprinted(error: anyhow::Error, source: &str) -> anyhow::Error {
    in_reprinted_with_origin(error, source, None)
}

pub fn in_reprinted_with_origin(
    error: anyhow::Error,
    source: &str,
    origin: Option<crate::hir::Origin>,
) -> anyhow::Error {
    let construct = origin
        .or_else(|| crate::hir::innermost_span(&error))
        .and_then(|origin| quote_origin(origin, source));
    let error = match construct {
        Some(quoted) => error.context(quoted),
        None => error,
    };
    error.context(Reprinted {
        text: source.into(),
        origin,
    })
}

/// Whether the module statement runs code of its own where it stands, unlike a declaration.
pub fn runs_in_module(statement: &oxc_ast::ast::Statement<'_>) -> bool {
    use oxc_ast::ast::Statement;
    matches!(
        statement,
        Statement::BlockStatement(_)
            | Statement::DoWhileStatement(_)
            | Statement::ExpressionStatement(_)
            | Statement::ForInStatement(_)
            | Statement::ForOfStatement(_)
            | Statement::ForStatement(_)
            | Statement::IfStatement(_)
            | Statement::LabeledStatement(_)
            | Statement::SwitchStatement(_)
            | Statement::ThrowStatement(_)
            | Statement::TryStatement(_)
            | Statement::WhileStatement(_)
    )
}

/// Whether a body or module has no directive the compiler would have to honour. `"use strict"`
/// changes nothing: every module is strict already, and the TypeScript transform keeps that.
pub fn directives_are_inert(directives: &[oxc_ast::ast::Directive<'_>]) -> bool {
    directives
        .iter()
        .all(|directive| directive.directive == "use strict")
}
