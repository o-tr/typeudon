pub use crate::field_defaults::FieldDefault;
pub mod absent_values;
pub mod allocations;
pub mod array_append;
pub mod array_calls;
pub mod array_length_clear;
pub mod array_like;
pub mod arrays;
mod behaviour_views;
mod bigint_operations;
pub mod builtins;
mod callable_metadata;
pub use callable_metadata::runtime_name_read;
pub mod called_body;
pub use called_body::{CalledBodies, generic_arguments, implementation};
pub mod class_instanceof;
pub mod class_keys;
pub mod code_free;
pub mod constructions;
pub mod conversion_members;
pub mod correlated_key_calls;
mod dead_accessor_delete;
pub mod declared_reads;
pub mod declared_types;
pub mod mutable_captures;
use declared_reads::DeclaredReads;
pub use declared_types::{BindingSource, binding_receiver, binding_source};
pub mod delete_optional;
pub mod destructure;
pub mod element_types;
pub mod evaluation;
pub use element_types::plain_name;
mod event_resolution;
pub mod exec_slot_zero;
pub mod expanding_types;
pub(crate) mod field_stability;
pub mod for_in;
pub mod function_tags;
mod function_timing;
pub use function_tags::{Difference, serves};
pub mod held_as;
pub mod held_generators;
pub mod held_iterators;
pub mod held_literal;
pub mod hierarchy;
pub mod host_registry;
pub mod invocation;
pub use invocation::{AuthoredMethod, InvocationContract, InvocationInventory};
pub mod nominal_behaviours;
pub mod owner_references;
use crate::site::{FactKey, InstancePosition, InstanceSpan};
use crate::wrappers;
pub(crate) use host_registry::{is_handle_declaration, signed_enum_operand};
pub(crate) use integer_literals::signed_int32_literal;
pub mod in_operator;
pub mod inheritance;
pub mod initialized;
mod instance_flow;
pub mod integer_literals;
pub mod layout_decisions;
mod library_declarations;
pub mod literal_keys;
pub mod literal_methods;
pub mod literal_reads;
pub mod local_stored_views;
pub mod maps;
pub mod member_writes;
pub mod optional_guards;
pub use member_writes::{AssignedProperty, PlainMember, WriteReach};
pub mod method_fields;
pub mod method_values;
pub mod mixed_reads;
pub mod module_evaluation;
mod nameof;
pub mod native_arrays;
pub mod nullability;
pub mod number_tables;
pub(crate) mod number_text;
pub mod operand_effects;
pub mod operand_types;
pub use operand_effects::{OperandEffect, OperandEvaluation};
pub mod primitive_aliases;
pub mod private_members;
pub mod project_types;
mod reached_declarations;
pub mod received_values;
pub mod records;
pub use records::{is_unowned_primitive_record, same_unowned_primitive_record};
pub(crate) mod regexp_carrier;
pub mod regexp_constant;
pub mod regexp_match;
pub use regexp_match::{
    RegexpMatchCall, RegexpMatchOrigins, RegexpMatchSource, proved_metadata_diagnostics,
};
pub mod lexical_type_homes;
pub mod regexp_patterns;
pub mod registration;
pub mod tested;
mod type_predicates;
pub mod type_projection;
pub use method_values::is_nameof_argument;
pub use nameof::written_identifier_nameof;
pub mod promise_handler_returns;
pub mod rest_methods;
mod rest_tuples;
pub mod return_carriers;
pub mod set_iterators;
pub mod shared_writes;
mod signature_positions;
pub mod source;
mod spelling;
pub mod strict_reads;
mod sub_behaviour_helpers;
pub mod value_flow;
pub use spelling::Spelling;
pub mod library_identity;
pub mod storage_queries;
mod strings;
pub mod synced_strings;
pub mod this_binding;
mod throwing_operations;
pub mod tuple_rows;
pub mod typed_arrays;
pub mod types;
pub use types::{abi_return_has_value, authored_method_result};
pub mod unity_storage;
pub mod value_methods;
pub mod variants;
pub mod view_tests;
pub mod view_types;
pub mod views;
use crate::files::{GlobalPosition as _, INPUT};
use crate::fixed_files::FixedFile;
use crate::hir::{
    ArrayElementKind, NativeKind, NumberPredicate, PayloadKind, ScalarKind, ShapeId, ValueType,
};
use crate::tsrs_session::OwnedProgram;
use anyhow::{Context as _, Result};
pub use behaviour_views::{BehaviourViewPlan, ForwardedField, InterfacePlan, passes_this};
pub use class_keys::{ClassKeys, KeyListing, ListedClass, SpreadSource};
pub use event_resolution::{Resolution, resolve};
pub use in_operator::OBJECT_PROTOTYPE as PROTOTYPE_KEYS;
pub use sub_behaviour_helpers::{
    ProjectedSubBehaviourSlot, SubBehaviourHelperPlan, SubBehaviourHelpersPlan,
    SubBehaviourOwnerPlan, SubBehaviourParamPlan, SubBehaviourPartPlan, SubBehaviourSlotPlan,
    SubBehaviourStatementPlan,
};

use held_as::{UnionArms, union_arms};
pub use host_registry::{
    CheckedLibrarySet, OwnerReferenceTransport, behaviour_array_type, behaviour_handle_type,
    behaviour_owner, game_object_type, is_behaviour_handle, is_unity_object_class,
    owner_reference_transport, system_type,
};
pub use records::{FieldRole, RecordField, RecordShape};
use std::cell::RefCell;
use std::rc::Rc;
use std::sync::Arc;
use tsrs_ast::{Kind, ModifierFlags, Node, Symbol, SymbolFlags};
use tsrs_checker::{
    Checker, ContextFlags, ElementFlags, LiteralValue, ObjectFlags, SignatureKind, Type, TypeFlags,
};
use tsrs_compiler::{Context, new_compiler_host};
use tsrs_core::{CompilerOptions, P, Tristate};
use tsrs_vfs::{bundled, vfstest};
use typeudon_hir::{HashMap, HashSet};

const HOST: &str = include_str!("../../../assets/udon.d.ts");
const HOST_FILE: &str = "/udon.d.ts";
/// The private library marker that admits only `Object.values` at the final check, for the
/// post-check normalization to lower it. It is not a default library: every other ES2017 Object
/// member stays absent from the final check.
pub const OBJECT_VALUES_LIB: &str = "__typeudon_object_values";
const OBJECT_VALUES_DECLARATION: &str = "interface ObjectConstructor {\n  values<T>(o: { [s: string]: T } | ArrayLike<T>): T[];\n  values(o: {}): any[];\n}\n";

/// The prefix of the modules the host provides, whose declarations are not program code.
pub const STUB_MODULES: &str = "@ootr/typeudon/stubs/";

/// A rejection of the construct at `span`, carrying the span as a typed value.
pub fn unsupported(reason: String, span: oxc_span::Span) -> anyhow::Error {
    crate::hir::Unsupported {
        shapes: Vec::new(),
        ask: None,
        reason,
        origin: crate::hir::Origin {
            start: span.start,
            end: span.end,
        },
    }
    .into()
}

/// Whether `specifier` names a module the host declares.
pub fn host(specifier: &str) -> bool {
    // Why a set: a project of a few hundred imports asks once per import, and each ask walked every
    // line of the declaration text.
    static MODULES: std::sync::OnceLock<std::collections::HashSet<&'static str>> =
        std::sync::OnceLock::new();
    MODULES
        .get_or_init(|| {
            HOST.lines()
                .filter_map(|line| {
                    line.strip_prefix("declare module \"")
                        .and_then(|rest| rest.strip_suffix("\" {"))
                })
                .collect()
        })
        .contains(specifier)
}

/// The checker rejected the source. A distinct error type lets callers classify the failure
/// without reading its message.
#[derive(Debug)]
pub struct TypeScriptDiagnostics {
    message: String,
    /// Byte offset and length of the first diagnostic in the text the checker saw. Dropped when an
    /// earlier stage rewrote that text, since the offset then names regenerated code.
    pub span: Option<(u32, u32)>,
    /// A position already resolved against the file it belongs to, for the passes that read each
    /// project file's own text before the files are linked.
    pub located: Option<crate::Location>,
    /// The span this diagnostic had in a text an earlier stage reprinted, with that text. The
    /// span is no position in the author's file, so `span` is empty; a caller that holds the
    /// linked text carries it back (`rust/src/realign.rs`).
    pub reprinted: Option<ReprintedSpan>,
    /// The diagnostics of a message that lists several, each with its offset in the text the
    /// checker saw, for a caller that can name the author's position of each (`describe`).
    listed: Vec<(u32, String)>,
}

/// A span of a text an earlier stage reprinted, kept with the text it indexes.
#[derive(Clone, Debug)]
pub struct ReprintedSpan {
    pub text: std::sync::Arc<str>,
    pub span: (u32, u32),
}

/// The offset and length of the first diagnostic when it lies in the checked source; one in a host
/// declaration has no offset into it.
/// The libraries the post-link check admits, and the default of `generics::plan`, which runs on
/// the same linked text just before it. The project check deliberately keeps a wider default
/// (see `project::load`).
pub fn default_libs() -> Vec<String> {
    [
        "lib.es5.d.ts",
        "lib.es2015.core.d.ts",
        "lib.es2015.collection.d.ts",
        "lib.es2015.iterable.d.ts",
        "lib.es2015.generator.d.ts",
        "lib.es2015.promise.d.ts",
        "lib.es2017.string.d.ts",
        "lib.es2019.string.d.ts",
        "lib.es2020.bigint.d.ts",
        "lib.es2015.symbol.wellknown.d.ts",
        "lib.es2016.array.include.d.ts",
        "lib.es2019.array.d.ts",
        "lib.es2021.string.d.ts",
        "lib.es2022.array.d.ts",
        // Why include it when nothing here runs a `SharedArrayBuffer`: without it `ArrayBufferLike` is
        // `ArrayBuffer`, and a lone file accepts what TypeScript and the project check refuse.
        "lib.es2017.sharedmemory.d.ts",
    ]
    .map(String::from)
    .to_vec()
}

/// The checker's diagnostics of a program.
pub fn program_diagnostics(program: &OwnedProgram, ctx: &Context) -> Vec<P<tsrs_ast::Diagnostic>> {
    program.diagnostics(ctx)
}

/// What the checker reports for one program. `offsets` has one entry per diagnostic: its position in the
/// input file, or `u32::MAX` for another file.
#[derive(Clone)]
pub struct Verdict {
    pub span: Option<(u32, u32)>,
    pub messages: Vec<String>,
    /// The diagnostic at each entry in `offsets`, without rendering or parsing a message.
    pub(super) codes: Vec<i32>,
    pub offsets: Vec<u32>,
    /// The arguments the checker substituted into each message and its chain, in the order it
    /// reports them (the property, type and class names, as written).
    pub arguments: Vec<String>,
}

/// A program built by `input_program`, with the verdict it gave. Why the verdict lives here:
/// asking a program for its diagnostics a second time reads freed memory.
pub struct InputProgram {
    pub program: OwnedProgram,
    /// Why one context for every question: the checker the program builds on the first question
    /// keeps it, so a context made and dropped by that question leaves the checker a dangling one.
    /// Declared after the program so that the program is freed first.
    pub context: Context,
    verdict: std::cell::OnceCell<std::rc::Rc<Verdict>>,
    /// The numbers of the references in it, for `CheckedSource::reference_numbers`.
    pub references: mixed_reads::References,
}

impl std::ops::Deref for InputProgram {
    type Target = OwnedProgram;
    fn deref(&self) -> &OwnedProgram {
        &self.program
    }
}

/// The verdict on `program`, whose checker is asked for its diagnostics once.
pub fn verdict(program: &InputProgram) -> std::rc::Rc<Verdict> {
    let checked = || {
        let diagnostics = program_diagnostics(program, &program.context);
        std::rc::Rc::new(Verdict {
            span: first_input_span(&diagnostics),
            codes: diagnostics
                .iter()
                .map(|diagnostic| diagnostic.code())
                .collect(),
            messages: diagnostics
                .iter()
                .map(|d| format!("TS{}: {}", d.code(), diagnostic_text(*d, true)))
                .collect(),
            offsets: diagnostics
                .iter()
                .map(|d| match d.file() {
                    Some(file) if file.file_name() == input_path() => d.pos().unwrap_or(u32::MAX),
                    _ => u32::MAX,
                })
                .collect(),
            arguments: diagnostics
                .iter()
                .flat_map(|d| message_arguments(*d))
                .collect(),
        })
    };
    program.verdict.get_or_init(checked).clone()
}

fn message_arguments(diagnostic: P<tsrs_ast::Diagnostic>) -> Vec<String> {
    let mut all = diagnostic.message_args().to_vec();
    for link in diagnostic.message_chain() {
        all.extend(message_arguments(*link));
    }
    all
}

pub fn first_input_span(diagnostics: &[P<tsrs_ast::Diagnostic>]) -> Option<(u32, u32)> {
    let first = diagnostics.first()?;
    if first.file()?.file_name() != input_path() {
        return None;
    }
    Some((first.pos()?, first.len().unwrap_or(0)))
}

/// The text of a checker diagnostic, with advice that fits Udon in place of tsrs's.
/// TS2580 and TS2591 (an undeclared Node global such as `process` or `require`) lose the advice to
/// install `@types/node`: declaring the global would type-check a program that Udon cannot run,
/// since Udon has no Node host. TS1239 on a `@SerializeField` parameter says to declare a field:
/// accepting the parameter as a serialized field would run differently on Unity, which does not
/// inject constructor arguments. Other parameter decorators keep tsrs's text because that advice
/// would not apply to them. TS2550 and TS2583 (a member or global from a newer ECMAScript library)
/// lose the advice to change the `lib` option when `fixed_libraries` is set: the post-link checks
/// use a fixed library set whatever the project's tsconfig says, so following that advice cannot
/// help, whereas the project check honors the tsconfig `lib` and keeps it.
/// The offsets where an identifier is the callee of a call, through parentheses, `!` and type assertions.
/// The value says whether `this` at the call can be a behaviour: inside an instance member of a
/// class that extends something, through arrow functions only. The checker's type of the class is
/// not available here, so a base class that is not a behaviour is not told apart.
fn callee_starts(text: &str) -> std::collections::HashMap<u32, bool> {
    #[derive(Default)]
    struct Callees {
        starts: std::collections::HashMap<u32, bool>,
        class_extends: bool,
        this_is_instance: bool,
        /// `this` where the class under construction is defined: its decorators, parameter
        /// decorators, heritage and computed keys run there, not on an instance.
        definition_this: bool,
        keep_for_method_value: bool,
    }
    impl Callees {
        fn within(&mut self, this_is_instance: bool, walk: impl FnOnce(&mut Self)) {
            let saved = std::mem::replace(&mut self.this_is_instance, this_is_instance);
            walk(self);
            self.this_is_instance = saved;
        }
    }
    impl<'a> oxc_ast_visit::Visit<'a> for Callees {
        fn visit_class(&mut self, class: &oxc_ast::ast::Class<'a>) {
            let saved = std::mem::replace(&mut self.class_extends, class.heritage.is_some());
            let definition = std::mem::replace(&mut self.definition_this, self.this_is_instance);
            oxc_ast_visit::walk::walk_class(self, class);
            self.definition_this = definition;
            self.class_extends = saved;
        }
        fn visit_static_block(&mut self, block: &oxc_ast::ast::StaticBlock<'a>) {
            self.within(false, |this| {
                oxc_ast_visit::walk::walk_static_block(this, block)
            });
        }
        fn visit_decorator(&mut self, decorator: &oxc_ast::ast::Decorator<'a>) {
            let definition = self.definition_this;
            self.within(definition, |this| {
                oxc_ast_visit::walk::walk_decorator(this, decorator)
            });
        }
        fn visit_method_definition(&mut self, method: &oxc_ast::ast::MethodDefinition<'a>) {
            self.visit_decorators(&method.decorators);
            self.visit_property_key(&method.key);
            // `this` is not initialized in a derived constructor until `super()` returns, and
            // the parameters and the code before it cannot be told apart here.
            let instance = !method.r#static
                && self.class_extends
                && method.kind != oxc_ast::ast::MethodDefinitionKind::Constructor;
            self.keep_for_method_value = true;
            self.within(instance, |this| {
                this.visit_function(&method.value, oxc_syntax::scope::ScopeFlags::Function)
            });
        }
        fn visit_property_definition(&mut self, property: &oxc_ast::ast::PropertyDefinition<'a>) {
            self.visit_decorators(&property.decorators);
            self.visit_property_key(&property.key);
            if let Some(annotation) = &property.type_annotation {
                self.visit_ts_type_annotation(annotation);
            }
            if let Some(value) = &property.value {
                let instance = !property.r#static && self.class_extends;
                self.within(instance, |this| this.visit_expression(value));
            }
        }
        fn visit_accessor_property(&mut self, property: &oxc_ast::ast::AccessorProperty<'a>) {
            self.visit_decorators(&property.decorators);
            self.visit_property_key(&property.key);
            if let Some(annotation) = &property.type_annotation {
                self.visit_ts_type_annotation(annotation);
            }
            if let Some(value) = &property.value {
                let instance = !property.r#static && self.class_extends;
                self.within(instance, |this| this.visit_expression(value));
            }
        }
        fn visit_function(
            &mut self,
            function: &oxc_ast::ast::Function<'a>,
            flags: oxc_syntax::scope::ScopeFlags,
        ) {
            if std::mem::take(&mut self.keep_for_method_value) {
                oxc_ast_visit::walk::walk_function(self, function, flags);
            } else {
                self.within(false, |this| {
                    oxc_ast_visit::walk::walk_function(this, function, flags)
                });
            }
        }
        fn visit_call_expression(&mut self, call: &oxc_ast::ast::CallExpression<'a>) {
            let mut callee = &call.callee;
            loop {
                match callee {
                    oxc_ast::ast::Expression::ParenthesizedExpression(inner) => {
                        callee = &inner.expression;
                    }
                    oxc_ast::ast::Expression::TSNonNullExpression(inner) => {
                        callee = &inner.expression;
                    }
                    oxc_ast::ast::Expression::TSAsExpression(inner) => {
                        callee = &inner.expression;
                    }
                    oxc_ast::ast::Expression::TSSatisfiesExpression(inner) => {
                        callee = &inner.expression;
                    }
                    oxc_ast::ast::Expression::TSTypeAssertion(inner) => {
                        callee = &inner.expression;
                    }
                    oxc_ast::ast::Expression::Identifier(name) => {
                        self.starts.insert(name.span.start, self.this_is_instance);
                        break;
                    }
                    _ => break,
                }
            }
            oxc_ast_visit::walk::walk_call_expression(self, call);
        }
    }
    let allocator = oxc_allocator::Allocator::default();
    let parsed = oxc_parser::Parser::new(&allocator, text, oxc_span::SourceType::ts()).parse();
    let mut callees = Callees::default();
    oxc_ast_visit::Visit::visit_program(&mut callees, &parsed.program);
    callees.starts
}

/// The Udon replacement for a global timer function, which no host provides. The compiler does not
/// absorb the call: the host's delayed events take an event name and no payload, run no closure,
/// and have no cancel.
fn timer_replacement(name: &str, in_instance_member: bool) -> Option<(&str, &'static str)> {
    let schedule = match name {
        "setTimeout" if in_instance_member => {
            "call `this.SendCustomEventDelayedSeconds(\"method\", UdonTypeConverters.toUdonFloat(milliseconds / 1000))` on a public method that takes no arguments and returns nothing, importing UdonTypeConverters from \"@ootr/typeudon/stubs/UdonTypes\""
        }
        "setImmediate" if in_instance_member => {
            "call `this.SendCustomEventDelayedFrames(\"method\", 1n as UdonInt)` on a public method that takes no arguments and returns nothing, importing UdonInt from \"@ootr/typeudon/stubs/UdonTypes\""
        }
        "setTimeout" | "setImmediate" => {
            "`this` is not a behaviour here, so it has no `SendCustomEventDelayedSeconds` or `SendCustomEventDelayedFrames`: delegate the scheduling to a behaviour instance method, which calls them on a public method that takes no arguments and returns nothing"
        }
        "clearTimeout" | "clearImmediate" => {
            "a delayed event cannot be cancelled, so schedule it with `SendCustomEventDelayedSeconds` or `SendCustomEventDelayedFrames` from a behaviour instance method and have the target method return early when a field says it is no longer wanted"
        }
        _ => return None,
    };
    Some((name, schedule))
}

pub fn diagnostic_text(diagnostic: P<tsrs_ast::Diagnostic>, fixed_libraries: bool) -> String {
    let mut flattened = Vec::new();
    tsrs_compiler::diagnosticwriter::write_flattened_diagnostic_message(
        &mut flattened,
        diagnostic,
        "\n",
    );
    let text = String::from_utf8_lossy(&flattened).into_owned();
    let decorator = diagnostic
        .file()
        .zip(diagnostic.pos())
        .and_then(|(file, pos)| {
            let source = file.text();
            let start = usize::try_from(pos).ok()?;
            let end = start.checked_add(usize::try_from(diagnostic.len()?).ok()?)?;
            source.get(start..end)
        });
    let library = text.split_once(". Do you need to change your target library?");
    // Only a call has a delayed event to turn into: `typeof setTimeout` and `const f = setImmediate`
    // name the function as a value, which the advice would misdescribe.
    // The parse runs only for a diagnostic that names a timer, so a file with many other errors is
    // not parsed once for each.
    let timer = matches!(diagnostic.code(), 2304 | 2580 | 2591)
        .then_some(decorator)
        .flatten()
        .zip(diagnostic.file().zip(diagnostic.pos()))
        .filter(|(name, _)| timer_replacement(name, true).is_some())
        .and_then(|(name, (file, pos))| {
            let in_instance_member = *callee_starts(file.text()).get(&pos)?;
            timer_replacement(name, in_instance_member)
        });
    if let Some((name, replacement)) = timer {
        return format!("{text}\n`{name}` does not exist in Udon: {replacement}");
    }
    // `DataToken` declares a getter only on the kinds that answer it, so a read no test proves is
    // a missing property. The checker's message alone does not say what to write.
    if diagnostic.code() == 2339
        && text
            .lines()
            .next()
            .is_some_and(|line| line.ends_with("DataToken'."))
    {
        return format!(
            "{text}\nA DataToken has a value getter only for the kinds that answer it, and reading it from another kind halts the VM: keep the token in a `const` and test its kind first (`const token = list.get_Item(i); if (token.TokenType === TokenType.String) {{ ... token.String ... }}`, or `token.IsNumber` before `token.Double`)"
        );
    }
    match (
        diagnostic.code(),
        text.split_once(". Do you need to install type definitions for node?"),
    ) {
        (2550 | 2583, _) if fixed_libraries && library.is_some() => format!(
            "{}. The compiler supports only ES5, ES2015, the ES2016 array includes, the ES2019 array `flat`, the ES2021 string `replaceAll`, the ES2022 array `at`, and the ES2017 string, ES2019 string and ES2020 BigInt libraries, and a tsconfig `lib` does not widen them: use a supported member instead",
            library.map_or("", |(head, _)| head)
        ),
        (2580 | 2591, Some((head, _))) => format!(
            "{head}. Node host globals do not exist in Udon: remove the use, or pass the value in through a serialized field"
        ),
        (1239, _) if decorator.is_some_and(|name| name.contains("SerializeField")) => format!(
            "{text}\n@SerializeField applies to fields, and Unity does not inject constructor arguments: declare a field with the decorator instead"
        ),
        _ => text,
    }
}

impl TypeScriptDiagnostics {
    pub fn new(message: String) -> Self {
        Self::with_span(None, message)
    }

    pub fn with_span(span: Option<(u32, u32)>, message: String) -> Self {
        Self {
            message,
            span,
            located: None,
            reprinted: None,
            listed: Vec::new(),
        }
    }

    /// The failure that lists `messages`, those of `verdict` or a subset of them.
    pub fn listing(span: Option<(u32, u32)>, messages: &[String], verdict: &Verdict) -> Self {
        let mut error =
            Self::with_span(span, format!("type check failed:\n{}", messages.join("\n")));
        error.listed = verdict
            .offsets
            .iter()
            .zip(&verdict.messages)
            .filter(|(offset, message)| **offset != u32::MAX && messages.contains(message))
            .map(|(offset, message)| (*offset, message.clone()))
            .collect();
        error
    }

    /// The message with each listed diagnostic's position, as `at` names it for an offset in the
    /// checked text. None where nothing is listed, or the offsets are of another text than `span`.
    pub fn describe(&self, at: impl Fn(u32) -> Option<(u32, u32)>) -> Option<String> {
        if self.listed.first().map(|(offset, _)| *offset) != self.span.map(|(start, _)| start) {
            return None;
        }
        let mut message = self.message.clone();
        for (offset, listed) in &self.listed {
            let Some((line, column)) = at(*offset) else {
                continue;
            };
            let Some((code, rest)) = listed.split_once(": ") else {
                continue;
            };
            message = message.replacen(listed, &format!("{code} at {line}:{column}: {rest}"), 1);
        }
        Some(message)
    }

    /// Replaces the message with what `reword` makes of it, if it makes anything.
    pub fn reword(&mut self, reword: impl FnOnce(&str) -> Option<String>) {
        if let Some(message) = reword(&self.message) {
            self.message = message;
        }
    }

    pub fn with_location(located: Option<crate::Location>, message: String) -> Self {
        Self {
            located,
            ..Self::new(message)
        }
    }
}

impl std::fmt::Display for TypeScriptDiagnostics {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for TypeScriptDiagnostics {}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HostSymbol {
    Debug,
    TypeUdonBehaviour,
    UdonBehaviour,
    UdonStatic,
    SerializeField,
    SubBehaviour,
    Owner,
    UdonSynced,
    Console,
    UdonByte,
    UdonInt,
    UdonLong,
    UdonUInt,
    UdonULong,
    UdonDouble,
    UdonFloat,
    Mathf,
    Vector3,
    Vector2,
    Convert,
    SystemByteArray,
    SystemBitConverter,
    SystemStringOps,
    SystemInt32Array,
    SystemInt64Array,
    SystemBooleanArray,
    SystemSingleArray,
    SystemSingle,
    SystemMath,
    SystemArray,
    UdonArray,
    UdonList,
    /// Type-only helpers of the `UdonList` module (`ValueType`, `DefaultGuard`).
    UdonListHelper,
    Type,
    UdonTypeConverters,
    /// The compile-time `nameof` intrinsic.
    Nameof,
    DataList,
    /// The public `DataToken`: the union of the token arms and the value that constructs them.
    DataToken,
    /// The declarations that hold `DataToken`'s members and construct signatures.
    DataTokenMembers,
    DataDictionary,
    External(ExternalType),
    /// A host enum, by the Udon type name of its heap constants.
    Enum(&'static str),
}

use crate::hir::{
    ConvertCall, ExternalClass, ExternalType, MathIntrinsic, MathfIntrinsic, NativeConstructor,
    NativeMember, StringMember, UdonConverter,
};

#[derive(Default)]
pub struct MathDeclarations {
    variable: Option<P<Node>>,
    globals: Vec<P<Node>>,
    members: Vec<(P<Node>, MathIntrinsic)>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReturnKind {
    Void,
    Value(ValueType),
    Async(Option<ValueType>),
}

impl From<crate::hir::ReturnKind> for ReturnKind {
    fn from(kind: crate::hir::ReturnKind) -> Self {
        match kind {
            crate::hir::ReturnKind::Void => Self::Void,
            crate::hir::ReturnKind::Value(ty) => Self::Value(ty),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ParameterSignature {
    pub ty: ValueType,
    pub stable_reference: bool,
    /// A checker-declared never parameter, not an execution proof.
    pub never: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub struct MethodSignature {
    pub parameters: Vec<ParameterSignature>,
    pub return_kind: ReturnKind,
    /// Checker-declared never result; the lowerer must establish non-returning completion.
    pub never: bool,
}

/// A property `JSON.stringify` writes: its name, the field that holds it, and how its value is
/// written.
#[derive(Clone, Debug, PartialEq)]
pub struct JsonProperty {
    pub name: String,
    pub target: ObjectFieldTarget,
    pub kind: JsonValueKind,
    /// The value may be `null`, which is written as `null`.
    pub nullable: bool,
    /// The value may be `undefined`, which leaves the property out.
    pub optional: bool,
    /// The class constructor assigns the field in the body, after every field with an initializer:
    /// its key is where the first assignment puts it, which the lowering proves is the declared
    /// place (`ConstructorOrder`).
    pub constructed: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub enum JsonValueKind {
    Boolean,
    Number,
    String,
    /// An object of a class, written as the object of its own properties.
    Object(Vec<JsonProperty>),
    /// An array of one scalar type, whose elements are never `null` or `undefined`.
    Array(JsonElement),
    /// An array of one scalar type that may also hold `null`, `undefined` or both, written with
    /// `null` for each of them.
    HoleArray(JsonElement, JsonHoles),
    /// An array of arrays of one scalar type, written row by row.
    Rows(JsonElement),
    /// An array of arrays of arrays of one scalar type, written row by row inside each plane.
    Cubes(JsonElement),
    Hypercubes(JsonElement),
    /// The object a call of a function makes, written by the properties of its type: the order
    /// the object writes them in is the order of the record the function returns, which only the
    /// lowered function says.
    Made(JsonMade),
    /// An array of objects, each written as `Made` says, one after the other: its length is known
    /// when the text is made.
    MadeRows(JsonRows),
    /// A record of a shape that holds itself: its text has no end of properties to list, so the
    /// writer of the shape (`HostCalls::json_again`) writes it.
    Again(crate::hir::ShapeId),
}

/// The element writer plan for an array of records.
/// A view plan names the complete set of physical layouts, not the source discriminator.
#[derive(Clone, Debug, PartialEq)]
pub enum JsonRows {
    Single(JsonMade),
    /// The elements are records of a shape that holds itself.
    Again(crate::hir::ShapeId),
    ClosedView {
        view: crate::hir::ViewId,
        arms: Vec<JsonMade>,
    },
}

/// The object `JSON.stringify` writes when the order of its keys is a fact of the lowered
/// program: where that order is read from, the shape of the record, and the properties of its
/// type, in the order the type lists them.
#[derive(Clone, Debug, PartialEq)]
pub struct JsonMade {
    pub order: JsonOrder,
    pub shape: ShapeId,
    pub properties: Vec<JsonProperty>,
}

impl JsonMade {
    /// Whether writing the object calls a `toJSON`, which is the author's code and may change
    /// what is still to be written.
    pub fn calls_to_json(&self) -> bool {
        match &self.order {
            JsonOrder::ToJson { .. } => true,
            JsonOrder::Classes { arms, .. } => arms.iter().any(Self::calls_to_json),
            JsonOrder::Returns(_) | JsonOrder::Shape | JsonOrder::Declared => self
                .properties
                .iter()
                .any(|property| property.kind.calls_to_json()),
        }
    }
}

impl JsonValueKind {
    /// Whether writing a value of this kind calls a `toJSON`. A shape that holds itself calls none
    /// (`again`).
    pub fn calls_to_json(&self) -> bool {
        match self {
            Self::Made(made) | Self::MadeRows(JsonRows::Single(made)) => made.calls_to_json(),
            Self::MadeRows(JsonRows::ClosedView { arms, .. }) => {
                arms.iter().any(JsonMade::calls_to_json)
            }
            Self::Object(children) => children.iter().any(|child| child.kind.calls_to_json()),
            Self::Boolean
            | Self::Number
            | Self::String
            | Self::Array(_)
            | Self::HoleArray(..)
            | Self::Rows(_)
            | Self::Cubes(_)
            | Self::Hypercubes(_)
            | Self::MadeRows(JsonRows::Again(_))
            | Self::Again(_) => false,
        }
    }
}

/// How the writer of an object calls its `toJSON`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum ToJsonCall {
    /// A method of the object's class or literal.
    Method(crate::hir::FunctionId),
    /// The function value `field` holds, called by the dispatch of its signature.
    Tagged {
        field: u32,
        dispatch: crate::hir::FunctionId,
    },
    /// The function object `field` holds, called through the view of its signature.
    Viewed {
        field: u32,
        view: crate::hir::ViewId,
        member: crate::hir::ViewMemberId,
    },
}

/// Where the lowering reads the order of the keys an object writes.
#[derive(Clone, Debug, PartialEq)]
pub enum JsonOrder {
    /// The records the returns of this function make: the object a call of it made.
    Returns(crate::hir::FunctionId),
    /// What this call of the object's `toJSON` returns. The one property describes that value and
    /// names no field. `keyed` says the function takes the key, which the writer is then given.
    ToJson { call: ToJsonCall, keyed: bool },
    /// Every record of the shape the program makes: an object a name, a parameter, a field or an
    /// element holds has no record of its own the checker could name, and every object of the
    /// shape began as one of them.
    Shape,
    /// The properties are already in the order the objects write them (the instances of a class,
    /// whose keys the class declares).
    Declared,
    /// An instance held as the view of a class that others extend, where one of them has a
    /// `toJSON`: the writer of the class the object was built by writes it. The arms are the
    /// writers of those classes by their layouts, and the object lists no property of its own.
    Classes {
        view: crate::hir::ViewId,
        arms: Vec<JsonMade>,
    },
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum JsonElement {
    Boolean,
    Number,
    String,
}

/// What an element of an array that `JSON.stringify` writes may be besides its scalar. Why three
/// writers: `null` and `undefined` are stored differently (an unset presence flag, a null element
/// under a set one), so a writer for one reads the wrong storage of an array of another.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum JsonHoles {
    Null,
    Undefined,
    Both,
}

/// One field of a rest record and where it is copied from.
#[derive(Clone, Debug)]
pub struct RestCopy {
    pub name: String,
    /// The field of the source.
    pub from: u32,
    /// The field of the rest.
    pub to: u32,
}

/// `const { a, ...rest } = o`: the record `rest` is, and the fields of `o` it copies.
#[derive(Clone, Debug)]
pub struct ObjectRest {
    /// The shape of the record the pattern reads.
    pub source: ShapeId,
    /// The shape of `rest`.
    pub shape: ShapeId,
    /// For each field of `rest`, the name and the field of the source it copies, and its own.
    pub copies: Vec<RestCopy>,
}

/// The key the type of one position of a spread tuple is recorded under, for the constant that
/// reads it before what follows the spread runs. Why a reversed span: no source expression has
/// one, so it cannot meet the key of a real operand.
pub fn tuple_position_span(start: u32, end: u32, position: usize) -> SourceSpan {
    SourceSpan {
        start: end + 1 + position as u32,
        end: start,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TupleSpread {
    pub shape: ShapeId,
    /// The positions every value of the tuple holds; the others are present when its `length`
    /// covers them.
    pub required: usize,
}

/// A dense allocation and the one additional position an indexed store can fill.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TupleSegment {
    pub initial: usize,
    pub may_append: bool,
}

/// A tuple of one element type that is held as an array, read where a tuple of positions of
/// different types is expected.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TupleConversion {
    pub shape: ShapeId,
    /// The positions the array holds, which is its length.
    pub length: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ObjectFieldTarget {
    pub shape: ShapeId,
    pub field: u32,
}

/// A checked record key either identifies its fields or retains the precise
/// reason the existing union-key selection cannot read them.
#[derive(Clone, Debug)]
pub enum UnionKeyFields {
    /// Every selected field is present in the record layout. Reads and writes
    /// share the same exact field targets and key carrier.
    Present {
        key_kind: ScalarKind,
        targets: Vec<(crate::hir::Literal, ObjectFieldTarget)>,
    },
    /// A field the key may select whose storage permits undefined.
    MayReadUndefined {
        key_kind: ScalarKind,
        member: String,
        targets: Vec<(crate::hir::Literal, ObjectFieldTarget)>,
    },
    NumericKey {
        member: String,
        finite: bool,
    },
}

enum UnionKeyRefusal<'a> {
    MayReadUndefined(&'a str),
    NumericKey { member: &'a str, finite: bool },
}

/// Which existing dispatch consumes the resolved fields. Reading preserves
/// their own absence state; writes and correlated splits require present fields.
#[derive(Clone, Copy)]
pub enum UnionKeyUse {
    Read,
    PresentOnly,
}

impl UnionKeyFields {
    /// A single admission decision for lowering and for the held-key planner.
    /// Refusal keeps the diagnostic member without allocating an error for a query.
    fn targets_or_member(
        &self,
        usage: UnionKeyUse,
    ) -> std::result::Result<&[(crate::hir::Literal, ObjectFieldTarget)], UnionKeyRefusal<'_>> {
        match (self, usage) {
            (Self::Present { targets, .. }, UnionKeyUse::Read | UnionKeyUse::PresentOnly)
            | (Self::MayReadUndefined { targets, .. }, UnionKeyUse::Read) => Ok(targets.as_slice()),
            (Self::MayReadUndefined { member, .. }, UnionKeyUse::PresentOnly) => {
                Err(UnionKeyRefusal::MayReadUndefined(member))
            }
            (Self::NumericKey { member, finite }, _) => Err(UnionKeyRefusal::NumericKey {
                member,
                finite: *finite,
            }),
        }
    }

    pub fn targets(
        &self,
        usage: UnionKeyUse,
    ) -> anyhow::Result<&[(crate::hir::Literal, ObjectFieldTarget)]> {
        self.targets_or_member(usage).map_err(|reason| {
            let message = match reason {
                UnionKeyRefusal::MayReadUndefined(member) => format!(
                    "record access by a union key may name member `{member}` whose value may be undefined; this access is unsupported"
                ),
                UnionKeyRefusal::NumericKey { member, finite: true } => format!(
                    "record access by a finite numeric key may name member `{member}`; numeric record-key dispatch is unsupported"
                ),
                UnionKeyRefusal::NumericKey { member, finite: false } => format!(
                    "record access by a numeric key lacks an authenticated finite member selection (declared member `{member}` is not a proved selection); numeric record-key dispatch is unsupported"
                ),
            };
            typeudon_hir::Unsupported::reject(message)
        })
    }

    pub fn key_kind(&self) -> ScalarKind {
        match self {
            Self::Present { key_kind, .. } | Self::MayReadUndefined { key_kind, .. } => *key_kind,
            Self::NumericKey { .. } => ScalarKind::Number,
        }
    }

    pub fn supports(&self, usage: UnionKeyUse) -> bool {
        self.targets_or_member(usage).is_ok()
    }
}

/// What a resolving call adopts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Adoption {
    /// A Promise, which settles with the type.
    Promise(ValueType),
    Thenable(ThenableTarget),
}

/// An admitted `Object.assign`: the target's layout and what each property of the sources does,
/// in the order the sources write them.
#[derive(Clone, Debug)]
pub struct ObjectAssign {
    pub shape: ShapeId,
    pub properties: Vec<AssignedProperty>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ThenableTarget {
    pub through_view: bool,
    pub dispatch: crate::hir::ThenableDispatch,
    pub resolvers: usize,
    /// Every actual fulfillment of this selected method has no argument.
    pub empty_fulfillment: bool,
}

/// The checked iteration carrier and the selected adoption of its element, if any.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ForAwaitSource {
    pub ty: ValueType,
    pub thenable: Option<ThenableTarget>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ObjectMethodTarget {
    pub shape: ShapeId,
    pub method: u32,
}

/// The type as text that is parsed or compared again. Why not `type_to_string`: it shortens a
/// long type, a literal among them, to text that is no type.
pub fn full_type_text(checker: &mut Checker, ty: P<Type>) -> String {
    use tsrs_checker::TypeFormatFlags;
    checker.type_to_string_ex_exported(
        ty,
        None,
        TypeFormatFlags::NoTruncation
            | TypeFormatFlags::AllowUniqueESSymbolType
            | TypeFormatFlags::UseAliasDefinedOutsideCurrentScope,
        None,
    )
}

/// The identity of a member declared in the class template `shape` instantiates.
pub fn shape_member(shape: ShapeId, offset: u32) -> u32 {
    crate::site::member_identity(offset, shape.0 >> crate::site::INSTANCE_SHIFT)
}

/// A byte offset into the checked source: where the checker's facts about an expression or
/// declaration are keyed. Ids and shapes are separate types, so one cannot stand in for the other.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct SourceOffset(pub u32);

/// A call of a Promise executor's resolving function.
#[derive(Clone, Copy, Debug)]
pub struct ResolverCall {
    pub offset: InstancePosition,
    pub rejected: bool,
    /// The call is in a function inside the executor, which may run after the Promise has waiters.
    pub later: bool,
}

/// The start and end offsets of one node: keys the facts that belong to an expression as a whole.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SourceSpan {
    pub start: u32,
    pub end: u32,
}

/// The checked fixed tuple rest positions and their exact written source type,
/// if its type is the same tuple the checker expanded into the signature.
#[derive(Clone, Debug)]
pub struct RestTupleExpansion {
    pub optional: Vec<bool>,
    pub written_type: Option<SourceSpan>,
}

/// Facts about the calls and constructions of host-defined operations (strings, arrays, maps,
/// numerics, native containers), keyed by the position of the member name.
/// The array methods that take a callback and are lowered by inlining it into a loop.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArrayCallbackMethod {
    ForEach,
    Some,
    Every,
    Filter,
    /// `findIndex` and `find`: unlike the others they visit holes, as `undefined`.
    FindIndex,
    Find,
    Reduce,
    /// `reduceRight(callback, initial)`: `reduce` from the last position down.
    ReduceRight,
    /// `map(callback)`: a hole of the receiver stays a hole in the result.
    Map,
    /// `flatMap(callback)` of a callback that returns an array of numbers, strings or booleans: the
    /// returned arrays' present elements, one level flattened.
    FlatMap,
    /// `sort(compare)`: a merge sort with the comparison inlined, for a pure comparison.
    Sort,
    /// `join(separator)` of a number array: a loop that prints each element. The other element
    /// kinds keep the backend's own join.
    Join,
}

/// What a callback method over a project array needs to build its loop.
#[derive(Clone, Copy, Debug)]
pub struct ArrayCallback {
    pub method: ArrayCallbackMethod,
    pub array: ValueType,
    pub element: ValueType,
    /// What `reduce` returns, which is the type of its accumulator.
    pub result: Option<ValueType>,
    /// A stored element may be `undefined`. When storage cannot distinguish that
    /// from a hole, the loop needs a proof of which it can encounter.
    pub require_dense: bool,
    /// The element type rules `undefined` out, so a missing element is a hole unless this program
    /// stored one, which the lowered program is asked. `unknown` neither says so nor sets
    /// `require_dense`: what its stores hold decides.
    pub excludes_undefined: bool,
    /// The same for the elements of a `flatMap` result, which are those of every returned array.
    pub result_excludes_undefined: bool,
    /// A `filter` result whose elements may be `undefined`: a predicate that keeps `undefined`
    /// gives the same array type as the receiver's, and the kept element is pushed as it is.
    pub result_admits_undefined: bool,
}

impl ArrayCallback {
    /// The element type at the call boundary includes stored `undefined` even
    /// when the array represents it with a separate presence flag.
    pub fn element_argument(self) -> ValueType {
        ValueType {
            undefined: self.require_dense || self.element.undefined,
            ..self.element
        }
    }
}

/// A library global conversion function named as a callback.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CallbackConversion {
    Number,
    String,
    Boolean,
}

/// What each step of an iterator of an array gives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArrayIteration {
    Keys,
    Values,
    Entries,
}

/// A call that makes an iterator of an array.
#[derive(Clone, Copy, Debug)]
pub struct ArrayIteratorCall {
    pub iteration: ArrayIteration,
    /// The type of the array that is iterated.
    pub array: ValueType,
    /// The representation of the `[index, element]` pair of `entries()` as an element of an
    /// array, where it has one.
    pub pair: Option<crate::hir::ArrayElementKind>,
    /// The read required when the iterator hands on an element.
    pub presence: crate::hir::WalkPresence,
}

impl ArrayIteratorCall {
    /// Whether the iterator yields elements at a type that rules `undefined` out.
    pub fn hands_on_elements(&self) -> bool {
        self.iteration != ArrayIteration::Keys
            && self.presence == crate::hir::WalkPresence::RequireNeverLacking
    }
}

/// The combinator a `Promise.all` or `Promise.race` call runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PromiseCombinator {
    All,
    Race,
}
/// Declares `HostCalls` and `HostCalls::forget_within`, which prunes every table. Why a macro: the
/// pruning must cover each table the struct declares, and Rust cannot enumerate fields, so a
/// hand-written list silently misses the next table added.
macro_rules! host_calls {
    ($(#[$meta:meta])* pub struct HostCalls { $($(#[$field_meta:meta])* pub $field:ident: $ty:ty,)* }) => {
        site_facts! {
            $(#[$meta])*
            pub struct HostCalls {
                $($(#[$field_meta])* pub $field: $ty,)*
            }
        }

        impl HostCalls {
            /// Removes facts by copy and authored start. Why: a source dropped before
            /// lowering would otherwise leave facts that read the whole program (the bigint source's
            /// pops make every array one that may shrink).
            pub fn forget_within(&mut self, inside: &dyn Fn(InstancePosition) -> bool) {
                $(self.$field.forget_within(inside);)*
            }
        }
    };
}

/// Declares a struct of fact tables and implements `SiteFacts` for it, which reports every typed
/// `Site` key of its tables (tables keyed by bare offsets report none, and a field that is
/// another `SiteFacts` struct is descended into). Why a macro: the check in
/// `CheckedSource::verify_sites` must cover each table the struct declares, and Rust cannot
/// enumerate fields, so a hand-written list silently misses the next table added.
macro_rules! site_facts {
    ($(#[$meta:meta])* $vis:vis struct $name:ident { $($(#[$field_meta:meta])* $fvis:vis $field:ident: $ty:ty,)* }) => {
        $(#[$meta])*
        $vis struct $name {
            $($(#[$field_meta])* $fvis $field: $ty,)*
        }

        impl SiteFacts for $name {
            fn each_site(&self, f: &mut dyn FnMut(&'static str, crate::site::SiteRef)) {
                $(
                    {
                        #[allow(unused_imports)]
                        use self::site_probe::{ViaFacts as _, ViaNone as _, ViaTable as _};
                        (&&&site_probe::Probe(&self.$field)).walk(stringify!($field), f);
                    }
                )*
            }

            fn merge_instance(&mut self, from: &Self, instance: u32, body: (u32, u32)) {
                $(
                    {
                        #[allow(unused_imports)]
                        use self::merge_probe::{ViaFacts as _, ViaNone as _, ViaTable as _};
                        (&&&merge_probe::Probe(std::cell::RefCell::new(&mut self.$field), &from.$field))
                            .merge(instance, body);
                    }
                )*
            }
        }
    };
}

/// The checked declaration of a generator method, whose callable result is not scalar.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GeneratorMethodUse {
    /// Absence of a complete zero-use proof does not authorize pruning.
    MaybeReferenced,
    /// The checked private member census proves no authored occurrence names it.
    Unreferenced,
}

site_facts! {
/// The iterators that a class written after the check holds (see `held_iterators`).
#[derive(Clone, Debug, Default)]
pub struct HeldIterators {
    /// The calls that make a held iterator.
    pub calls: HashMap<InstanceSpan, held_iterators::Iterator>,
    /// The variables that stand for a loop over the call of a generator that starts them, by where
    /// they are declared and where the loop reads them (`const it = g(); for (const x of it) ...`).
    pub looped: HashSet<InstancePosition>,
    /// The calls that run a generator method, by the start of the name of the method.
    pub method_calls: HashMap<InstanceSpan, InstancePosition>,
    /// The generator methods that the access whose name starts at the key can reach, by the start
    /// of the method's name (`check::instance_flow`). Recorded for every access spelled like one.
    pub generator_reach: HashMap<InstancePosition, HashSet<InstancePosition>>,
    /// The checked generator method declarations and their source-use verdict.
    /// They have generator parameter facts, not an ordinary scalar callable signature.
    pub generator_methods: HashMap<InstancePosition, GeneratorMethodUse>,
    /// The variables that a `for...of` over a held iterator iterates.
    pub loops: HashMap<InstanceSpan, held_iterators::Iterator>,
    /// What the loops iterate, and the calls that loops iterate, where the loop has to close the
    /// iterator that it leaves abruptly.
    pub closing: HashSet<InstanceSpan>,
    /// Those of `closing` where closing runs a `finally`, which may throw.
    pub unwinding: HashSet<InstanceSpan>,
    /// The variables of a held generator that a `yield` starts and that may take a value of
    /// `next(value)`, by the start of their name.
    pub received: HashSet<InstancePosition>,
    /// What `next(value)` gives a generator that uses none of it.
    pub unread: HashSet<InstanceSpan>,
    /// The arrays that a `for...of` with a `yield` in it iterates, with their type.
    pub iterated: HashMap<InstanceSpan, ValueType>,
    /// The `null!` that a generated class field or generator completion slot writes where no
    /// read comes before the first store, with the type of the variable or the field.
    pub unset: HashMap<crate::site::Site<crate::site::Expr>, crate::hir::PayloadKind>,
    /// The classes whose steps are a method of a behaviour, with that behaviour: they belong to
    /// its program alone.
    pub of_behaviours: HashMap<crate::hir::ShapeId, crate::hir::ShapeId>,
}
}

impl HeldIterators {
    pub fn unreferenced_method(&self, identity: InstancePosition) -> bool {
        self.generator_methods.get(&identity) == Some(&GeneratorMethodUse::Unreferenced)
    }

    pub fn has_unreferenced_methods(&self) -> bool {
        self.generator_methods
            .values()
            .any(|usage| *usage == GeneratorMethodUse::Unreferenced)
    }

    pub fn registered_generator_method(&self, identity: InstancePosition) -> bool {
        self.generator_methods.contains_key(&identity)
    }
}

site_facts! {
/// The facts the post-check constant-key and callback normalization reads.
#[derive(Default, Clone)]
pub struct LiteralKeyFacts {
    /// Erasable computed data keys, indexed by the authored key expression.
    pub numeric_properties: HashMap<crate::site::Site<crate::site::Expr>, String>,
    /// Computed member accesses whose key is a compile-time identifier name, by the key
    /// expression's site: the member name.
    pub computed_members: HashMap<crate::site::Site<crate::site::Expr>, String>,
    /// The string each computed key or call argument that is a constant always holds.
    pub constant_strings: HashMap<crate::site::Site<crate::site::Expr>, String>,
    /// `Object.values` calls of the default library, by the call site: the element kind of the
    /// array the call answers with.
    pub object_values_calls: HashMap<crate::site::Site<crate::site::CallExpr>, Option<crate::hir::ArrayElementKind>>,
    /// Identifier references of the default library's `Number`, `String` and `Boolean`.
    pub global_conversions: HashMap<crate::site::Site<crate::site::Ident>, CallbackConversion>,
    /// Authenticated unary, nonvarying pure Math callback members: the callback's extra
    /// arguments cannot be operands of this intrinsic.
    pub unary_math_callbacks: HashMap<crate::site::Site<crate::site::MemberName>, MathIntrinsic>,
    /// Named array callbacks whose wrapper arrow narrows its parameter on the program's word, by
    /// the callback expression's site.
    pub named_callback_facts: HashSet<crate::site::Site<crate::site::Expr>>,
    /// Local bindings whose inferred type reads a callback's own bindings (`arguments[...]` or
    /// `new.target`) and is therefore retyped after the callback rewrite.
    pub deferred_local_types: HashSet<crate::site::Site<crate::site::Ident>>,
    /// The checked type of each expression inside a function expression that reads its own
    /// bindings, used after rewriting those reads to retype affected expressions.
    pub callback_expression_types:
        HashMap<crate::site::Site<crate::site::Expr>, ValueType>,
    /// Assertion targets known to denote the whole ordinary primitive/nullish
    /// domain, not a literal, enum, brand or merely the same lowered carrier.
    pub callback_ordinary_assertions: HashSet<crate::site::Site<crate::site::Expr>>,
    /// Array callback calls whose result type was `any` because the callback reads its own
    /// bindings. The post-check rewrite fills `ArrayCallback::result` and removes the site.
    pub pending_callback_results: HashSet<crate::site::Site<crate::site::MemberName>>,
    /// Array `join` calls whose receiver type contained `any` from a callback result. The post-check
    /// rewrite adds the site to `array_join_calls` once the receiver type is known.
    pub pending_array_join_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
}
}

/// A struct of fact tables (see `site_facts!`).
pub trait SiteFacts {
    fn each_site(&self, f: &mut dyn FnMut(&'static str, crate::site::SiteRef));
    /// Adds what the registration of generic function instance `instance` found inside `body`
    /// (see `CheckedSource::merge_instance`).
    fn merge_instance(&mut self, from: &Self, instance: u32, body: (u32, u32));
}

/// Picks, like `site_probe`, how a field takes the facts of an instance: a table copies the
/// entries that belong to the instance's copy of the body, a nested struct of tables descends, and
/// any other field is left as the primary registration made it.
mod merge_probe {
    use super::{SiteFacts, SiteTable};
    use std::cell::RefCell;

    pub struct Probe<'a, T>(pub RefCell<&'a mut T>, pub &'a T);

    pub trait ViaTable {
        fn merge(&self, instance: u32, body: (u32, u32));
    }
    impl<T: SiteTable> ViaTable for &&Probe<'_, T> {
        fn merge(&self, instance: u32, body: (u32, u32)) {
            self.0.borrow_mut().merge_instance(self.1, instance, body);
        }
    }

    pub trait ViaFacts {
        fn merge(&self, instance: u32, body: (u32, u32));
    }
    impl<T: SiteFacts> ViaFacts for &Probe<'_, T> {
        fn merge(&self, instance: u32, body: (u32, u32)) {
            self.0.borrow_mut().merge_instance(self.1, instance, body);
        }
    }

    pub trait ViaNone {
        fn merge(&self, instance: u32, body: (u32, u32));
    }
    impl<T> ViaNone for Probe<'_, T> {
        fn merge(&self, _: u32, _: (u32, u32)) {}
    }
}

/// Picks, by method resolution on `&&&Probe(field)`, how a field reports its sites: a table does,
/// a nested `SiteFacts` struct does, and any other field has none.
mod site_probe {
    use super::{SiteFacts, SiteTable};

    pub struct Probe<'a, T>(pub &'a T);

    pub trait ViaTable {
        fn walk(&self, name: &'static str, f: &mut dyn FnMut(&'static str, crate::site::SiteRef));
    }
    impl<T: SiteTable> ViaTable for &&Probe<'_, T> {
        fn walk(&self, name: &'static str, f: &mut dyn FnMut(&'static str, crate::site::SiteRef)) {
            self.0.each_site(&mut |site| f(name, site));
        }
    }

    pub trait ViaFacts {
        fn walk(&self, name: &'static str, f: &mut dyn FnMut(&'static str, crate::site::SiteRef));
    }
    impl<T: SiteFacts> ViaFacts for &Probe<'_, T> {
        fn walk(&self, _: &'static str, f: &mut dyn FnMut(&'static str, crate::site::SiteRef)) {
            self.0.each_site(f);
        }
    }

    pub trait ViaNone {
        fn walk(&self, name: &'static str, f: &mut dyn FnMut(&'static str, crate::site::SiteRef));
    }
    impl<T> ViaNone for Probe<'_, T> {
        fn walk(&self, _: &'static str, _: &mut dyn FnMut(&'static str, crate::site::SiteRef)) {}
    }
}

/// The view identities of one imported instance: the old view and member names mapped to the
/// shared signatures of the primary program.
struct ViewRemap {
    views: HashMap<crate::hir::ViewId, crate::hir::ViewId>,
    members: HashMap<crate::hir::ViewMemberId, crate::hir::ViewMemberId>,
}

trait RemapViews {
    fn remap_views(&mut self, remap: &ViewRemap);
}

impl RemapViews for crate::hir::ViewId {
    fn remap_views(&mut self, remap: &ViewRemap) {
        if let Some(&new) = remap.views.get(self) {
            *self = new;
        }
    }
}

impl RemapViews for crate::hir::ViewMemberId {
    fn remap_views(&mut self, remap: &ViewRemap) {
        if let Some(&new) = remap.members.get(self) {
            *self = new;
        }
    }
}

impl RemapViews for Adoption {
    fn remap_views(&mut self, remap: &ViewRemap) {
        if let Self::Promise(ty) = self {
            ty.remap_views(remap);
        }
    }
}

impl RemapViews for member_writes::SelectedViewWrite {
    fn remap_views(&mut self, remap: &ViewRemap) {
        self.view.remap_views(remap);
        self.member.remap_views(remap);
    }
}

impl RemapViews for GeneratorDelegate {
    fn remap_views(&mut self, remap: &ViewRemap) {
        self.element.remap_views(remap);
    }
}

impl RemapViews for ObjectFieldTarget {
    fn remap_views(&mut self, _: &ViewRemap) {}
}

impl RemapViews for crate::hir::ArrayElementKind {
    fn remap_views(&mut self, remap: &ViewRemap) {
        match self {
            Self::View(view) | Self::NullableView(view) => view.remap_views(remap),
            Self::Object(_)
            | Self::NullableObject(_)
            | Self::UndefinedObject(_)
            | Self::NullableUndefinedObject(_)
            | Self::NullOnly
            | Self::Scalar(_)
            | Self::Mixed(_)
            | Self::NullableMixed(_)
            | Self::Int32Number
            | Self::Int64BigInt
            | Self::NullHoles(_)
            | Self::SparseNullableScalar(_)
            | Self::NullableScalar(_)
            | Self::External(_)
            | Self::NullableExternal(_)
            | Self::Vector(_)
            | Self::TypedArray(_)
            | Self::List(_)
            | Self::NullableList(_)
            | Self::UndefinedList(_)
            | Self::NullableUndefinedList(_)
            | Self::Promise
            | Self::Array(_) => {}
        }
    }
}

impl RemapViews for crate::hir::PayloadKind {
    fn remap_views(&mut self, remap: &ViewRemap) {
        match self {
            Self::View(view) => view.remap_views(remap),
            Self::Array(kind) => kind.remap_views(remap),
            _ => {}
        }
    }
}

impl RemapViews for ValueType {
    fn remap_views(&mut self, remap: &ViewRemap) {
        if let Some(payload) = &mut self.payload {
            payload.remap_views(remap);
        }
    }
}

impl RemapViews for ParameterSignature {
    fn remap_views(&mut self, remap: &ViewRemap) {
        self.ty.remap_views(remap);
    }
}

impl RemapViews for crate::check::ReturnKind {
    fn remap_views(&mut self, remap: &ViewRemap) {
        match self {
            Self::Value(value) => value.remap_views(remap),
            Self::Async(Some(value)) => value.remap_views(remap),
            Self::Void | Self::Async(None) => {}
        }
    }
}

impl RemapViews for MethodSignature {
    fn remap_views(&mut self, remap: &ViewRemap) {
        for parameter in &mut self.parameters {
            parameter.remap_views(remap);
        }
        self.return_kind.remap_views(remap);
    }
}

impl RemapViews for ClosureCapture {
    fn remap_views(&mut self, remap: &ViewRemap) {
        self.ty.remap_views(remap);
    }
}

impl RemapViews for LocalFunction {
    fn remap_views(&mut self, remap: &ViewRemap) {
        self.signature.remap_views(remap);
        for capture in &mut self.captures {
            capture.remap_views(remap);
        }
    }
}

impl RemapViews for ArgumentLocalFunction {
    fn remap_views(&mut self, remap: &ViewRemap) {
        self.local.remap_views(remap);
    }
}

impl RemapViews for ClosureFunction {
    fn remap_views(&mut self, remap: &ViewRemap) {
        for capture in &mut self.captures {
            capture.remap_views(remap);
        }
    }
}

impl RemapViews for TagSignature {
    fn remap_views(&mut self, remap: &ViewRemap) {
        self.signature.remap_views(remap);
    }
}

impl RemapViews for UnionCall {
    fn remap_views(&mut self, remap: &ViewRemap) {
        self.view.remap_views(remap);
        self.member.remap_views(remap);
        if let Some(receiver) = &mut self.optional_receiver {
            receiver.remap_views(remap);
        }
    }
}

impl RemapViews for ArrayIteratorCall {
    fn remap_views(&mut self, remap: &ViewRemap) {
        self.array.remap_views(remap);
        if let Some(pair) = &mut self.pair {
            pair.remap_views(remap);
        }
    }
}

impl RemapViews for ArrayCallback {
    fn remap_views(&mut self, remap: &ViewRemap) {
        self.array.remap_views(remap);
        self.element.remap_views(remap);
        if let Some(result) = &mut self.result {
            result.remap_views(remap);
        }
    }
}

impl RemapViews for JsonProperty {
    fn remap_views(&mut self, remap: &ViewRemap) {
        match &mut self.kind {
            JsonValueKind::Object(children) => children.remap_views(remap),
            JsonValueKind::Made(made) => made.remap_views(remap),
            JsonValueKind::MadeRows(rows) => rows.remap_views(remap),
            _ => {}
        }
    }
}

impl RemapViews for JsonMade {
    fn remap_views(&mut self, remap: &ViewRemap) {
        if let JsonOrder::Classes { view, arms } = &mut self.order {
            view.remap_views(remap);
            arms.remap_views(remap);
        }
        self.properties.remap_views(remap);
    }
}

impl RemapViews for JsonRows {
    fn remap_views(&mut self, remap: &ViewRemap) {
        match self {
            JsonRows::Again(_) => {}
            Self::Single(made) => made.remap_views(remap),
            Self::ClosedView { view, arms } => {
                view.remap_views(remap);
                arms.remap_views(remap);
            }
        }
    }
}

impl<T: RemapViews> RemapViews for Option<T> {
    fn remap_views(&mut self, remap: &ViewRemap) {
        if let Some(value) = self {
            value.remap_views(remap);
        }
    }
}

impl<T: RemapViews> RemapViews for Vec<T> {
    fn remap_views(&mut self, remap: &ViewRemap) {
        for value in self {
            value.remap_views(remap);
        }
    }
}

impl<A: RemapViews, B: RemapViews> RemapViews for (A, B) {
    fn remap_views(&mut self, remap: &ViewRemap) {
        self.0.remap_views(remap);
        self.1.remap_views(remap);
    }
}

impl<K: Eq + std::hash::Hash, V: RemapViews> RemapViews for HashMap<K, V> {
    fn remap_views(&mut self, remap: &ViewRemap) {
        for value in self.values_mut() {
            value.remap_views(remap);
        }
    }
}

fn remap_view_member_helpers(
    member: &mut crate::hir::ViewMember,
    fresh: &impl Fn(&mut u32) -> crate::hir::FunctionId,
    next: &mut u32,
) {
    match member {
        crate::hir::ViewMember::Field { get, set, .. } => {
            *get = fresh(next);
            if let Some(set) = set {
                *set = fresh(next);
            }
        }
        crate::hir::ViewMember::Method {
            function, present, ..
        } => {
            *function = fresh(next);
            if let Some(present) = present {
                *present = fresh(next);
            }
        }
    }
}

impl CheckedSource {
    /// The conversions that produce a string at the operand itself, including a spilled read.
    pub fn converts_number_to_text(&self, span: InstanceSpan) -> bool {
        self.number_text_operands.contains(&span)
            || self.strict_number_text_operands.contains(&span)
            || self.nullable_number_text_operands.contains(&span)
    }

    /// A remote transport view receives a physical allocation at the Behaviour
    /// boundary. Its actual transport implementation is filled by lowering.
    pub fn view_has_runtime_representation(&self, view: crate::hir::ViewId) -> bool {
        self.view_facts
            .views
            .get(&view)
            .is_some_and(|facts| !facts.implementations.is_empty())
            || self.view_facts.function_members.contains_key(&view)
            || self
                .object_facts
                .owner_reference_views
                .get(&view)
                .is_some_and(|contract| matches!(contract.role, owner_references::Role::Remote))
    }

    /// Pick the typed delete only from original checked delete-site metadata.
    /// Legacy fallback is retained for provisional same-key widened sites until
    /// every checked instance has merged the canonical layout.
    pub fn checked_delete_at(
        &self,
        site: crate::site::Site<crate::site::Expr>,
    ) -> Option<anyhow::Result<ObjectFieldTarget>> {
        if let Some(field) = self.checked_record_delete_at(site) {
            return Some(Ok(field));
        }
        Some(self.references.optional_deletes.get(&site)?.ok_or_else(|| {
            typeudon_hir::Unsupported::reject(
                "delete requires a checked optional own property with presence storage",
            )
        }))
    }

    fn checked_record_delete_at(
        &self,
        site: crate::site::Site<crate::site::Expr>,
    ) -> Option<ObjectFieldTarget> {
        let target = *self.references.record_deletes.get(&site)?;
        if self.references.optional_deletes.contains_key(&site)
            && (!self.object_facts.preserves_record_key_set(target.shape)
                || !self
                    .object_facts
                    .record_shapes
                    .get(&target.shape)
                    .is_some_and(|record| {
                        record.fields.iter().any(|field| {
                            field.identity == target.field
                                && field.optional
                                && field.ty.undefined
                                && field.mutable
                                && field.role == FieldRole::Declared
                        })
                    }))
        {
            return None;
        }
        Some(target)
    }

    /// Replaces the view and member identities an instance's facts name with the shared
    /// signatures of this program, where a signature the instance registered already had one
    /// here under another view identity.
    fn remap_instance_views(&mut self, remap: &ViewRemap) {
        self.literal_keys
            .callback_expression_types
            .remap_views(remap);
        self.mixed_reads.remap_views(remap);
        self.element_reads.remap_views(remap);
        self.operand_types.remap_views(remap);
        self.invoked_functions.remap_views(remap);
        self.locals.local_types.remap_views(remap);
        self.locals.destructuring_fields.remap_views(remap);
        self.locals.array_pattern_roots.remap_views(remap);
        self.locals.array_pattern_fields.remap_views(remap);
        self.locals.expression_types.remap_views(remap);
        self.locals.condition_types.remap_views(remap);
        self.arrays.array_types.remap_views(remap);
        self.arrays.array_constructors.remap_views(remap);
        self.object_facts.field_types.remap_views(remap);
        self.object_facts.closed_local_view_slots.remap_views(remap);
        self.project_calls.method_signatures.remap_views(remap);
        self.project_calls.function_signatures.remap_views(remap);
        self.project_calls.generator_collectors.remap_views(remap);
        self.project_calls.generator_delegates.remap_views(remap);
        self.project_calls.generator_results.remap_views(remap);
        self.project_calls.constructor_signatures.remap_views(remap);
        self.erased.optional_receivers.remap_views(remap);
        self.erased.spilled_operands.remap_views(remap);
        self.erased.projected_sequence_types.remap_views(remap);
        self.view_facts.view_fields.remap_views(remap);
        self.view_facts.selected_writes.remap_views(remap);
        self.view_facts.view_binding_fields.remap_views(remap);
        self.view_facts.view_roots.remap_views(remap);
        self.view_facts.view_receivers.remap_views(remap);
        self.view_facts.view_calls.remap_views(remap);
        self.view_facts.text_view_calls.remap_views(remap);
        self.view_facts.view_coercions.remap_views(remap);
        self.arrays.opaque_functions.remap_views(remap);
        self.view_facts.view_projections.remap_views(remap);
        self.view_facts.union_calls.remap_views(remap);
        self.function_tags.local_values.remap_views(remap);
        self.function_tags
            .closure_optional_receivers
            .remap_views(remap);
        self.function_tags.closure_functions.remap_views(remap);
        self.function_tags.local_functions.remap_views(remap);
        self.function_tags
            .argument_local_functions
            .remap_views(remap);
        self.function_tags.signatures.remap_views(remap);
        self.function_tags.own_parameters.remap_views(remap);
        self.literal_keys.object_values_calls.remap_views(remap);
        self.host_calls.awaited_cells.remap_views(remap);
        self.host_calls.then_cells.remap_views(remap);
        self.host_calls.held_combinators.remap_views(remap);
        self.host_calls.executor_adoptions.remap_views(remap);
        self.host_calls.resolved_values.remap_views(remap);
        self.host_calls.executor_resolves.remap_views(remap);
        self.host_calls.returned_cells.remap_views(remap);
        self.host_calls.promise_callbacks.remap_views(remap);
        self.host_calls
            .typed_array_set_array_calls
            .remap_views(remap);
        self.host_calls.array_at_calls.remap_views(remap);
        self.host_calls.array_from_length_calls.remap_views(remap);
        self.host_calls.array_iterator_calls.remap_views(remap);
        self.host_calls.array_callback_calls.remap_views(remap);
        self.host_calls.array_text_sites.remap_views(remap);
        self.host_calls.json_stringify_calls.remap_views(remap);
        for alternatives in self.host_calls.json_stringify_this.values_mut() {
            for (_, properties) in alternatives {
                properties.remap_views(remap);
            }
        }
        self.host_calls.json_stringify_made.remap_views(remap);
        self.host_calls.json_stringify_made_rows.remap_views(remap);
        for made in self.object_facts.json_again.values_mut() {
            made.remap_views(remap);
        }
        self.object_facts.rest_tuple_literals.remap_views(remap);
    }

    /// Imports the view definitions an instance registered that the primary program has no
    /// definition for, and the implementations it found, giving each new view member a fresh
    /// helper identity here. Facts merged from the instance name these views.
    fn import_instance_views(&mut self, from: &CheckedSource) {
        let fresh = |next: &mut u32| -> crate::hir::FunctionId {
            let id = crate::hir::FunctionId(*next);
            *next += 1;
            id
        };
        let mut next = self.view_facts.next_synthetic;
        for (&id, from_view) in &from.view_facts.views {
            let mut added_members = Vec::new();
            if let Some(existing) = self.view_facts.views.get_mut(&id) {
                // Why member by member: the copy's view can have a member this program's lacks, the
                // call of a union of functions that only the copy makes, and then every
                // implementation needs its target.
                for (&shape, targets) in &from_view.implementations {
                    let held = existing.implementations.entry(shape).or_default();
                    for (&member, target) in targets {
                        held.entry(member).or_insert(*target);
                    }
                }
                for (&member, definition) in &from_view.members {
                    if !existing.members.contains_key(&member) {
                        added_members.push((member, definition.clone()));
                    }
                }
                for (member, mut definition) in added_members {
                    remap_view_member_helpers(&mut definition, &fresh, &mut next);
                    existing.members.insert(member, definition);
                }
                continue;
            }
            let mut view = from_view.clone();
            for member in view.members.values_mut() {
                remap_view_member_helpers(member, &fresh, &mut next);
            }
            self.view_facts.views.insert(id, view);
            if let Some(class_view) = from.view_facts.class_views.get(&id) {
                self.view_facts.class_views.insert(id, class_view.clone());
            }
            if let Some(&member) = from.view_facts.function_members.get(&id) {
                self.view_facts.function_members.insert(id, member);
            }
            if let Some(parts) = from.view_facts.union_views.get(&id) {
                self.view_facts.union_views.insert(id, parts.clone());
            }
        }
        for (&id, class_view) in &from.view_facts.class_views {
            self.view_facts
                .class_views
                .entry(id)
                .and_modify(|held| {
                    held.selected_methods.extend(&class_view.selected_methods);
                    held.primitive_members
                        .extend(class_view.primitive_members.iter().copied())
                })
                .or_insert_with(|| class_view.clone());
        }
        for (&id, &member) in &from.view_facts.function_members {
            self.view_facts.function_members.entry(id).or_insert(member);
        }
        for (&id, parts) in &from.view_facts.union_views {
            let held = self
                .view_facts
                .union_views
                .entry(id)
                .or_insert_with(|| parts.clone());
            for shared in &parts.shared {
                if !held.shared.iter().any(|(member, _)| *member == shared.0) {
                    held.shared.push(shared.clone());
                }
            }
        }
        self.view_facts.next_synthetic = self.view_facts.next_synthetic.max(next);
    }

    /// Takes the facts that `instance` registered for the copy of the generic function it names:
    /// the sites of the body that carry the instance, and the offsets and spans inside the body
    /// moved to the copy's range of offsets. What the instance saw outside the body is the
    /// primary registration's, which leaves the generic function out (see `generic_functions`).
    pub fn merge_instance(&mut self, instance: &CheckedInstance) {
        SiteFacts::merge_instance(self, &instance.facts, instance.instance, instance.body);
        self.relocate_regexp_bindings(&instance.facts, instance.instance, instance.body);
        self.relocate_error_owners(&instance.facts, instance.instance, instance.body);
        self.relocate_callable_owners(&instance.facts, instance.instance, instance.body);
        self.object_facts.source_constructed_shapes.extend(
            instance
                .facts
                .object_facts
                .source_constructed_shapes
                .iter()
                .copied(),
        );
        self.object_facts.source_object_shapes.extend(
            instance
                .facts
                .object_facts
                .source_object_shapes
                .iter()
                .copied(),
        );
        // The captures a function holds name the variables of the body by offset: values, which
        // the tables' key shift does not reach.
        // Why the rows are found from the instance's own facts: the destination maps hold every
        // earlier instance's rows too, and a scan of them visits each row once per later import.
        let shift = instance.instance;
        let signatures = self.import_closure_signatures(&instance.facts);
        self.import_instance_views(&instance.facts);
        let mut remap = ViewRemap {
            views: HashMap::default(),
            members: HashMap::default(),
        };
        for (index, signature) in instance.facts.function_tags.closures.iter().enumerate() {
            let canonical = &self.function_tags.closures[signatures[index]];
            if signature.view != canonical.view {
                remap.views.insert(signature.view, canonical.view);
            }
            if signature.member != canonical.member {
                remap.members.insert(signature.member, canonical.member);
            }
        }
        if !remap.views.is_empty() || !remap.members.is_empty() {
            self.remap_instance_views(&remap);
        }
        let from = &instance.facts.function_tags;
        let body = instance.body;
        self.import_tagged_signatures(from, instance.instance, body);
        let from = &instance.facts.function_tags;
        let copy_captures = |captures: &mut [ClosureCapture]| {
            for capture in captures {
                capture.copy_into(shift, body);
            }
        };
        for key in from
            .local_functions
            .keys()
            .filter_map(|span| span.copied(shift, body))
        {
            if let Some(function) = self.function_tags.local_functions.get_mut(&key) {
                copy_captures(&mut function.captures);
            }
        }
        for key in from
            .argument_local_functions
            .keys()
            .filter_map(|span| span.copied(shift, body))
        {
            if let Some(functions) = self.function_tags.argument_local_functions.get_mut(&key) {
                for function in functions {
                    if let Some(span) = function.span.copied(shift, body) {
                        function.span = span;
                    }
                    for read in &mut function.arguments {
                        if let Some(copy) = read.copied(shift, body) {
                            *read = copy;
                        }
                    }
                    copy_captures(&mut function.local.captures);
                }
            }
        }
        for key in from
            .closure_functions
            .keys()
            .filter_map(|span| span.copied(shift, body))
        {
            if let Some(function) = self.function_tags.closure_functions.get_mut(&key) {
                function.signature = signatures[function.signature];
                copy_captures(&mut function.captures);
            }
        }
        for key in from
            .closure_calls
            .keys()
            .filter_map(|span| span.copied(shift, body))
        {
            if let Some(index) = self.function_tags.closure_calls.get_mut(&key) {
                *index = signatures[*index];
            }
        }
        for key in from
            .closure_named
            .keys()
            .filter_map(|span| span.copied(shift, body))
        {
            if let Some(named) = self.function_tags.closure_named.get_mut(&key) {
                named.signature = signatures[named.signature];
                if let Some(function) = named.function.copied(shift, body) {
                    named.function = function;
                }
            }
        }
        for key in from
            .closure_dispatch
            .keys()
            .filter_map(|span| span.copied(shift, body))
        {
            if let Some(tests) = self.function_tags.closure_dispatch.get_mut(&key) {
                for test in tests {
                    test.named.signature = signatures[test.named.signature];
                    if let Some(class) = test.class.copied(shift, body) {
                        test.class = class;
                    }
                    if let Some(function) = test.named.function.copied(shift, body) {
                        test.named.function = function;
                    }
                }
            }
        }
        self.set_iterators.merge_instance(
            &instance.facts.set_iterators,
            instance.instance,
            instance.body,
        );
    }

    /// Only generator declarations and method result types inside the copied body move
    /// with their referring sites. Outer and external declarations keep their owners.
    fn relocate_callable_owners(&mut self, from: &Self, instance: u32, body: (u32, u32)) {
        let relocate = |owner: InstancePosition| owner.copied(instance, body).unwrap_or(owner);
        let source_held = &from.held_iterators;
        let held = &mut self.held_iterators;
        for (source, target) in [
            (&source_held.calls, &mut held.calls),
            (&source_held.loops, &mut held.loops),
        ] {
            for key in source
                .keys()
                .filter_map(|span| (*span).copied(instance, body))
            {
                if let Some(held) = target.get_mut(&key) {
                    held.generator = relocate(held.generator);
                }
            }
        }
        for key in source_held
            .method_calls
            .keys()
            .filter_map(|span| (*span).copied(instance, body))
        {
            if let Some(owner) = held.method_calls.get_mut(&key) {
                *owner = relocate(*owner);
            }
        }
        for (source, target) in [
            (
                &from.project_calls.generator_calls,
                &mut self.project_calls.generator_calls,
            ),
            (
                &from.project_calls.method_field_results,
                &mut self.project_calls.method_field_results,
            ),
        ] {
            for key in source.keys().filter_map(|at| (*at).copied(instance, body)) {
                if let Some(owner) = target.get_mut(&key) {
                    *owner = relocate(*owner);
                }
            }
        }
        for key in source_held
            .generator_reach
            .keys()
            .filter_map(|at| (*at).copied(instance, body))
        {
            if let Some(reached) = held.generator_reach.get_mut(&key) {
                *reached = reached.iter().copied().map(relocate).collect();
            }
        }
    }

    /// A copied Error call or super site names a target inside the body when the target was
    /// registered there; a target declared outside the copy keeps its authored owner.
    fn relocate_error_owners(&mut self, from: &Self, instance: u32, body: (u32, u32)) {
        for (site, owner) in &from.project_calls.error_super_owners {
            if site.instance() == instance
                && let Some(copy) = (*owner).copied(instance, body)
                && let Some(held) = self.project_calls.error_super_owners.get_mut(site)
            {
                *held = copy;
            }
        }
        for (site, owner) in &from.project_calls.error_method_calls {
            if site.instance() == instance
                && let Some(copy) = (*owner).copied(instance, body)
                && let Some(held) = self.project_calls.error_method_calls.get_mut(site)
            {
                *held = copy;
            }
        }
        for (site, owner) in &from.project_calls.error_getter_reads {
            if site.instance() == instance
                && let Some(copy) = (*owner).copied(instance, body)
                && let Some(held) = self.project_calls.error_getter_reads.get_mut(site)
            {
                *held = copy;
            }
        }
        for (site, owner) in &from.project_calls.error_init_calls {
            if site.instance() == instance
                && let Some(copy) = (*owner).copied(instance, body)
                && let Some(held) = self.project_calls.error_init_calls.get_mut(site)
            {
                *held = copy;
            }
        }
    }

    /// A copied read or write may still name a binding outside the copied body.
    pub fn relocate_regexp_bindings(&mut self, from: &Self, instance: u32, body: (u32, u32)) {
        let copied = |position: &InstancePosition| position.copied(instance, body);
        let relocate = |position: &mut InstancePosition| {
            if let Some(local) = copied(position) {
                *position = local;
            }
        };
        for key in from.regexp_match_writes.keys().filter_map(copied) {
            if let Some((holder, source)) = self.regexp_match_writes.get_mut(&key) {
                relocate(holder);
                match source {
                    RegexpMatchSource::Copy(from) => relocate(from),
                    RegexpMatchSource::Call(_)
                    | RegexpMatchSource::Plain
                    | RegexpMatchSource::Absent
                    | RegexpMatchSource::Element(_) => {}
                }
            }
        }
        for (reads, incoming) in [
            (&mut self.regexp_match_reads, &from.regexp_match_reads),
            (&mut self.regexp_group_reads, &from.regexp_group_reads),
        ] {
            for site in incoming.keys().filter(|site| site.instance() == instance) {
                if let Some(holder) = reads.get_mut(site) {
                    relocate(holder);
                }
            }
        }
        for key in from.regexp_groups_bindings.keys().filter_map(copied) {
            if let Some(origin) = self.regexp_groups_bindings.get_mut(&key) {
                relocate(origin);
            }
        }
        for key in from.regexp_groups_patterns.keys().filter_map(copied) {
            match self.regexp_groups_patterns.get_mut(&key) {
                Some(RegexpGroupsPattern::Alias { target }) => relocate(target),
                Some(RegexpGroupsPattern::Fields { origin }) => relocate(origin),
                None => {}
            }
        }
    }

    /// Points the call at `call` at the copy of the generic function `declaration` whose
    /// declaration's name is at `name_start`. The call is in the copy numbered `within`, merged
    /// already, or in the text itself for 0. Whether the registration that holds the call
    /// resolved it to the declaration.
    pub fn redirect_call(
        &mut self,
        within: u32,
        call: SourceOffset,
        declaration: SourceOffset,
        name_start: u32,
    ) -> bool {
        let found = self
            .project_calls
            .function_calls
            .iter()
            .find(|(site, function)| {
                site.start() == call.0
                    && site.instance() == within
                    && function.target().0 == declaration.0
            })
            .map(|(site, _)| *site);
        found.is_some_and(|site| {
            self.project_calls.function_calls.insert(
                site,
                ProjectFunctionCall::Other(crate::hir::FunctionId(name_start)),
            );
            true
        })
    }

    /// Takes the layouts the instance added (from its own range of identities); a layout the text
    /// already had must be what the instance found it to be, or the facts the instance merged
    /// would name a layout that is not this one.
    pub fn merge_shapes(&mut self, instance: &CheckedInstance) -> bool {
        let (from, instance) = (&instance.facts, instance.instance);
        let added = |shape: &ShapeId| shape.0 >> crate::site::INSTANCE_SHIFT == instance;
        let theirs = &from.object_facts;
        let own = &mut self.object_facts;
        // Why every layout of the text must come back unchanged, not only the ones the instance
        // lists: widening the layouts of records that flow into one another can replace a layout
        // of the text by one of the body, which the facts merged from the instance then name.
        let mut updates = Vec::new();
        for (shape, record) in &own.record_shapes {
            // The layouts another instance added are not the text's.
            if shape.0 >> crate::site::INSTANCE_SHIFT != 0 {
                continue;
            }
            let Some(found) = theirs.record_shapes.get(shape) else {
                return false;
            };
            // Why mutability alone is merged instead of refused: a layout is shared by a
            // readonly type and a mutable record of the same properties, and whether any use
            // writes a field is learned as each instance sees its own types. A write is only
            // admitted by the source's own checked types; sharing the slot makes the layout
            // writable for every holder of it.
            let same_start = |short: &RecordShape, long: &RecordShape| {
                short.fields.iter().zip(&long.fields).all(|(a, b)| {
                    a.identity == b.identity
                        && a.name == b.name
                        && a.ty == b.ty
                        && a.optional == b.optional
                        && a.role == b.role
                })
            };
            let union_mutability = |fields: &mut [RecordField], other: &[RecordField]| {
                for (field, other) in fields.iter_mut().zip(other) {
                    field.mutable |= other.mutable;
                }
            };
            // Why a layout may gain properties after its own: the facts of the text name the
            // properties it had by their place, which stays. Why the layout of an earlier
            // instance may be longer than what this one found: that instance grew it, and this
            // one left it as the text laid it out.
            if found.fields.len() <= record.fields.len() && same_start(found, record) {
                let mut merged = record.clone();
                union_mutability(&mut merged.fields, &found.fields);
                if !record.same_fields(&merged) {
                    updates.push((*shape, merged, false));
                }
                continue;
            }
            let kept = found.fields.len() > record.fields.len()
                && same_start(record, found)
                && theirs.widened_shapes.contains(shape);
            if !kept {
                return false;
            }
            let mut merged = found.clone();
            union_mutability(&mut merged.fields, &record.fields);
            updates.push((*shape, merged, true));
        }
        // A text layout keeps this proof only if this instance also authenticates
        // every contributing key row and neither view grew or shrank the layout.
        // Already merged instances have separate identity ranges.
        let prior_layouts = &own.record_shapes;
        own.complete_record_key_shapes.retain(|shape| {
            shape.0 >> crate::site::INSTANCE_SHIFT != 0
                || (theirs.complete_record_key_shapes.contains(shape)
                    && prior_layouts
                        .get(shape)
                        .zip(theirs.record_shapes.get(shape))
                        .is_some_and(|(a, b)| a.fields.len() == b.fields.len()))
        });
        own.complete_record_key_shapes.extend(
            theirs
                .complete_record_key_shapes
                .iter()
                .copied()
                .filter(added),
        );
        own.complete_record_primitive_fields
            .retain(|&(shape, field)| {
                own.complete_record_key_shapes.contains(&shape)
                    && (shape.0 >> crate::site::INSTANCE_SHIFT != 0
                        || theirs
                            .complete_record_primitive_fields
                            .contains(&(shape, field)))
            });
        own.complete_record_primitive_fields.extend(
            theirs
                .complete_record_primitive_fields
                .iter()
                .copied()
                .filter(|(shape, _)| added(shape)),
        );
        for (shape, record, grown) in updates {
            own.record_shapes.insert(shape, record);
            if grown {
                own.widened_shapes.insert(shape);
            }
        }
        for (shape, record) in &theirs.record_shapes {
            if added(shape) {
                own.record_shapes.insert(*shape, record.clone());
            }
        }
        for (shape, terms) in &theirs.record_header_terms {
            if added(shape) {
                own.record_header_terms.insert(*shape, terms.clone());
            } else if let Some(known) = own.record_header_terms.get_mut(shape) {
                for term in terms {
                    if !known.contains(term) {
                        known.push(term.clone());
                    }
                }
                known.sort();
            } else {
                own.record_header_terms.insert(*shape, terms.clone());
            }
        }
        own.required_field_reads.extend(
            theirs
                .required_field_reads
                .iter()
                .map(|(key, name)| (*key, name.clone())),
        );
        own.deleted_names
            .extend(theirs.deleted_names.iter().cloned());
        // Why also the text's layouts: a type parameter can make a tuple only here, and it takes the
        // layout of a record type of the text with the same fields.
        own.tuple_shapes.extend(theirs.tuple_shapes.iter().copied());
        for (shapes, found) in [
            (&mut own.widened_shapes, &theirs.widened_shapes),
            (&mut own.deleted_shapes, &theirs.deleted_shapes),
            (&mut own.source_object_shapes, &theirs.source_object_shapes),
        ] {
            shapes.extend(found.iter().filter(|shape| added(shape)));
        }
        true
    }

    /// Gives the identifier at `to` the facts that narrow the first of `reads` (the spans of
    /// identifiers the checker saw) that has any: a call that a pass wrote passes a variable as a
    /// read of its own, which holds the variable as the reads in the function it calls were
    /// narrowed to. Why not only the first read: a tested read (`typeof c`) has no fact.
    pub fn copy_read_facts(
        &mut self,
        reads: &[InstanceSpan],
        to: crate::site::Site<crate::site::Ident>,
        observation: crate::hir::ReadObservation,
    ) {
        let span = to.range();
        for from in reads {
            let ident_site = crate::site::Site::from_range(*from);
            if self.captured_narrowed_reads.contains(from) {
                self.captured_narrowed_reads.insert(span);
            }
            if self.unity_reads.contains(from) {
                self.unity_reads.insert(span);
            }
            if self.captured_unity_reads.contains(from) {
                self.captured_unity_reads.insert(span);
            }
            if let Some(claimed) = self.claimed_reads.get(from).cloned() {
                self.claimed_reads
                    .insert(span, claimed.transported(observation));
            }
            if self.predicate_values.contains(from) {
                self.predicate_values.insert(span);
            }
            if let Some(reference) = self.read_references.get(from).copied() {
                self.read_references.insert(span, reference);
            }
            if let Some(&held) = self.tests.get(from) {
                self.tests.insert(span, held);
            }
            if let Some(narrowed) = self.mixed_reads.get(from).cloned() {
                self.mixed_reads.insert(span, narrowed);
            } else if self.literal_reads.contains(from)
                || self.tests.get(from).is_some_and(|test| test.literals)
                || self.narrowed_literal_tests.contains(from)
            {
                if self.narrowed_literal_tests.contains(from) {
                    self.narrowed_literal_tests.insert(span);
                }
                if let Some(kinds) = self.whole_kind_tests.get(from).cloned() {
                    self.whole_kind_tests.insert(span, kinds);
                }
                if self.literal_reads.contains(from) {
                    self.literal_reads.insert(span);
                }
                if self.fresh_record_reads.contains(from) {
                    self.fresh_record_reads.insert(span);
                }
                if let Some(&narrowed) = self.presence_reads.get(from) {
                    self.presence_reads.insert(span, narrowed);
                }
                if let Some(before) = self.tested_types.get(from).cloned() {
                    self.tested_types.insert(span, before);
                }
            } else if let Some(narrowed) = self.element_reads.get(from).cloned() {
                self.element_reads.insert(span, narrowed);
            } else if let Some(shape) = self.view_facts.view_downcasts.get(&ident_site).copied() {
                self.view_facts.view_downcasts.insert(to, shape);
            } else if self
                .view_facts
                .view_downcasts_to_inherited
                .contains(&ident_site)
            {
                self.view_facts.view_downcasts_to_inherited.insert(to);
            } else if let Some(kind) = self
                .arrays
                .opaque_narrowed
                .get(&crate::site::Site::from_range(*from))
                .copied()
            {
                self.arrays
                    .opaque_narrowed
                    .insert(crate::site::Site::from_range(span), kind);
            } else {
                continue;
            }
            return;
        }
    }
    /// Fails when any fact table keyed by `Site` holds a position the parse of the same text does
    /// not have. Why: the keying bug or grammar disagreement behind it would otherwise surface as
    /// a fact that silently never matches.
    pub fn verify_sites(
        &self,
        program: &oxc_ast::ast::Program<'_>,
    ) -> Result<(), crate::site::SiteMiss> {
        let mut sites: Vec<(&'static str, crate::site::SiteRef)> = Vec::new();
        self.each_site(&mut |table, site| sites.push((table, site)));
        if sites.is_empty() {
            return Ok(());
        }
        let mut wanted = [false; crate::site::KINDS];
        for (_, site) in &sites {
            wanted[site.kind] = true;
        }
        let index = crate::site::SiteIndex::of(program, wanted);
        match sites.into_iter().find(|(_, site)| !index.contains(site)) {
            Some((table, site)) => Err(crate::site::SiteMiss {
                table,
                kind: site.kind_name,
                start: site.start,
                end: site.end,
            }),
            None => Ok(()),
        }
    }
}

/// A table keyed by where the checker found the fact.
pub trait SiteTable {
    fn forget_within(&mut self, inside: &dyn Fn(InstancePosition) -> bool);
    /// Copies from `from` what belongs to the copy of the generic function body `body` made for
    /// `instance`: a typed site by its instance, an offset or span inside `body` moved to the
    /// copy's range of offsets.
    fn merge_instance(&mut self, from: &Self, instance: u32, body: (u32, u32));
    /// Reports each typed site; tables keyed by bare offsets report none.
    fn each_site(&self, _: &mut dyn FnMut(crate::site::SiteRef)) {}
}

impl HostCalls {
    pub fn array_text_at(&self, operand: oxc_span::Span) -> Option<&ArrayCallback> {
        self.array_text_sites.get(&InstanceSpan::from_oxc(operand)?)
    }
}

impl<K: crate::site::SiteKind> SiteTable for HashSet<crate::site::Site<K>> {
    fn forget_within(&mut self, inside: &dyn Fn(InstancePosition) -> bool) {
        self.retain(|site| !inside(site.position()));
    }
    fn merge_instance(&mut self, from: &Self, instance: u32, _: (u32, u32)) {
        self.extend(from.iter().filter(|site| site.instance() == instance));
    }
    fn each_site(&self, f: &mut dyn FnMut(crate::site::SiteRef)) {
        for site in self {
            f(crate::site::SiteRef::of(site));
        }
    }
}

impl<K: crate::site::SiteKind, V: Clone> SiteTable for HashMap<crate::site::Site<K>, V> {
    fn forget_within(&mut self, inside: &dyn Fn(InstancePosition) -> bool) {
        self.retain(|site, _| !inside(site.position()));
    }
    fn merge_instance(&mut self, from: &Self, instance: u32, _: (u32, u32)) {
        self.extend(
            from.iter()
                .filter(|(site, _)| site.instance() == instance)
                .map(|(site, value)| (*site, value.clone())),
        );
    }
    fn each_site(&self, f: &mut dyn FnMut(crate::site::SiteRef)) {
        for site in self.keys() {
            f(crate::site::SiteRef::of(site));
        }
    }
}

/// Whether an offset or span of the text lies in `body`, the part of it that an instance copies.
fn in_body(body: (u32, u32), start: u32, end: u32) -> bool {
    body.0 <= start && end <= body.1
}

fn shift_span(span: SourceSpan, instance: u32) -> SourceSpan {
    SourceSpan {
        start: crate::site::shift_offset(span.start, instance),
        end: crate::site::shift_offset(span.end, instance),
    }
}

// Legacy tables still interoperate with packed declaration and generator identities.
impl FactKey for SourceOffset {
    fn position(self) -> InstancePosition {
        InstancePosition::from_oxc(self.0)
    }
    fn copied(self, instance: u32, body: (u32, u32)) -> Option<Self> {
        (body.0..body.1)
            .contains(&self.0)
            .then(|| Self(crate::site::shift_offset(self.0, instance)))
    }
}

impl FactKey for SourceSpan {
    fn position(self) -> InstancePosition {
        InstancePosition::from_oxc(self.start)
    }
    fn copied(self, instance: u32, body: (u32, u32)) -> Option<Self> {
        in_body(body, self.start, self.end).then(|| shift_span(self, instance))
    }
}

impl<K: FactKey, V: Clone> SiteTable for HashMap<K, V> {
    fn forget_within(&mut self, inside: &dyn Fn(InstancePosition) -> bool) {
        self.retain(|key, _| !inside(key.position()));
    }
    fn merge_instance(&mut self, from: &Self, instance: u32, body: (u32, u32)) {
        self.extend(
            from.iter()
                .filter_map(|(key, value)| Some((key.copied(instance, body)?, value.clone()))),
        );
    }
}

impl<K: FactKey> SiteTable for HashSet<K> {
    fn forget_within(&mut self, inside: &dyn Fn(InstancePosition) -> bool) {
        self.retain(|key| !inside(key.position()));
    }
    fn merge_instance(&mut self, from: &Self, instance: u32, body: (u32, u32)) {
        self.extend(from.iter().filter_map(|key| key.copied(instance, body)));
    }
}

/// Only the authenticated instance extern dispatches an event. A project method can
/// have exactly the same name and signature.
pub fn is_send_custom_event(member: &crate::hir::ExternalMember) -> bool {
    !member.is_static
        && is_behaviour_handle(member.receiver)
        && matches!(&member.access,
            crate::hir::ExternalAccess::Method { signature, .. }
            if signature == typeudon_externs::KnownExtern::InterfacesIUdonEventReceiverSendCustomEvent.signature())
}

host_calls! {
#[derive(Default, Clone)]
pub struct HostCalls {
    /// Self-send candidates that still need their argument evaluated, by authenticated member.
    pub event_choices: HashMap<crate::site::Site<crate::site::MemberName>, Vec<String>>,
    /// `UdonArray.empty()` calls, by the start of the member name.
    pub udon_array_empty_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    /// `Debug.Log*` and `console.*` calls, by the start of the member name, with the level.
    pub log_calls: HashMap<crate::site::Site<crate::site::MemberName>, crate::hir::LogMethod>,
    /// The `finally` blocks of generators that may throw, leave or run project code
    /// (`throwing_operations`).
    pub throwing_cleanups: HashSet<crate::site::Site<crate::site::FinallyBlock>>,
    pub promise_then_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    pub promise_catch_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    pub promise_reject_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    pub promise_resolve_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    /// `Promise.resolve(promise)` calls that return their argument as it is, by the offset of the
    /// member name.
    pub promise_identity_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    /// `await e` where `e` is a settled Promise cell rather than a job: the awaited value.
    pub awaited_cells: HashMap<crate::site::Site<crate::site::AwaitExpr>, ValueType>,
    /// `then` and `catch` whose receiver is a Promise held in a heap cell, by the offset of the member
    /// name, with the type the cell settles with.
    pub then_cells: HashMap<crate::site::Site<crate::site::MemberName>, ValueType>,
    /// Resolving calls of a Promise executor whose argument is adopted, by the offset of the call.
    pub executor_adoptions: HashMap<InstancePosition, Adoption>,
    /// Resolving calls of a Promise executor that settle with a value, by the offset of the call,
    /// with the type the constructed Promise settles with.
    pub executor_resolves: HashMap<InstancePosition, ValueType>,
    /// `Promise.resolve(object)` of a thenable of a project class, by the offset of the member name,
    /// with its `then` method.
    pub thenable_resolves: HashMap<crate::site::Site<crate::site::MemberName>, ThenableTarget>,
    /// Direct calls of the resolving functions supplied by the adoption job.
    pub thenable_resolver_calls: HashMap<InstancePosition, ResolverCall>,
    /// `Promise.resolve` calls that make a Promise, by the offset of the member name, with the type
    /// it settles with, which the type argument may make wider than the value it is given.
    pub resolved_values: HashMap<crate::site::Site<crate::site::MemberName>, ValueType>,
    /// `return cell;` of an async function, by the offset of the `return`, with the type the cell
    /// settles with.
    pub returned_cells: HashMap<crate::site::Site<crate::site::ReturnStmt>, ValueType>,
    /// The `returned_cells` whose operand may be `undefined`: no cell to adopt.
    pub absent_returned_cells: HashSet<crate::site::Site<crate::site::ReturnStmt>>,
    /// The `promise_identity_calls` whose operand may be `undefined`, which resolves to a new
    /// Promise instead of being its operand.
    pub absent_identity_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    /// Calls of `Promise.all` and `Promise.race`, the combinators of the supported library.
    pub promise_combinator_calls: HashMap<crate::site::Site<crate::site::MemberName>, PromiseCombinator>,
    /// The combinator calls that an `await` waits on.
    pub awaited_combinator_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    /// The `Promise.resolve` calls between an `await` and its combinator call, which give the
    /// Promise they are given.
    pub erased_resolve_calls: HashSet<crate::site::Site<crate::site::CallExpr>>,
    /// The combinator calls over an array value, with what their Promise settles with where a
    /// cell can hold it.
    pub held_combinators: HashMap<crate::site::Site<crate::site::MemberName>, Option<ValueType>>,
    /// Calls of an async function whose Promise is dropped: an expression statement, alone or
    /// under `void`.
    pub discarded_async_calls: HashSet<crate::site::Site<crate::site::CallExpr>>,
    /// Calls of an async function whose Promise is stored: a declaration's initializer, an
    /// assignment's right side or the value a function other than an async one returns.
    pub started_async_calls: HashSet<crate::site::Site<crate::site::CallExpr>>,
    /// `Promise.resolve(...)` calls that an async function returns.
    pub returned_async_resolves: HashSet<crate::site::Site<crate::site::CallExpr>>,
    /// `Promise.reject(...)` calls that an async function returns outside every `try`.
    pub returned_async_rejects: HashSet<crate::site::Site<crate::site::CallExpr>>,
    pub promise_callbacks: HashMap<crate::site::Site<crate::site::ArrowFn>, MethodSignature>,
    /// The actual registered callbacks for which the shared whole-program thenable census is empty.
    pub thenable_free_callbacks: HashSet<crate::site::Site<crate::site::ArrowFn>>,
    /// Authenticated construction and direct uses of its resolving functions. None means an
    /// executor whose functions may escape or otherwise cannot be lowered synchronously.
    pub promise_executors: HashMap<crate::site::Site<crate::site::NewExpr>, Option<Vec<ResolverCall>>>,
    pub map_constructors: HashMap<crate::site::Site<crate::site::Expr>, crate::hir::MapType>,
    /// Object literals that make a numeric-index object, which is stored as a map.
    pub table_literals: HashMap<crate::site::Site<crate::site::Expr>, crate::hir::MapType>,
    /// `table[key]` of a numeric-index object: a read, the target of `=`, or a `delete`.
    pub table_elements: HashMap<crate::site::Site<crate::site::Expr>, crate::hir::MapType>,
    /// `key in table` of a numeric-index object.
    pub table_in: HashMap<crate::site::Site<crate::site::Expr>, crate::hir::MapType>,
    /// The `new Set(...)` among `map_constructors`.
    pub set_constructors: HashSet<crate::site::Site<crate::site::Expr>>,
    pub map_calls: HashMap<crate::site::Site<crate::site::MemberName>, (crate::hir::MapType, crate::hir::MapMember)>,
    /// The `Set.add` calls among `map_calls`: each is `set(x, true)` of the shared representation.
    pub set_adds: HashSet<crate::site::Site<crate::site::MemberName>>,
    pub map_first_keys: HashMap<crate::site::Site<crate::site::MemberName>, crate::hir::MapType>,
    pub map_sizes: HashMap<crate::site::Site<crate::site::MemberName>, crate::hir::MapType>,
    pub map_projections: HashMap<crate::site::Site<crate::site::MemberName>, (crate::hir::MapType, crate::hir::MapProjection)>,
    /// The expression a `for of` iterates when it is a `Set`, keyed by where the expression starts.
    pub set_loops: HashMap<crate::site::Site<crate::site::Expr>, crate::hir::MapType>,
    /// Map entry loops and Set.entries destructuring loops, with a Set indicator.
    pub map_entry_loops: HashMap<crate::site::Site<crate::site::Expr>, (crate::hir::MapType, bool)>,
    /// Map entry loops whose iterable is `map.entries()`, which iterates the same entries as `map`.
    pub map_entries_call_loops: HashSet<crate::site::Site<crate::site::Expr>>,
    /// `map.forEach(callback)` calls, by the offset of the method name.
    /// The map, and whether it stands for a `Set`, whose callback gets the element twice.
    pub map_for_each_calls: HashMap<crate::site::Site<crate::site::MemberName>, (crate::hir::MapType, bool)>,
    pub array_from_calls: HashSet<crate::site::Site<crate::site::CallExpr>>,
    /// Map entry arrays and Set.entries arrays, keyed by the producing expression.
    /// A pair of one type is an array of two (no record shape); the first flag denotes a Set and the
    /// second that the expression is `x.entries()` of the collection rather than the collection.
    pub map_entry_arrays:
        HashMap<crate::site::Site<crate::site::Expr>, (crate::hir::MapType, Option<crate::hir::ShapeId>, bool, bool)>,
    /// `Array.from(set)`, with the Set's map type.
    pub set_to_array_calls: HashMap<crate::site::Site<crate::site::CallExpr>, crate::hir::MapType>,
    /// The Set argument of a spread inside an array literal, by the argument's start.
    pub set_spreads: HashMap<crate::site::Site<crate::site::Expr>, crate::hir::MapType>,
    /// The string argument of a spread inside an array literal: its code points are the elements.
    pub string_spreads: HashSet<crate::site::Site<crate::site::Expr>>,
    /// Checked tuple layout of a Map constructor's array source. A homogeneous pair is
    /// stored as an array. Other entries have their own interned record shape.
    pub map_entry_elements: HashMap<crate::site::Site<crate::site::Expr>, crate::hir::ArrayElementKind>,
    /// `Array.of(a, b, ...)` calls, by the call's offset; each is the array literal of its arguments.
    pub array_of_calls: HashSet<crate::site::Site<crate::site::CallExpr>>,
    /// `Array.isArray(value)` calls the static type of `value` decides, by the call's offset.
    pub array_is_array_calls: HashMap<crate::site::Site<crate::site::CallExpr>, bool>,
    /// The array type of each iterable of a `for await` that is an array.
    pub for_await_sources: HashMap<crate::site::Site<crate::site::Expr>, ForAwaitSource>,
    pub array_push_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    pub array_unshift_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    /// Calls with a tuple to evaluate before invocation whose selected member is a single
    /// default-library method, even when the receiver has an object representation.
    pub fixed_library_spread_calls: HashSet<crate::site::Site<crate::site::CallExpr>>,
    /// The checked operand of a homogeneous tuple spread of known length in a call or `new`, with the
    /// tuple's length. Normalization can retain this original operand when it writes a constant.
    pub call_tuple_spreads: HashMap<crate::site::Site<crate::site::Expr>, usize>,
    /// The checked operand of an array-carried tuple with optional positions in a call or
    /// `new`, with the number of parameters it can fill. Only a project callee without a rest parameter
    /// takes them.
    pub optional_call_tuple_spreads: HashMap<crate::site::Site<crate::site::Expr>, usize>,
    /// The checked operand of an array-carried tuple spread that fills fixed parameters before
    /// the callee's rest parameter. The value counts those fixed parameters.
    pub rest_call_tuple_spreads: HashMap<crate::site::Site<crate::site::Expr>, usize>,
    pub array_slice_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    /// `Uint8Array.set` whose source is a `Uint8Array`.
    pub typed_array_set_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    /// `bytes.set(values, offset?)` of an array of numbers, by the offset of the member name, with
    /// the receiver's type and the source's element kind.
    pub typed_array_set_array_calls: HashMap<crate::site::Site<crate::site::MemberName>, (ValueType, ArrayElementKind)>,
    /// Every `subarray` call of a typed array: the one written directly as the source of a `set`
    /// is fused into that copy, any other one is a value.
    pub typed_array_subarray_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    /// Array binding patterns whose rest becomes a copied slice of their generated root.
    /// The root's origin is the real pattern, not the span given the synthesized `slice`.
    pub array_rest_patterns: HashSet<crate::site::Site<crate::site::ArrayPattern>>,
    /// The `concat` calls, by the offset of the member name, with the arguments that are
    /// statically primitive (`HostCall::ArrayConcat::elements`).
    pub array_concat_calls: HashMap<crate::site::Site<crate::site::MemberName>, u64>,
    pub array_pop_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    pub array_shift_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    pub array_reverse_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    pub array_copy_within_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    pub array_fill_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    pub array_index_of_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    pub array_includes_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    /// `at` calls on an array of numbers, strings or booleans that may hold `null` or `undefined`,
    /// by the member name, with the element representation that picks the
    /// compiler-owned helper.
    pub array_at_calls: HashMap<crate::site::Site<crate::site::MemberName>, crate::hir::ArrayElementKind>,
    /// `flat()` calls on an array of arrays of numbers, strings or booleans, by the start of the
    /// member name, with the kind of the inner elements.
    pub array_flat_calls: HashMap<crate::site::Site<crate::site::MemberName>, crate::hir::ScalarKind>,
    pub array_last_index_of_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    pub array_join_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    /// `Array.from(text)` of a `string`, which is `[...text]`.
    pub string_to_array_calls: HashSet<crate::site::Site<crate::site::CallExpr>>,
    /// `Array.from(array)` of a project array, which copies it.
    pub array_copy_calls: HashSet<crate::site::Site<crate::site::CallExpr>>,
    /// `Array.from({ length }, callback)`, by the member name, with the type of the
    /// array it builds.
    pub array_from_length_calls: HashMap<crate::site::Site<crate::site::MemberName>, ValueType>,
    /// `xs.keys()`, `xs.values()` and `xs.entries()` on a project array.
    pub array_iterator_calls:
        HashMap<crate::site::Site<crate::site::MemberName>, ArrayIteratorCall>,
    /// `forEach`, `some`, `every` and `filter` calls on a project array, with the array's type
    /// and its element type.
    pub array_callback_calls: HashMap<crate::site::Site<crate::site::MemberName>, ArrayCallback>,
    /// For an arrow passed to a method: whether what it returns may be `undefined`, and `null`.
    pub callback_returns: HashMap<crate::site::Site<crate::site::ArrowFn>, (bool, bool)>,
    /// Keyed by span, not a `Site`: the operand is any expression kind, and `SiteIndex` has no
    /// kind for "any expression".
    /// An operand whose text is the `join()` of an array of numbers (a template substitution, or
    /// an operand of `+` or `+=`), by its span.
    pub array_text_sites: HashMap<InstanceSpan, ArrayCallback>,
    pub inspector_index_of_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    pub array_splice_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    /// `xs.length = 0` of an array, by the `length` name, which empties it like `splice(0)`.
    pub array_length_clears: HashSet<crate::site::Site<crate::site::MemberName>>,
    pub string_members: HashMap<crate::site::Site<crate::site::MemberName>, StringMember>,
    pub string_transform_calls: HashMap<crate::site::Site<crate::site::MemberName>, crate::hir::StringTransform>,
    /// `padStart` (`true`) and `padEnd` (`false`) calls on a string, by the member name.
    pub string_pad_calls: HashMap<crate::site::Site<crate::site::MemberName>, bool>,
    /// `replaceAll(search, replacement)` calls on a string with two string arguments, by the start
    /// of the member name.
    pub string_replace_all_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    /// `normalize()` and `normalize(form)` calls on a string whose form is a string, by the start
    /// of the member name.
    pub string_normalize_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    /// Calls of built-in `String` methods refused with their own reason, by the start of the
    /// member name.
    pub refused_string_calls: HashMap<crate::site::Site<crate::site::MemberName>, crate::hir::RefusedStringMethod>,
    pub string_search_calls: HashMap<crate::site::Site<crate::site::MemberName>, crate::hir::StringSearch>,
    pub string_slice_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    pub string_split_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    pub string_replace_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    /// `Object.is(a, b)` calls whose operands are both numbers, by the start of `is`.
    pub object_is_number_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    /// `Object.is(a, b)` calls whose operands can hold no number, by the start of `is`: SameValue
    /// is `===` for them.
    pub object_is_strict_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    pub string_to_string_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    pub udon_converter_calls: HashMap<crate::site::Site<crate::site::MemberName>, UdonConverter>,
    /// `UdonTypeConverters.numberToUdonLong` (false) and `numberToUdonULong` (true) calls.
    pub number_long_calls: HashMap<crate::site::Site<crate::site::MemberName>, bool>,
    pub number_calls: HashSet<crate::site::Site<crate::site::CallExpr>>,
    /// The `value as UdonInt` assertions over a `bigint` call result, variable or member, by the
    /// start of the assertion.
    pub bigint_udon_int_casts: HashSet<crate::site::Site<crate::site::Expr>>,
    /// The expressions whose branded integer is widened to a plain `bigint`, by an assertion, the
    /// type expected of them or a comparison, which converts its native value.
    pub widened_integers: HashSet<crate::site::Site<crate::site::Expr>>,
    /// The `Number(value)` calls whose argument may be a bigint the emitter converts through its
    /// decimal text, by the start of the call.
    pub number_of_bigint_calls: HashSet<crate::site::Site<crate::site::CallExpr>>,
    /// The `Number(text)` calls whose argument is a string, by the start of the call.
    pub number_of_string_calls: HashSet<crate::site::Site<crate::site::CallExpr>>,
    /// The unary `+` whose operand is a string, by the start of the expression.
    pub string_plus_operators: HashSet<crate::site::Site<crate::site::UnaryPlus>>,
    /// `value.toString()` of a `number` or a `bigint` without a radix, by the position of
    /// `toString`.
    pub number_to_string_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    /// `value.toString(radix)` of a `number` with one argument, by the position of `toString`.
    pub number_to_radix_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    /// `value.toString(radix)` of a `bigint` with one argument, by the position of `toString`.
    pub bigint_to_radix_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    /// `value.toFixed(digits)` of a `number`, by the position of `toFixed`.
    pub number_to_fixed_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    /// The `JSON.stringify(object)` calls over an object literal of numbers, booleans and strings, by
    /// the offset of `stringify`, with the properties in the order the text lists them.
    pub json_stringify_calls: HashMap<crate::site::Site<crate::site::MemberName>, Vec<JsonProperty>>,
    /// The calls of `JSON.stringify(this)` in a method of a class that others of an admitted hierarchy
    /// extend, by the offset of `stringify`: the properties of each class below, which the call
    /// writes when the instance is of that class (`json_stringify_calls` has those of the class
    /// itself).
    pub json_stringify_this:
        HashMap<crate::site::Site<crate::site::MemberName>, Vec<(ShapeId, Vec<JsonProperty>)>>,
    /// The calls that make a record written by `JSON.stringify`, with the function each must run.
    /// Trailing trivia is not part of the call: it cannot detach this proof from the dispatch.
    pub json_made_calls: HashMap<crate::site::Site<crate::site::CallExpr>, crate::hir::FunctionId>,
    /// The `JSON.stringify(object)` calls over an object that a call of a function made, by the
    /// offset of `stringify`.
    pub json_stringify_made: HashMap<crate::site::Site<crate::site::MemberName>, JsonMade>,
    /// The `JSON.stringify(rows)` calls over an array of records or instances, by the offset of
    /// `stringify`: each array element uses the checked row plan.
    pub json_stringify_made_rows: HashMap<crate::site::Site<crate::site::MemberName>, JsonRows>,
    /// `JSON.stringify(value)` of a name that holds a boolean, a number or a string, and whether
    /// it may also hold `null`.
    pub json_stringify_scalars: HashMap<crate::site::Site<crate::site::MemberName>, (JsonElement, bool)>,
    /// `JSON.stringify(array)` of an array whose type fixes its scalar elements, and its depth.
    pub json_stringify_arrays: HashMap<crate::site::Site<crate::site::MemberName>, (JsonElement, usize)>,
    /// `JSON.stringify(xs)` of an array of booleans, numbers or strings that may hold `null`,
    /// `undefined` or both.
    pub json_stringify_null_arrays: HashMap<crate::site::Site<crate::site::MemberName>, (JsonElement, JsonHoles)>,
    /// The `JSON.stringify(argument)` calls above whose argument is no name, by the offset of
    /// `stringify`: the text reads the argument more than once, so it is read into a constant.
    pub json_stringify_spills: HashSet<crate::site::Site<crate::site::MemberName>>,
    /// `value.toExponential(digits)` and `value.toPrecision(precision)` of a `number`.
    pub number_to_exponential_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    pub number_to_precision_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    pub number_predicate_calls: HashMap<crate::site::Site<crate::site::MemberName>, NumberPredicate>,
    /// The calls of the global `isNaN` / `isFinite`, by the start of the call.
    pub global_predicate_calls: HashMap<crate::site::Site<crate::site::CallExpr>, NumberPredicate>,
    /// The calls of the library's `Boolean(value)` conversion with one argument, by the start of
    /// the call.
    pub boolean_calls: HashSet<crate::site::Site<crate::site::CallExpr>>,
    /// `String.fromCharCode(...)` calls on the library's own `String`.
    pub string_from_char_code_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    /// `String.fromCodePoint(code)` with one argument, by the start of the property name.
    pub string_from_code_point_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    /// `String.fromCharCode(...codes)` with the spread as its only argument.
    pub string_from_char_codes_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    /// `BigInt.asUintN(..)` and `BigInt.asIntN(..)` (`true`) calls on the library's own `BigInt`.
    pub bigint_as_n_calls: HashMap<crate::site::Site<crate::site::MemberName>, bool>,
    /// `Date.now()` calls on the library's own `Date`.
    pub date_now_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    /// `new Date().getTime()` and `new Date().valueOf()` of the library's `Date`, by the call.
    pub date_now_time_calls: HashSet<crate::site::Site<crate::site::CallExpr>>,
    /// `+new Date()` of the library's `Date`, by the unary expression.
    pub date_now_plus: HashSet<crate::site::Site<crate::site::UnaryPlus>>,
    pub parse_int_calls: HashSet<crate::site::Site<crate::site::CallExpr>>,
    /// `parseFloat(text)` calls on the library's own function, by the start of the call.
    pub parse_float_calls: HashSet<crate::site::Site<crate::site::CallExpr>>,
    pub string_calls: HashSet<crate::site::Site<crate::site::CallExpr>>,
    pub bigint_calls: HashMap<crate::site::Site<crate::site::CallExpr>, crate::hir::BigIntRepresentation>,
    pub math_calls: HashMap<crate::site::Site<crate::site::MemberName>, MathIntrinsic>,
    /// The `Math.max` and `Math.min` calls with a spread argument, which the lowering turns into a
    /// call of the helper over the array of the arguments.
    pub math_spread_calls: HashMap<crate::site::Site<crate::site::MemberName>, MathIntrinsic>,
    pub mathf_calls: HashMap<crate::site::Site<crate::site::MemberName>, MathfIntrinsic>,
    pub min_int64_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    pub byte_array_calls: HashMap<crate::site::Site<crate::site::MemberName>, crate::hir::ByteArrayCall>,
    pub native_byte_array_calls: HashMap<crate::site::Site<crate::site::MemberName>, crate::hir::ByteArrayCall>,
    pub int32_array_calls: HashMap<crate::site::Site<crate::site::MemberName>, crate::hir::ByteArrayCall>,
    pub int64_array_calls: HashMap<crate::site::Site<crate::site::MemberName>, crate::hir::ByteArrayCall>,
    pub boolean_array_calls: HashMap<crate::site::Site<crate::site::MemberName>, crate::hir::ByteArrayCall>,
    pub single_array_calls: HashMap<crate::site::Site<crate::site::MemberName>, crate::hir::ByteArrayCall>,
    pub system_array_calls: HashMap<crate::site::Site<crate::site::MemberName>, crate::hir::SystemArrayCall>,
    pub bit_converter_calls: HashMap<crate::site::Site<crate::site::MemberName>, crate::hir::ScalarKind>,
    pub string_op_calls: HashMap<crate::site::Site<crate::site::MemberName>, crate::hir::StringOp>,
    pub convert_calls: HashMap<crate::site::Site<crate::site::MemberName>, ConvertCall>,
    pub builtin_constructors:
        HashMap<crate::site::Site<crate::site::Expr>, (crate::hir::BuiltinKind, crate::hir::ErrorName)>,
    pub builtin_members: HashMap<crate::site::Site<crate::site::MemberName>, crate::hir::BuiltinMember>,
    /// `new C()` of an Error subclass, by the offset of the expression.
    pub error_subclass_constructions: HashMap<crate::site::Site<crate::site::Expr>, ErrorSubclassNew>,
    pub native_constructors: HashMap<crate::site::Site<crate::site::Expr>, NativeConstructor>,
    pub native_calls: HashMap<crate::site::Site<crate::site::MemberName>, NativeMember>,
    pub static_native_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    /// Static externs reached through a behaviour class that inherits them from
    /// `TypeUdonBehaviour`, by their property offset. The receiver names a class, which a static
    /// call does not evaluate.
    pub behaviour_static_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    /// The site of a `for of` statement iterating a native dictionary.
    pub dictionary_iterations: HashSet<crate::site::Site<crate::site::ForOfStmt>>,
    pub native_members: HashMap<crate::site::Site<crate::site::MemberName>, NativeMember>,
}
}

/// The target of the checked site. The ordinary declaration is the original lexical free
/// function or a method reached through its own named class. Generic redirects, generated
/// registrations and inherited static receivers keep the executable target but not that premise.
#[derive(Clone, Copy, Debug)]
pub enum ProjectFunctionCall {
    Ordinary(crate::hir::FunctionId),
    Other(crate::hir::FunctionId),
}

impl ProjectFunctionCall {
    pub fn target(self) -> crate::hir::FunctionId {
        match self {
            Self::Ordinary(function) | Self::Other(function) => function,
        }
    }

    pub fn ordinary(self) -> Option<crate::hir::FunctionId> {
        match self {
            Self::Ordinary(function) => Some(function),
            Self::Other(_) => None,
        }
    }
}

/// The checked completion of a direct generator delegation. The source projection prints the
/// actual checked type when an absent initial slot would otherwise lose the reference carrier.
#[derive(Clone, Debug)]
pub struct GeneratorResult {
    pub carrier: ValueType,
    pub source: Option<type_projection::PrintableType>,
}

impl RemapViews for GeneratorResult {
    fn remap_views(&mut self, remap: &ViewRemap) {
        self.carrier.remap_views(remap);
    }
}

/// Exact selected direct invocation entries, including the original supplied
/// arity. The default phase runs after all supplied argument evaluations.
#[derive(Clone, Debug)]
pub struct CopiedGeneratorEntries {
    pub supplied: usize,
    pub entries: Vec<CopiedGeneratorEntry>,
}

/// One selected invocation entry, separating the actual argument phase from
/// the later parameter initialization.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CopiedGeneratorEntry {
    /// Bind the supplied value; no default runs.
    Supplied,
    /// The argument is omitted or intrinsic undefined (no evaluation effect).
    Default,
    /// The supplied expression definitely yields undefined, but still runs
    /// once in actual argument order before the parameter default.
    EvaluateThenDefault,
}

/// What a `yield*` forwards: the type of each value, and whether its operand is an array, the
/// one operand that can lack an element.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GeneratorDelegate {
    pub element: ValueType,
    pub array: bool,
}

site_facts! {
/// Calls to methods, functions and constructors declared in the project and the signatures they resolve to.
#[derive(Default, Clone)]
pub struct ProjectCalls {
    pub projected_source: Option<String>,
    pub method_calls: HashMap<crate::site::Site<crate::site::CallExpr>, crate::hir::FunctionId>,
    /// Generic method calls that run one instance per key, by the called member's name: each key
    /// with its instance number.
    pub correlated_calls: HashMap<SourceOffset, correlated_key_calls::CorrelatedCall<u32>>,
    /// Ordinary method bodies whose source receivers have no call or detached read.
    pub unreferenced_methods: HashSet<crate::hir::FunctionId>,
    /// Exact receiver calls and the number of entrances in their closed source set.
    pub fixed_object_calls: HashMap<crate::site::Site<crate::site::CallExpr>, (ObjectMethodTarget, usize)>,
    /// Closed source entrances of static methods with parameter defaults.
    pub static_default_calls: HashMap<crate::site::Site<crate::site::CallExpr>, usize>,
    pub static_calls: HashMap<crate::site::Site<crate::site::CallExpr>, ProjectFunctionCall>,
    /// The class a static call is reached through, by the call: the named class, the enclosing
    /// class of `this`, or the home class of `super`.
    pub static_call_receivers:
        HashMap<crate::site::Site<crate::site::CallExpr>, crate::hir::ShapeId>,
    /// The class a static getter or setter is reached through, by the property access that reads
    /// or writes it: the named class, the enclosing class of `this`, or the home class of `super`.
    pub static_accessor_receivers:
        HashMap<crate::site::Site<crate::site::Expr>, crate::hir::ShapeId>,
    /// The signature of each method, function and constructor, by the offset of its declaration's
    /// name. Not a `Site`: the key is the declaration's identity (the same offset is its
    /// `FunctionId`), which the normalization also mints for the functions it writes.
    pub method_signatures: HashMap<SourceOffset, MethodSignature>,
    pub function_calls: HashMap<crate::site::Site<crate::site::CallExpr>, ProjectFunctionCall>,
    /// The methods, getters and constructors of Error subclasses, each a function of its
    /// receiver, by the authored declaration name and its instance owner.
    pub error_members: HashSet<InstancePosition>,
    /// Own uninitialized field slots per authored Error constructor, even for an empty set.
    pub error_constructor_members: HashMap<InstancePosition, Vec<u8>>,
    /// The lexical constructor of each checked super call. Its exact call span is
    /// retained on the normalized statement until the lowered receiver proof.
    pub error_super_owners: HashMap<crate::site::Site<crate::site::Expr>, InstancePosition>,
    /// Exhaustive tag partitions when distinct Error implementations can run.
    pub error_dispatch: HashMap<crate::site::Site<crate::site::Expr>, Vec<(i32, InstancePosition)>>,
    /// The calls of a method of an Error subclass, and the function each runs.
    pub error_method_calls:
        HashMap<crate::site::Site<crate::site::CallExpr>, InstancePosition>,
    /// The reads of a getter of an Error subclass, and the function each runs.
    pub error_getter_reads: HashMap<crate::site::Site<crate::site::Expr>, InstancePosition>,
    /// The `new` and `super(..)` expressions that run a constructor of an Error subclass.
    pub error_init_calls: HashMap<crate::site::Site<crate::site::Expr>, InstancePosition>,
    /// The `super(..)` calls of the library's constructor: whether the message it is given may
    /// be undefined, or `None` when it is given none.
    pub error_super_messages: HashMap<crate::site::Site<crate::site::Expr>, Option<bool>>,
    /// The cell each parameter property of an Error subclass constructor is assigned to, by the
    /// authored parameter name and its instance owner. The normalization writes the assignment.
    pub error_parameter_properties: HashMap<InstancePosition, crate::hir::BuiltinMember>,
    pub function_signatures: HashMap<SourceOffset, MethodSignature>,
    /// The signature of the function that collects a generator into an array, by the start of the
    /// generator's name.
    pub generator_collectors: HashMap<InstancePosition, MethodSignature>,
    /// What each `yield*` forwards, by the start of the `yield*` expression: the
    /// loop variable of the loop that stands for the delegation has no node of the source to read
    /// it from.
    pub generator_delegates: HashMap<InstancePosition, GeneratorDelegate>,
    /// The loops the normalization wrote for a `yield*`, by the offset where each starts. A
    /// `yield*` passes closing on to its operand, which an authored `for...of` does not.
    pub delegation_loops: HashSet<u32>,
    /// The generator each call runs, by the start of the name its callee ends in: the offset of the
    /// generator's name.
    /// A call whose body `called_body` does not prove has no entry.
    pub generator_calls: HashMap<InstancePosition, InstancePosition>,
    /// The class whose instance `this` is at a call `this.name(...)` of a generator method, by the
    /// start of the name: where the name of the class starts in the text. No entry where `this` is
    /// the class itself or is not bound by a class, or where the class has no name.
    pub generator_receivers: HashMap<InstancePosition, SourceOffset>,
    /// The selected actual default entry at a copied generator call, by its callee name.
    pub generator_default_entries: HashMap<InstancePosition, CopiedGeneratorEntries>,
    /// The `yield` expressions whose value is `undefined` and may be replaced by it (a `const` or
    /// `let` initializer, or the right side of an assignment statement), by their start. The
    /// checker has settled that the target admits `undefined` and has typed the local.
    pub received_values: HashSet<InstancePosition>,
    /// The type of the value of a `yield*` of a generator call, by the start of the `yield*`
    /// expression: the return value of the delegate, which the expansion keeps in a local.
    pub generator_results: HashMap<InstancePosition, GeneratorResult>,
    pub constructor_calls: HashMap<crate::site::Site<crate::site::NewExpr>, crate::hir::FunctionId>,
    pub constructor_signatures: HashMap<SourceOffset, MethodSignature>,
    /// The constructor each `super(...)` call of an admitted hierarchy runs, by the start of the call;
    /// none when the base class declares no constructor.
    /// Not a `Site`: the normalization writes the `super(...)` of an inherited constructor at the
    /// class name, and the key is shared with `object_facts.super_receivers`.
    pub super_constructors: HashMap<SourceOffset, Option<crate::hir::FunctionId>>,
    pub getter_reads: HashMap<crate::site::Site<crate::site::MemberName>, crate::hir::FunctionId>,
    /// The property of an `obj.p = v;` / `obj.p += v;` / `obj.p++;` statement whose `p` is a
    /// setter, by the property's offset, and the setter's method.
    pub setter_writes: HashMap<crate::site::Site<crate::site::MemberName>, crate::hir::FunctionId>,
    pub object_method_calls: HashMap<crate::site::Site<crate::site::MemberName>, ObjectMethodTarget>,
    /// The calls of `object_method_calls` that pass no receiver: the calls a method held as a
    /// value makes, whose method reads no `this`.
    pub receiverless_method_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    /// The calls whose type names a method of an object literal, but whose receiver is not proved
    /// to be one literal. Only the wording of the refusal reads it.
    pub unproven_literal_calls: HashSet<crate::site::Site<crate::site::MemberName>>,
    /// The `toString` method a conversion of an instance to text calls, by the span of the
    /// converted operand: a template substitution, an argument of `String(...)`, or the operand of
    /// a `+` whose other operand is a string.
    pub template_text_methods: HashMap<crate::site::Site<crate::site::Expr>, ObjectMethodTarget>,
    /// Calls `ref.method()` on a value of a behaviour class, by call span.
    pub behaviour_calls: HashMap<crate::site::Site<crate::site::CallExpr>, BehaviourCall>,
    /// Fields `ref.field` of a behaviour class, by the offset of the field's name.
    pub behaviour_fields: HashMap<crate::site::Site<crate::site::MemberName>, BehaviourField>,
    /// The fields whose arrow stands for a method (`check::method_fields`), by the start of the
    /// field's name, which is the method's identity.
    pub method_fields: HashSet<InstancePosition>,
    /// The methods that are assigned (`check::method_fields::assigned`), by the start of the name.
    /// Each is a field of a function value (`tsnormalize::method_fields::slots`).
    pub method_slots: HashSet<InstancePosition>,
    /// The parameters of method fields that the field's written function type lets a call omit,
    /// by the start of the arrow's parameter.
    pub method_field_optional_parameters: HashSet<InstancePosition>,
    /// The result type node of each method field's method, by the field name's offset.
    pub method_field_results: HashMap<InstancePosition, InstancePosition>,
    /// `gameObject.GetComponent<T>()` where `T` is a behaviour class, by call span.
    pub behaviour_lookups: HashMap<crate::site::Site<crate::site::CallExpr>, BehaviourLookup>,
}
}

impl ProjectCalls {
    /// Authenticate the selected ordinary method result at the actual call.
    pub fn ordinary_method_target(
        &self,
        site: crate::site::Site<crate::site::CallExpr>,
        static_method: bool,
    ) -> Option<crate::hir::FunctionId> {
        if static_method {
            self.static_calls.get(&site)?.ordinary()
        } else {
            self.method_calls.get(&site).copied()
        }
    }

    /// Lexical constructor of the checked super, with the owner transferred when the copy has one.
    pub fn error_super_owner(
        &self,
        site: crate::site::Site<crate::site::Expr>,
    ) -> Option<InstancePosition> {
        self.error_super_owners.get(&site).copied()
    }
}

/// A lookup of a project behaviour by class: the class, or why the type argument is not one.
#[derive(Clone)]
pub struct BehaviourLookup {
    pub class: Option<&'static str>,
}

/// A field read or written through a reference to another behaviour: the class, the name of the
/// variable the field is exported as and the type it carries (`None` where no variable of the
/// declared type exists).
#[derive(Clone)]
pub struct BehaviourField {
    pub class: &'static str,
    pub name: String,
    pub ty: Option<ValueType>,
}

impl BehaviourField {
    pub fn unsupported_type(name: &str) -> anyhow::Error {
        typeudon_hir::Unsupported::reject(format!(
            "the field {name} has a type no variable of a declared UdonSharp class holds"
        ))
    }
}

/// A method called through a reference to another behaviour the class that declares it, the method and, when the call cannot be made, why.
#[derive(Clone)]
pub struct BehaviourCall {
    /// The linked class name of the handle declaration, projected or retained.
    pub class: &'static str,
    pub method: String,
    pub nominal: Option<crate::hir::BehaviourCallBinding>,
    pub refusal: Option<&'static str>,
    /// The variables the call writes and reads, and the types they carry.
    pub layout: Option<BehaviourLayout>,
    pub signature: Option<MethodSignature>,
    /// Whether the last parameter is a rest parameter, which the call packs its trailing
    /// arguments into.
    pub rest: bool,
    /// The class whose declaration the call resolved to, which a subclass that inherits the
    /// method is not.
    pub declared_in: Option<String>,
    /// Whether each parameter is typed by an interface a handle is held through.
    pub interface_parameters: Vec<bool>,
    /// The call is written where `this` is the running behaviour (an instance member, not a static
    /// one and not inside a `function`), so `this` as an argument is the program's own handle.
    pub this_is_instance: bool,
    /// A parameter or the result of the method is or holds a function value.
    pub holds_functions: bool,
}

impl BehaviourCall {
    pub const FUNCTION_VALUE_REFUSAL: &'static str = "a parameter or the result holds a function value, which only the program that made it can call";
}

/// The names a method of a behaviour is exported under: the event, the variable of each
/// parameter, and the variable of the result.
#[derive(Clone)]
pub struct BehaviourLayout {
    pub label: String,
    pub parameters: Vec<String>,
    pub result: Option<String>,
}

site_facts! {
/// Numeric literals that the checker established to be native Udon integers.
#[derive(Default, Clone)]
pub struct UdonLiterals {
    pub udon_byte_literals: HashMap<crate::site::Site<crate::site::Expr>, u8>,
    /// The brand of each operand of `++` or `--` that is a branded integer, by the operand.
    pub branded_updates: HashMap<crate::site::Site<crate::site::Expr>, crate::hir::ScalarKind>,
    pub udon_int_literals: HashMap<crate::site::Site<crate::site::Expr>, i32>,
    pub udon_long_literals: HashMap<crate::site::Site<crate::site::Expr>, i64>,
    pub udon_uint_literals: HashMap<crate::site::Site<crate::site::Expr>, u32>,
    pub udon_ulong_literals: HashMap<crate::site::Site<crate::site::Expr>, u64>,
    /// The literal a read of an entry of a readonly constant table is, by the entry's name in
    /// `table.name`.
    pub const_table_members: HashMap<crate::site::Site<crate::site::MemberName>, ConstTableEntry>,
    /// The same for `table["name"]`, by the key.
    pub const_table_keys: HashMap<crate::site::Site<crate::site::Expr>, ConstTableEntry>,
    /// Values of eligible field reads, materialized from the original checked tree
    /// before rewriting. The ordinary field evaluator still verifies the result carrier.
    pub ordinary_field_constants: HashMap<crate::site::Site<crate::site::Ident>, typeudon_hir::constant::Constant>,
    /// A scalar const read with its checked declaration, initialization and source-value proof.
    /// Normalization must authenticate both arena allocations and execution order before use.
    pub ordinary_scalar_reads: HashMap<crate::site::Site<crate::site::Ident>, OrdinaryScalarRead>,
}
}

#[derive(Clone, Debug)]
pub struct OrdinaryScalarRead {
    pub declaration: crate::site::Site<crate::site::Ident>,
    pub value: OrdinaryScalarSource,
    /// Only an ordinary instance initializer can consume this value as a field default.
    pub ordinary_field: bool,
}

#[derive(Clone, Debug)]
pub enum OrdinaryScalarSource {
    /// The checked ordinary held-literal proof, including authenticated const aliases.
    Held(variants::TagLiteral),
    /// Carrier and temporal proof only: the exact original initializer still needs
    /// closed ordinary source evaluation. Neither its type nor this site supplies a value.
    ClosedInitializer(crate::site::Site<crate::site::Expr>),
}

/// A literal entry of a table written `const T = { ... } as const`.
#[derive(Clone, Debug, PartialEq)]
pub enum ConstTableEntry {
    Number(f64),
    UdonInt(i32),
    Boolean(bool),
    String(String),
}

/// A member of a view derived from its base class in the class table.
#[derive(Clone, Debug)]
pub struct ClassViewMember {
    pub id: crate::hir::ViewMemberId,
    /// Exact written member selected by the checker at the class-view declaration.
    pub original: Option<crate::hir::BehaviourMemberOrigin>,
    pub name: String,
    pub optional: bool,
}
/// The class-table source of a view of a base class: the base shape and the member names each
/// implementing class answers. The lowering resolves the targets from `Objects.classes`.
#[derive(Clone, Debug)]
pub struct ClassView {
    pub base: ShapeId,
    pub members: Vec<ClassViewMember>,
    /// Conversion contracts select a member independently for each actual
    /// implementation, rather than by the declared base member's name.
    pub primitive_members: HashSet<crate::hir::ViewMemberId>,
    /// Restricted entries refer back to the ordinary member whose concrete
    /// target the class table resolves after inheritance.
    pub selected_methods: HashMap<crate::hir::ViewMemberId, crate::hir::ViewMemberId>,
}

site_facts! {
/// Interface views, variant unions and their members.
#[derive(Default, Clone)]
pub struct ViewFacts {
    pub views: HashMap<crate::hir::ViewId, crate::hir::View>,
    /// The views of base classes, whose implementations the lowering derives from the class table.
    pub class_views: HashMap<crate::hir::ViewId, ClassView>,
    pub variant_reads: HashMap<SourceOffset, (variants::Read, bool)>,
    /// The writes of a field every arm of a union view has, by the offset of the property name: each arm with its field.
    pub shared_writes: HashMap<SourceOffset, Vec<(ShapeId, u32)>>,
    /// The concrete variant requested by the read of a narrowed identifier.
    pub variant_values: HashMap<crate::site::Site<crate::site::Ident>, ShapeId>,
    /// The layouts of an arm that a record declaring its discriminator as `boolean` (or as the
    /// two literals of the union) is held as: an object of one takes its header from the value of
    /// its discriminator when it is built.
    pub valued: HashMap<ShapeId, variants::Valued>,
    /// The headers of the objects that are an arm, by the layout of the arm: those of the layout
    /// itself, and those of a valued layout that holds the arm's literal.
    pub arm_headers: HashMap<ShapeId, Vec<crate::hir::HeaderId>>,
    /// The arms of each union, and the plain reads of a field of an arm: what `arm_headers` and
    /// the dispatch of those reads are computed from, again when a copy of a generic declaration
    /// adds to `valued` (`merge_arm_layouts`).
    pub arm_sets: Vec<variants::ArmSet>,
    pub arm_reads: HashMap<SourceOffset, variants::ArmRead>,
    /// The reads of the string or number tag of a union of records, by the site of the member name.
    pub variant_tag_values: HashMap<crate::site::Site<crate::site::MemberName>, variants::LiteralTagRead>,
    /// The members named by authored member accesses.
    pub view_fields: HashMap<SourceOffset, (crate::hir::ViewId, crate::hir::ViewMemberId)>,
    /// Selected actual receiver layouts of a source write through an otherwise
    /// unwritable view. The complete member and receiver sites are authenticated.
    pub selected_writes: HashMap<crate::site::Site<crate::site::Expr>, member_writes::SelectedViewWrite>,
    /// Reads of an optional method that only ask whether it is there.
    pub presence_reads: HashSet<SourceOffset>,
    /// Members read by object binding patterns over a view, by their actual keys.
    pub view_binding_fields: HashMap<crate::site::Site<crate::site::Ident>, (crate::hir::ViewId, crate::hir::ViewMemberId)>,
    /// The view bound to the root of an object pattern, by the site of the pattern.
    pub view_roots: HashMap<crate::site::Site<crate::site::ObjectPattern>, crate::hir::ViewId>,
    /// The view that the receiver of a field access through a view holds, by the site of the
    /// receiver: the type of the temporary an update of the field reads its receiver into once.
    pub view_receivers: HashMap<crate::site::Site<crate::site::Expr>, crate::hir::ViewId>,
    /// The receivers of shared field reads that are read once into a variable, such as a call, a
    /// getter or an element.
    pub evaluated_once: HashSet<crate::site::Site<crate::site::Expr>>,
    pub view_calls: HashMap<InstanceSpan, (crate::hir::ViewId, crate::hir::ViewMemberId)>,
    /// The operand of a text conversion (a template substitution, `String(x)`, `+` with a string)
    /// whose type is a view, by its span: the conversion calls the member `toString` of the view.
    pub text_view_calls: HashMap<InstanceSpan, (crate::hir::ViewId, crate::hir::ViewMemberId)>,
    /// The number of parameters of the member a narrowed receiver's call resolved to, for the calls
    /// of `view_calls` redirected to the union's helper, which takes more when a sibling has more.
    pub narrowed_union_arity: HashMap<InstanceSpan, usize>,
    pub view_coercions: HashMap<SourceSpan, crate::hir::ViewId>,
    /// The receiver of a call to a method only one member of a union view has, by the span of the
    /// receiver: the member's view it is read as.
    pub view_projections: HashMap<SourceSpan, crate::hir::ViewId>,
    /// The site of `x instanceof C` where `x` is a view: the shape of `C` and of each class
    /// that extends it, and whether `x` may be absent there.
    pub view_instanceof: HashMap<crate::site::Site<crate::site::Expr>, (Vec<ShapeId>, bool)>,
    /// `'key' in x` and `x.property === literal` where `x` is a view and the classes the view
    /// lists decide the answer, by the site of the comparison itself.
    pub view_tests: HashMap<crate::site::Site<crate::site::Expr>, view_tests::ViewTest>,
    /// A read of a variable that holds a view but that `instanceof` narrowed to a class, by the
    /// site of the identifier: the shape of the class.
    pub view_downcasts: HashMap<crate::site::Site<crate::site::Ident>, ShapeId>,
    /// Such a read where the class has a subclass that the view holds too: the value may be an
    /// instance of the subclass, so it cannot be projected to the class.
    pub view_downcasts_to_inherited: HashSet<crate::site::Site<crate::site::Ident>>,
    /// Property reads of a view type that `instanceof` narrowed to a class.
    pub view_property_narrowed: HashMap<SourceOffset, P<Node>>,
    /// Such a read where the class is listed by the view and has no subclass the view holds, by
    /// the offset of the property access: the shape of the class.
    pub view_property_downcasts: HashMap<SourceOffset, ShapeId>,
    /// The same for an element read, by its site.
    pub view_element_downcasts: HashMap<crate::site::Site<crate::site::Expr>, ShapeId>,
    /// The property reads of `view_property_downcasts` whose value is read for a member only the
    /// class has, by the same offset.
    pub view_class_receivers: HashSet<SourceOffset>,
    /// The declarations of the properties a view `instanceof` takes as its operand. Why a read is
    /// refused by the property and not by the branch of the test: control flow narrows a read after
    /// a guard that exits, through a parenthesis or a comment, as well as inside the branch.
    pub view_instanceof_properties: HashSet<P<Node>>,
    pub view_getters: HashSet<SourceOffset>,
    /// The `readonly` fields that serve a mutable interface member, by the offset of the field
    /// name. TypeScript lets a store through the interface reach them.
    pub view_written: HashSet<SourceOffset>,
    /// The one member of each view of a closure signature: the call of a
    /// function value.
    pub function_members: HashMap<crate::hir::ViewId, crate::hir::ViewMemberId>,
    /// The member views of each union of views and the members the union shares, each with the
    /// member that each of those views has for it. Why kept: a class made after the check (the
    /// object of a function value) is added to the union's implementations too.
    pub union_views: HashMap<crate::hir::ViewId, UnionParts>,
    /// The calls of a value of a union of function views, by the span of the call: the union's view
    /// and its member for the call. Why kept: the normalization writes the method call of each.
    pub union_calls: HashMap<SourceSpan, UnionCall>,
    /// The first identity (function, shape, field or offset) above those the checker handed out,
    /// for a pass that writes declarations the checker never saw.
    pub next_synthetic: u32,
}
}

/// A call of a value of a union of function views: the union's view and its member for the call,
/// and the type of the receiver where the call is optional (`f?.()`).
#[derive(Clone, Copy, Debug)]
pub struct UnionCall {
    pub view: crate::hir::ViewId,
    pub member: crate::hir::ViewMemberId,
    pub optional_receiver: Option<crate::hir::ValueType>,
}

/// What a union of views is made of.
#[derive(Clone, Debug, Default)]
pub struct UnionParts {
    pub views: Vec<crate::hir::ViewId>,
    pub shared: Vec<(crate::hir::ViewMemberId, Vec<crate::hir::ViewMemberId>)>,
}

site_facts! {
/// Record and class shapes, their fields and how objects are constructed.
#[derive(Default, Clone)]
pub struct ObjectFacts {
    pub declaration_order: HashMap<ShapeId, usize>,
    /// The behaviour classes as written, by where their names start.
    pub written_behaviours: HashMap<SourceOffset, host_registry::WrittenBehaviour>,
    /// The class each class extends, both by where their names start.
    pub class_bases: HashMap<SourceOffset, SourceOffset>,
    /// The writes of each admitted `Object.assign` call.
    pub object_assigns: HashMap<crate::site::Site<crate::site::Expr>, ObjectAssign>,
    /// Some member of the project is named `toString` or `valueOf` or has a computed key: an
    /// object may then convert to text by running it.
    pub declares_conversion_members: bool,
    pub source_object_shapes: HashSet<ShapeId>,
    pub source_constructed_shapes: HashSet<ShapeId>,
    /// Nominal allocation families selected by the actual boundary roles.
    pub owner_reference_views: HashMap<crate::hir::ViewId, owner_references::Contract>,
    pub record_shapes: HashMap<ShapeId, RecordShape>,
    /// Per-layout checked discriminator/view contract terms. A record with terms
    /// cannot cross a behaviour boundary as a shared header-bearing reference;
    /// copied records carry this contract in their signature instead.
    pub record_header_terms: HashMap<ShapeId, Vec<String>>,
    /// The `JSON.stringify` writer plan of each record shape that holds itself.
    pub json_again: HashMap<ShapeId, JsonMade>,
    /// The layouts of `record_shapes` by the fields they were interned for: what an instance of a
    /// generic function starts its own layouts from.
    pub record_seed: Option<records::RecordSeed>,
    /// The conversions to text of a generic copy (`module_evaluation::Conversions`).
    pub conversions: module_evaluation::Conversions,
    /// Physical holder slots whose source closure, layout, and reserved view were finalized.
    /// An ordinary interface-typed field does not establish this storage authority.
    pub closed_local_view_slots: HashMap<(ShapeId, u32), crate::hir::ViewId>,
    /// The record layouts that several records share, which another program cannot rebuild.
    pub widened_shapes: HashSet<ShapeId>,
    /// Canonical plain layouts whose registered constituents all declare the same
    /// complete key set. This does not prove an object's runtime own keys or order.
    pub complete_record_key_shapes: HashSet<ShapeId>,
    /// Required source primitive data fields, proved in every constituent
    /// of each complete record layout (not inferred from the wire carrier).
    pub complete_record_primitive_fields: HashSet<(ShapeId, u32)>,
    /// The record layouts a `delete` removes a property from where the layout is shared, so the
    /// statement is a store of `undefined`. Why recorded apart: the store keeps the key where it
    /// was, and a delete followed by a store moves it to the end.
    pub deleted_shapes: HashSet<ShapeId>,
    /// The reads, by the start of the property name, of a property that the shared layout of
    /// its record makes optional and the type read through does not: such an object holds it.
    pub present_reads: HashSet<crate::site::Site<crate::site::MemberName>>,
    /// The reads of a property through a numeric-looking key literal (`record["1"]`) that are
    /// present as `present_reads` are, by the start of the key literal. Not a `Site`: the
    /// normalization layer rewrites the access to a static one whose name starts where the literal
    /// did but ends elsewhere, so only the start is shared between the check and the final parse.
    pub present_key_reads: HashSet<SourceOffset>,
    /// The reads, by the start of the property name, of an object-typed property that the type read
    /// through declares required but the shared layout of its record makes optional: the value is
    /// taken as present, which `required_field_reads` makes the backend verify; with the property
    /// each reads.
    pub asserted_field_reads:
        HashMap<crate::site::Site<crate::site::MemberName>, (ShapeId, u32)>,
    /// The properties, by layout and field, that a read takes through a type declaring them
    /// required while the shared layout of the record lets the slot be `undefined`, with their
    /// names: the backend rejects a program that can leave one of them `undefined`.
    pub required_field_reads: HashMap<(ShapeId, u32), String>,
    /// Not a `Site`: keyed by the class name offset, the class's `ShapeId`, which the normalization layer reads.
    pub record_classes: HashSet<SourceOffset>,
    /// Empty classes that extend an Error class, by the start of the class name. They have no
    /// run-time declaration: `new` builds the Error cell and `instanceof` reads its tag.
    /// Not a `Site`: keyed by the class name offset, the class's `ShapeId`, which the normalization layer reads.
    pub error_subclasses: HashSet<SourceOffset>,
    pub record_literals: HashMap<crate::site::Site<crate::site::Expr>, ShapeId>,
    /// A record literal whose layout depends on the first property's checked value.
    pub tagged_literals: HashMap<crate::site::Site<crate::site::Expr>, Vec<variants::TaggedArm>>,
    /// Dense array-backed tuple segments with a proven element count at the spread.
    pub tuple_literal_segments: HashMap<crate::site::Site<crate::site::Expr>, TupleSegment>,
    /// The checked operand of a record-tuple spread in an array literal or a call.
    pub tuple_spreads: HashMap<crate::site::Site<crate::site::Expr>, TupleSpread>,
    /// A variable that holds an array and is read where a record tuple is expected, by the start
    /// of the variable.
    pub tuple_conversions: HashMap<crate::site::Site<crate::site::Expr>, TupleConversion>,
    /// The `for...in` loops over an array.
    pub for_in_arrays: HashMap<crate::site::Site<crate::site::ForInStmt>, ValueType>,
    /// The keys of an `Object.keys(E)` call of a numeric enum, by the start of `keys`.
    pub object_keys_calls: HashMap<crate::site::Site<crate::site::MemberName>, Vec<String>>,
    /// The `Object.keys` calls whose argument has no one layout, by the start of `keys`.
    pub object_keys_refused: HashSet<crate::site::Site<crate::site::MemberName>>,
    /// The `Object.keys` calls of an object, by the start of `keys`, with what they ask.
    pub object_key_listings: HashMap<crate::site::Site<crate::site::MemberName>, KeyListing>,
    /// The `for...in` loops over an object, with what each asks.
    pub for_in_listings: HashMap<crate::site::Site<crate::site::ForInStmt>, KeyListing>,
    /// `'key' in o` that asks which keys `o` holds, with what it asks and the key.
    pub in_listings: HashMap<crate::site::Site<crate::site::Expr>, (KeyListing, String)>,
    /// The names of the properties some `delete` removes. Why names and not only the shapes of
    /// `deleted_shapes`: the receiver may be typed as a base, an interface or a type parameter, so
    /// its shape is not that of the object that loses the key.
    pub deleted_names: HashSet<String>,
    /// The layouts of tuples, which are arrays in JavaScript. A record type with the same fields
    /// can share one.
    pub tuple_shapes: HashSet<ShapeId>,
    pub record_spreads: HashMap<crate::site::Site<crate::site::ObjectSpread>, SpreadSource>,
    /// The arm layout of each branch of a conditional spread over present records.
    pub spread_arm_shapes: HashMap<crate::site::Site<crate::site::Expr>, ShapeId>,
    /// Keyed by the declaration's name offset, which doubles as the `FieldId`/`ShapeId` of the declaration, so it is an identity and not a `Site`.
    pub field_types: HashMap<SourceOffset, ValueType>,
    /// The fields whose declared type has a zero to start from, by the start of the field's name.
    /// Keyed by the declaration's name offset, which doubles as the `FieldId`/`ShapeId` of the declaration, so it is an identity and not a `Site`.
    pub zero_start_fields: HashSet<SourceOffset>,
    /// The literals of each decorated field typed as a union of string literals.
    /// Keyed by the declaration's name offset, which doubles as the `FieldId`/`ShapeId` of the declaration, so it is an identity and not a `Site`.
    pub field_string_unions: HashMap<SourceOffset, Vec<Vec<u16>>>,
    /// The decorated fields whose type leaves out values of its own storage type: a literal, a
    /// union of literals or an enum.
    /// Keyed by the declaration's name offset, which doubles as the `FieldId`/`ShapeId` of the declaration, so it is an identity and not a `Site`.
    pub narrowed_fields: HashSet<SourceOffset>,
    /// Keyed by the declaration's name offset, which doubles as the `FieldId`/`ShapeId` of the declaration, so it is an identity and not a `Site`.
    pub object_field_shapes: HashMap<SourceOffset, ShapeId>,
    /// Member names and literal keys share no single site kind. The target retains the declaration's owner.
    pub object_field_references: HashMap<InstancePosition, ObjectFieldTarget>,
    /// A registered object field occurrence whose declared source property is an exact
    /// primitive. Its name does not denote a generator method. Do not infer this from
    /// the lowered carrier (a held function can have a numeric tag).
    pub primitive_field_references: HashMap<InstancePosition, ObjectFieldTarget>,
    /// A read `tuple[i]` of a position of a rest tuple's rest array, by the start of the index
    /// literal: the index in that array (`i` less the leading positions). The field reference of
    /// the same literal names the array.
    /// Not a `Site`: keyed by the index literal, which has no site kind and is paired with `object_field_references`.
    pub rest_tuple_reads: HashMap<InstancePosition, usize>,
    /// The array kind of the rest array a rest tuple literal builds, by the start of the literal.
    pub rest_tuple_literals: HashMap<crate::site::Site<crate::site::Expr>, ArrayElementKind>,
    /// The key literals of element accesses that name a property by an integer-like string, by
    /// the literal's offset.
    pub integer_key_accesses: HashSet<crate::site::Site<crate::site::Expr>>,
    /// A record access `record[key]` by a key of a union of string literals, by the start of
    /// the key: the field each literal names, in union order, or why its field selection is refused.
    pub union_key_reads: HashMap<crate::site::Site<crate::site::Expr>, UnionKeyFields>,
    /// Keyed by the declaration's name offset, which doubles as the `FieldId`/`ShapeId` of the declaration, so it is an identity and not a `Site`.
    pub parameter_properties: HashMap<SourceOffset, ObjectFieldTarget>,
    /// Generated constructions (including closure views) use the position of the new node written by normalization.
    pub object_new_shapes: HashMap<InstancePosition, ShapeId>,
    /// The class each admitted helper class extends. A class that is only extended has no
    /// instance of its own.
    pub class_extends: HashMap<ShapeId, ShapeId>,
    /// Field name offsets (FieldIds) whose constant initializers must run after base reads or writes.
    pub ordered_initializers: HashMap<ShapeId, HashSet<SourceOffset>>,
    /// The same pairs for every class of an admitted hierarchy, whether or not it has a record
    /// shape: the classes whose static members a body that reads `this` is lowered for.
    pub static_extends: HashMap<ShapeId, ShapeId>,
    /// The fields and parameter properties a class of an admitted hierarchy declares under the name of
    /// an abstract accessor of a class it extends, by the accessor's name, with the offset of the field's name (its `FieldId`).
    pub accessor_fields: HashMap<ShapeId, Vec<(crate::hir::MemberName, SourceOffset)>>,
    /// The instance fields and parameter properties each project class declares, by name, with
    /// the offset of the field's name (its `FieldId`).
    pub class_fields: HashMap<ShapeId, Vec<(String, SourceOffset)>>,
    /// The `super` of each `super.m(...)` call of an admitted hierarchy, by its start: the call runs
    /// the method the base declares on the instance, not the one the class of the instance has.
    /// Not a `Site`: shares keys with constructor identities (`ShapeId` offsets) and the `super(...)` calls the lowering lists by offset.
    pub super_receivers: HashSet<SourceOffset>,
    /// The classes of an admitted hierarchy that declare no constructor under a base that has one: each
    /// runs the constructor of the base through a generated `constructor(...) { super(...); }`
    /// that takes the parameters of the base's, and the value is that base constructor and, per
    /// parameter, whether a call may leave it out (a `?` or a default).
    pub inherited_constructors: HashMap<ShapeId, (crate::hir::FunctionId, Vec<bool>)>,
    pub retained_object_shapes: HashSet<ShapeId>,
    /// The classes a member of which is reached through a value of the class, not through `this`:
    /// an accessor read or written, or an instance `JSON.stringify` writes.
    pub member_receiver_shapes: HashSet<ShapeId>,
    /// The classes whose fields `JSON.stringify` writes: it reads them without naming them, so
    /// reading a class's own text proves nothing about when they are read.
    pub json_written_shapes: HashSet<ShapeId>,
    /// The class of the receiver of an accessor access in an admitted hierarchy, by the start of the
    /// property: the access runs the accessor that class answers with, which the declaration the
    /// checker names (the base's) need not be.
    pub accessor_receivers: HashMap<crate::site::Site<crate::site::MemberName>, ShapeId>,
    /// Classes declared as behaviours, recorded before normalization erases the declarations.
    pub behaviour_shapes: HashSet<ShapeId>,
    /// The roots: classes that carry both the decorator and the base. With the sub-behaviours, a
    /// class named after its file is that file's program; the others are behaviours of no program.
    pub entry_behaviour_shapes: HashSet<ShapeId>,
    /// Classes that extend `TypeUdonBehaviour` without `@UdonBehaviour`.
    pub sub_behaviour_shapes: HashSet<ShapeId>,
    /// The project classes above a behaviour that extends them, which no program instantiates, each
    /// with the behaviour at the bottom of its chain.
    pub chain_bases: HashMap<ShapeId, ShapeId>,
    /// The behaviours that extend a project class that is one of those bases.
    pub chain_leaves: HashSet<ShapeId>,
    /// Methods that lost a parameter of their behaviour's own type, by name offset.
    /// Keyed by the declaration's name offset, which doubles as the `FieldId`/`ShapeId` of the declaration, so it is an identity and not a `Site`.
    pub erased_parameter_methods: HashSet<SourceOffset>,
    /// The parameter names such a method had before the erasure, in order: the export layout of
    /// the method is derived from its declaration as written.
    /// Keyed by the declaration's name offset, which doubles as the `FieldId`/`ShapeId` of the declaration, so it is an identity and not a `Site`.
    pub original_parameter_names: HashMap<SourceOffset, Vec<String>>,
}
}

/// What `new C()` of an Error subclass allocates.
#[derive(Clone)]
pub struct ErrorSubclassNew {
    pub tag: i32,
    /// Whether the argument of `new` is the message: no constructor runs, so none writes it.
    pub message_param: bool,
    /// The cell numbers of the properties and the value each holds before a constructor runs.
    pub fields: Vec<(i32, builtins::Initial)>,
}

impl ProjectCalls {
    pub fn inherit_signature(
        &mut self,
        shape: ShapeId,
        function: crate::hir::FunctionId,
        optional: &[bool],
    ) -> bool {
        let Some(mut signature) = self
            .constructor_signatures
            .get(&SourceOffset(function.0))
            .cloned()
        else {
            return false;
        };
        // The generated constructor forwards undefined for an omitted argument
        // so the base, not the forwarding copy, evaluates the default.
        for (parameter, optional) in signature.parameters.iter_mut().zip(optional) {
            parameter.ty.undefined |= *optional;
        }
        self.constructor_signatures
            .insert(SourceOffset(shape.0), signature);
        true
    }
}

impl CheckedSource {
    /// The parent checker supplies the signature only when its copy is merged.
    pub fn finish_inherited_signatures(&mut self) -> Result<()> {
        let mut inherited: Vec<_> = self
            .object_facts
            .inherited_constructors
            .iter()
            .filter(|(shape, _)| {
                !self
                    .project_calls
                    .constructor_signatures
                    .contains_key(&SourceOffset(shape.0))
            })
            .collect();
        inherited.sort_by_key(|(shape, _)| crate::site::InstancePosition::from_oxc(shape.0).offset);
        for (&shape, (_, optional)) in inherited {
            let target = self
                .project_calls
                .super_constructors
                .get(&SourceOffset(shape.0))
                .copied()
                .flatten();
            typeudon_hir::ensure_supported!(
                target.is_some_and(|function| self
                    .project_calls
                    .inherit_signature(shape, function, optional)),
                "an inherited constructor requires a represented parent signature"
            );
        }
        Ok(())
    }
}

impl ObjectFacts {
    /// Shapes of records directly nested in a record field.
    fn record_child_shapes(ty: ValueType) -> Vec<ShapeId> {
        match ty.payload {
            Some(PayloadKind::Object(shape)) => vec![shape],
            Some(PayloadKind::Array(ArrayElementKind::Object(shape))) => vec![shape],
            _ => Vec::new(),
        }
    }

    /// Whether a record or any record directly nested in its fields has a checked
    /// discriminator or view contract.
    fn record_header_sensitive(&self, shape: ShapeId, active: &mut HashSet<ShapeId>) -> bool {
        if self
            .record_header_terms
            .get(&shape)
            .is_some_and(|terms| !terms.is_empty())
        {
            return true;
        }
        if !active.insert(shape) {
            return false;
        }
        let sensitive = self.record_shapes.get(&shape).is_some_and(|record| {
            record.fields.iter().any(|field| {
                Self::record_child_shapes(field.ty)
                    .into_iter()
                    .any(|child| self.record_header_sensitive(child, active))
            })
        });
        active.remove(&shape);
        sensitive
    }

    /// A full, collision-free encoding of a record's checked discriminator and
    /// nested record contracts. None means no local header or discriminator tag
    /// can distinguish this record's physical layout.
    pub fn record_header_contract(&self, shape: ShapeId) -> Option<String> {
        if !self.record_header_sensitive(shape, &mut HashSet::default()) {
            return None;
        }
        fn hex(out: &mut String, text: &str) {
            use std::fmt::Write as _;
            for byte in text.as_bytes() {
                let _ = write!(out, "{byte:02x}");
            }
        }
        fn build(
            facts: &ObjectFacts,
            shape: ShapeId,
            active: &mut HashSet<ShapeId>,
            out: &mut String,
        ) {
            if !active.insert(shape) {
                out.push_str("cycle;");
                return;
            }
            out.push_str("record.{");
            if let Some(terms) = facts.record_header_terms.get(&shape) {
                for term in terms {
                    out.push_str("t=");
                    hex(out, term);
                    out.push(';');
                }
            }
            if let Some(record) = facts.record_shapes.get(&shape) {
                for field in &record.fields {
                    out.push_str("f=");
                    hex(out, &field.name);
                    out.push(':');
                    for child in ObjectFacts::record_child_shapes(field.ty) {
                        if facts.record_header_sensitive(child, &mut HashSet::default()) {
                            build(facts, child, active, out);
                        }
                    }
                    out.push(';');
                }
            }
            out.push('}');
            active.remove(&shape);
        }
        let mut canonical = String::from("v2;");
        build(self, shape, &mut HashSet::default(), &mut canonical);
        let mut encoded = String::from("h2");
        hex(&mut encoded, &canonical);
        Some(encoded)
    }

    /// The selected field declaration of an admitted class layout. The physical
    /// layout builder resolves declaration aliases separately; inherited names
    /// must not be looked up only in the receiver's immediate own fields.
    pub fn class_field_declaration(&self, shape: ShapeId, name: &str) -> Option<SourceOffset> {
        std::iter::successors(Some(shape), |shape| self.class_extends.get(shape).copied()).find_map(
            |shape| {
                self.class_fields
                    .get(&shape)?
                    .iter()
                    .find_map(|(member, identity)| (member == name).then_some(*identity))
            },
        )
    }

    /// Does widening preserve the full set of declared data keys of every view?
    /// This separate fact never clears the ordinary width-widened marker.
    pub fn preserves_record_key_set(&self, shape: ShapeId) -> bool {
        self.complete_record_key_shapes.contains(&shape)
    }
    /// A read of a required ordinary data property through a proven exact physical record.
    /// Unlike a source-symbol lookup, this projection has no declared receiver
    /// type to resolve accessors, width views or optional-presence guarantees.
    pub fn complete_record_field(
        &self,
        receiver: ValueType,
        name: &str,
    ) -> Option<(ObjectFieldTarget, ValueType)> {
        let Some(PayloadKind::Object(shape)) = receiver.payload else {
            return None;
        };
        if !self.preserves_record_key_set(shape)
            || self.widened_shapes.contains(&shape)
            || self.deleted_shapes.contains(&shape)
            || records::OBJECT_PROTOTYPE_MEMBERS.contains(&name)
        {
            return None;
        }
        let field = self.record_shapes.get(&shape)?.field_named(name)?;
        if field.role != FieldRole::Declared || field.may_be_absent() || field.ty.undefined {
            return None;
        }
        Some((
            ObjectFieldTarget {
                shape,
                field: field.identity,
            },
            field.ty,
        ))
    }

    /// A read of a required ordinary primitive data property through a proven exact physical record.
    /// Unlike a source-symbol lookup, this projection has no declared receiver
    /// type to resolve accessors, width views or optional-presence guarantees.
    pub fn complete_data_member(
        &self,
        receiver: ValueType,
        name: &str,
    ) -> Option<(ObjectFieldTarget, ValueType)> {
        let (target, field_ty) = self.complete_record_field(receiver, name)?;
        self.complete_record_primitive_fields
            .contains(&(target.shape, target.field))
            .then_some((target, field_ty))
    }
}

#[derive(Clone, Copy)]
pub enum PrivateStaticTest {
    Constant(bool),
    EvaluateThenFalse,
}

/// A complete authored type query and the actual value declaration it names.
/// Exact authored query identity, with an optional name-independent type
/// projection. A required lexical move needs the latter; a declaration that
/// stays in its own home does not. Neither authorizes evaluation of the value.
#[derive(Clone, Debug)]
pub struct TypeQueryProjection {
    pub operand: crate::site::Site<crate::site::Ident>,
    pub binding: crate::site::Site<crate::site::Ident>,
    pub ty: Option<type_projection::PrintableType>,
}

/// Exact distinct source declarations of a checked type-space identifier
/// that shares a symbol with a value. This receipt never permits a move.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RetainedTypeValueHome {
    pub type_binding: crate::site::Site<crate::site::Ident>,
    pub value_binding: crate::site::Site<crate::site::Ident>,
}

site_facts! {
/// Resolutions of identifiers to host symbols, fields, modules and statics.
#[derive(Default, Clone)]
pub struct ReferenceFacts {
    pub host_references: HashMap<crate::site::Site<crate::site::Ident>, HostSymbol>,
    /// The field a `this.x` member expression reads, by the whole expression. The normalization
    /// passes that rewrite behaviour members add entries after the parse, as `Site::synthetic`.
    pub field_references: HashMap<crate::site::Site<crate::site::Expr>, crate::hir::FieldId>,
    pub module_references: HashMap<crate::site::Site<crate::site::Ident>, SourceOffset>,
    /// The declaration of the static field a `C.x` names, by the member name.
    pub static_references: HashMap<crate::site::Site<crate::site::MemberName>, SourceOffset>,
    /// The start of each `this` that is the object of a static member read or call, and the class
    /// the enclosing static member belongs to. Not a `Site`: the lowering lists them by offset,
    /// as the HIR carries them.
    pub static_this_receivers: HashMap<SourceOffset, crate::hir::ShapeId>,
    /// Each `this` of a static field initializer or static block, which is the declaring class
    /// whichever class the program reads the result through.
    pub static_initializer_this: std::collections::HashSet<SourceOffset>,
    /// The start of each `super` that is the object of a static member access, and the class whose
    /// static members it reaches (`super` starts at that class's base).
    pub static_super_receivers: HashMap<SourceOffset, crate::hir::ShapeId>,
    /// The class a static field read is reached through, by the start of the read: the named
    /// class, the enclosing class of `this`, or the home class of `super`.
    pub static_field_reads: HashMap<SourceOffset, crate::hir::ShapeId>,
    /// The class a static field write (`=`, a compound assignment, `++` or `--`) is reached
    /// through, by the start of the assignment or update.
    pub static_field_writes: HashMap<SourceOffset, crate::hir::ShapeId>,
    /// Checked result and operand evaluation of each private static brand test.
    pub private_static_in: HashMap<crate::site::Site<crate::site::Expr>, PrivateStaticTest>,
    /// The same for `C["x"]`, by the key literal, which `integer_key_accesses` rewrites to a
    /// member whose name has the literal's span.
    pub static_key_references: HashMap<crate::site::Site<crate::site::Expr>, SourceOffset>,
    pub undefined_references: HashSet<crate::site::Site<crate::site::Ident>>,
    /// Identifiers that name the lib globals `Infinity` and `NaN`, with their value.
    pub global_number_references: HashMap<crate::site::Site<crate::site::Expr>, f64>,
    /// Identifiers that name a project enum declaration itself, which has no value at run time.
    pub enum_references: HashSet<crate::site::Site<crate::site::Ident>>,
    /// Actual declaration identity of an authored type-only reference.
    pub type_home_identities: HashMap<crate::site::Site<crate::site::Ident>, SourceOffset>,
    /// A separate type-space identity, usable only at an unchanged root
    /// declaration pair. Never feeds the transportable type-only map.
    pub retained_type_value_homes: HashMap<crate::site::Site<crate::site::Ident>, RetainedTypeValueHome>,
    /// Exact checked source type of a value query, keyed by the complete query node.
    pub type_query_projections: HashMap<crate::site::Site<crate::site::TypeQuery>, TypeQueryProjection>,
    /// For each such identifier, the offset of the name of the enum declaration it names.
    pub enum_identities: HashMap<crate::site::Site<crate::site::Ident>, SourceOffset>,
    /// Positive evidence that this exact local enum reference runs after its final declaration.
    /// Moving a read requires this proof, not merely the absence of an early-read warning.
    pub initialized_local_enum_references: HashMap<crate::site::Site<crate::site::Ident>, SourceOffset>,
    /// Such identifiers indexed by a string that is not written as a literal, `E[name]`: which
    /// member that reads is not known here, and the index is not a value to read a name back by.
    pub enum_text_indexes: HashSet<crate::site::Site<crate::site::Ident>>,
    /// Such identifiers that may run before the last declaration of a merged enum of a function
    /// body (written before it, or in a hoisted function of that body): the member or the name
    /// the read asks for may not be on the enum object yet.
    pub early_enum_reads: HashSet<crate::site::Site<crate::site::Ident>>,
    /// Class tags whose layout or prototype supplies the checked key.
    pub error_presence: HashMap<crate::site::Site<crate::site::Expr>, Vec<i32>>,
    pub error_instanceof: HashSet<crate::site::Site<crate::site::Expr>>,
    /// Members read through an assertion to an Error type of a value that is not already one.
    pub unnarrowed_error_reads: HashSet<crate::site::Site<crate::site::MemberName>>,
    /// `x instanceof C` of an Error subclass, by the expression's offset: the tags of `C` and of
    /// the classes that extend it.
    pub error_subclass_instanceof: HashMap<crate::site::Site<crate::site::Expr>, builtins::ErrorSubclassTest>,
    /// `x instanceof C` where the class of `x` and `C` are classes of the project, by the expression's offset: whether a present `x` is an instance.
    pub class_instanceof: HashMap<crate::site::Site<crate::site::Expr>, bool>,
    pub property_presence: HashMap<crate::site::Site<crate::site::Expr>, ObjectFieldTarget>,
    pub record_deletes: HashMap<crate::site::Site<crate::site::Expr>, ObjectFieldTarget>,
    /// `delete o.a;` statements whose target is an optional data property, by the start of the
    /// `delete` expression. The target, when known, is the exact class field. Widened
    /// records must pass the separate finalized layout check in `checked_record_delete_at`.
    pub optional_deletes: HashMap<crate::site::Site<crate::site::Expr>, Option<ObjectFieldTarget>>,
    /// `xs[xs.length] = v;` statements on an array, by the assignment, with the
    /// site the `push` they become is registered under.
    pub array_appends: HashMap<crate::site::Site<crate::site::Expr>, crate::site::Site<crate::site::MemberName>>,
}
}

/// The actual authored type of a record whose numeric tag fields may need
/// materialization. Opaque unknown imposes no callable field annotation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RecordTagAnnotation {
    Projected(SourceSpan),
    Opaque(SourceSpan),
}

impl RecordTagAnnotation {
    pub fn source(self) -> SourceSpan {
        match self {
            Self::Projected(span) | Self::Opaque(span) => span,
        }
    }
}

site_facts! {
/// Local variable types, initialization and destructuring.
#[derive(Default, Clone)]
pub struct LocalFacts {
    /// By the binding's name. Passes that capture or initialize locals add entries after the
    /// parse, as `Site::synthetic`.
    pub local_types: HashMap<crate::site::Site<crate::site::Ident>, ValueType>,
    /// Exact checked registered record storage types by actual local binding.
    pub record_entries: HashMap<crate::site::Site<crate::site::Ident>, type_projection::RecordEntry>,
    pub printable_record_storage: HashMap<crate::site::Site<crate::site::Ident>, type_projection::PrintableType>,
    /// Written type extent of a record storage receipt carrying function tags.
    pub tagged_record_annotations: HashMap<crate::site::Site<crate::site::Ident>, RecordTagAnnotation>,
    /// Actual compiler-emitted local instance evaluation environment bindings.
    /// Each is joined from the text writer's emitted initializer extent.
    pub local_evaluation_environments: HashMap<crate::site::Site<crate::site::Ident>, SourceSpan>,
    /// Exact authored source domains of supported generator iteration bindings. The expanded
    /// consumer's literal initializer must not replace the checker's wider source domain.
    pub generator_iteration_sources: HashMap<crate::site::Site<crate::site::Ident>, type_projection::PrintableType>,
    /// The actual source local callable bindings whose storage was deferred
    /// pending a direct lift or checked held representation. If one remains
    /// untyped when storage is required, it is an unfulfilled representation
    /// obligation, not a missing arbitrary checker fact.
    pub deferred_callable_storage: HashSet<crate::site::Site<crate::site::Ident>>,
    /// The `const` variables of loops over the elements of an array itself. A walk of a string,
    /// `Set`, `Map`, typed array or list never lacks an element; one of an array's iterator
    /// (`values()`, `entries()`) can, is not recorded, and so needs an array without holes.
    pub array_walks: HashSet<crate::site::Site<crate::site::Ident>>,
    /// Iteration bindings whose uses can all take a missing element: each observes the value or
    /// stands after a test that rules the absence out. Whether the walk can have one is another question (`array_walks`).
    pub observed_iterations: HashMap<crate::site::Site<crate::site::Ident>, typeudon_hir::IterationObservation>,
    /// Bindings introduced to pass each iterated value to a consumer.
    pub iteration_forwarders: HashSet<crate::site::Site<crate::site::Ident>>,
    /// Generated immutable local initialized by an exact existing binding. Its synthetic
    /// offsets are not authored execution positions; the lift planner uses actual statement order.
    pub generated_initialized_copies: HashMap<crate::site::Site<crate::site::Ident>, crate::site::Site<crate::site::Ident>>,
    /// Exact checked binding types of source parameters retained by generated copies or methods.
    pub printable_parameters: HashMap<crate::site::Site<crate::site::Ident>, type_projection::PrintableType>,
    pub destructuring_shapes: HashMap<crate::site::Site<crate::site::ObjectPattern>, ShapeId>,
    /// The rest bindings of object patterns, by the binding's name: what the new record copies.
    pub object_rests: HashMap<crate::site::Site<crate::site::Ident>, ObjectRest>,
    pub destructuring_fields:
        HashMap<crate::site::Site<crate::site::Ident>, (ObjectFieldTarget, ValueType)>,
    /// Keys of `const { a } = this`: the field of the enclosing class each reads. A behaviour's
    /// own field or an object's is told apart where the read is lowered.
    pub this_destructuring_fields:
        HashMap<crate::site::Site<crate::site::Ident>, ObjectFieldTarget>,
    /// The array patterns `const [a, b] = tuple` that read a fixed tuple, by the pattern,
    /// with the type of the value they read.
    pub array_pattern_roots: HashMap<crate::site::Site<crate::site::ArrayPattern>, ValueType>,
    /// The type of each position of the array patterns that read a tuple that is a record.
    pub array_pattern_fields:
        HashMap<crate::site::Site<crate::site::ArrayPattern>, Vec<ValueType>>,
    /// The type of each expression whose value the lowering holds in a temporary, by the
    /// expression's start: the elements on the right of `[a, b] = [b, a]`, which are held until
    /// every target has been assigned, and the reason of `await Promise.reject(reason)`, which is
    /// held across the wait.
    pub expression_types: HashMap<crate::site::Site<crate::site::Expr>, ValueType>,
    /// The type of each condition that decides whether part of its expression runs: the left of
    /// `&&` and `||`, and the test of `?:`. The lowering holds one in a temporary when work of
    /// the branch has to run between it and the expression.
    pub condition_types: HashMap<crate::site::Site<crate::site::Expr>, ValueType>,
    /// The calls written as a whole statement whose type is `never` (`fail("x");`), by the call's
    /// start: nothing runs after them.
    pub never_calls: HashSet<crate::site::Site<crate::site::CallExpr>>,
    /// Locals with an erased never annotation, by binding start. The annotation
    /// does not establish runtime reachability.
    pub never_locals: HashSet<crate::site::Site<crate::site::Ident>>,
    pub catch_bindings: HashSet<crate::site::Site<crate::site::Ident>>,
    pub catch_references: HashMap<crate::site::Site<crate::site::Ident>, crate::hir::CatchId>,
}
}

impl LocalFacts {
    /// A local registered during checking may be stored under the active
    /// generic instance, while later Oxc passes look up by authored span.
    pub fn ident_site_of_oxc_decl(
        &self,
        span: oxc_span::Span,
    ) -> Option<crate::site::Site<crate::site::Ident>> {
        use crate::site::InstancePosition;
        let (instance, authored) = InstancePosition::decode_span(span.start, span.end)?;
        self.local_types
            .keys()
            .find(|site| {
                site.instance() == instance
                    && site.start() == authored.start
                    && site.end() == authored.end
            })
            .copied()
    }
}

site_facts! {
/// Object-literal methods and accessors, and getter declarations.
#[derive(Default, Clone)]
pub struct AccessorFacts {
    /// Keyed by the declaration's name offset, which doubles as the `FieldId`/`ShapeId` of the declaration, so it is an identity and not a `Site`.
    pub literal_methods: HashMap<SourceOffset, ShapeId>,
    /// Keyed by the declaration's name offset, which doubles as the `FieldId`/`ShapeId` of the declaration, so it is an identity and not a `Site`.
    pub literal_accessors: HashSet<SourceOffset>,
    pub dead_accessor_deletes: HashSet<crate::site::Site<crate::site::ExprStmt>>,
    pub accessor_references:
        HashMap<crate::site::Site<crate::site::MemberName>, literal_methods::Accessor>,
    /// Keyed by the declaration's name offset, which doubles as the `FieldId`/`ShapeId` of the declaration, so it is an identity and not a `Site`.
    pub getter_declarations: HashSet<SourceOffset>,
    /// Keyed by the declaration's name offset, which doubles as the `FieldId`/`ShapeId` of the declaration, so it is an identity and not a `Site`.
    pub setter_declarations: HashSet<SourceOffset>,
}
}

site_facts! {
/// Array and typed-array types, constructors and length reads.
#[derive(Default, Clone)]
pub struct ArrayFacts {
    pub array_types: HashMap<crate::site::Site<crate::site::Expr>, ArrayElementKind>,
    /// The reads of a capture that the closure conversion holds in a one-slot array until the
    /// declaration completes. An earlier use is refused, so the slot is filled at every one.
    pub late_capture_reads: HashSet<crate::site::Site<crate::site::Expr>>,
    /// Reads of a box holding a function beside a primitive that take the function object out.
    pub opaque_functions: HashMap<crate::site::Site<crate::site::Expr>, crate::hir::ViewId>,
    /// Reads of a variable declared `unknown` at a place TypeScript narrowed it to one scalar.
    pub opaque_narrowed: HashMap<crate::site::Site<crate::site::Expr>, ScalarKind>,
    pub array_constructors: HashMap<crate::site::Site<crate::site::Expr>, ArrayElementKind>,
    /// `Array(...)` called as a function without a type argument: it resolves to the `any[]`
    /// signature, so no element kind is known for the array it makes.
    pub untyped_array_calls: HashSet<crate::site::Site<crate::site::Expr>>,
    pub native_array_copies: HashMap<crate::site::Site<crate::site::CallExpr>, crate::hir::NativeArrayKind>,
    pub native_array_factories: HashMap<crate::site::Site<crate::site::CallExpr>, crate::hir::NativeArrayKind>,
    pub typed_array_constructors: HashMap<crate::site::Site<crate::site::NewExpr>, crate::hir::TypedArrayKind>,
    /// `new Uint16Array([a, b])` and `Uint16Array.of(a, b)`, keyed by the span of the expression: a call on the result starts at the same offset.
    pub typed_array_literals: HashMap<crate::site::Site<crate::site::Expr>, crate::hir::TypedArrayKind>,
    pub array_lengths: HashSet<crate::site::Site<crate::site::MemberName>>,
    /// `byteLength` of a typed array, keyed by the member name: the bytes of one element. Also in `array_lengths`.
    pub typed_array_byte_lengths: HashMap<crate::site::Site<crate::site::MemberName>, f64>,
    /// `new UdonList<E>()`, a call of `get`/`set`/`push` on a list (keyed by the call), and a read
    /// of its `length` (keyed by the member name).
    pub list_constructors: HashMap<crate::site::Site<crate::site::NewExpr>, crate::hir::NativeArrayKind>,
    /// Keyed by the whole span, not the start: a call or access that begins another one (`a[0][1]`,
    /// `UdonList.withLength(2, 0).get(0)`) starts at the same offset as the inner one.
    /// `UdonList.withLength<E>(n, default(E))`, keyed by the call.
    pub list_with_lengths: HashMap<crate::site::Site<crate::site::CallExpr>, crate::hir::NativeArrayKind>,
    /// `UdonList.of<E>(a, b, ...)` without a spread, by the call.
    pub list_ofs: HashMap<crate::site::Site<crate::site::CallExpr>, crate::hir::NativeArrayKind>,
    /// `UdonList.from(array, default?)` and `UdonList.fromNative(native, default?)`: the element
    /// kind, whether the source is a native array already, and whether a default was named.
    pub list_froms: HashMap<crate::site::Site<crate::site::CallExpr>, (crate::hir::NativeArrayKind, bool, bool)>,
    /// A checked element access `list[i]` and its native List carrier,
    /// keyed by the complete access span. All place consumers share this
    /// identity rather than maintaining a second kind-specific inventory.
    pub list_indexes: HashMap<crate::site::Site<crate::site::Expr>, crate::hir::NativeArrayKind>,
    /// Checked List writes for the ordered operand plan, keyed by the whole
    /// operation. Int32 updates require a representable step at this site.
    pub list_value_writes: HashSet<crate::site::Site<crate::site::Expr>>,
    pub list_stores: HashSet<crate::site::Site<crate::site::Expr>>,
    pub list_calls: HashMap<crate::site::Site<crate::site::CallExpr>, crate::hir::ListOp>,
    /// The `toArray()` calls among them: the native copy of `list_calls` converted to an array.
    pub list_to_arrays: HashMap<crate::site::Site<crate::site::CallExpr>, crate::hir::NativeArrayKind>,
    pub list_lengths: HashSet<crate::site::Site<crate::site::MemberName>>,
    /// Members other than `length` read from an Inspector-filled array of Unity objects or strings.
    pub external_array_members: HashSet<crate::site::Site<crate::site::MemberName>>,
}
}

site_facts! {
/// Declarations and calls the normalizer removes: nameof calls, identity decorators, enums, unreached declarations and optional receivers.
#[derive(Default, Clone)]
pub struct ErasedFacts {
    pub unreached_declarations: HashSet<crate::site::Site<crate::site::Ident>>,
    pub nameof_calls: HashMap<crate::site::Site<crate::site::CallExpr>, String>,
    pub identity_decorators: HashSet<crate::site::Site<crate::site::Decorator>>,
    pub identity_decorator_functions: HashSet<crate::site::Site<crate::site::Ident>>,
    /// Exact source-owned type-only declaration identities (including interface fragments).
    pub type_home_declarations: HashMap<crate::site::Site<crate::site::Ident>, SourceOffset>,
    /// The name of each enum declaration of the source, with the name of the first declaration
    /// of that enum: declarations of one name in one scope merge into one enum.
    pub enum_declarations: HashMap<crate::site::Site<crate::site::Ident>, SourceOffset>,
    pub enum_values: HashMap<crate::site::Site<crate::site::MemberName>, f64>,
    /// The member of a string enum read as `E.Member`, by the offset of the member's name: its text.
    pub enum_strings: HashMap<crate::site::Site<crate::site::MemberName>, String>,
    /// Kept on spans: the keys are the links of an optional chain, which are `ChainElement`s and
    /// not `Expression`s of the Oxc parse, and the lowering reads them through the origin span of
    /// nodes the normalization synthesized, so no site kind names them.
    pub optional_receivers: HashMap<SourceSpan, ValueType>,
    /// Strict equality of an authored optional member chain with a checked,
    /// effect-free present literal, including the result on its absent path.
    pub optional_guard_comparisons: HashMap<crate::site::Site<crate::site::Expr>, optional_guards::Comparison>,
    /// The type of each expression on the way from a spilling node up to its statement, and of
    /// each operand beside them: the operands that the normalization reads into a constant.
    /// Kept on spans for the same reason as `optional_receivers`: the operands include the links
    /// of optional chains, and the readers hold the origin span of synthesized nodes.
    pub spilled_operands: HashMap<SourceSpan, ValueType>,
    /// The checked evaluation effect of each operand a normalization consumer may read more than
    /// once. A repeatable operand may be read again; a single-evaluation operand is bound once at
    /// its source point by the shared ordered-evaluation spill.
    pub operand_effects: HashMap<SourceSpan, OperandEffect>,
    /// A generated sequence can select a position of the original operand.
    /// The operand itself still needs its own type when spilled.
    pub projected_sequence_types: HashMap<crate::site::Site<crate::site::Expr>, ValueType>,
    /// Sequences whose ordered operand types were recorded. An authored
    /// source-selected value names its exact identity-preserving origin;
    /// generated or disputed sites do not mint that edge.
    pub ordered_sequences: HashMap<crate::site::Site<crate::site::Expr>, Option<SourceSpan>>,
    /// Each extra source-owned sequence wrapper and the exact expression it wraps.
    /// A conflicting edge cannot authorize a value move.
    pub ordered_sequence_wrappers: HashMap<crate::site::Site<crate::site::Expr>, Option<SourceSpan>>,
    /// Each `this` that `behaviour_owner` wrote to stand for the behaviour a helper was built by.
    /// Kept on offsets: the text rewrite `behaviour_owner` hands `check` bare start offsets, with
    /// no end to make a site of.
    pub behaviour_owners: HashSet<SourceOffset>,
    /// The behaviour classes those stand for.
    pub behaviour_owner_shapes: HashSet<ShapeId>,
    /// The field of that behaviour each member of a helper stands for, by the start of the
    /// property name. Why not by the start of the member, where field facts are kept: every
    /// member of a chain shares it, so the enclosing member of `this.owner.peer.count` would take
    /// the field `peer` names.
    /// Kept on offsets: keyed by the property name that follows a `behaviour_owners` receiver, written by the normalization after the verified parse.
    pub behaviour_owner_fields: HashMap<SourceOffset, crate::hir::FieldId>,
    /// An authenticated field construction whose erased owner call needs the shared lowered bootstrap proof.
    pub early_owner_fields: HashMap<crate::hir::FieldId, EarlyOwnerField>,
    /// What each name of the source refers to, by the start of the name, recorded only for a
    /// source with a held behaviour (see `behaviour_owner::before_events`). A name with no entry
    /// has no binding the checker could give.
    /// Kept on offsets: the keys are names of any identifier, reference or declaration, and a
    /// site kind that covers all of them has no reader but this table.
    pub bindings: HashMap<SourceOffset, Vec<Bound>>,
    /// The property each generated accessor of a behaviour's forwarding class serves, by the start
    /// of the accessor's name: a mention of the property can run it.
    /// Kept on offsets: the accessors are written after the check, with no node to make a site of.
    pub accessor_properties: HashMap<SourceOffset, String>,
}
}

/// The checked root's owning behaviour, actual constructed helper shape and,
/// for a closed factory entrance, the selected instance method declaration.
#[derive(Clone, Copy, Debug)]
pub struct EarlyOwnerField {
    pub owner: ShapeId,
    pub helper: ShapeId,
    pub factory: Option<crate::hir::FunctionId>,
}

/// What a name refers to, as far as the call analysis of a held behaviour is concerned.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Bound {
    /// A method, accessor or function of the source, by the start of its name.
    Code(SourceOffset),
    /// Something that is not code to run and has no code of the source to reach: a field, a
    /// variable, a parameter, a class, or a declaration of the library.
    Data,
    /// A declaration whose code the name does not fix: a member of an interface, an alias.
    Dynamic,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FunctionOperation {
    Call,
    Apply,
    Bind,
}

#[derive(Clone, Copy, Debug)]
pub struct InvocationStep {
    /// Only the first operation supplies the dynamic receiver.
    pub forward_receiver: bool,
    pub operation: FunctionOperation,
    /// A checked final apply operand read by position after all receivers.
    pub tuple_width: Option<usize>,
    /// Flat argument slot before which this receiver must run. Several
    /// prefix-free binds may share a slot with a later operation. The final
    /// slot may follow all supplied arguments.
    pub receiver_before: Option<usize>,
}

site_facts! {
/// Call signatures and uses of function values in the checked program.
#[derive(Clone, Debug, Default)]
pub struct FunctionTagFacts {
    /// Bodyless declarations whose checked implementation supplies the result storage.
    pub result_overloads: HashMap<SourceOffset, SourceOffset>,
    /// Direct calls of a returned or passed object through a wider signature.
    pub result_forwards: HashSet<SourceSpan>,
    /// Reads of a module target's dynamic receiver, by lexical owner.
    pub receiver_reads: HashMap<SourceOffset, SourceOffset>,
    /// Nested functions held as values, initialized at the declaration.
    pub local_values: HashMap<InstanceSpan, ValueType>,
    /// The assigned bindings a `then` or `catch` handler captures, by declaration: each needs one
    /// location, which the handler reads when it runs.
    pub handler_cells: HashMap<SourceOffset, ValueType>,
    /// The assigned locals that a `then` or `catch` handler may take by value when it is made,
    /// by the handler's span: their cell, or a `for` header's copy of one iteration.
    pub handler_snapshots: HashMap<SourceSpan, Vec<String>>,
    /// A checked test for the presence of a function (true) or its absence
    /// (false), by the span of the comparison.
    pub function_tests: HashMap<SourceSpan, bool>,
    pub signatures: Vec<TagSignature>,
    /// Tag signatures whose dispatch the compiler's JSON writer calls without a source reference.
    pub json_dispatches: HashSet<SourceOffset>,
    /// The function expressions of a tagged signature, by span: the signature and the tag.
    pub functions: HashMap<SourceSpan, (usize, u32)>,
    /// The parameters of a function expression of `functions` that its own annotations give
    /// other types than the signature's, by span. Why only these: the module function the pass
    /// makes of the expression has to take what its body was checked against, which a call
    /// through the signature converts its arguments to as for any call.
    pub own_parameters: HashMap<SourceSpan, Vec<ParameterSignature>>,
    /// Exact incoming authored parameter domains for a moved tagged function,
    /// including the absence consumed by a written default prologue.
    pub exact_own_parameters: HashMap<InstanceSpan, Vec<Option<type_projection::PrintableType>>>,
    /// Checked tag components, including the authored binding
    /// annotations that change together with their stored values.
    pub tagged_bindings: HashMap<InstancePosition, TaggedBindingProjection>,
    /// Actual selected callable at each generated bind allocation.
    pub bound_targets: HashSet<InstancePosition>,
    /// Actual invocation operands connected to a selected factory input,
    /// including components for which no storage receipt could be issued.
    pub observed_result_bindings: HashSet<InstancePosition>,
    /// Actual same-allocation local record alias edges, retained by a
    /// selected callable field component.
    pub tagged_record_aliases: HashMap<InstancePosition, TaggedRecordAlias>,
    /// Authored queries of these bindings and records, by operand. Each query
    /// and the declarations it types change representation together.
    pub storage_queries: HashMap<InstanceSpan, TaggedStorageQuery>,
    /// Ordered assignments keyed by their retained target.
    pub record_stores: HashMap<InstanceSpan, TaggedRecordStore>,
    /// Source-callable inputs share the tag graph but never authorize numeric storage.
    pub callable_locals: HashMap<InstancePosition, TaggedBindingProjection>,
    /// Actual argument of a callable formal whose incoming domain is open.
    pub callable_arguments: HashMap<(InstanceSpan, usize), InstanceSpan>,
    /// Exact caller read retained at a closed record parameter slot.
    pub tagged_record_arguments: HashMap<(InstanceSpan, usize), TaggedRecordAlias>,
    /// Actual closed returned record transport, not a declared record result.
    pub tagged_record_returns: HashMap<InstanceSpan, TaggedRecordReturn>,
    pub record_return_sources: HashSet<InstancePosition>,
    /// Source lineage only. A call here need not be pure, nor its method closed to external callers.
    pub fresh_record_calls: HashMap<InstanceSpan, FreshRecordCall>,
    /// Complete checked fresh record result of a public Behaviour method, by
    /// the authored start of its name.
    pub public_record_returns: HashMap<u32, PublicRecordReturn>,
    /// Direct selected own-member demand on the same closed tag component.
    pub direct_record_members: HashMap<InstanceSpan, (usize, TaggedRecordMember)>,
    /// Unannotated allocations with a complete selected-member observation census.
    pub complete_record_roots: HashSet<InstancePosition>,

    /// Stable local allocations with declared optional callable data slots.
    pub optional_record_tags: HashMap<InstancePosition, OptionalRecordTags>,
    /// The reads of a module function as a value of a tagged signature, by span: the signature
    /// and the tag.
    pub named: HashMap<SourceSpan, (usize, u32)>,
    /// The calls through a value of a tagged signature, by span.
    pub calls: HashMap<SourceSpan, usize>,
    /// Actual record member calls whose reachable declaration cannot be
    /// consumed as a stored callable. An ordinary method route may still exist.
    pub record_calls_without_stored_value: HashSet<SourceSpan>,
    /// Innermost operation first. A final bind is consumed by an ordinary invocation.
    pub operations: HashMap<SourceSpan, Vec<InvocationStep>>,
    /// Diagnostic owner at the receiver and its checked argument site.
    pub receiver_sequences: HashMap<crate::site::Site<crate::site::Expr>, String>,
    /// Calls whose ignored receivers run after the final supplied argument.
    pub trailing_receivers: HashMap<SourceSpan, SourceSpan>,
    /// The signatures of values held as objects of a view.
    pub closures: Vec<ClosureSignature>,
    /// The function expressions of those signatures, by span.
    pub closure_functions: HashMap<InstanceSpan, ClosureFunction>,
    /// A runtime parameter standing for a lexical receiver, by actual checked read.
    pub receiver_captures: HashMap<InstanceSpan, type_projection::ReceiverCapture>,
    /// Flow-authenticated exact printable type of an immutable closure snapshot at its creation.
    pub closure_capture_projections: HashMap<InstanceSpan, Vec<type_projection::NarrowedCapture>>,
    /// Immutable parameters captured by a returned closure, keyed by the actual allocation.
    pub returned_parameters: HashMap<InstanceSpan, Vec<type_projection::ReturnedParameter>>,
    /// Exact declaration/initializer/read type of an actual immutable snapshot.
    pub initialized_capture_projections: HashMap<InstanceSpan, Vec<type_projection::InitializedCapture>>,
    /// Authored mutable or immutable local callable storage with a closed checked closure use component.
    pub closure_storage_components: Vec<type_projection::ClosureStorageComponent>,
    /// Closed local callable array storage in actual generated-class representation.
    pub closure_array_storage: Vec<type_projection::ClosureArrayStorage>,
    /// Actual callable reads holding the running Behaviour require a complete
    /// generated storage projection before their closure is materialized.
    pub required_callable_capture_reads: HashSet<InstanceSpan>,
    /// The calls through a value of such a signature, by span: the signature, and whether the
    /// callee may be absent.
    pub closure_calls: HashMap<InstanceSpan, usize>,
    /// A held function value named as a call argument, by the argument: the index of its
    /// signature in `signatures`, or in `closures` when the flag is set.
    pub callback_values: HashMap<SourceSpan, (usize, bool)>,
    /// The arrows an array method is given in place of a held function value, each at the span
    /// of the value it calls.
    pub held_callbacks: HashSet<SourceSpan>,
    /// The type of the value an optional call `f?.(x)` goes through, by the span of the call: the
    /// `?.` of the call moves to a member the pass writes, which is an optional receiver as the
    /// `?.` of a member read is.
    pub closure_optional_receivers: HashMap<InstanceSpan, ValueType>,
    /// The reads of a module function as a value of such a signature, by span: the signature, the
    /// start of the function's name and how many parameters it takes. The pass makes one object
    /// for each function and signature, which every read names.
    pub closure_named: HashMap<InstanceSpan, ClosureNamed>,
    /// The reads of a method whose receiver may be of classes with different methods, by span:
    /// the classes to test the receiver for, in order, each with the value it gives. The entry of
    /// `closure_named` at the span is the value when none of the tests holds.
    pub closure_dispatch: HashMap<InstanceSpan, Vec<ClosureDispatch>>,
    /// The signatures of `closures` that a value of one is also held as: the narrow and the wide
    /// signature, by index.
    pub closure_supers: Vec<(usize, usize)>,
    /// The local functions that may become functions of the module, by the span of the function.
    pub local_functions: HashMap<InstanceSpan, LocalFunction>,
    /// Complete direct ordinary local record-held invocation entrances,
    /// by actual authored body and exact call/callee occurrences. No entry
    /// means unknown; an empty vector proves no execution of that body.
    pub record_callable_entrances: HashMap<InstanceSpan, Vec<(InstanceSpan, InstanceSpan)>>,
    /// Ordinary late mutable cells whose held record owners precede the
    /// authored initializer. These provisional placements need an all-access
    /// execution proof before normalization may allocate the cell earlier.
    pub late_held_cells: HashMap<InstancePosition, Vec<InstancePosition>>,
    /// Flow-authenticated narrowed printable types, not unconditional capture annotations.
    pub narrowed_capture_projections: HashMap<InstanceSpan, Vec<type_projection::NarrowedCapture>>,
    /// Local functions reading implicit arguments, by the ordinary source owner's span.
    /// They are not lift candidates until that owner's actual supplied snapshot is registered.
    pub argument_local_functions: HashMap<InstanceSpan, Vec<ArgumentLocalFunction>>,
    /// Function-valued local representation was deferred and a genuine direct lift is required.
    pub required_local_lifts: HashSet<InstanceSpan>,
    /// The constants a literal initializes whose reads can be written as the literal, by the
    /// start of the name.
    pub literal_constants: HashSet<SourceOffset>,
    /// The fields that store a function value, by the start of the name.
    pub stored_function_fields: HashSet<SourceOffset>,
}

}

impl FunctionTagFacts {
    /// The variables that live in a cell, which a function and the code around it share: by the
    /// declared name.
    pub fn cell_declarations(&self) -> impl Iterator<Item = SourceOffset> + '_ {
        self.closure_functions
            .values()
            .flat_map(|function| &function.captures)
            .chain(
                self.local_functions
                    .values()
                    .flat_map(|function| &function.captures),
            )
            .filter(|capture| capture.cell)
            .map(|capture| SourceOffset(capture.declaration.offset))
            .chain(self.handler_cells.keys().copied())
    }
}

/// A function declared inside another function, with what it reads of the functions around it.
#[derive(Clone, Debug)]
pub struct LocalFunction {
    pub signature: MethodSignature,
    /// Actual authored return domain, independently checked from the lowered signature.
    pub written_return: Option<type_projection::WrittenReturn>,
    /// Module evaluation has checked the source declaration's initialization before registration.
    pub module_initialized: bool,
    /// A late direct cell is made at its authored declaration, not at this
    /// function's creation. This candidate must be consumed by a real lift.
    pub requires_lift: bool,
    /// The variables of enclosing functions the body reads, in the order of the first read.
    pub captures: Vec<ClosureCapture>,
}

/// A checked local signature and ordinary captures, awaiting the actual bindings for the
/// implicit arguments occurrences. Never a LocalFunction authorization on its own.
#[derive(Clone, Debug)]
pub struct ArgumentLocalFunction {
    pub span: InstanceSpan,
    pub local: LocalFunction,
    /// Exact authored implicit identifier occurrences, all with the map key's lexical owner.
    pub arguments: Vec<InstanceSpan>,
}

impl FunctionTagFacts {
    /// The signatures of `closures` that a value of `signature` is also held as.
    pub fn supers_of(&self, signature: usize) -> Vec<usize> {
        self.closure_supers
            .iter()
            .filter(|(narrow, _)| *narrow == signature)
            .map(|(_, wide)| *wide)
            .collect()
    }
}

/// A module function, or a method that reads no `this`, read as a value of a closure signature.
#[derive(Clone, Copy, Debug)]
pub struct ClosureNamed {
    /// The authored receiver needs evaluation at the read, even when the
    /// selected function consumes no receiver.
    pub computed_receiver: bool,
    pub signature: usize,
    /// The start of the name of the function or method.
    pub function: InstancePosition,
    pub parameters: usize,
    /// The class that declares the method, for a method.
    pub method: Option<crate::hir::ShapeId>,
    /// The method is static: it is called on its class.
    pub is_static: bool,
}

impl ClosureCapture {
    pub fn copy_into(&mut self, instance: u32, body: (u32, u32)) {
        if let Some(owner) = self.declaration.copied(instance, body) {
            self.declaration = owner;
        }
        for read in &mut self.reads {
            if let Some(copy) = read.copied(instance, body) {
                *read = copy;
            }
        }
    }
}

impl InstanceSpan {
    /// The narrowing tables and Oxc still address reads by packed spans.
    pub fn oxc_source_span(self) -> SourceSpan {
        SourceSpan {
            start: self.start.oxc_offset(),
            end: InstancePosition {
                offset: self.end,
                ..self.start
            }
            .oxc_offset(),
        }
    }
}

/// One test of the receiver of a method read: `receiver instanceof class` gives `named`.
#[derive(Clone, Debug)]
pub struct ClosureDispatch {
    /// The start of the name of the class.
    pub class: InstancePosition,
    /// The shapes of the class and of the classes below it.
    pub shapes: Vec<crate::hir::ShapeId>,
    pub named: ClosureNamed,
}

/// The signature of a closure: what a call passes and returns, and the view its values are held as.
#[derive(Clone, Debug)]
pub struct ClosureSignature {
    /// Source domains shared by every checked view and forwarded target of this entry.
    pub exact_parameters: Vec<Option<type_projection::PrintableType>>,
    pub signature: MethodSignature,
    pub view: crate::hir::ViewId,
    pub member: crate::hir::ViewMemberId,
}

/// The actual lexical class and the value the generated closure stores for it.
/// A native current owner carries the authenticated lexical receiver site,
/// not a fabricated ordinary object with the same class declaration.
#[derive(Clone, Copy, Debug)]
pub struct ClosureOwner {
    pub shape: crate::hir::ShapeId,
    pub carrier: ValueType,
    pub source: Option<crate::site::Site<crate::site::Expr>>,
}

impl ClosureOwner {
    pub fn native(&self) -> Option<crate::hir::ExternalType> {
        if self.source.is_some()
            && let Some(crate::hir::PayloadKind::Native(crate::hir::NativeKind::External(owner))) =
                self.carrier.payload
        {
            return Some(owner);
        }
        None
    }
}

/// A function expression that is a value of a closure signature and the variables of enclosing
/// functions it reads, in the order it first reads them.
#[derive(Clone, Debug)]
pub struct ClosureFunction {
    pub signature: usize,
    pub captures: Vec<ClosureCapture>,
    /// The class whose `this` the function reads, which holds the function as a method of its own.
    pub owner: Option<ClosureOwner>,
    /// Checked ordinary root lexical instance type, tied to the actual
    /// owner carrier before the synthetic capture declaration is made.
    pub owner_printable: Option<type_projection::PrintableType>,
    /// Set for a Promise executor's resolving function read as a value: the object has no source
    /// function, and calls its one capture. `true` for the rejecting one.
    pub resolver: Option<bool>,
}

/// A captured variable: the start of its declaration's name and the type it is held as.
#[derive(Clone, Debug)]
pub struct ClosureCapture {
    pub declaration: InstancePosition,
    /// A write can be observed through this capture. All captures of
    /// the same binding must then hold the same cell.
    pub cell: bool,
    /// The binding is unavailable at creation. A closure stored in its own initializer
    /// needs a private slot. A later scalar delays materialization until it is available.
    pub deferred: bool,
    pub ty: ValueType,
    /// Exact checked source type for an ordinary capture or the value stored
    /// in a mutable cell. Consumed before the binding becomes the cell itself.
    pub printable: Option<type_projection::PrintableType>,
    /// The reads of the variable in the function: a lifted function's call passes the variable
    /// as a new read that has the narrowing facts of one of them.
    /// A full declared primitive domain, with narrower actual reads proved
    /// by guards in this body. These reads do not narrow the caller's operand.
    pub body_guarded: bool,
    pub reads: Vec<InstanceSpan>,
}

impl ClosureCapture {
    /// An immutable present callable capture whose exact authored reads can
    /// be authenticated by the closed generated-class storage component.
    pub fn generated_callable_capture(&self) -> Option<crate::hir::ViewId> {
        if self.cell
            || self.deferred
            || self.ty.nullable()
            || self.declaration.instance != 0
            || self.reads.is_empty()
            || self.reads.iter().any(|read| read.start.instance != 0)
        {
            return None;
        }
        match self.ty.payload {
            Some(crate::hir::PayloadKind::View(view)) => Some(view),
            _ => None,
        }
    }

    /// Readers sharing one physical entry must agree on its source projection.
    /// A body's own guard is never promoted into transported read facts.
    pub fn intersect_entry_projection(&mut self, other: &Self) {
        if self.printable != other.printable {
            self.printable = None;
        }
        self.body_guarded |= other.body_guarded;
    }

    /// The source facts of the transported dependency, not facts established in
    /// the receiving body. The full declared entry needs no borrowed narrowing.
    pub fn entry_reads(&self) -> &[InstanceSpan] {
        if self.body_guarded { &[] } else { &self.reads }
    }

    /// Mutable and deferred captures transport their storage identity, not the
    /// value an authored read of that storage observes.
    pub fn entry_observation(&self) -> crate::hir::ReadObservation {
        if self.cell || self.deferred {
            crate::hir::ReadObservation::DependencyOnly
        } else {
            crate::hir::ReadObservation::Value
        }
    }

    /// Whether a function made at `made_at` is followed to the value this capture had there:
    /// the variable is declared before it and no write can be seen through the capture, and a
    /// read in the function rests on a narrowing (`captured_narrowed_reads`, `narrowed`).
    pub fn followed(&self, made_at: InstancePosition, narrowed: &HashSet<InstanceSpan>) -> bool {
        !self.cell
            && !self.deferred
            && !self.body_guarded
            && self.declaration < made_at
            && self.reads.iter().any(|read| narrowed.contains(read))
    }
}

/// A tagged signature: what a call through it passes and returns, and the function of each tag.
#[derive(Clone, Debug)]
pub struct TagSignature {
    /// Checked receiver storage, independent of the ordinary argument list.
    pub receiver: Option<ParameterSignature>,
    /// Whether each forwarded parameter can be printed from its carrier alone.
    /// No effect on signature equality or the choice of a dispatch target.
    pub projectable_parameters: Vec<bool>,
    /// The exact checked call domain, valid for every actual target and call.
    /// Unlike a carrier, this may retain literal, union and authored omission.
    pub exact_parameters: Vec<Option<type_projection::PrintableType>>,
    /// Every call takes its callee type from a function replaced by this tag.
    pub projectable_tag: bool,
    /// Checked formal declarations called without a closed incoming tag component.
    pub callable_formals: HashSet<InstancePosition>,
    /// Connected callee components whose actual tag binding receipts must be consumed.
    pub required_tag_bindings: HashSet<InstancePosition>,
    pub signature: MethodSignature,
    /// The offset the dispatch of the signature is named by: the start of a written function
    /// type, or the end of the parameters of a function expression. No name the author wrote
    /// starts at either.
    pub name: SourceOffset,
    /// In tag order, from tag 1.
    pub targets: Vec<TagTarget>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TaggedValue {
    /// The exact binding read, absent for a registered tag replacement.
    Leaf(Option<InstancePosition>),
    /// A selected own record field whose actual registered producer is retained.
    RecordMember(TaggedRecordMember),
    /// Every possible result of the checked selection, in actual arm order.
    Selection([InstanceSpan; 2]),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TaggedRecordMember {
    /// The original annotated holder of this component.
    pub holder: InstancePosition,
    /// The actual replacement allocation, if a lexical store detached this receiver.
    pub replacement: Option<InstanceSpan>,
    /// The actual local receiver of this selected member read.
    pub receiver: InstancePosition,
    pub producer: InstanceSpan,
    pub binding: Option<InstancePosition>,
    /// An actual captured producer in this checked closed result function.
    /// The retained lexical parameter and every call must authenticate it.
    pub producer_capture: Option<InstanceSpan>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TaggedRecordStore {
    pub signature: usize,
    pub field: String,
    pub before: TaggedRecordMember,
    pub after: TaggedRecordMember,
}

#[derive(Clone, Debug, Default)]
pub struct OptionalRecordTags {
    pub fields: HashMap<String, OptionalTagSlot>,
    pub tests: HashSet<InstanceSpan>,
}

#[derive(Clone, Copy, Debug)]
pub struct OptionalTagSlot {
    pub signature: usize,
    /// An omitted property has a callable domain but no tag producer.
    pub producer: Option<InstanceSpan>,
}

/// A checked initializer or argument read of one actual record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TaggedRecordAlias {
    pub holder: InstancePosition,
    pub source: InstancePosition,
    pub initializer: InstanceSpan,
    pub returned: Option<InstanceSpan>,
}

/// One authored `typeof` of a tagged binding or of a name of a tagged record.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TaggedStorageQuery {
    pub binding: InstancePosition,
    /// Whether the query prints the changed type itself. A `const` without a
    /// written type does not: its tag literal is the type `1`, not `number`.
    pub prints_storage: bool,
    /// Every declaration the query types, with its written annotation.
    pub typed: Vec<(InstancePosition, InstanceSpan)>,
}

impl TaggedStorageQuery {
    /// The same query in the copy that `instance` makes of `body`.
    fn copied(&self, instance: u32, body: (u32, u32)) -> Self {
        let binding = |key: InstancePosition| key.copied(instance, body).unwrap_or(key);
        let typed = self.typed.iter().map(|&(name, annotation)| {
            let written = annotation.copied(instance, body).unwrap_or(annotation);
            (binding(name), written)
        });
        Self {
            binding: binding(self.binding),
            prints_storage: self.prints_storage,
            typed: typed.collect(),
        }
    }
}

impl FunctionTagFacts {
    fn import_queries(&mut self, from: &Self, instance: u32, body: (u32, u32)) {
        for (operand, query) in &from.storage_queries {
            if let Some(operand) = operand.copied(instance, body) {
                self.storage_queries
                    .insert(operand, query.copied(instance, body));
            }
        }
    }

    /// Whether this written type follows a queried declaration, so that it
    /// changes with it and stays as written.
    pub fn typed_by_query(&self, annotation: SourceSpan) -> bool {
        self.storage_queries.values().any(|query| {
            query.prints_storage
                && query
                    .typed
                    .iter()
                    .any(|(_, written)| written.oxc_source_span() == annotation)
        })
    }
}

/// Every actual return and call of one checked local record result.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TaggedRecordReturn {
    pub holder: InstancePosition,
    pub source: InstancePosition,
    /// Actual allocation expression, when there is no source binding.
    pub source_allocation: Option<InstanceSpan>,
    pub annotation: Option<InstanceSpan>,
    pub reads: Vec<InstanceSpan>,
    pub calls: Vec<InstanceSpan>,
    /// Exact returned-call expression and its checked result owner.
    pub forwarded: HashMap<InstanceSpan, InstanceSpan>,
}

impl TaggedValue {
    pub fn dependency(self) -> Option<InstancePosition> {
        match self {
            Self::Leaf(binding) => binding,
            Self::RecordMember(member) => member.binding,
            Self::Selection(_) => None,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct TaggedValueNode {
    pub span: InstanceSpan,
    pub value: TaggedValue,
}

#[derive(Clone, Debug)]
pub struct TaggedInput {
    /// The expression stored at this initializer, store or argument.
    pub span: InstanceSpan,
    /// The complete checked result graph (including the root), not just
    /// the leaf expressions found somewhere in its subtree.
    pub values: Vec<TaggedValueNode>,
    pub origin: TaggedInputOrigin,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TaggedInputOrigin {
    Value,
    Argument(InstanceSpan),
    Default,
    Assignment,
}

#[derive(Clone, Debug)]
pub struct TaggedBindingProjection {
    pub field: Option<TaggedField>,
    /// A virtual node representing every element of a closed local array.
    pub array: Option<type_projection::CallableArrayStorage>,
    /// A closed ordinary result is another node of this representation component.
    pub result: Option<TaggedResult>,
    /// Initializer followed by every direct store, every argument or every result.
    pub inputs: Vec<TaggedInput>,
    pub argument_position: Option<usize>,
    pub signature: usize,
    pub annotated: bool,
    /// An authored nullable scalar whose only input is an actual array element.
    pub array_element_annotation: Option<type_projection::CallableElementAnnotation>,
}

/// Class storage is keyed by the declared slot. Each retained access must
/// still use the checked receiver and serve the same store or call.
#[derive(Clone, Debug)]
pub struct TaggedField {
    pub aliases: HashMap<SourceSpan, (SourceSpan, TaggedReceiver)>,
    pub name: String,
    pub owner: SourceSpan,
    pub annotation: Option<SourceSpan>,
    pub accesses: HashMap<SourceSpan, TaggedFieldAccess>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TaggedFieldAccess {
    pub member: SourceSpan,
    pub receiver: SourceSpan,
    pub binding: TaggedReceiver,
    pub role: TaggedFieldRole,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TaggedReceiver {
    Alias(SourceSpan),
    New,
    This,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TaggedFieldRole {
    Store(SourceSpan),
    Dispatch(SourceSpan),
    Transfer,
}

#[derive(Clone, Debug)]
pub enum TaggedResultOwner {
    Method(type_projection::ClosedMethodResult),
    Function { calls: Vec<SourceSpan> },
}

impl TaggedResultOwner {
    pub fn calls(&self) -> &[SourceSpan] {
        match self {
            Self::Method(method) => &method.calls,
            Self::Function { calls } => calls,
        }
    }
}

#[derive(Clone, Debug)]
pub struct TaggedResult {
    pub owner: TaggedResultOwner,
    pub home: SourceSpan,
    pub annotation: Option<SourceSpan>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TagTarget {
    /// A function expression, by its span.
    Expression(SourceSpan),
    /// A module function, by the start of its name.
    Declaration(SourceOffset),
}

/// One actual local invocation selects an own callable from this fresh result.
/// The allocation site can repeat. Only the pair with the factory call identifies
/// the expression that produced this receiver, never a shared runtime object.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FreshRecordCall {
    pub owner: InstanceSpan,
    pub declaration: InstanceSpan,
    pub factory: InstanceSpan,
    pub method: crate::hir::FunctionId,
    pub allocation: InstanceSpan,
    pub selection: InstanceSpan,
    pub producer: InstanceSpan,
    pub target: TagTarget,
}

/// One public Behaviour method whose complete actual return layout is the
/// checked fresh record at these exact return allocation sites.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PublicRecordReturn {
    /// The actual method name site whose printable record storage is authenticated.
    pub site: crate::site::Site<crate::site::Ident>,
    /// The complete checked method declaration span.
    pub declaration: InstanceSpan,
    pub owner: InstanceSpan,
    pub annotation: InstanceSpan,
    /// Every actual return expression, ordered by authored position.
    pub returns: Vec<PublicRecordReturnSite>,
}

/// One actual return of a public method: either a fresh plain record literal or
/// a direct lexical call forwarding another authenticated public method result.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PublicRecordReturnSite {
    pub span: InstanceSpan,
    /// The target method name start when this return forwards its checked call.
    pub forwarded: Option<u32>,
}

/// A binding initialized directly from a literal pattern match or exec whose metadata reads the
/// typed lowering can reproduce.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RegexpMetadataKind {
    Match,
    Exec,
}

/// What a replacement callback's parameter holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReplaceParameterType {
    String,
    StringOrUndefined,
    Number,
}

/// An authenticated written pattern. A constructor's cooked body and flags are not literal
/// syntax and must reach the parser without reconstructing a delimited spelling.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CheckedPatternSource {
    Literal(String),
    Constructed { body: String, flags: String },
}

impl CheckedPatternSource {
    pub fn literal_text(&self) -> Option<&str> {
        match self {
            Self::Literal(raw) => Some(raw),
            Self::Constructed { .. } => None,
        }
    }
}

/// The regular-expression pattern an operand always holds, and whether reading it cannot fail.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstantPattern {
    pub source: CheckedPatternSource,
    pub initialized: bool,
    /// Whether a constant holds the object, so that it outlives the call. A literal written at
    /// the call is a new object each time.
    pub held: bool,
    /// Whether this call may be lowered as the literal itself: nothing can tell the held object
    /// from a new one. Without it the pattern is still this literal, but runs as the held value.
    pub acts_as_literal: bool,
}

/// The default-library match-array member a property read names.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RegexpMetadataMember {
    Index,
    Input,
    Groups,
}

/// How a checked object pattern takes apart a RegExp match's groups.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RegexpGroupsPattern {
    /// `const { groups: g } = m` or `const { groups } = m`: one binding takes the groups
    /// object of a match binding, named by its declaration start.
    Alias { target: InstancePosition },
    /// `const { x, y = ... } = m.groups`: each key reads a named group of the match whose
    /// pattern is at the metadata binding declaration start `origin`.
    Fields { origin: InstancePosition },
}

/// Where the signature of a function view was read: the written function type, arrow or local
/// declaration the checker registered, or a concrete function type a generic instantiation gave to
/// an expression, which no source declaration in the primary program spells.
#[derive(Clone, Copy, Debug)]
pub enum FunctionViewSource {
    Node(P<Node>),
    Type(P<Type>),
}

site_facts! {
#[derive(Default, Clone)]
pub struct CheckedSource {
    /// Authenticated authored deferred return requests in exact final callback sites.
    pub deferred_reason_claims: HashMap<crate::site::Site<crate::site::ArrowFn>, ValueType>,
    /// Source-only nominal identities; not storage, ABI or body-isolation evidence.
    pub nominal_behaviours: nominal_behaviours::Facts,
    pub argument_literals: crate::site::ArgumentLiterals,
    /// ECMAScript-private lexical owner and rename receipts issued by the
    /// native private-name conversion before symbolic lowering.
    pub private_lexical: crate::static_receivers::PrivateLexical,
    /// Constant member keys, parser aliases and callback facts for the post-check normalization.
    pub literal_keys: LiteralKeyFacts,
    /// The external class of each projected behaviour, by its linked declaration name, with the
    /// handle interfaces it implements (see `CheckedSource::behaviour_class`).
    pub behaviour_classes: HashMap<String, &'static ExternalClass>,
    /// Reads of a variable or property of a union of primitive kinds that the checker narrowed,
    /// by the span of the read: the type the read has (see `mixed_reads`).
    pub mixed_reads: HashMap<InstanceSpan, ValueType>,
    /// The reads of an element of an array of a union of primitive kinds, with a literal index,
    /// that the checker narrowed: the narrowed type, by the span of the read. Why apart from
    /// `mixed_reads`: the checker keeps these across writes through another reference to the
    /// array, so each is only a claim until `analysis::stale_narrowings` proves it.
    pub element_reads: HashMap<InstanceSpan, ValueType>,
    /// The narrowed reads of a variable that a function lowered apart captured.
    /// The narrowed reads of a variable that a function lowered apart captured.
    pub captured_narrowed_reads: HashSet<InstanceSpan>,
    /// The reads, written where a function lowered apart is made, that hand it a variable it
    /// captures (`tsnormalize`): what a narrowing inside the function rests on, at that point.
    pub capture_creations: HashSet<SourceSpan>,
    /// The leading capture parameters by generated function name offset.
    /// Snapshot and direct invocation projection receipts remain distinct.
    pub capture_parameters: HashMap<u32, Vec<crate::hir::CaptureEntry>>,
    /// The references to an alias of a primitive, by span (see `primitive_aliases`).
    pub primitive_aliases: primitive_aliases::References,
    /// The calls the source writes. A member read a pass rewrote into a call is not one.
    pub written_calls: HashSet<SourceSpan>,
    /// The reference of the target of each assignment and update, by its span.
    pub store_references: HashMap<InstanceSpan, u64>,
    /// The reads that rely on the checker's narrowing of a union of literals, by span (see
    /// `literal_reads`).
    pub literal_reads: HashSet<InstanceSpan>,
    /// Member reads of a fresh constructed record whose actual checked field value and place
    /// identity were proved unchanged since construction.
    pub fresh_record_reads: HashSet<InstanceSpan>,
    /// The values the type of each read leaves it (`literal_reads::claimed_values`), for a test
    /// run to check.
    pub claimed_reads: HashMap<InstanceSpan, crate::hir::ClaimedType>,
    /// The expressions in a function for which the checker has a type predicate, written or
    /// inferred (`type_predicates::collect_values`).
    pub predicate_values: HashSet<InstanceSpan>,
    /// See `h::LiteralReads::tests`.
    pub tests: HashMap<InstanceSpan, crate::hir::TestedPlace>,
    /// The tests of such a place whose type already lacks some literals, by span.
    pub narrowed_literal_tests: HashSet<InstanceSpan>,
    /// Of those, the `typeof` subjects, with the kinds their type before the test holds as the whole
    /// primitive.
    pub whole_kind_tests: HashMap<InstanceSpan, Vec<crate::hir::ScalarKind>>,
    /// See `h::LiteralReads::unnarrowed`.
    pub unnarrowed_tests: HashSet<InstanceSpan>,
    /// Those of `literal_reads` that rely only on the value not being `null` or `undefined`,
    /// with the type the checker narrowed each to, where it has a stored form.
    pub presence_reads: HashMap<InstanceSpan, Option<crate::hir::ValueType>>,
    /// The reads the checker types as a Unity object without `null`, by span (see
    /// `unity_storage::record_read`).
    pub unity_reads: HashSet<InstanceSpan>,
    /// Those of `unity_reads` in a function that may run later than the code around it, of a
    /// variable declared outside it.
    pub captured_unity_reads: HashSet<InstanceSpan>,
    /// When each function asked about runs (`function_timing`).
    pub functions_run: HashMap<u32, function_timing::Runs>,
    /// Where a generator written out after the check stops, so that code the checker did not see
    /// there has run when it goes on: the statements that mark it in an expanded loop, by span,
    /// and the `next` of an iterator that a variable holds.
    pub suspension_points: HashSet<SourceSpan>,
    pub resumed_functions: HashSet<crate::hir::FunctionId>,
    /// The type the checker has for each tested read (`typeof x`, `x === 1`) of a union of
    /// primitive kinds before the test, by span (see `mixed_reads`).
    pub tested_types: HashMap<InstanceSpan, ValueType>,
    /// The numbers `read_references` and `store_references` name references by.
    pub reference_numbers: mixed_reads::References,
    /// Which reference of the checker each read of `mixed_reads` and `tested_types` is, by span:
    /// two reads with the same one share their narrowings (see `mixed_reads`).
    pub read_references: HashMap<InstanceSpan, u64>,
    /// The iterators of a `Set` that cannot change, walked as an array and a position.
    pub set_iterators: set_iterators::Facts,
    /// The generators whose iterators are held by a class written after the check.
    pub held_iterators: HeldIterators,
    /// The declarations the generating steps recorded for this text (see `GeneratedNames`):
    /// the stages of this check recognise them by this record, not by their names.
    pub generated: GeneratedNames,
    /// The behaviour interface views planned on the checked source.
    pub behaviour_views: Vec<BehaviourViewPlan>,
    /// The sub-behaviour helper plan of the checked source.
    pub sub_behaviour_helpers: Option<SubBehaviourHelpersPlan>,
    /// The exported slot fields a sub-behaviour helper rewrite wrote before each behaviour field,
    /// by the field's identity.
    pub sub_behaviour_slots: HashMap<SourceOffset, HashSet<SourceOffset>>,
    /// Whether an operation computes on a bigint (`bigint_operations`).
    pub has_bigint_operations: bool,
    /// Text conversions whose operand is still `any` until post-check type repair.
    pub pending_number_text_operands: HashSet<InstanceSpan>,
    /// Operands whose Number-to-text conversion the lowering hands to the project's printer.
    pub number_text_operands: HashSet<InstanceSpan>,
    /// The operands of the same places whose type is `number` with `null` or `undefined`.
    pub nullable_number_text_operands: HashSet<InstanceSpan>,
    /// The operands of the same places whose type is a union of a Number with another primitive
    /// (`string | number`, `number | bigint`). Why recorded apart: the backend prints the member
    /// that value holds through the printer, but no node wraps the operand, so the lowering only
    /// asks for the printer where one is named here.
    pub mixed_number_text_operands: HashSet<InstanceSpan>,
    /// The receivers of `value.toString()` of a `number`, which must be present.
    pub strict_number_text_operands: HashSet<InstanceSpan>,
    /// The `bigint` receivers of `toString()`, which the template that spells them would print as
    /// "null" or "undefined" where Node throws.
    pub bigint_text_receivers: HashSet<InstanceSpan>,
    /// The names that index an element access (`object[key]`) with the type `number`. A
    /// generated guard that spells such a key as text needs the printer for it, where the
    /// author's text never converted it.
    pub number_element_keys: HashSet<InstanceSpan>,
    /// The spans of the expressions whose type includes `undefined`.
    pub absent_values: HashSet<InstanceSpan>,
    /// The spans of the stored values that are a bare name whose type, narrowed at that place,
    /// excludes `undefined`.
    pub present_values: HashSet<InstanceSpan>,
    /// Element accesses of slot 0 of a successful checked value `exec` result (see `exec_slot_zero`).
    pub exec_slot_zero_reads: HashSet<SourceSpan>,
    /// The starts of the names of the calls of a method the default library declares on `Array` or
    /// a typed array (see `array_calls`).
    pub library_array_calls: HashSet<InstancePosition>,
    /// The starts of the names of those calls that sort (`sort`, `toSorted`).
    pub library_sort_calls: HashSet<InstancePosition>,
    /// Type references whose name resolves to the default library's `Array` interface.
    pub library_array_type_references: HashSet<crate::site::Site<crate::site::Ident>>,
    /// The index-read operands typed as a fixed tuple, with its length (see `tuple_rows`).
    pub tuple_rows: HashMap<InstanceSpan, u32>,
    /// The type of the operands that a rule of admission reads (see `operand_types`).
    pub operand_types: HashMap<SourceSpan, ValueType>,
    /// The length of the fixed tuple bound by each array pattern.
    pub tuple_pattern_roots: HashMap<crate::site::Site<crate::site::ArrayPattern>, u32>,
    /// The names of the first parameters of callbacks that the program narrows on its own word
    /// (see `absent_values::collect_narrowed_parameters`).
    pub narrowed_parameters: HashSet<InstanceSpan>,
    pub references: ReferenceFacts,
    pub locals: LocalFacts,
    pub accessors: AccessorFacts,
    pub arrays: ArrayFacts,
    pub erased: ErasedFacts,
    /// Calls that resolve to the default library's `RegExp.prototype.test`.
    pub regexp_library_tests: HashSet<crate::site::Site<crate::site::CallExpr>>,
    /// Calls that resolve to the default library's `RegExp.prototype.exec`.
    pub regexp_library_execs: HashSet<crate::site::Site<crate::site::CallExpr>>,
    /// The regular-expression literal, as written, that the pattern operand of a `test` or a
    /// string method always holds, where the pattern is not written at the call.
    pub regexp_constant_patterns: HashMap<crate::site::Site<crate::site::CallExpr>, ConstantPattern>,
    pub regexp_string_searches: HashSet<crate::site::Site<crate::site::CallExpr>>,
    pub regexp_string_replaces: HashSet<crate::site::Site<crate::site::CallExpr>>,
    /// Authenticated string replace/replaceAll calls whose pattern is a RegExp value and whose
    /// replacement is a direct callback function.
    pub regexp_value_replace_callbacks: HashSet<crate::site::Site<crate::site::CallExpr>>,
    /// The checked type of each unannotated parameter of a function written as the replacement of
    /// a `replace` / `replaceAll` call, where the checker gives it one.
    pub regexp_callback_parameters:
        HashMap<crate::site::Site<crate::site::Ident>, ReplaceParameterType>,
    pub regexp_string_replace_alls: HashSet<crate::site::Site<crate::site::CallExpr>>,
    pub regexp_string_splits: HashSet<crate::site::Site<crate::site::CallExpr>>,
    pub regexp_string_matches: HashSet<crate::site::Site<crate::site::CallExpr>>,
    pub regexp_string_match_alls: HashSet<crate::site::Site<crate::site::CallExpr>>,
    /// Authenticated `new RegExp(pattern, flags)` calls with literal string arguments.
    pub regexp_value_constructions: HashSet<crate::site::Site<crate::site::NewExpr>>,
    /// Authenticated `RegExp(pattern, flags)` calls with literal string arguments.
    pub regexp_value_call_constructions: HashSet<crate::site::Site<crate::site::CallExpr>>,
    /// Authenticated default-library match-array metadata property reads, by property name.
    pub regexp_metadata_reads:
        HashMap<crate::site::Site<crate::site::MemberName>, RegexpMetadataMember>,
    /// Const bindings that hold the groups object of a metadata binding, by the declaration
    /// name start, with the declaration start of the metadata binding they name.
    pub regexp_groups_bindings: HashMap<InstancePosition, InstancePosition>,
    /// Checked object patterns that take apart a match's groups, by the pattern start.
    pub regexp_groups_patterns: HashMap<InstancePosition, RegexpGroupsPattern>,
    /// The variables that carry a match (see `check::regexp_match`), by the start of their name,
    /// with what the matches of each can come from.
    pub regexp_match_holders: HashMap<InstancePosition, RegexpMatchOrigins>,
    /// What such a variable is given, by the start of its declared name or of the name a write
    /// targets, with the variable.
    pub regexp_match_writes: HashMap<InstancePosition, (InstancePosition, RegexpMatchSource)>,
    /// The variable whose `index`, `input` or `groups` a member read takes.
    pub regexp_match_reads: HashMap<crate::site::Site<crate::site::MemberName>, InstancePosition>,
    /// The variable whose groups a member read takes a name from.
    pub regexp_group_reads: HashMap<crate::site::Site<crate::site::MemberName>, InstancePosition>,
    pub regexp_value_members:
        HashMap<crate::site::Site<crate::site::MemberName>, crate::check::regexp_patterns::RegExpValueMember>,
    pub host_calls: HostCalls,
    pub project_calls: ProjectCalls,
    pub literals: UdonLiterals,
    pub view_facts: ViewFacts,
    pub object_facts: ObjectFacts,
    pub function_tags: FunctionTagFacts,
    /// The function expressions a module-level declarator calls where it is written, by span.
    pub invoked_functions: HashMap<SourceSpan, MethodSignature>,
    /// The rest parameters that are array patterns over a tuple (`...[a, b]: [A, B?]`), by where
    /// the parameter starts, with whether each position is optional: the signature lists the
    /// positions as parameters, and the normalization writes them so.
    pub rest_tuples: HashMap<SourceOffset, RestTupleExpansion>,
}
}

use library_declarations::*;
use types::*;

/// The program the checker sees for one source: the source and the host declarations.
pub fn input_program(source: &str) -> Rc<InputProgram> {
    input_program_with_libs(source, &[])
}

struct KeptProgram {
    source: String,
    extra_libs: Vec<String>,
    object_values: bool,
    declared: Rc<DeclaredReads>,
    program: Rc<InputProgram>,
}

thread_local! {
    // The stages of one compile ask the checker about the same text one after another, and a
    // program is parsed, bound and has its checker built before it answers the first question.
    // Why one entry and not a map: the stages form a chain, so the only program worth keeping is
    // the one the previous stage read, and a second would raise the peak memory by a whole program.
    static KEPT_PROGRAM: std::cell::RefCell<Option<KeptProgram>> =
        const { std::cell::RefCell::new(None) };
}

/// Gives back the program kept for the next question. Why callers end a compile with it: a program
/// that outlives the compile that built it is memory nobody can reach.
pub fn release_input_program() {
    // `try_with`: this also runs from a guard's drop while the thread exits.
    let kept = KEPT_PROGRAM.try_with(|kept| kept.borrow_mut().take());
    drop(kept);
    let unchecked = UNCHECKED_PROGRAMS.try_with(|kept| kept.take());
    drop(unchecked);
    declared_reads::release();
}

/// A program of its own for `source`, shared with no other question.
pub fn fresh_input_program(source: &str) -> InputProgram {
    new_input_program(source, &[], false)
}

/// The program of `source` as the compiler types it.
fn new_input_program(source: &str, extra_libs: &[&str], object_values: bool) -> InputProgram {
    typed_program(build_input_program(source, extra_libs, object_values))
}

/// `program` with its checker told the declared types that differ from the written ones
/// (`synced_strings`, numeric-index reads) and the reads that are typed as declared.
fn typed_program(program: OwnedProgram) -> InputProgram {
    let program = InputProgram {
        program,
        context: Context::default(),
        verdict: Default::default(),
        references: Default::default(),
    };
    if let Some(file) = program.get_source_file(&crate::check::input_path()) {
        let mut checker = program.get_type_checker_for_file(&program.context, file);
        synced_strings::declare(&mut checker, &program);
        declared_reads::declare(&mut checker, &program);
        // A numeric-index object is stored as a map, where a missing key reads `undefined`.
        checker.absent_number_index = true;
    }
    program
}

/// `input_program` with more libraries than the post-link check admits.
pub fn input_program_with_libs(source: &str, extra_libs: &[&str]) -> Rc<InputProgram> {
    input_program_with(source, extra_libs, false)
}

/// Whether the parsed source has a `.values(...)` call, a sound prefilter that lets a source
/// without one use the ordinary cached program for the final check.
pub fn may_use_object_values(source: &str) -> bool {
    use oxc_ast::ast::Expression;
    use oxc_ast_visit::{Visit, walk};
    crate::shared_parse::with(source, |syntax| {
        let Some(syntax) = syntax else {
            return false;
        };
        struct Find(bool);
        impl<'a> Visit<'a> for Find {
            fn visit_call_expression(&mut self, call: &oxc_ast::ast::CallExpression<'a>) {
                let values = "values";
                if let Expression::StaticMemberExpression(member) = &call.callee {
                    self.0 |= member.property.name.as_str() == values;
                }
                walk::walk_call_expression(self, call);
            }
        }
        let mut find = Find(false);
        find.visit_program(&syntax.program);
        find.0
    })
}

/// The program of the registration check: the same host declarations plus only `Object.values`,
/// which the post-check normalization lowers so the ordinary check need not admit the rest of the
/// ES2017 Object library.
pub fn input_program_for_registration(source: &str, extra_libs: &[&str]) -> Rc<InputProgram> {
    input_program_with(source, extra_libs, true)
}

fn input_program_with(source: &str, extra_libs: &[&str], object_values: bool) -> Rc<InputProgram> {
    let hit = KEPT_PROGRAM.with(|kept| {
        kept.borrow()
            .as_ref()
            .filter(|kept| {
                // Why a program that gave diagnostics is not offered again: the checker queries made
                // on it afterwards read freed memory (a crash on a large project). One that
                // gave none is offered: `diagnose` of a text and the instanceof scan of the same
                // text would otherwise build it twice.
                kept.program
                    .verdict
                    .get()
                    .is_none_or(|verdict| verdict.codes.is_empty())
                    && kept.source == source
                    && kept.object_values == object_values
                    && declared_reads::active_is(&kept.declared)
                    && kept.extra_libs.len() == extra_libs.len()
                    && kept.extra_libs.iter().zip(extra_libs).all(|(a, b)| a == b)
            })
            .map(|kept| Rc::clone(&kept.program))
    });
    if let Some(program) = hit {
        return program;
    }
    // Why the old program is freed before the new one is built: a program is freed while others
    // of the thread are alive only on this path, and the libraries the checker loads are shared
    // between programs of a thread.
    release_input_program();
    let program = Rc::new(new_input_program(source, extra_libs, object_values));
    KEPT_PROGRAM.with(|kept| {
        *kept.borrow_mut() = Some(KeptProgram {
            source: source.to_owned(),
            extra_libs: extra_libs.iter().map(|lib| lib.to_string()).collect(),
            object_values,
            declared: declared_reads::active(),
            program: Rc::clone(&program),
        });
    });
    program
}

pub const UNCHECKED_INDEX_ADVICE: &str = "`noUncheckedIndexedAccess` is always on: an element read may be `undefined`, so test it (`const item = items[i]; if (item !== undefined) { ... }`) or give a fallback (`items[i] ?? 0`). The value of a `yield` may be `undefined` too, because `next()` sends nothing";

/// The program of a text and of the reads in it that are typed as declared.
type UncheckedProgram = (String, Rc<DeclaredReads>, Rc<InputProgram>);

thread_local! {
    static UNCHECKED_PROGRAMS: std::cell::RefCell<Vec<UncheckedProgram>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

/// The program of `source` with `noUncheckedIndexedAccess`, where an element read says that it
/// may miss. Why kept until the compile ends: freeing it while the program that asks is alive
/// leaves that one's checker reading freed memory.
fn unchecked_input_program(source: &str) -> Rc<InputProgram> {
    let hit = UNCHECKED_PROGRAMS.with_borrow(|kept| {
        kept.iter()
            .find(|(text, declared, _)| text == source && declared_reads::active_is(declared))
            .map(|(_, _, program)| Rc::clone(program))
    });
    if let Some(program) = hit {
        return program;
    }
    let libraries = [
        WrittenContext::BeforeLibraryLowering.libraries(),
        &["lib.es2020.string.d.ts"],
    ]
    .concat();
    let program = Rc::new(InputProgram {
        program: build_program(
            &[(&input_path(), source, 0)],
            &libraries,
            may_use_object_values(source),
            Tristate::True,
        ),
        context: Context::default(),
        verdict: Default::default(),
        references: Default::default(),
    });
    if let Some(file) = program.get_source_file(&input_path()) {
        let mut checker = program.get_type_checker_for_file(&program.context, file);
        declared_reads::declare(&mut checker, &program);
    }
    let kept = (
        source.to_owned(),
        declared_reads::active(),
        Rc::clone(&program),
    );
    UNCHECKED_PROGRAMS.with_borrow_mut(|programs| programs.push(kept));
    program
}

/// The checks of the authored text that need a program of their own.
///
/// Refuses a declaration that merges into a library declaration (`library_merges`), a source
/// that type-checks only without `noUncheckedIndexedAccess`: what an element or
/// index-signature read gives may be absent, which every later stage is told only by this check,
/// and a type assertion that its operand's type does not prove (`unsafe_assertions`).
/// Why a check of its own and not the option on the stages' programs: they read text the compiler
/// writes itself, whose element reads it proves by other means.
///
/// A source with an error that a later lowering removes has its assertions judged too, and the
/// refusal is returned for the caller to report once every later stage has accepted the text.
/// Why not at once: an error that stays is the text's first fault, and a later stage reports it.
pub fn refuse_unchecked_index_access(
    source: &str,
    methods: Option<&mut HashMap<SourceOffset, AuthoredMethod>>,
) -> Result<Option<anyhow::Error>> {
    refuse_unchecked_index_access_with_claims(source, methods, None)
}

pub fn refuse_unchecked_index_access_with_claims(
    source: &str,
    methods: Option<&mut HashMap<SourceOffset, AuthoredMethod>>,
    deferred: Option<&mut Vec<crate::unsafe_assertions::DeferredReasonClaim>>,
) -> Result<Option<anyhow::Error>> {
    // `matchAll` is lowered too, and without its declaration what it gives has no type to judge.
    let libraries = [
        WrittenContext::BeforeLibraryLowering.libraries(),
        &["lib.es2020.string.d.ts"],
    ]
    .concat();
    let checked = build_program(
        &[(&input_path(), source, 0)],
        &libraries,
        false,
        Tristate::True,
    );
    let ctx = Context::default();
    let indexed = program_diagnostics(&checked, &ctx);
    if let Some(merge) =
        crate::library_merges::first_library_merge(&checked, &ctx, &[input_path().into_owned()])
    {
        let lines = crate::location::LineIndex::new(source);
        let (line, column) = lines
            .position(source, merge.start as usize)
            .unwrap_or_default();
        return Err(merge.refusal(line, column, merge.start, merge.end));
    }
    // Why before the second program below is built: the checker is asked about a program that
    // gave diagnostics only while no other program has been checked since.
    let judged = checked
        .get_source_file(&input_path())
        .map_or(Ok(()), |file| {
            let mut checker = checked.get_type_checker_for_file(&ctx, file);
            if let Some(methods) = methods {
                *methods = written_methods(&checked, &mut checker, file.as_node(), source);
            }
            if let Some(deferred) = deferred {
                crate::unsafe_assertions::refuse_in_deferred(
                    &checked,
                    &mut checker,
                    file.as_node(),
                    source,
                    HOST_FILE,
                    !indexed.is_empty(),
                    deferred,
                )
            } else {
                crate::unsafe_assertions::refuse_in(
                    &checked,
                    &mut checker,
                    file.as_node(),
                    source,
                    HOST_FILE,
                    !indexed.is_empty(),
                )
            }
        });
    if indexed.is_empty() {
        return judged.map(|()| None);
    }
    // What fails without the option too is left to the stage that reports it.
    let plain = build_input_program(source, &libraries, false);
    let plain_ctx = Context::default();
    let known: HashSet<(i32, Option<u32>)> = program_diagnostics(&plain, &plain_ctx)
        .iter()
        .map(|d| (d.code(), d.pos()))
        .collect();
    let added: Vec<_> = indexed
        .into_iter()
        .filter(|d| !known.contains(&(d.code(), d.pos())))
        .collect();
    if added.is_empty() {
        return Ok(judged.err());
    }
    let lines = crate::location::LineIndex::new(source);
    let messages: Vec<String> = added
        .iter()
        .map(|d| {
            let at = d
                .pos()
                .filter(|_| d.file().is_some_and(|f| f.file_name() == input_path()))
                .and_then(|pos| lines.position(source, pos as usize))
                .map_or_else(String::new, |(line, column)| format!(" at {line}:{column}"));
            format!("TS{}{at}: {}", d.code(), diagnostic_text(*d, true))
        })
        .collect();
    Err(TypeScriptDiagnostics::with_span(
        first_input_span(&added),
        format!(
            "{UNCHECKED_INDEX_ADVICE}\ntype check failed:\n{}",
            messages.join("\n")
        ),
    )
    .into())
}

/// The original single-file checker can also supply a retained current handle.
fn written_methods(
    program: &tsrs_compiler::Program,
    checker: &mut Checker,
    file: P<Node>,
    source: &str,
) -> HashMap<SourceOffset, AuthoredMethod> {
    let classes = file
        .statements()
        .iter()
        .copied()
        .filter(|node| tsrs_ast::is_class_declaration(*node));
    let base = host_behaviour(program).type_udon_behaviour;
    let behaviours: HashSet<_> = classes
        .clone()
        .filter(|&class| base.is_some_and(|base| inheritance::is_or_extends(checker, class, base)))
        .collect();
    let inventory = (!behaviours.is_empty())
        .then(|| InvocationInventory::new(program, checker, behaviours, &HashSet::default()));
    let mut sites: HashMap<P<Node>, Vec<(u32, u32)>> = HashMap::default();
    if let Some(inventory) = &inventory {
        let mut nodes = Vec::new();
        collect_nodes(file, &mut nodes);
        for call in nodes {
            if let Some((held, method, key, false)) = inventory.selection(checker, call)
                && method.parent() == Some(held)
                && let Some(end) = call.global_end()
            {
                sites.entry(method).or_default().push((key, end));
            }
        }
    }
    classes
        .flat_map(|class| class.as_class_declaration().members().nodes())
        .filter(|member| tsrs_ast::is_method_declaration(**member))
        .filter_map(|&method| {
            let (offset, returned, result_slot) = authored_method_result(checker, source, method)?;
            let invocation = inventory
                .as_ref()
                .and_then(|inv| inv.method(checker, method, returned));
            Some((
                offset,
                AuthoredMethod {
                    direct_sites: sites.remove(&method).unwrap_or_default(),
                    result_slot,
                    invocation,
                },
            ))
        })
        .collect()
}

thread_local! {
    static MODULES: std::cell::RefCell<Option<Arc<crate::shared::RemoteModules>>> = const { std::cell::RefCell::new(None) };
}

/// A back-import must see the same declaration as the linked caller,
/// including its private members. The entry replaces its own snapshot.
pub fn input_path() -> std::borrow::Cow<'static, str> {
    use std::borrow::Cow;
    MODULES.with_borrow(|m| {
        m.as_ref()
            .map_or(Cow::Borrowed(INPUT), |m| Cow::Owned(m.entry.clone()))
    })
}

fn in_original_module(node: P<Node>) -> bool {
    MODULES.with_borrow(|modules| {
        modules.as_ref().is_some_and(|m| {
            tsrs_ast::get_source_file_of_node(node)
                .is_some_and(|file| m.files.iter().any(|(path, _)| path == file.file_name()))
        })
    })
}

/// A linked snapshot is shared only within one compile. Source-only cache
/// keys cannot distinguish two links with the same imports but different exports.
pub struct ModuleScope(Option<Arc<crate::shared::RemoteModules>>);

impl ModuleScope {
    pub fn enter<'a>(
        classes: impl IntoIterator<Item = &'a crate::shared::BehaviourClass>,
    ) -> Option<Self> {
        let modules = classes.into_iter().find_map(|c| c.modules.clone())?;
        MODULES.with(|current| {
            if current
                .borrow()
                .as_ref()
                .is_some_and(|old| Arc::ptr_eq(old, &modules))
            {
                return None;
            }
            release_input_program();
            Some(Self(current.replace(Some(modules))))
        })
    }
}
impl Drop for ModuleScope {
    fn drop(&mut self) {
        release_input_program();
        MODULES.with(|current| current.replace(self.0.take()));
    }
}

fn build_input_program(source: &str, extra_libs: &[&str], object_values: bool) -> OwnedProgram {
    build_program(
        &[(&input_path(), source, 0)],
        extra_libs,
        object_values,
        Tristate::Unknown,
    )
}

/// The program of `files`, each a name, its text and its base (see `crate::files`).
pub(crate) fn build_program(
    files: &[(&str, &str, u32)],
    extra_libs: &[&str],
    object_values: bool,
    no_unchecked_indexed_access: Tristate,
) -> OwnedProgram {
    static HOST_WITH_OBJECT_VALUES: std::sync::LazyLock<String> =
        std::sync::LazyLock::new(|| format!("{HOST}\n{OBJECT_VALUES_DECLARATION}"));
    let declarations = if object_values {
        HOST_WITH_OBJECT_VALUES.as_str()
    } else {
        HOST
    };

    let modules = MODULES.with_borrow(Clone::clone);
    let fs = bundled::wrap_fs(vfstest::from_map(
        files
            .iter()
            .map(|(name, text, _)| (*name, *text))
            .chain(modules.iter().flat_map(|m| {
                m.files
                    .iter()
                    .map(|(path, source)| (path.as_str(), source.as_str()))
            }))
            .chain([(HOST_FILE, declarations)]),
        true,
    ));
    let host = new_compiler_host("/", Arc::new(fs), &bundled::lib_path(), None, None, None);
    let mut options = CompilerOptions {
        strict: Tristate::True,
        strict_null_checks: Tristate::True,
        no_unchecked_indexed_access,
        experimental_decorators: Tristate::True,
        no_emit: Tristate::True,
        single_threaded: Tristate::True,
        // Why the libraries are not checked: they are fixed text, and checking them is a large
        // share of a small compile. A redeclaration that only breaks a library member goes
        // unreported.
        skip_default_lib_check: Tristate::True,
        skip_lib_check: Tristate::True,
        lib: Some(
            default_libs()
                .into_iter()
                .chain(extra_libs.iter().map(|lib| lib.to_string()))
                .collect(),
        ),
        ..Default::default()
    };
    if let Some(modules) = &modules {
        let mut paths = tsrs_core::collections::OrderedMap::default();
        for (name, targets) in &modules.paths {
            paths.insert(name.clone(), Some(targets.clone()));
        }
        options.paths = Some(Arc::new(paths));
        options.paths_base_path = modules.base.clone();
        options.module = tsrs_core::ModuleKind::ES_NEXT;
        options.module_resolution = tsrs_core::ModuleResolutionKind::BUNDLER;
        options.allow_importing_ts_extensions = Tristate::True;
    }
    let config = tsrs_tsoptions::new_parsed_command_line(
        P::new(options),
        files
            .iter()
            .map(|(name, _, _)| (*name).into())
            .chain([HOST_FILE.into()])
            .collect(),
        vec![],
        Default::default(),
    );
    let mut program = OwnedProgram::new(
        config,
        host,
        Some(FixedFile {
            name: HOST_FILE,
            text: declarations,
        }),
    );
    if let Some(modules) = modules {
        // Project ingress checked the original files. Only the linked input needs
        // new diagnostics, including errors at references to imported types.
        for (path, _) in &modules.files {
            if let Some(file) = program.get_source_file(path) {
                file.check_js_directive
                    .set(Some(P::new(tsrs_ast::CheckJsDirective {
                        enabled: false,
                        range: tsrs_ast::CommentRange {
                            text_range: Default::default(),
                            kind: Kind::SingleLineCommentTrivia,
                            has_trailing_new_line: true,
                        },
                    })));
            }
        }
    }
    program.set_bases(files.iter().map(|(name, _, base)| (*name, *base)));
    program
}

/// The written check runs before some library operations are lowered. Its libraries must
/// describe those operations without making them available in the final program.
#[derive(Clone, Copy)]
pub enum WrittenContext {
    Default,
    BeforeLibraryLowering,
}

impl WrittenContext {
    const REGEXP_LIBRARY: &'static str = "lib.es2018.regexp.d.ts";

    pub(crate) fn libraries(self) -> &'static [&'static str] {
        // The early input is checked against the declarations of both later lowerings. Neither
        // library belongs in the final check: it must still reject operations left unlowered.
        const OBJECT: &str = "lib.es2017.object.d.ts";
        match self {
            Self::Default => &[],
            Self::BeforeLibraryLowering => &[OBJECT, Self::REGEXP_LIBRARY],
        }
    }

    /// A program of `source` under these libraries that nothing else holds, and the messages of
    /// its type check.
    pub fn fresh_checked_program(self, source: &str) -> (InputProgram, Rc<Verdict>) {
        let program = new_input_program(source, self.libraries(), false);
        let verdict = verdict(&program);
        (program, verdict)
    }

    pub fn diagnose(self, source: &str) -> Result<()> {
        diagnose_with_libs(source, self.libraries())
    }

    /// `diagnose` with every declaration typed as written, for a program whose checks
    /// otherwise see another declared type (`synced_strings::declares`).
    pub fn diagnose_as_written(self, source: &str) -> Result<()> {
        let program = build_input_program(source, self.libraries(), false);
        let ctx = Context::default();
        let diagnostics = program_diagnostics(&program, &ctx);
        if diagnostics.is_empty() {
            return Ok(());
        }
        Err(TypeScriptDiagnostics::with_span(
            first_input_span(&diagnostics),
            format!(
                "type check failed:\n{}",
                diagnostics
                    .iter()
                    .map(|d| format!("TS{}: {}", d.code(), diagnostic_text(*d, true)))
                    .collect::<Vec<_>>()
                    .join("\n")
            ),
        )
        .into())
    }
}

pub fn diagnose(source: &str) -> Result<()> {
    WrittenContext::Default.diagnose(source)
}

/// A computed declaration key whose evaluation has no effects and whose actual value
/// is a string, including names that cannot be written as identifiers.
pub fn constant_property_key(checker: &mut Checker, key: P<Node>) -> Option<String> {
    let actual = held_literal::property_literal(checker, key)?;
    let ty = checker.get_type_at_location(key);
    if variants::tag_literal(checker, ty)? != actual {
        return None;
    }
    match actual {
        variants::TagLiteral::String(units) => String::from_utf16(&units).ok(),
        _ => None,
    }
}

/// Reports a syntax or binding error of `source` as a diagnostic with its offending span, before
/// the rewriting stages that read the recovered tree for routing only.
pub fn validate_syntax(source: &str) -> Result<()> {
    match crate::shared_parse::validate(source) {
        Some(error) => Err(TypeScriptDiagnostics::with_span(error.span, error.message).into()),
        None => Ok(()),
    }
}

fn diagnose_with_libs(source: &str, extra_libs: &[&str]) -> Result<()> {
    diagnosis(&verdict(&input_program_with_libs(source, extra_libs)))
}

fn diagnosis(verdict: &Verdict) -> Result<()> {
    if verdict.messages.is_empty() {
        return Ok(());
    }
    Err(TypeScriptDiagnostics::with_span(
        verdict.span,
        format!("type check failed:\n{}", verdict.messages.join("\n")),
    )
    .into())
}

/// The widened primitive kinds a type can have: `number`, `string` and `boolean`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Primitive {
    Number,
    String,
    Boolean,
}

impl Primitive {
    /// An exact ordinary scalar source type, excluding enum, brand, any,
    /// nullable and mixed domains. Callers may widen an actual literal first.
    pub fn exact_checked(checker: &mut Checker, ty: P<Type>) -> Option<Self> {
        [
            (checker.get_number_type(), Self::Number),
            (checker.get_string_type(), Self::String),
            (checker.get_boolean_type(), Self::Boolean),
        ]
        .into_iter()
        .find_map(|(actual, kind)| (actual == ty).then_some(kind))
    }

    /// The keyword that writes it.
    pub fn keyword(self) -> &'static str {
        match self {
            Self::Number => "number",
            Self::String => "string",
            Self::Boolean => "boolean",
        }
    }
}

/// For each group of spans, the one primitive kind, widened (`number`, `string`, `boolean`), that every expression with
/// the given spans has in `source`; `None` when the source does not type-check, a span
/// names no expression, or the kinds differ. Why a query on the checker and not the literal
/// text: a write such as `n * 2` has the kind of its operands, which only the checker knows.
pub fn common_primitive_kinds(source: &str, groups: &[Vec<(u32, u32)>]) -> Vec<Option<Primitive>> {
    let program = input_program(source);
    let ctx = &program.context;
    if !verdict(&program).messages.is_empty() {
        return vec![None; groups.len()];
    }
    let Some(file) = program.get_source_file(&crate::check::input_path()) else {
        return vec![None; groups.len()];
    };
    let mut checker = program.get_type_checker_for_file(ctx, file);
    let mut nodes = Vec::new();
    collect_nodes(file.as_node(), &mut nodes);
    groups
        .iter()
        .map(|spans| {
            let mut kind = None;
            for &span in spans {
                let node = nodes.iter().find(|node| {
                    node.global_pos()
                        .is_some_and(|pos| tsrs_scanner::skip_trivia(source, pos) == span.0)
                        && node.global_end() == Some(span.1)
                })?;
                let flags = checker.get_type_at_location(*node).flags();
                let this = if flags.intersects(TypeFlags::NumberLike) {
                    Primitive::Number
                } else if flags.intersects(TypeFlags::StringLike) {
                    Primitive::String
                } else if flags.intersects(TypeFlags::BooleanLike) {
                    Primitive::Boolean
                } else {
                    return None;
                };
                if kind.is_some_and(|known| known != this) {
                    return None;
                }
                kind = Some(this);
            }
            kind
        })
        .collect()
}

/// For the name of each property access at `spans` (start and end in `source`), the span of
/// the name of the one declaration its symbol has, when that declaration is a method written in
/// `source`; `None` when the checker reports an error, or the symbol has another declaration or
/// another kind of one.
pub fn method_declarations(source: &str, spans: &[(u32, u32)]) -> Vec<Option<(u32, u32)>> {
    member_declarations(source, spans, |_, declaration| {
        matches!(
            declaration.kind(),
            Kind::MethodDeclaration | Kind::PropertyAssignment
        )
    })
}

pub fn static_field_declarations(source: &str, spans: &[(u32, u32)]) -> Vec<Option<(u32, u32)>> {
    member_declarations(source, spans, |_, declaration| {
        declaration.kind() == Kind::PropertyDeclaration
            && declaration.modifier_flags().contains(ModifierFlags::Static)
    })
}

/// A source method can move to an ordinary record frame only when the
/// same checked outer-binding proof used by ordinary record methods admits it.
pub fn closed_method_declarations(source: &str, spans: &[(u32, u32)]) -> Vec<Option<(u32, u32)>> {
    member_declarations(source, spans, |checker, declaration| {
        declaration.kind() == Kind::MethodDeclaration
            && tsrs_ast::get_source_file_of_node(declaration).is_some_and(|file| {
                !literal_methods::captures_outer_binding(checker, declaration, |binding| {
                    tsrs_ast::get_source_file_of_node(*binding) == Some(file)
                })
            })
    })
}

fn member_declarations(
    source: &str,
    spans: &[(u32, u32)],
    accepts: impl Fn(&mut Checker, P<Node>) -> bool,
) -> Vec<Option<(u32, u32)>> {
    let program = input_program(source);
    let ctx = &program.context;
    if !verdict(&program).messages.is_empty() {
        return vec![None; spans.len()];
    }
    let Some(file) = program.get_source_file(&crate::check::input_path()) else {
        return vec![None; spans.len()];
    };
    let mut checker = program.get_type_checker_for_file(ctx, file);
    let mut nodes = Vec::new();
    collect_nodes(file.as_node(), &mut nodes);
    let span_of = |node: P<Node>| {
        let start = tsrs_scanner::skip_trivia(source, node.global_pos()?);
        Some((start, node.global_end()?))
    };
    spans
        .iter()
        .map(|&span| {
            let access = nodes.iter().copied().find(|candidate| {
                candidate.kind() == Kind::ElementAccessExpression
                    && span_of(
                        candidate
                            .as_element_access_expression()
                            .argument_expression(),
                    ) == Some(span)
            });
            let symbol = access
                .and_then(|access| checker.get_symbol_at_location_exported(access))
                .or_else(|| {
                    let element = access?.as_element_access_expression();
                    let mut key = element.argument_expression();
                    key = wrappers::skip_outer_expressions(key, wrappers::ANY);
                    if key.kind() != Kind::StringLiteral {
                        return None;
                    }
                    let receiver = checker.get_type_at_location(element.expression());
                    checker.get_property_of_type_exported(receiver, key.text())
                })
                .or_else(|| {
                    let node = *nodes.iter().find(|node| {
                        matches!(
                            node.kind(),
                            Kind::Identifier | Kind::StringLiteral | Kind::NumericLiteral
                        ) && span_of(**node) == Some(span)
                    })?;
                    checker.get_symbol_at_location_exported(node)
                })?;
            let [declaration] = symbol.declarations()[..] else {
                return None;
            };
            if !accepts(&mut checker, declaration)
                || tsrs_ast::get_source_file_of_node(declaration)?.file_name() != input_path()
            {
                return None;
            }
            let name = declaration.name()?;
            let name = if name.kind() == Kind::ComputedPropertyName {
                name.as_computed_property_name().expression()
            } else {
                name
            };
            span_of(name)
        })
        .collect()
}

pub type CalledMethodResolution = Option<(Option<(u32, u32)>, bool, Option<(u32, u32)>)>;

/// Resolve the original method declaration for each call in the checked source.
pub fn called_method_declarations(
    source: &str,
    spans: &[(u32, u32)],
) -> Vec<CalledMethodResolution> {
    let program = input_program(source);
    let ctx = &program.context;
    if !verdict(&program).messages.is_empty() {
        return vec![None; spans.len()];
    }
    let Some(file) = program.get_source_file(&crate::check::input_path()) else {
        return vec![None; spans.len()];
    };
    let mut checker = program.get_type_checker_for_file(ctx, file);
    let mut nodes = Vec::new();
    collect_nodes(file.as_node(), &mut nodes);
    let span_of = |node: P<Node>| {
        let start = tsrs_scanner::skip_trivia(source, node.global_pos()?);
        Some((start, node.global_end()?))
    };
    spans
        .iter()
        .map(|&span| {
            let call = *nodes.iter().find(|node| {
                matches!(node.kind(), Kind::CallExpression | Kind::NewExpression)
                    && span_of(**node) == Some(span)
            })?;
            let declaration = checker
                .get_resolved_signature_exported(call)
                .declaration()?;
            let non_generic = declaration.type_parameters().is_empty();
            let signature = span_of(declaration);
            let method = (|| {
                let declaration = if matches!(
                    declaration.kind(),
                    Kind::ArrowFunction | Kind::FunctionExpression
                ) {
                    let parent = wrappers::outer(declaration, wrappers::ANY).parent()?;
                    if parent.kind() != Kind::PropertyAssignment {
                        return None;
                    }
                    parent
                } else {
                    declaration
                };
                if !matches!(
                    declaration.kind(),
                    Kind::MethodDeclaration | Kind::PropertyAssignment
                ) || tsrs_ast::get_source_file_of_node(declaration)?.file_name() != input_path()
                {
                    return None;
                }
                let name = declaration.name()?;
                let name = if name.kind() == Kind::ComputedPropertyName {
                    name.as_computed_property_name().expression()
                } else {
                    name
                };
                span_of(name)
            })();
            Some((method, non_generic, signature))
        })
        .collect()
}

#[derive(Default)]
struct WriteState {
    pub expanding: expanding_types::Expanding,
    pub active: HashSet<P<Type>>,
    pub memo: HashMap<P<Type>, Option<Spelling>>,
    pub cycles: usize,
}

fn write_spelling(
    checker: &mut Checker,
    written_at: P<Node>,
    ty: P<Type>,
    state: &mut WriteState,
) -> Option<Spelling> {
    if state.expanding.contains(ty) {
        return None;
    }
    if let Some(result) = state.memo.get(&ty) {
        return result.clone();
    }
    if !state.active.insert(ty) {
        state.cycles += 1;
        return None;
    }
    let cycles = state.cycles;
    let result = write_spelling_inner(checker, written_at, ty, state);
    state.active.remove(&ty);
    // A fallback reached via a recursive edge is contextual; only cache answers
    // whose construction was independent of the active ancestors.
    if cycles == state.cycles {
        state.memo.insert(ty, result.clone());
    }
    result
}

fn write_spelling_inner(
    checker: &mut Checker,
    written_at: P<Node>,
    ty: P<Type>,
    state: &mut WriteState,
) -> Option<Spelling> {
    if ty.flags().intersects(TypeFlags::TemplateLiteral) {
        // Written as a template literal type: each text escaped back to source, each hole a type.
        let template = ty.as_template_literal_type();
        let mut parts = vec![Spelling::from("`")];
        for (index, part) in template.texts().iter().enumerate() {
            let mut text = String::new();
            for character in part.chars() {
                match character {
                    '`' | '\\' | '$' => {
                        text.push('\\');
                        text.push(character);
                    }
                    ' '..='~' => text.push(character),
                    other => text.push_str(&format!("\\u{{{:x}}}", u32::from(other))),
                }
            }
            parts.push(text.into());
            if let Some(hole) = ty.types().get(index) {
                parts.extend([
                    "${".into(),
                    write_spelling(checker, written_at, *hole, state)?,
                    "}".into(),
                ]);
            }
        }
        parts.push("`".into());
        Some(Spelling::concat(parts))
    } else if arrays::is_fixed_tuple(ty) {
        let tuple = if ty.object_flags().intersects(ObjectFlags::Reference) {
            ty.target()?
        } else {
            ty
        };
        let readonly = tuple.as_tuple_type().is_readonly();
        let elements = if arrays::is_empty_tuple(ty) {
            Vec::new()
        } else {
            crate::type_arguments(checker, ty).to_vec()
        };
        let elements: Option<Vec<_>> = elements
            .into_iter()
            .map(|element| write_spelling(checker, written_at, element, state))
            .collect();
        Some(Spelling::concat([
            if readonly {
                "readonly [".into()
            } else {
                Spelling::syntax("[")
            },
            Spelling::join(elements?, ", "),
            Spelling::syntax("]"),
        ]))
    } else if checker.is_array_type_exported(ty) {
        let readonly = ty.target()? == checker.global_readonly_array_type;
        let [element] = crate::type_arguments(checker, ty) else {
            return None;
        };
        let element = *element;
        let text = write_spelling(checker, written_at, element, state)?;
        Some(Spelling::concat([
            if readonly {
                "readonly (".into()
            } else {
                Spelling::syntax("(")
            },
            text,
            Spelling::syntax(")[]"),
        ]))
    } else if ty.flags().intersects(TypeFlags::Union)
        && !ty
            .flags()
            .intersects(TypeFlags::Boolean | TypeFlags::EnumLike)
    {
        if let Some(text) = write_merged_literals(checker, written_at, ty, state) {
            return Some(text);
        }
        let members: Option<Vec<_>> = ty
            .types()
            .iter()
            .map(|member| write_spelling(checker, written_at, *member, state))
            .collect();
        let text = Spelling::join(members?, " | ");
        (!text.is_empty()).then_some(text)
    } else {
        nameless(checker, written_at, ty)
            .map(|text| {
                let keyword =
                    !ty.flags().intersects(TypeFlags::EnumLike) && is_primitive_keyword(ty);
                Spelling::leaf(text, keyword)
            })
            .or_else(|| {
                if ty.flags() != TypeFlags::Object {
                    return None;
                }
                write_literal(checker, written_at, ty, state)
                    .or_else(|| write_function(checker, written_at, ty, state))
            })
    }
}

/// Writes anonymous primitive records at one checker location, retaining the DAG
/// across requests in that same checker session.
pub struct PrimitiveLiteralWriter {
    written_at: P<Node>,
    state: WriteState,
}
impl PrimitiveLiteralWriter {
    /// The nodes and every type given to this writer belong to this one checker arena.
    pub fn new(checker: &mut Checker, written_at: P<Node>, nodes: &[P<Node>]) -> Self {
        Self {
            written_at,
            state: WriteState {
                expanding: expanding_types::collect(checker, nodes),
                ..Default::default()
            },
        }
    }

    /// Whether a written type can stand for `ty` in a copy. Use the same expanding-type
    /// answer as spelling, including where a named alias is tried after spelling fails.
    pub fn writable(&self, checker: &mut Checker, ty: P<Type>) -> bool {
        writable_in(checker, ty, &self.state.expanding, &mut HashMap::default())
    }

    pub fn write(&mut self, checker: &mut Checker, ty: P<Type>) -> Option<Spelling> {
        // The root must be a literal, not a named type or an array.
        let text = write_literal(checker, self.written_at, ty, &mut self.state)?;
        text.is_primitive().then_some(text)
    }
}

/// A union of object literal types written as one type literal whose properties are the union of
/// theirs: a property that every member has keeps its type (the union of the members' types), one
/// that some lack is optional. Why: `c ? { a } : { a, c }` is the type `{ a; c?: undefined } |
/// { a; c }`, which has no representation, and a read of a property absent from one member gives
/// `undefined` there, as an optional property does. Not when a member has a property of its own
/// kind that is not plain, and not for a union that has any other kind of member.
fn write_merged_literals(
    checker: &mut Checker,
    written_at: P<Node>,
    ty: P<Type>,
    state: &mut WriteState,
) -> Option<Spelling> {
    let members = ty.types().to_vec();
    if members.len() < 2 {
        return None;
    }
    // Each property: its name, and for each member the written type, or `None` where absent.
    let mut names: Vec<String> = Vec::new();
    let mut per_member: Vec<Vec<(String, Spelling, bool)>> = Vec::new();
    for member in &members {
        if state.expanding.contains(*member)
            || member.flags() != TypeFlags::Object
            || !member.object_flags().intersects(ObjectFlags::Anonymous)
            || !member
                .symbol()?
                .flags()
                .intersects(SymbolFlags::TypeLiteral | SymbolFlags::ObjectLiteral)
        {
            return None;
        }
        let mut properties = Vec::new();
        for property in checker.get_properties_of_type_exported(*member).to_vec() {
            let name = property.name().to_owned();
            let optional = property.flags().intersects(SymbolFlags::Optional);
            let field = checker.get_type_of_symbol_exported(property);
            let field = if nullability::is_undefined(field) {
                Spelling::syntax("undefined")
            } else {
                write_spelling(checker, written_at, field, state)?
            };
            if !names.contains(&name) {
                names.push(name.clone());
            }
            properties.push((name, field, optional));
        }
        per_member.push(properties);
    }
    let mut written = Vec::new();
    for name in &names {
        let mut types: Vec<Spelling> = Vec::new();
        let mut optional = false;
        for properties in &per_member {
            match properties.iter().find(|(other, _, _)| other == name) {
                Some((_, field, is_optional)) => {
                    optional |= *is_optional;
                    // An optional property's type has `undefined` added by the checker.
                    let field = if *is_optional {
                        field.without_undefined()
                    } else {
                        field.clone()
                    };
                    if field != Spelling::from("undefined") && !types.contains(&field) {
                        types.push(field);
                    }
                }
                None => optional = true,
            }
        }
        if types.is_empty() {
            return None;
        }
        written.push(Spelling::concat([
            Spelling::leaf(
                format!("{name}{}: ", if optional { "?" } else { "" }),
                tsrs_scanner::is_valid_identifier(name),
            ),
            Spelling::join(types, " | "),
        ]));
    }
    Some(Spelling::concat([
        Spelling::syntax("{ "),
        Spelling::join(written, "; "),
        Spelling::syntax(" }"),
    ]))
}

/// A function type with one call signature written as a function type: `(a: number) => number`.
/// Only plain parameters (no rest, `this` or type parameters, identifier names) whose
/// types and result all have a written form. Why: the result of a returned arrow that itself
/// returns an arrow is a function type the conversion must see written (`a => b => c => ...`).
fn write_function(
    checker: &mut Checker,
    written_at: P<Node>,
    ty: P<Type>,
    state: &mut WriteState,
) -> Option<Spelling> {
    if !ty.object_flags().intersects(ObjectFlags::Anonymous)
        || !ty
            .symbol()?
            .flags()
            .intersects(SymbolFlags::Function | SymbolFlags::Method | SymbolFlags::TypeLiteral)
        || !checker
            .get_signatures_of_type_exported(ty, SignatureKind::Construct)
            .is_empty()
        || !checker.get_index_infos_of_type_exported(ty).is_empty()
        || !checker.get_properties_of_type_exported(ty).is_empty()
    {
        return None;
    }
    let signatures = checker.get_signatures_of_type_exported(ty, SignatureKind::Call);
    let [signature] = signatures else {
        return None;
    };
    let signature = *signature;
    if !signature.type_parameters().is_empty()
        || signature.this_parameter().is_some()
        || signature
            .flags
            .get()
            .intersects(tsrs_checker::SignatureFlags::HasRestParameter)
    {
        return None;
    }
    let mut parameters = Vec::new();
    for (position, parameter) in signature.parameters().iter().copied().enumerate() {
        let name = parameter.name();
        let mut characters = name.chars();
        if !characters
            .next()
            .is_some_and(|first| first.is_ascii_alphabetic() || first == '_' || first == '$')
            || !characters.all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '$'))
        {
            return None;
        }
        // Why the signature and not the parameter's symbol: a default value makes it optional too.
        let optional = position >= signature.min_argument_count();
        let ty = checker.get_type_of_symbol_exported(parameter);
        parameters.push(Spelling::concat([
            Spelling::leaf(format!("{name}{}: ", if optional { "?" } else { "" }), true),
            write_spelling(checker, written_at, ty, state)?,
        ]));
    }
    let result = checker.get_return_type_of_signature_exported(signature);
    let result = if result.flags().intersects(TypeFlags::Void) {
        "void".into()
    } else {
        write_spelling(checker, written_at, result, state)?
    };
    Some(Spelling::concat([
        Spelling::syntax("("),
        Spelling::join(parameters, ", "),
        Spelling::syntax(") => "),
        result,
    ]))
}

/// An object literal type or a type literal written as a type literal: `{ a: number; b?: string }`.
/// A method or a function-typed property is written as a property whose type is the member's
/// function type: the record representation stores a capture-free function value for it. Call,
/// construct and index signatures, accessors without a plain value and complex signatures stay
/// unwritten.
fn write_literal(
    checker: &mut Checker,
    written_at: P<Node>,
    ty: P<Type>,
    state: &mut WriteState,
) -> Option<Spelling> {
    if state.expanding.contains(ty)
        || !ty.object_flags().intersects(ObjectFlags::Anonymous)
        || !ty
            .symbol()?
            .flags()
            .intersects(SymbolFlags::TypeLiteral | SymbolFlags::ObjectLiteral)
        || !checker
            .get_signatures_of_type_exported(ty, SignatureKind::Call)
            .is_empty()
        || !checker
            .get_signatures_of_type_exported(ty, SignatureKind::Construct)
            .is_empty()
        || !checker.get_index_infos_of_type_exported(ty).is_empty()
    {
        return None;
    }
    let mut members = Vec::new();
    for property in checker.get_properties_of_type_exported(ty).to_vec() {
        let name = property.name();
        let mut characters = name.chars();
        if !characters
            .next()
            .is_some_and(|first| first.is_ascii_alphabetic() || first == '_' || first == '$')
            || !characters.all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '$'))
            || !property.flags().intersects(
                SymbolFlags::Property
                    | SymbolFlags::Method
                    | SymbolFlags::GetAccessor
                    | SymbolFlags::SetAccessor,
            )
        {
            return None;
        }
        let field = checker.get_type_of_symbol_exported(property);
        let optional = property.flags().intersects(SymbolFlags::Optional);
        let readonly = checker.is_readonly_symbol_exported(property);
        members.push(Spelling::concat([
            Spelling::leaf(
                format!(
                    "{}{name}{}: ",
                    if readonly { "readonly " } else { "" },
                    if optional { "?" } else { "" }
                ),
                true,
            ),
            write_spelling(checker, written_at, field, state)?,
        ]));
    }
    (!members.is_empty()).then(|| {
        Spelling::concat([
            Spelling::syntax("{ "),
            Spelling::join(members, "; "),
            Spelling::syntax(" }"),
        ])
    })
}

/// The text of a type that can be written: a primitive keyword, `null`, `undefined`, a literal, or
/// an enum whose name means that enum where it is written.
fn nameless(checker: &mut Checker, written_at: P<Node>, ty: P<Type>) -> Option<String> {
    if ty.flags().intersects(TypeFlags::EnumLike) {
        return enum_text(checker, written_at, ty);
    }
    nameless_primitive(checker, ty)
}

/// An enum, or a member of one, as the checker prints it for the place it is written at: `E`,
/// `E.A`, or with the names an import or a namespace gives there (`S.A`, `N.E.A`). The first name
/// of that text is then resolved there, and the text is used only when it is the declaration the
/// enum's own path starts with: the enum, the namespace it is in, or an import of either.
/// Why the name is resolved although the printer chose it for that place: the printer falls back
/// to the declared name when it finds none that reaches the enum, and that name may mean another
/// declaration there.
fn enum_text(checker: &mut Checker, written_at: P<Node>, ty: P<Type>) -> Option<String> {
    let symbol = ty.symbol()?;
    let declared = if symbol.flags().intersects(SymbolFlags::EnumMember) {
        symbol.parent()?
    } else {
        symbol
    };
    if !declared.flags().intersects(SymbolFlags::Enum) {
        return None;
    }
    // The names the printer chose, read from the type node it prints and not from the printed
    // text: a member that is no identifier is an indexed access there, which is no path.
    let node = checker.type_to_type_node_ex(
        ty,
        Some(written_at),
        tsrs_checker::Flags::AllowUniqueESSymbolType
            | tsrs_checker::Flags::UseAliasDefinedOutsideCurrentScope
            | tsrs_checker::Flags::IgnoreErrors,
        tsrs_checker::InternalFlags::None,
        None,
    )?;
    if node.kind() != Kind::TypeReference {
        return None;
    }
    let mut written = Vec::new();
    entity_names(node.as_type_reference_node().type_name(), &mut written)?;
    let text = written.join(".");
    // The names from the first one to the enum.
    let path = if symbol == declared {
        &written[..]
    } else {
        written.split_last()?.1
    };
    let names: Vec<&str> = path.iter().map(String::as_str).collect();
    if names.is_empty() {
        return None;
    }
    // The declaration the first name must mean: as many parents above the enum as the path has
    // names before it. An import may give the first one another name.
    let mut first = declared;
    for (above, name) in names.iter().rev().enumerate() {
        if above > 0 {
            first = first.parent()?;
        }
        if above + 1 < names.len() && first.name() != *name {
            return None;
        }
    }
    // A name before a `.` is read as a namespace, the enum's own name alone as a type: a type
    // alias of that name hides the second and not the first.
    let meaning = if symbol == declared && names.len() == 1 {
        SymbolFlags::Type
    } else {
        SymbolFlags::Namespace
    };
    let found = checker.resolve_name_exported(names[0], written_at, meaning, false)?;
    let found = if found.flags().intersects(SymbolFlags::Alias) {
        checker.get_aliased_symbol(found)
    } else {
        found
    };
    if checker.get_merged_symbol_exported(found) != checker.get_merged_symbol_exported(first) {
        return None;
    }
    Some(text)
}

/// Whether `ty` is written as one of the keywords `number`, `string`, `boolean`, `null`,
/// `undefined`, `true` or `false`.
fn is_primitive_keyword(ty: P<Type>) -> bool {
    let flags = ty.flags();
    if flags.intersects(TypeFlags::BooleanLiteral) {
        return true;
    }
    if flags.intersects(TypeFlags::Literal) {
        // `1e309` has the literal type `Infinity`, which is written as `number`.
        return matches!(
            ty.as_literal_type().value(),
            Some(LiteralValue::Number(value)) if !value.0.is_finite()
        );
    }
    flags.intersects(
        TypeFlags::Number
            | TypeFlags::String
            | TypeFlags::Boolean
            | TypeFlags::Null
            | TypeFlags::Undefined,
    )
}

/// The identifiers of an entity name, left to right; `None` for anything else.
fn entity_names(name: P<Node>, names: &mut Vec<String>) -> Option<()> {
    match name.kind() {
        Kind::Identifier => names.push(name.text().to_owned()),
        Kind::QualifiedName => {
            let qualified = name.as_qualified_name();
            entity_names(qualified.left(), names)?;
            entity_names(qualified.right(), names)?;
        }
        _ => return None,
    }
    Some(())
}

/// The text of a type that needs no name.
pub fn nameless_primitive(checker: &mut Checker, ty: P<Type>) -> Option<String> {
    let flags = ty.flags();
    // `true` and `false` are not literal types with a value: the checker names them.
    if flags.intersects(TypeFlags::BooleanLiteral) {
        return Some(checker.type_to_string_exported(ty));
    }
    if flags.intersects(TypeFlags::Literal) {
        return Some(match ty.as_literal_type().value()? {
            // `1e309` has the literal type `Infinity`, which no type syntax writes: `number`
            // holds it, and widens no further than the primitive the value has.
            LiteralValue::Number(value) if !value.0.is_finite() => "number".to_owned(),
            LiteralValue::Number(value) => value.to_string(),
            LiteralValue::Boolean(_) => return None,
            LiteralValue::BigInt(value) => format!(
                "{}{}n",
                if value.negative { "-" } else { "" },
                if value.base10_value.is_empty() {
                    "0"
                } else {
                    value.base10_value
                }
            ),
            // Every unit that is not plain ASCII is escaped, which also writes a lone surrogate.
            LiteralValue::String(value) => {
                let mut text = String::from("\"");
                for unit in typeudon_semantics::constant::js_string_units(value.as_bytes()) {
                    match char::from_u32(u32::from(unit)) {
                        Some(character @ ' '..='~') if !matches!(character, '"' | '\\') => {
                            text.push(character);
                        }
                        _ => text.push_str(&format!("\\u{unit:04x}")),
                    }
                }
                text.push('"');
                text
            }
        });
    }
    [
        (TypeFlags::Number, "number"),
        (TypeFlags::String, "string"),
        (TypeFlags::Boolean, "boolean"),
        (TypeFlags::BigInt, "bigint"),
        (TypeFlags::Null, "null"),
        (TypeFlags::Undefined, "undefined"),
    ]
    .into_iter()
    .find(|(flag, _)| flags.intersects(*flag))
    .map(|(_, text)| text.to_owned())
}

/// The declarations the generating steps wrote into the checked text and recorded when they
/// wrote them: `behaviour_handles`, the declarations of the linked text whose values are behaviour
/// handles, and `instanceof`, the tests the inheritance
/// stage wrote. Why names: the stages between the writing step and this check move every span
/// but keep a name the writing step made fresh, which the checker resolves to the declaration. A check given
/// no record recognises no generated declaration, and a behaviour handle type or a generated
/// test call is then refused or left unfolded rather than taken for the compiler's own.
#[derive(Clone, Debug, Default)]
pub struct GeneratedNames {
    /// Outstanding authenticated source claims, supplied only to the final
    /// unchanged-text registration whose lowered bindings must prove them.
    pub deferred_reason_claims: Vec<crate::unsafe_assertions::DeferredReasonClaim>,
    /// Fresh module declarations allocated by held-call separation.
    pub bound_factories: HashSet<String>,
    /// Fresh declarations representing an authored mixed iterable, not ordinary array sources.
    pub mixed_iterable_carriers: HashSet<String>,
    pub original_classes: Vec<crate::shared::OriginalClassDeclaration>,
    pub linked_bindings: HashSet<String>,
    /// Exact initializer extents emitted by the shared local per-evaluation class rewrite.
    pub local_evaluation_initializers: HashSet<(u32, u32)>,
    /// Where the same rewrite wrote the object literal of each constructed instance without members.
    pub empty_instance_literals: HashSet<u32>,
    /// Whether the text is a program, set by the driver that compiles it. Only a program has
    /// declarations that nothing reaches; a fragment checked by itself runs nothing.
    pub whole_program: bool,
    /// The requested entry, only when the linker puts it in this file. A file with
    /// no authenticated entry keeps all its exported declarations.
    pub entry_behaviour: Option<String>,
    /// Whether the text joins several project files. Each file's stored Unity objects were then
    /// checked as written, so only the copies of generic declarations are left to check.
    pub linked_project: bool,
    /// The linked names of declarations whose values are behaviour handles.
    pub behaviour_handles: HashSet<String>,
    /// Whether the source may contain a helper that holds a behaviour (`behaviour_owner`),
    /// which needs the binding facts of `before_events`.
    pub record_behaviour_bindings: bool,
    /// The linked names of the interfaces that a serialized field holds handles of.
    pub handle_interfaces: HashSet<String>,
    /// The methods each class writes, by its linked name.
    pub behaviour_classes: HashMap<String, crate::shared::BehaviourClass>,
    /// The fresh helper prefix when the typed RegExp lowering is used instead of the text stages.
    pub regexp_prefix: Option<String>,
    /// The members of each flattened namespace, by the names the flattening gave them.
    pub namespace_members: Vec<Vec<String>>,
    /// The names written for the generated names that `nameof` may read, by the generated name.
    pub written_names: std::collections::HashMap<String, String>,
    /// The names of the matchers written for constant patterns, recorded by the generating step.
    pub regexp_matchers: HashSet<String>,
    /// The names the linked helper sources declare at the top level: compiler text, which the
    /// checker-backed queries over the whole program must not read as the author's.
    pub helper_declarations: HashSet<String>,
    /// The matcher helper declarations' names, recorded by the generating step.
    pub regexp_test: Option<String>,
    pub regexp_test_groups: Option<String>,
    pub regexp_at_start: Option<String>,
    pub regexp_match: Option<String>,
    pub regexp_match_groups: Option<String>,
    pub regexp_match_at_start: Option<String>,
    /// The helper that a write of a match beside its index, input and groups calls.
    pub regexp_held: Option<String>,
    pub regexp_match_first: Option<String>,
    pub regexp_match_first_optional: Option<String>,
    pub regexp_match_all: Option<String>,
    pub regexp_match_all_optional: Option<String>,
    pub regexp_match_all_starts: Option<String>,
    pub regexp_search: Option<String>,
    pub regexp_search_groups: Option<String>,
    pub regexp_replace: Option<String>,
    pub regexp_replace_groups: Option<String>,
    pub regexp_split: Option<String>,
    pub regexp_split_groups: Option<String>,
    pub regexp_replace_at_start: Option<String>,
    pub regexp_split_optional: Option<String>,
    pub regexp_find_all: Option<String>,
    /// The exact generated RegExp value helper class and method names, when the typed helper
    /// source links that class.
    pub regexp_value_class: Option<String>,
    pub regexp_value_test: Option<String>,
    pub regexp_value_exec: Option<String>,
    pub regexp_value_exec_index: Option<String>,
    pub regexp_value_replace_fn: Option<String>,
    pub regexp_value_replace_all_fn: Option<String>,
    pub regexp_value_last_index_write: Option<String>,
    pub regexp_value_replace: Option<String>,
    pub regexp_value_replace_all: Option<String>,
    pub regexp_value_split: Option<String>,
    pub regexp_value_match: Option<String>,
    pub regexp_value_match_global: Option<String>,
    pub regexp_value_match_all: Option<String>,
    pub regexp_value_search: Option<String>,
    /// The exact top-level names the checked regular-expression helper source declares.
    pub regexp_declarations: HashSet<String>,
}

/// Canonical minified text of one TypeScript type, for comparing instantiations.
pub fn canonical_type_key(text: &str) -> String {
    use oxc_allocator::Allocator;
    use oxc_ast::ast::{Statement, TSType};
    use oxc_ast_visit::{VisitMut, walk_mut};
    use oxc_codegen::{Codegen, CodegenOptions, Context, Gen};
    use oxc_parser::Parser;
    use oxc_span::{GetSpan, SourceType};

    struct Normalize;
    impl<'a> VisitMut<'a> for Normalize {
        fn visit_ts_type(&mut self, ty: &mut TSType<'a>) {
            walk_mut::walk_ts_type(self, ty);
        }
        fn visit_ts_union_type(&mut self, ty: &mut oxc_ast::ast::TSUnionType<'a>) {
            walk_mut::walk_ts_union_type(self, ty);
            ty.types.sort_by_key(|member| type_text(member));
        }
        fn visit_ts_intersection_type(&mut self, ty: &mut oxc_ast::ast::TSIntersectionType<'a>) {
            walk_mut::walk_ts_intersection_type(self, ty);
            ty.types.sort_by_key(|member| type_text(member));
        }
    }
    fn type_text(ty: &TSType<'_>) -> String {
        let mut codegen = Codegen::new().with_options(CodegenOptions::minify());
        ty.print(&mut codegen, Context::default());
        codegen.into_source_text()
    }
    let mut current = text.to_owned();
    loop {
        let allocator = Allocator::default();
        let wrapped = format!("type T = {current};");
        let parsed = Parser::new(&allocator, &wrapped, SourceType::ts()).parse();
        if !parsed.diagnostics.is_empty() {
            return current;
        }
        let mut program = parsed.program;
        let Some(Statement::TSTypeAliasDeclaration(alias)) = program.body.first_mut() else {
            return current;
        };
        if let TSType::TSParenthesizedType(paren) = &alias.type_annotation {
            let span = paren.type_annotation.span();
            current = wrapped[span.start as usize..span.end as usize].to_owned();
            continue;
        }
        Normalize.visit_ts_type(&mut alias.type_annotation);
        return type_text(&alias.type_annotation);
    }
}

/// The kind of generic template an instance request registers.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum InstanceKind {
    Function,
    Class,
    Interface,
    Method,
}

/// How a concrete template instance is named in its use sites, so a checker can obtain the
/// concrete checker type for each instantiation from the node the program already wrote.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InstanceUseKind {
    TypeReference,
    NewExpression,
    Heritage,
}

/// One use site of a concrete generic class or interface instantiation in the source, with the
/// instance whose declaration body encloses it (`None` for module-level uses).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InstanceUse {
    pub offset: SourceOffset,
    pub kind: InstanceUseKind,
    pub enclosing: Option<u32>,
}

/// One concrete instantiation of a generic class or interface template, as the environment
/// knows it before registration: its declaration, concrete identity, and the source uses that
/// let a registration checker materialize the concrete type.
#[derive(Clone, Debug)]
pub struct TemplateInstance {
    pub declaration: SourceOffset,
    pub kind: InstanceKind,
    pub instance: u32,
    pub uses: Vec<InstanceUse>,
    /// Canonical type-argument keys, one per template parameter.
    pub arguments: Vec<String>,
}

/// The instantiation environment of one program source. `items` names generic class and
/// interface instances; `method_uses` maps a generic method call's member name to its copy.
#[derive(Clone, Debug, Default)]
pub struct InstanceEnvironment {
    /// Direct caller sites selected by the generic copy plan. A nested
    /// invocation also needs its outer instance and is not a direct site.
    pub function_inputs: HashMap<u32, Vec<SourceOffset>>,
    pub items: Vec<TemplateInstance>,
    pub method_uses: HashMap<SourceOffset, u32>,
    pub method_declarations: HashMap<SourceOffset, u32>,
    /// A generic method called from inside another generic template instance: the enclosing
    /// instance number and call-site member offset resolve to the callee method instance.
    pub nested_method_uses: HashMap<(u32, SourceOffset), u32>,
    /// A call split into one method instance per key, by its member offset.
    pub correlated_uses: HashMap<SourceOffset, correlated_key_calls::CorrelatedCall<u32>>,
}

/// The copy selected for one member use, independent of which declaration
/// supplies its implementation.
#[derive(Clone, Copy)]
pub struct MethodUse {
    pub instance: Option<u32>,
}

impl InstanceEnvironment {
    pub fn method_use(&self, enclosing: Option<u32>, member: Option<SourceOffset>) -> MethodUse {
        // A call in a template can select a different copy in each enclosing
        // instance. A direct selection still applies without an enclosing site.
        let instance = member.and_then(|at| {
            enclosing
                .and_then(|outer| self.nested_method_uses.get(&(outer, at)))
                .or_else(|| self.method_uses.get(&at))
                .copied()
        });
        MethodUse { instance }
    }
}

impl MethodUse {
    pub fn copied_offset(self, authored: SourceOffset) -> Option<u32> {
        self.instance
            .map(|copy| crate::site::shift_offset(authored.0, copy))
    }

    pub fn checked_offset(self, authored: SourceOffset) -> u32 {
        self.copied_offset(authored)
            .unwrap_or_else(|| crate::site::checker_offset(authored.0))
    }
}

#[derive(Debug)]
pub struct SeparateCalls {
    pub bound_factories: Vec<String>,
    pub mixed_iterable_carriers: Vec<String>,
    pub text: String,
    pub copies: u32,
}

impl std::fmt::Display for SeparateCalls {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("checking distinct callable storage")
    }
}

impl std::error::Error for SeparateCalls {}

/// Added to what an instance's registration refuses, which names a function type as if the
/// language had no such type.
pub const INSTANCE_SIGNATURES_HINT: &str = "while compiling a copy of a generic declaration, which \
    knows the function types of the program and of its own declaration: if what is refused below \
    is a function type that the copy builds from its type arguments, write concrete types in place \
    of the type parameter";

/// A declaration whose checked type a scope instance overrides with the type of a type source
/// expression, for a copy whose declaration has a narrower type than the written one.
#[derive(Clone, Debug)]
pub struct DeclarationTypeOverride {
    /// The start of the declaration's name in the source.
    pub declaration: u32,
    /// The expression whose checked type is the declaration's type, or `undefined` when absent.
    pub type_source: Option<(u32, u32)>,
}

/// One registration of a range of the source under a fresh instance number, with the checker
/// facts it finds shifted into that instance's identity space.
#[derive(Clone, Debug)]
pub struct ScopeInstance {
    pub from: u32,
    pub to: u32,
    pub instance: u32,
    pub overrides: Vec<DeclarationTypeOverride>,
}

/// One instantiation of a generic declaration, named by the offset of its name.
#[derive(Clone, Debug)]
pub struct InstanceRequest {
    pub declaration: SourceOffset,
    /// The instantiation kind whose declaration `declaration` names.
    pub kind: InstanceKind,
    /// The type each type parameter is given: the offset of the name of the alias that the copy
    /// plan appended to the text for it.
    pub bindings: Vec<u32>,
}

/// What `check_instances` registered for one request.
pub struct CheckedInstance {
    pub instance: u32,
    /// The span of the generic function's declaration in the text.
    pub body: (u32, u32),
    pub facts: CheckedSource,
}

pub fn offset_of(node: P<Node>, source: &str) -> Option<u32> {
    let pos = node.global_pos()?;
    Some(tsrs_scanner::skip_trivia(source, pos))
}

/// The declaration that `request` names and the types that its bindings name.
fn find_instance_nodes(
    file: P<Node>,
    source: &str,
    request: &InstanceRequest,
) -> Option<(P<Node>, Vec<P<Node>>)> {
    let declaration_kind = match request.kind {
        InstanceKind::Function => Kind::FunctionDeclaration,
        InstanceKind::Class => Kind::ClassDeclaration,
        InstanceKind::Interface => Kind::InterfaceDeclaration,
        InstanceKind::Method => Kind::MethodDeclaration,
    };
    let mut nodes = Vec::new();
    collect_nodes(file, &mut nodes);
    let mut declaration = None;
    // Why by offset and not by the position in `bindings`: parameters given the same argument
    // are bound by one alias.
    let mut types: HashMap<u32, P<Node>> = HashMap::default();
    for node in nodes {
        if node.kind() != declaration_kind && node.kind() != Kind::TypeAliasDeclaration {
            continue;
        }
        let Some(at) = node.name().and_then(|name| offset_of(name, source)) else {
            continue;
        };
        if node.kind() == declaration_kind && at == request.declaration.0 {
            declaration = Some(node);
        } else if request.bindings.contains(&at)
            && let Some(ty) = node.type_node()
        {
            types.insert(at, ty);
        }
    }
    let types = request
        .bindings
        .iter()
        .map(|at| types.get(at).copied())
        .collect::<Option<_>>()?;
    Some((declaration?, types))
}

/// The types a generic declaration's type parameters read as in an instance's checker.
type InstanceBindings = Vec<(P<tsrs_ast::Symbol>, P<tsrs_checker::Type>)>;

/// Binds the type parameters of the declaration that `request` names, and gives its span.
/// Why the call is not resolved again: the plan settled the arguments, and the copy writes them.
fn bind_instance(
    checker: &mut Checker,
    file: P<Node>,
    source: &str,
    request: &InstanceRequest,
) -> Option<(InstanceBindings, (u32, u32))> {
    let (declaration, types) = find_instance_nodes(file, source, request)?;
    let declared = declaration.type_parameters();
    if types.len() != declared.len() {
        return None;
    }
    let mut bound = Vec::new();
    for (&parameter, ty) in declared.iter().zip(types) {
        let symbol = checker.get_symbol_at_location_exported(parameter.name()?)?;
        bound.push((symbol, checker.get_type_from_type_node_exported(ty)));
    }
    let span = offset_of(declaration, source).zip(declaration.global_end())?;
    Some((bound, span))
}

/// The value of a string or number literal type that is not an enum member. Why not enum
/// members: they print as `E.A`, which the copy of a function cannot write for its argument.
fn plain_literal(ty: P<Type>) -> Option<LiteralValue> {
    let flags = ty.flags();
    (flags.intersects(TypeFlags::StringLiteral | TypeFlags::NumberLiteral)
        && !flags.intersects(TypeFlags::EnumLiteral))
    .then(|| ty.as_literal_type().value())
    .flatten()
}

/// Whether a copy written with the text of `ty` holds the same type, with the answers already
/// given. Why kept: the records of a program share their parts (a value used twice in a literal),
/// so asking per path takes exponential time. A declaration whose instances grow never reaches an equal type.
fn writable_in(
    checker: &mut Checker,
    ty: P<Type>,
    expanding: &expanding_types::Expanding,
    known: &mut HashMap<P<Type>, bool>,
) -> bool {
    if expanding.contains(ty) {
        return false;
    }
    if let Some(&answer) = known.get(&ty) {
        return answer;
    }
    // Why `false` first: a record whose property has its own type is not written, and the walk
    // would not end.
    known.insert(ty, false);
    let answer = writable_uncached(checker, ty, expanding, known);
    known.insert(ty, answer);
    answer
}

fn writable_uncached(
    checker: &mut Checker,
    ty: P<Type>,
    expanding: &expanding_types::Expanding,
    known: &mut HashMap<P<Type>, bool>,
) -> bool {
    let flags = ty.flags();
    let intrinsic = [
        checker.number_type,
        checker.string_type,
        checker.get_big_int_type(),
        checker.get_null_type(),
        checker.get_undefined_type(),
        checker.void_type,
        checker.true_type,
        checker.get_true_type(),
        checker.false_type,
        checker.get_false_type(),
    ];
    if intrinsic.contains(&ty) || plain_literal(ty).is_some() {
        return true;
    }
    if flags.intersects(TypeFlags::Union) {
        return ty
            .types()
            .to_vec()
            .into_iter()
            .all(|member| writable_in(checker, member, expanding, known));
    }
    if checker.is_array_type_exported(ty) {
        return match crate::type_arguments(checker, ty) {
            [element] => {
                let element = *element;
                writable_in(checker, element, expanding, known)
            }
            _ => false,
        };
    }
    if record_declaration(checker, ty, expanding, known).is_some() {
        return true;
    }
    if let Some(arguments) = class_instantiation(checker, ty) {
        return arguments
            .into_iter()
            .all(|argument| writable_in(checker, argument, expanding, known));
    }
    flags.intersects(TypeFlags::Object)
        && ty.object_flags().intersects(ObjectFlags::ClassOrInterface)
        && ty.target().is_none_or(|target| target == ty)
        && ty.symbol().is_some()
}

/// The object literal or type literal an anonymous record type is written by, for a record of
/// properties, methods or accessors (no call, construct or index signature) whose property and
/// member types a written type holds too.
fn record_declaration(
    checker: &mut Checker,
    ty: P<Type>,
    expanding: &expanding_types::Expanding,
    known: &mut HashMap<P<Type>, bool>,
) -> Option<P<Node>> {
    if expanding.contains(ty)
        || ty.flags() != TypeFlags::Object
        || !ty.object_flags().intersects(ObjectFlags::Anonymous)
    {
        return None;
    }
    // Why an instantiation only through its alias: the literal written in a generic declaration
    // types with that declaration's own type parameters, which a copy of another one does not bind.
    let instantiated =
        ty.object_flags().intersects(ObjectFlags::Instantiated) || ty.target().is_some();
    let arguments = ty.alias().map_or(&[][..], |alias| alias.type_arguments());
    if (instantiated && arguments.is_empty())
        || !arguments
            .iter()
            .all(|&argument| writable_in(checker, argument, expanding, known))
    {
        return None;
    }
    let symbol = ty.symbol()?;
    if !symbol
        .flags()
        .intersects(SymbolFlags::TypeLiteral | SymbolFlags::ObjectLiteral)
        || !checker
            .get_signatures_of_type_exported(ty, tsrs_checker::SignatureKind::Call)
            .is_empty()
        || !checker
            .get_signatures_of_type_exported(ty, tsrs_checker::SignatureKind::Construct)
            .is_empty()
        || !checker.get_index_infos_of_type_exported(ty).is_empty()
    {
        return None;
    }
    let [declaration] = symbol.declarations()[..] else {
        return None;
    };
    if !matches!(
        declaration.kind(),
        Kind::TypeLiteral | Kind::ObjectLiteralExpression
    ) {
        return None;
    }
    let properties = checker.get_properties_of_type_exported(ty).to_vec();
    if properties.is_empty() {
        return None;
    }
    for property in properties {
        // Why a declaration: a property the checker adds when it widens a union of records has
        // none, and no literal of the program holds it.
        if !property.flags().intersects(
            SymbolFlags::Property
                | SymbolFlags::Method
                | SymbolFlags::GetAccessor
                | SymbolFlags::SetAccessor,
        ) || property.declarations().is_empty()
        {
            return None;
        }
        // Why refused: such a member is code of its literal, which the layout names, and a written
        // record stores a value in its place.
        if symbol.flags().intersects(SymbolFlags::ObjectLiteral)
            && (property.flags().intersects(SymbolFlags::Accessor)
                || property.flags().intersects(SymbolFlags::Method)
                    && !property
                        .declarations()
                        .iter()
                        .all(|&member| value_methods::is_value_method(checker, member)))
        {
            return None;
        }
        let field = checker.get_type_of_symbol_exported(property);
        // Why no literal type of an object literal: a contextual type decides whether a property
        // keeps its literal type, which the written record does not have.
        if expanding.contains(field)
            || (declaration.kind() == Kind::ObjectLiteralExpression
                && field.flags().intersects(TypeFlags::Literal))
            || (!writable_in(checker, field, expanding, known) && !function_member(checker, field))
        {
            return None;
        }
    }
    Some(declaration)
}

/// Whether `ty` is a function type with one plain signature, which a record can hold as a member.
fn function_member(checker: &mut Checker, ty: P<Type>) -> bool {
    let flags = ty.flags();
    flags == TypeFlags::Object
        && ty.object_flags().intersects(ObjectFlags::Anonymous)
        && ty.symbol().is_some_and(|symbol| {
            symbol
                .flags()
                .intersects(SymbolFlags::Function | SymbolFlags::Method | SymbolFlags::TypeLiteral)
        })
        && checker
            .get_signatures_of_type_exported(ty, tsrs_checker::SignatureKind::Call)
            .first()
            .is_some_and(|signature| {
                signature.type_parameters().is_empty() && signature.this_parameter().is_none()
            })
}

/// The type arguments of an instantiation of a generic class. Why only a class: an interface or
/// an alias has its own routes.
fn class_instantiation(checker: &mut Checker, ty: P<Type>) -> Option<Vec<P<Type>>> {
    if ty.flags() != TypeFlags::Object {
        return None;
    }
    let target = ty.target().filter(|&target| target != ty)?;
    if !ty.object_flags().intersects(ObjectFlags::Reference)
        || !target.object_flags().intersects(ObjectFlags::Class)
        || checker.is_array_type_exported(ty)
    {
        return None;
    }
    Some(crate::type_arguments(checker, ty).to_vec())
}

/// Whether every diagnostic is TS18048 on a match metadata read that the
/// typed lowering must either represent or refuse. A diagnostic's file is part
/// of the proof: an equal offset in another file is not the same read.
pub fn proved_metadata_optional_reads(program: &InputProgram, verdict: &Verdict) -> bool {
    let Some(file) = program.get_source_file(&input_path()) else {
        return false;
    };
    regexp_match::proved_metadata_diagnostics(
        program,
        &program.context,
        verdict
            .codes
            .iter()
            .zip(&verdict.offsets)
            .map(|(&code, &offset)| (file, code, offset)),
    )
}

pub fn instance_verdict(
    program: &InputProgram,
    source: &str,
    request: &InstanceRequest,
    verdict: std::rc::Rc<Verdict>,
) -> std::rc::Rc<Verdict> {
    let Some(file) = program.get_source_file(&crate::check::input_path()) else {
        return verdict;
    };
    let Some((start, end)) = find_instance_nodes(file.as_node(), source, request)
        .and_then(|(node, _)| Some((offset_of(node, source)?, node.global_end()?)))
    else {
        return verdict;
    };
    keep_verdict_within(&verdict, start, end)
}

/// Why diagnostics outside the instance's own declaration are dropped: an instance source
/// specializes that declaration's type parameters to concrete arguments, so callers written for
/// another instantiation of the same generic function no longer type-check against it. The
/// primary check already validated those callers against the generic declaration, and the
/// instance registers only facts inside this declaration.
fn keep_verdict_within(
    verdict: &std::rc::Rc<Verdict>,
    start: u32,
    end: u32,
) -> std::rc::Rc<Verdict> {
    let keep = |offset: &u32| *offset != u32::MAX && start <= *offset && *offset < end;
    let indices: Vec<usize> = verdict
        .offsets
        .iter()
        .enumerate()
        .filter_map(|(index, offset)| keep(offset).then_some(index))
        .collect();
    if indices.len() == verdict.offsets.len() {
        return verdict.clone();
    }
    let span = indices.first().map(|&index| {
        verdict
            .span
            .unwrap_or((verdict.offsets[index], verdict.offsets[index]))
    });
    std::rc::Rc::new(Verdict {
        span,
        messages: indices
            .iter()
            .map(|&index| verdict.messages[index].clone())
            .collect(),
        codes: indices.iter().map(|&index| verdict.codes[index]).collect(),
        offsets: indices
            .iter()
            .map(|&index| verdict.offsets[index])
            .collect(),
        arguments: verdict.arguments.clone(),
    })
}

pub enum RegistrationInstance<'a> {
    Generic {
        request: &'a InstanceRequest,
        number: u32,
        body: &'a mut (u32, u32),
    },
    Scope {
        from: u32,
        to: u32,
        instance: u32,
        overrides: Vec<DeclarationTypeOverride>,
    },
}

/// Finds the checker symbols and expression types for a scope's declaration overrides.
pub fn declaration_type_overrides(
    checker: &mut Checker,
    file: P<Node>,
    source: &str,
    overrides: &[DeclarationTypeOverride],
) -> Vec<(P<tsrs_ast::Symbol>, P<Type>)> {
    let mut nodes = Vec::new();
    collect_nodes(file, &mut nodes);
    let at_offset = |offset: u32| {
        nodes.iter().copied().find(|node| {
            offset_of(*node, source).is_some_and(|at| at == offset)
                && node
                    .global_pos()
                    .is_some_and(|pos| tsrs_scanner::skip_trivia(source, pos) == offset)
        })
    };
    overrides
        .iter()
        .filter_map(|override_| {
            let declaration = nodes.iter().copied().find(|node| {
                node.kind() == Kind::Identifier
                    && node.global_pos().is_some_and(|pos| {
                        tsrs_scanner::skip_trivia(source, pos) == override_.declaration
                    })
            })?;
            let symbol = checker.get_symbol_at_location_exported(declaration)?;
            let ty = match override_.type_source {
                Some((start, end)) => {
                    let node = at_offset(start).filter(|node| node.global_end() == Some(end))?;
                    let ty = checker.get_type_at_location(node);
                    checker.get_widened_literal_type_exported(ty)
                }
                None => checker.get_undefined_type(),
            };
            Some((symbol, ty))
        })
        .collect()
}

/// The checker of one instance of a generic, with what its type parameters are bound to there.
pub struct InstanceChecker {
    pub checker: Box<Checker>,
    /// The span of the generic declaration in the text.
    pub body: (u32, u32),
    /// The types that the instance's type parameters have.
    pub types: Vec<P<Type>>,
}

pub fn instance_checker(
    program: &InputProgram,
    file: P<tsrs_ast::SourceFile>,
    source: &str,
    request: &InstanceRequest,
    held: &[held_iterators::Planned],
) -> Result<InstanceChecker> {
    let mut body = None;
    let mut types = Vec::new();
    let checker = program.instance_checker(|checker| {
        let Some((mut bound, span)) = bind_instance(checker, file.as_node(), source, request)
        else {
            return Vec::new();
        };
        body = Some(span);
        types = bound.iter().map(|(_, ty)| *ty).collect();
        bound.extend(held_iterators::types(checker, held));
        bound
    });
    let Some(body) = body else {
        typeudon_hir::bail_unsupported!(
            "an instantiation of a generic whose type arguments cannot be bound in a checker of its own"
        );
    };
    Ok(InstanceChecker {
        checker,
        body,
        types,
    })
}

/// Record the current checker's exact behaviour declarations and original nominal lineage facts.
pub fn record_source_behaviour_facts(
    checker: &mut Checker,
    input: &source::SourceInventory<'_>,
    host: &host_registry::HostRegistry,
    generated: &GeneratedNames,
    primary: bool,
    checked: &mut CheckedSource,
) {
    checked
        .behaviour_classes
        .clone_from(&host.native.behaviour_classes);
    checked.object_facts.written_behaviours =
        host.host
            .written_behaviours(checker, &input.source_nodes, input.text);
    checked.object_facts.class_bases =
        inheritance::class_bases(checker, &input.source_nodes, input.text);
    if primary {
        checked.nominal_behaviours =
            nominal_behaviours::collect(checker, &input.source_nodes, input.text, host, generated);
    }
}

pub fn prepare_held_iterators(
    program: &InputProgram,
    ctx: &Context,
    file: P<tsrs_ast::SourceFile>,
    source: &str,
    checked: &mut CheckedSource,
) -> Result<Vec<held_iterators::Planned>> {
    // Why for each registration: an instance of a generic function is checked by a checker of its
    // own, which reads the variables of the body by the types it is given.
    let held = held_iterators::plan(
        &mut program.get_type_checker_for_file(ctx, file),
        program,
        file.as_node(),
        source,
        &mut checked.held_iterators.looped,
        &mut checked.held_iterators.method_calls,
    )?;
    held_iterators::refuse_awaited(
        &mut program.get_type_checker_for_file(ctx, file),
        file.as_node(),
        source,
        &checked.held_iterators.looped,
    )?;
    checked
        .held_iterators
        .received
        .extend(held_iterators::received(&held, source));
    checked
        .held_iterators
        .unread
        .extend(held_iterators::unread(&held, source));
    instance_flow::record_generator_reach(
        &mut program.get_type_checker_for_file(ctx, file),
        file.as_node(),
        source,
        &mut checked.held_iterators.generator_reach,
    );
    Ok(held)
}

pub fn evaluate_and_collect_names(
    checker: &mut Checker,
    file: P<Node>,
    input: &mut source::SourceInventory,
    generated: &GeneratedNames,
    checked: &mut CheckedSource,
    can_evaluate: bool,
) -> Result<()> {
    if can_evaluate {
        let carried = checked.object_facts.record_seed.as_ref();
        input.evaluated = match carried.and_then(|seed| seed.evaluated.clone()) {
            Some(evaluated) => evaluated,
            None => {
                let mut evaluation = evaluation_of(checker, &input.source_nodes, file, generated);
                evaluation.evaluate(checker, file)?;
                std::sync::Arc::new(evaluation.evaluated(input.text))
            }
        };
        input.installed_private_fields = input
            .evaluated
            .installed_private_fields(&input.source_nodes, input.text);
    }
    let nameof_error = nameof::collect(
        checker,
        &input.nodes,
        input.text,
        &generated.written_names,
        checked,
    )
    .err();
    if can_evaluate && let Some(error) = nameof_error {
        return Err(error);
    }
    Ok(())
}

/// A module evaluation of `nodes` that has not run yet.
fn evaluation_of(
    checker: &mut Checker,
    nodes: &[P<Node>],
    file: P<Node>,
    generated: &GeneratedNames,
) -> module_evaluation::Evaluation {
    let mut evaluation = module_evaluation::Evaluation::default();
    evaluation.collect(checker, nodes, file);
    evaluation.collect_namespaces(checker, file, &generated.namespace_members);
    evaluation
}

/// The project methods that the conversions to text of this registration run.
pub fn collect_conversions(
    checker: &mut Checker,
    file: P<Node>,
    source: &str,
    input: &source::SourceInventory,
    host: &host_registry::HostRegistry,
    checked: &CheckedSource,
) -> module_evaluation::Conversions {
    let mut evaluation = module_evaluation::Evaluation::default();
    evaluation.collect(checker, &input.source_nodes, file);
    let own = match crate::site::active_instance_number() {
        Some(_) => &input.registered_nodes,
        None => &input.source_nodes,
    };
    evaluation.collect_text_calls(own, source, checked);
    evaluation.collect_json_calls(
        checker,
        own,
        &host.library.json_stringify_declarations,
        source,
        checked,
    );
    evaluation.conversions(source)
}

/// Evaluates the module with the project methods that `conversions` run.
/// Why a second walk: which conversions run a project `toString` is a fact of registration, and
/// registration relies on the first walk having refused what it cannot lay out.
pub fn evaluate_conversions(
    checker: &mut Checker,
    file: P<Node>,
    nodes: &[P<Node>],
    source: &str,
    generated: &GeneratedNames,
    conversions: &module_evaluation::Conversions,
) -> Result<()> {
    if conversions.is_empty() {
        return Ok(());
    }
    let mut evaluation = evaluation_of(checker, nodes, file, generated);
    evaluation.take_conversions(nodes, source, conversions);
    evaluation.evaluate(checker, file)
}

/// What the registration of the whole text proves for its instances (`records::RecordSeed`).
pub struct Verdicts {
    pub slot_zero: Option<exec_slot_zero::Carried>,
}

/// Collects the facts the post-registration passes read from one checked source.
pub fn collect_registration_facts(
    checker: &mut Checker,
    source: &str,
    input: &source::SourceInventory<'_>,
    nodes: &[P<Node>],
    records: &records::Records,
    strict: &strict_reads::Strict,
    checked: &mut CheckedSource,
) -> Verdicts {
    let source_nodes = &input.source_nodes[..];
    rest_tuples::collect(checker, nodes, source, checked);
    bigint_operations::collect(checker, nodes, checked);
    number_text::collect(checker, nodes, source, records, checked);
    throwing_operations::collect(nodes, source, checked);
    checked.object_facts.declares_conversion_members =
        called_body::declares_conversion_member(nodes);
    absent_values::collect(checker, nodes, source, checked);
    type_predicates::collect_values(checker, nodes, source, checked);
    let slot_zero = exec_slot_zero::collect(checker, nodes, source_nodes, source, checked, records);
    array_calls::collect(checker, nodes, source, checked);
    tuple_rows::collect(checker, nodes, source, strict, checked);
    absent_values::collect_narrowed_parameters(
        checker,
        nodes,
        input.ordered_source(),
        source_nodes,
        source,
        checked,
    );
    Verdicts { slot_zero }
}

/// The typed RegExp lowering reads the ES2018 match-array `groups` member itself; other
/// programs keep the narrower default library so an unlowered operation stays a diagnostic.
pub fn registration_extra_libs(generated: &GeneratedNames) -> &'static [&'static str] {
    if generated.regexp_prefix.is_some() {
        &[
            "lib.es2018.regexp.d.ts",
            "lib.es2024.regexp.d.ts",
            "lib.es2020.string.d.ts",
            "lib.es2020.symbol.wellknown.d.ts",
        ]
    } else {
        &[]
    }
}

pub fn collect_behaviour_views(
    program: &tsrs_compiler::Program,
    file: P<Node>,
    source: &str,
    checker: &mut Checker,
    checked: &mut CheckedSource,
) -> Result<()> {
    let handle_names: HashSet<String> = checked
        .generated
        .handle_interfaces
        .iter()
        .cloned()
        .collect();
    let borrowed: std::collections::HashSet<&str> =
        handle_names.iter().map(String::as_str).collect();
    checked.behaviour_views = behaviour_views::collect(
        checker,
        program,
        file,
        source,
        &borrowed,
        &checked.object_facts.written_behaviours,
    )?;
    Ok(())
}

pub fn plan_sub_behaviour_helpers(
    source: &str,
    primary: bool,
    checked: &mut CheckedSource,
) -> Result<()> {
    if primary {
        checked.sub_behaviour_helpers = sub_behaviour_helpers::plan(source, checked)?;
    }
    Ok(())
}

/// The refusal of `any`, quoting `node` from `source`, its text, where the caller holds it.
fn any_refusal(source: &str, node: P<Node>) -> anyhow::Error {
    let span = node
        .global_pos()
        .map(|pos| tsrs_scanner::skip_trivia(source, pos))
        .zip(node.global_end())
        .filter(|(start, end)| source.get(*start as usize..*end as usize).is_some());
    let origin = span
        .map(|(start, end)| typeudon_hir::Origin { start, end })
        .unwrap_or_default();
    let written = span
        .and_then(|(start, end)| source.get(start as usize..end as usize))
        .map_or_else(String::new, |written| format!("`{written}`: "));
    typeudon_hir::Unsupported::reject_at(
        origin,
        format!(
            "{written}any types are unsupported in project source. Use a concrete type or declare `unknown` and narrow the value before use (for example, with `typeof`)"
        ),
    )
}

/// The reason for an `Array(n)` that names no element type.
pub const UNTYPED_ARRAY_CALL: &str = "Array called without a type argument makes an any[] whose element type is unknown; write Array<T>(length) or new Array<T>(length)";

pub use unity_storage::{UseSites as UnityUseSites, validate as validate_unity_storage};

/// The nodes of the declarations a program reaches, for a plan made from the text before its
/// registration: a call that only unreached code writes must not ask for a generic copy.
pub fn reached_nodes(
    checker: &mut Checker,
    nodes: &[P<Node>],
    file: P<Node>,
    source: &str,
) -> Vec<P<Node>> {
    let unreached = reached_declarations::unreached(
        checker,
        nodes,
        file,
        source,
        &HashSet::default(),
        &Default::default(),
        None,
    );
    source::outside_removed(
        nodes,
        &[],
        |node| unreached.contains_key(&node),
        &HashSet::default(),
    )
    .1
}

pub fn validate_source_types(checker: &mut Checker, nodes: &[P<Node>], source: &str) -> Result<()> {
    validate_source_types_except(checker, nodes, nodes, source, &HashSet::default())
}

/// What `validate_source_types_except` asks of one node.
fn validate_node_types(
    checker: &mut Checker,
    node: P<Node>,
    declared: &HashSet<P<Node>>,
    source: &str,
    owners: &HashSet<SourceOffset>,
) -> Result<()> {
    if node.kind() == Kind::AnyKeyword {
        return Err(any_refusal(source, node));
    }
    // Before the early return below: `asserts value` names no type.
    type_predicates::refuse_unproven(checker, node)?;
    let Some(target) = node.type_node() else {
        return Ok(());
    };
    let flags = checker.get_type_at_location(target).flags();
    if flags.intersects(TypeFlags::Any) {
        return Err(any_refusal(source, target));
    }
    if matches!(
        node.kind(),
        Kind::AsExpression | Kind::TypeAssertionExpression
    ) && flags.intersects(TypeFlags::Unknown)
        && !node.global_pos().is_some_and(|pos| {
            owners.contains(&SourceOffset(tsrs_scanner::skip_trivia(source, pos)))
        })
    {
        typeudon_hir::bail_unsupported!(
            "`as unknown` is unsupported: remove the assertion and declare the value with the type you mean"
        );
    }
    // A user-written type predicate's body is not checked by TypeScript, so narrowing a value
    // to a record whose member is a function value cannot prove the stored function has the
    // narrowed signature. Function-type targets keep their existing diagnostics from the
    // function-value paths; only records that gain a callable field are refused here.
    if node.kind() == Kind::TypePredicate
        && let Some(narrowed) = node.type_node()
    {
        let narrowed = checker.get_type_at_location(narrowed);
        if type_has_callable_record_field(checker, narrowed, declared, 0) {
            typeudon_hir::bail_unsupported!(
                "a type predicate cannot narrow to a record with a function-valued member: TypeScript does not check the predicate body, so a function of another signature could reach the call"
            );
        }
    }
    Ok(())
}

/// `validate_source_types` for a text in which `behaviour_owner` wrote the `this as unknown` at
/// each of `owners`: that one names the running program, which the author's own assertion cannot.
pub fn validate_source_types_except(
    checker: &mut Checker,
    nodes: &[P<Node>],
    judged: &[P<Node>],
    source: &str,
    owners: &HashSet<SourceOffset>,
) -> Result<()> {
    let declared: HashSet<P<Node>> = nodes.iter().copied().collect();
    for &node in judged {
        validate_node_types(checker, node, &declared, source, owners)
            .map_err(|error| crate::files::at_node(error, node))?;
    }
    Ok(())
}

/// Whether `ty` is a function value or a record/interface with a member whose type is one,
/// descending only into project-declared record members.
fn type_holds_function_value(
    checker: &mut Checker,
    ty: P<Type>,
    declared: &HashSet<P<Node>>,
    depth: u32,
) -> bool {
    if depth > 16 {
        return false;
    }
    if ty.flags() == TypeFlags::Union || ty.flags() == TypeFlags::Intersection {
        return ty
            .types()
            .iter()
            .any(|member| type_holds_function_value(checker, *member, declared, depth + 1));
    }
    if !checker
        .get_signatures_of_type_exported(ty, SignatureKind::Call)
        .is_empty()
    {
        return true;
    }
    if ty.flags() != TypeFlags::Object
        || ty
            .object_flags()
            .intersects(ObjectFlags::Reference | ObjectFlags::Mapped)
    {
        return false;
    }
    let properties = checker.get_properties_of_type_exported(ty).to_vec();
    properties.iter().any(|property| {
        let declarations = property.declarations();
        let method_signature = declarations.iter().all(|declaration| {
            declaration.kind() == Kind::MethodSignature
                && declaration
                    .parent()
                    .is_some_and(|parent| parent.kind() == Kind::InterfaceDeclaration)
        });
        !declarations.is_empty()
            && !method_signature
            && declarations
                .iter()
                .all(|declaration| declared.contains(declaration))
            && {
                let field = checker.get_type_of_symbol_exported(*property);
                type_holds_function_value(checker, field, declared, depth + 1)
            }
    })
}

/// Whether `ty` is a record/interface with a project-declared member whose type is a function
/// value (or itself such a record), without treating a bare function type as a record.
fn type_has_callable_record_field(
    checker: &mut Checker,
    ty: P<Type>,
    declared: &HashSet<P<Node>>,
    depth: u32,
) -> bool {
    if depth > 16 {
        return false;
    }
    if ty.flags() == TypeFlags::Union || ty.flags() == TypeFlags::Intersection {
        return ty
            .types()
            .iter()
            .any(|member| type_has_callable_record_field(checker, *member, declared, depth + 1));
    }
    if ty.flags() != TypeFlags::Object
        || ty
            .object_flags()
            .intersects(ObjectFlags::Reference | ObjectFlags::Mapped)
    {
        return false;
    }
    let properties = checker.get_properties_of_type_exported(ty).to_vec();
    properties.iter().any(|property| {
        let declarations = property.declarations();
        let method_signature = declarations.iter().all(|declaration| {
            declaration.kind() == Kind::MethodSignature
                && declaration
                    .parent()
                    .is_some_and(|parent| parent.kind() == Kind::InterfaceDeclaration)
        });
        !declarations.is_empty()
            && !method_signature
            && declarations
                .iter()
                .all(|declaration| declared.contains(declaration))
            && {
                let field = checker.get_type_of_symbol_exported(*property);
                type_holds_function_value(checker, field, declared, depth + 1)
            }
    })
}

/// What the check of the source says of a tag's strings parameter. Whether anything changes the
/// array is asked of the lowered program (`ModuleOrigins::frozen`), for the body that
/// `CalledBodies` proves the template runs.
pub fn validate_tag_strings(checker: &mut Checker, nodes: &[P<Node>]) -> Result<()> {
    let mut calls = called_body::CalledBodies::default();
    for &tagged in nodes {
        if tagged.kind() != Kind::TaggedTemplateExpression {
            continue;
        }
        let Some(body) = calls.of(checker, nodes, tagged) else {
            typeudon_hir::bail_unsupported!(
                "the function a tagged template runs is not known, so what it does with the strings array is not either"
            );
        };
        let Some(&parameter) = body
            .parameters()
            .iter()
            .find(|&&parameter| !tsrs_ast::is_this_parameter(parameter))
        else {
            continue;
        };
        // Why: a rest parameter holds the strings array in an array, whose elements are read.
        typeudon_hir::ensure_supported!(
            parameter
                .as_parameter_declaration()
                .dot_dot_dot_token()
                .is_none(),
            "a tag cannot take its strings array in a rest parameter"
        );
        let Some(name) = parameter.name() else {
            continue;
        };
        let declared = checker.get_type_at_location(name);
        typeudon_hir::ensure_supported!(
            checker
                .get_property_of_type_exported(declared, "raw")
                .is_none(),
            "a tag cannot declare the `raw` strings of TemplateStringsArray: only the cooked strings are passed"
        );
    }
    Ok(())
}

/// `Promise.prototype.then` and `catch` as the default library declares them: the only handlers
/// whose identity authenticates a call as the host's. `library` is the default library file.
pub fn promise_handler_declarations(library: P<Node>) -> (Option<P<Node>>, Option<P<Node>>) {
    let (mut then, mut catch) = (None, None);
    library.for_each_child(&mut |node| {
        if node.kind() == Kind::InterfaceDeclaration
            && node.name().is_some_and(|name| name.text() == "Promise")
        {
            let method = |wanted: &str| {
                node.as_interface_declaration()
                    .members()
                    .nodes()
                    .iter()
                    .copied()
                    .find(|member| {
                        member.kind() == Kind::MethodSignature
                            && member.name().is_some_and(|name| name.text() == wanted)
                    })
            };
            then = method("then");
            catch = method("catch");
        }
        false
    });
    (then, catch)
}

/// Host declarations that authenticate a serialized field and the class that owns it.
#[derive(Clone, Copy)]
pub struct HostBehaviour {
    pub serialize_field: Option<P<Node>>,
    pub sub_behaviour: Option<P<Node>>,
    pub owner: Option<P<Node>>,
    pub udon_behaviour: Option<P<Node>>,
    pub type_udon_behaviour: Option<P<Node>>,
}

/// Whether a checker file name is the host declaration `name` at the root of the file system; on
/// Windows the root is the drive of the entry.
pub fn is_host_file(file_name: &str, name: &str) -> bool {
    file_name
        .strip_suffix(name)
        .and_then(|root| root.strip_suffix('/'))
        .is_some_and(|root| root.is_empty() || (root.len() == 2 && root.ends_with(':')))
}

impl HostBehaviour {
    /// The decorators a field is assigned through by the Inspector or the importer.
    pub fn serializing(&self) -> Vec<P<Node>> {
        self.serialize_field
            .into_iter()
            .chain(self.sub_behaviour)
            .chain(self.owner)
            .collect()
    }
}

pub fn host_behaviour(program: &tsrs_compiler::Program) -> HostBehaviour {
    let mut nodes = Vec::new();
    // A single source names the host file `/udon.d.ts`; a linked project, `/__typeudon_host.d.ts`.
    for host in program.get_source_files().iter().filter(|file| {
        ["udon.d.ts", "__typeudon_host.d.ts"]
            .iter()
            .any(|name| is_host_file(file.file_name(), name))
    }) {
        collect_nodes(host.as_node(), &mut nodes);
    }
    let find = |kind: Kind, wanted: &str| {
        nodes.iter().copied().find(|node| {
            node.kind() == kind && node.name().is_some_and(|name| name.text() == wanted)
        })
    };
    HostBehaviour {
        serialize_field: find(Kind::FunctionDeclaration, "SerializeField"),
        sub_behaviour: find(Kind::FunctionDeclaration, "SubBehaviour"),
        owner: find(Kind::FunctionDeclaration, "Owner"),
        udon_behaviour: find(Kind::FunctionDeclaration, "UdonBehaviour"),
        type_udon_behaviour: nodes
            .iter()
            .copied()
            .find(|&node| host_registry::is_behaviour_base(node)),
    }
}

/// The `GetComponent` overload of the host's `GameObject` whose type parameter is bounded by
/// `TypeUdonBehaviour`, found from the checked program: the declaration a call has to resolve to
/// for its type argument to name a behaviour that is looked up.
pub fn behaviour_lookup_declarations(program: &tsrs_compiler::Program) -> Vec<P<Node>> {
    let mut nodes = Vec::new();
    for host in program.get_source_files().iter().filter(|file| {
        ["udon.d.ts", "__typeudon_host.d.ts"]
            .iter()
            .any(|name| is_host_file(file.file_name(), name))
    }) {
        collect_nodes(host.as_node(), &mut nodes);
    }
    nodes
        .into_iter()
        .filter(|node| {
            node.kind() == Kind::MethodDeclaration
                && node.name().is_some_and(|name| {
                    name.kind() == Kind::Identifier && name.text() == "GetComponent"
                })
                && node.parent().is_some_and(|class| {
                    class.kind() == Kind::ClassDeclaration
                        && class.name().is_some_and(|name| name.text() == "GameObject")
                })
                && node.type_parameters().iter().any(|parameter| {
                    parameter
                        .as_type_parameter_declaration()
                        .constraint()
                        .is_some_and(|constraint| {
                            constraint.kind() == Kind::TypeReference
                                && constraint.as_type_reference_node().type_name().text()
                                    == "TypeUdonBehaviour"
                        })
                })
        })
        .collect()
}

/// Whether anything writes `node`, an access or a name.
pub fn is_written(node: P<Node>) -> bool {
    value_flow::written_by(node).is_some()
}

pub fn collect_nodes(node: P<Node>, nodes: &mut Vec<P<Node>>) {
    nodes.push(node);
    node.for_each_child(&mut |child| {
        collect_nodes(child, nodes);
        false
    });
}

type Declarations = Rc<[P<Node>]>;

thread_local! {
    // The interface and variable declarations of each library file, in source order. The host
    // registry looks a few dozen declarations up by name in every default library, and walking
    // all of a library's nodes for each lookup was most of the time of compiling a small
    // program. Not a field of the registry: the readers take a file node, and other
    // authentications read the same libraries. A program lives on one thread.
    static LIBRARY_DECLARATIONS: RefCell<HashMap<P<Node>, Declarations>> = RefCell::default();
}

/// Drops the remembered declarations; the program that owns them is about to be freed.
pub fn forget_library_declarations() {
    // `try_with`: a program kept in a thread-local is freed while the thread exits.
    let _ = LIBRARY_DECLARATIONS.try_with(|libraries| libraries.borrow_mut().clear());
}

/// The interface and variable declarations anywhere in the library file `lib`, in source order.
fn library_declarations(lib: P<Node>) -> Declarations {
    if let Some(known) =
        LIBRARY_DECLARATIONS.with(|libraries| libraries.borrow().get(&lib).cloned())
    {
        return known;
    }
    let mut nodes = Vec::new();
    collect_nodes(lib, &mut nodes);
    nodes.retain(|node| {
        matches!(
            node.kind(),
            Kind::InterfaceDeclaration | Kind::VariableDeclaration
        )
    });
    let declarations: Declarations = nodes.into();
    LIBRARY_DECLARATIONS
        .with(|libraries| libraries.borrow_mut().insert(lib, Rc::clone(&declarations)));
    declarations
}

impl CheckedSource {
    /// Exclude source nodes carrying a native integer conversion from ordinary JS constant
    /// evaluation. The closed/leaf-aware evaluator separately excludes typed wrappers and
    /// establishes the actual ordinary value; this predicate is not a value proof by itself.
    pub fn ordinary_source_constant_operand(&self, node: &oxc_ast::ast::Expression<'_>) -> bool {
        let site = crate::site::Site::of_oxc_expr(node);
        let literals = &self.literals;
        !literals.udon_byte_literals.contains_key(&site)
            && !literals.udon_int_literals.contains_key(&site)
            && !literals.udon_long_literals.contains_key(&site)
            && !literals.udon_uint_literals.contains_key(&site)
            && !literals.udon_ulong_literals.contains_key(&site)
            && !self.host_calls.bigint_udon_int_casts.contains(&site)
            && !self.host_calls.widened_integers.contains(&site)
    }

    /// The class of the projected behaviour `identity`. Why this record and not an interner
    /// keyed by the name alone: a handle looked up as `C` must have the type of the class the
    /// check registered for this program, which lists the interfaces it implements, and another
    /// program may give the same name to another class.
    pub fn behaviour_class(&self, identity: &str) -> &'static ExternalClass {
        self.behaviour_classes
            .get(identity)
            .copied()
            .expect("the check registers the class of every behaviour the lowering names")
    }
}
