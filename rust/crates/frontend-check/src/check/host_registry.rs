//! Authenticated host and default-library identities, grouped by capability family.
use super::registration::SymbolAt;
use super::source::SourceInventory;
use super::*;
use crate::hir::{
    ByRefResult, ExternalAccess, ExternalClass, ExternalMember, ExternalType, HostEnum,
};

mod native;
pub(crate) use native::is_handle_declaration;
mod tables;
use tables::*;

/// Only the whole, unmerged host enum in its selected constructor parameter
/// may receive a code outside the declared members. Letting the assertion
/// escape would also grant the checker's exhaustive member narrowing.
pub(crate) fn signed_enum_operand(
    checker: &mut Checker,
    assertion: P<Node>,
    target: P<Type>,
    host: &str,
) -> bool {
    let arg = wrappers::outer(assertion, wrappers::PARENTHESES);
    let Some(call) = arg.parent().filter(|n| n.kind() == Kind::NewExpression) else {
        return false;
    };
    let trusted =
        |node| tsrs_ast::get_source_file_of_node(node).is_some_and(|file| file.file_name() == host);
    let Some(symbol) = target.symbol() else {
        return false;
    };
    let [declaration] = symbol.declarations() else {
        return false;
    };
    if call.arguments() != [arg]
        || declaration.kind() != Kind::EnumDeclaration
        || !trusted(*declaration)
        || checker.get_declared_type_of_symbol_exported(symbol) != target
        || !declaration.name().is_some_and(|name| {
            ENUM_TYPES.iter().any(|(declared, udon)| {
                name.text() == *declared && typeudon_externs::signed_enum_domain(udon)
            })
        })
    {
        return false;
    }
    let signature = checker.get_resolved_signature_exported(call);
    signature.declaration().is_some_and(trusted)
        && matches!(signature.parameters(), [parameter] if element_types::symbol_type(checker, *parameter) == target)
}

/// The default libraries that declare collection interfaces and constructors in this program.
fn collection_libraries(
    program: &tsrs_compiler::Program,
) -> impl Iterator<Item = P<tsrs_ast::SourceFile>> + '_ {
    [
        "lib.es2015.collection.d.ts",
        "lib.es2015.iterable.d.ts",
        "lib.es2015.symbol.wellknown.d.ts",
    ]
    .into_iter()
    .filter_map(|library| {
        let path = format!("{}/{}", bundled::lib_path(), library);
        program
            .get_source_file(&path)
            .filter(|lib| program.is_source_file_default_library(lib.path()))
    })
}

/// The canonical Set declaration in one checked program, or no authority for a merged declaration.
pub struct CheckedLibrarySet([Option<P<Type>>; 2]);

/// What a step of the iterator that an array method of the iterable library returns gives, by
/// the declared result: the method takes nothing and returns an iterator of a number (the keys),
/// of a tuple (the entries) or of the element type (the values).
pub(super) fn array_iteration(method: P<Node>) -> Option<crate::check::ArrayIteration> {
    method
        .name()
        .filter(|name| name.kind() == Kind::Identifier)?;
    if !method.parameters().is_empty() {
        return None;
    }
    let result = method.type_node()?;
    if result.kind() != Kind::TypeReference {
        return None;
    }
    let [step] = result.type_arguments() else {
        return None;
    };
    Some(match step.kind() {
        Kind::NumberKeyword => crate::check::ArrayIteration::Keys,
        Kind::TupleType => crate::check::ArrayIteration::Entries,
        _ => crate::check::ArrayIteration::Values,
    })
}

impl CheckedLibrarySet {
    pub fn new(program: &tsrs_compiler::Program, checker: &mut Checker) -> Self {
        let mut declarations = maps::Declarations::named(maps::Collection::Set);
        for lib in collection_libraries(program) {
            declarations.collect(lib.as_node());
        }
        // The project uses the authored lib list (ESNext by default). Its Set can
        // include extra bundled declarations, not just the post-link collection APIs.
        let bundled_prefix = format!("{}/", bundled::lib_path());
        let targets = declarations.targets_with(checker, |node| {
            matches!(
                node.kind(),
                Kind::InterfaceDeclaration | Kind::VariableDeclaration
            ) && tsrs_ast::get_source_file_of_node(node).is_some_and(|source| {
                source.file_name().starts_with(&bundled_prefix)
                    && program.is_source_file_default_library(source.path())
            })
        });
        Self(targets)
    }

    pub fn element(&self, checker: &mut Checker, ty: P<Type>) -> Option<P<Type>> {
        maps::set_element(checker, ty, self.0)
    }
}

/// Whether a declaration belongs to the injected host file, independent of
/// which source/project checker is asking.
pub(super) fn is_host_declaration(declaration: P<Node>) -> bool {
    tsrs_ast::get_source_file_of_node(declaration).is_some_and(|file| {
        ["udon.d.ts", "__typeudon_host.d.ts"]
            .iter()
            .any(|name| super::is_host_file(file.file_name(), name))
    })
}

/// The injected host base, not an authored class with the same spelling.
pub(super) fn is_behaviour_base(node: P<Node>) -> bool {
    node.kind() == Kind::ClassDeclaration
        && matches!(
            node.name().map(|name| name.text()),
            Some("TypeUdonBehaviour")
        )
        && is_host_declaration(node)
}

#[derive(Default)]
pub struct HostDeclarations {
    pub trusted: Vec<(P<Node>, HostSymbol)>,
    pub converter_methods: Vec<(P<Node>, UdonConverter)>,
    /// `numberToUdonLong` (false) and `numberToUdonULong` (true), folded while lowering.
    pub number_long_methods: Vec<(P<Node>, bool)>,
}
impl HostDeclarations {
    /// The host capability that `symbol` is, through any import alias.
    pub fn identity(
        &self,
        checker: &mut Checker,
        mut symbol: P<tsrs_ast::Symbol>,
    ) -> Option<HostSymbol> {
        if symbol.flags().contains(tsrs_ast::SymbolFlags::Alias) {
            symbol = checker.get_aliased_symbol(symbol);
        }
        // A merged declaration must not inherit the host capability merely by sharing its name
        // or its module specifier. `DataToken` is a type and a value of one name: every
        // declaration must be trusted as the same capability.
        let declarations = symbol.declarations();
        let (_, host_symbol) = declarations
            .first()
            .and_then(|first| self.trusted.iter().find(|(seed, _)| seed == first))?;
        declarations
            .iter()
            .all(|declaration| {
                self.trusted
                    .iter()
                    .any(|(seed, other)| seed == declaration && other == host_symbol)
            })
            .then_some(*host_symbol)
    }

    /// The receiver names exactly one authenticated host declaration, through an import
    /// alias if present. Unlike `identity`, this does not admit merged declarations.
    pub fn has_singleton_identity(
        &self,
        checker: &mut Checker,
        mut symbol: P<tsrs_ast::Symbol>,
        expected: &[HostSymbol],
    ) -> bool {
        if symbol.flags().contains(tsrs_ast::SymbolFlags::Alias) {
            symbol = checker.get_aliased_symbol(symbol);
        }
        let [declaration] = symbol.declarations() else {
            return false;
        };
        expected
            .iter()
            .any(|host| self.trusted.contains(&(*declaration, *host)))
    }

    /// How the class is written as a behaviour: decorated with the host's `UdonBehaviour`,
    /// extending its `TypeUdonBehaviour`, both or neither.
    pub(super) fn written_behaviour(
        &self,
        checker: &mut Checker,
        class: P<Node>,
    ) -> WrittenBehaviour {
        let mut is = |expression: P<Node>, host: HostSymbol| {
            checker
                .get_symbol_at_location_exported(expression)
                .and_then(|symbol| self.identity(checker, symbol))
                == Some(host)
        };
        WrittenBehaviour {
            decorated: class.decorators().iter().any(|decorator| {
                decorator.expression().is_some_and(|expression| {
                    expression.kind() == Kind::CallExpression
                        && expression
                            .expression()
                            .is_some_and(|callee| is(callee, HostSymbol::UdonBehaviour))
                })
            }),
            based: super::inheritance::extends_expression(class)
                .is_some_and(|base| is(base, HostSymbol::TypeUdonBehaviour)),
        }
    }

    /// The behaviour classes among `nodes`, by where their names start.
    pub fn written_behaviours(
        &self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        source: &str,
    ) -> HashMap<SourceOffset, WrittenBehaviour> {
        nodes
            .iter()
            .filter(|node| node.kind() == Kind::ClassDeclaration)
            .filter_map(|&class| {
                let written = self.written_behaviour(checker, class);
                let start = class.name()?.global_pos()?;
                (written.decorated || written.based).then(|| {
                    let start = SourceOffset(tsrs_scanner::skip_trivia(source, start));
                    (start, written)
                })
            })
            .collect()
    }
}

/// A behaviour class as written. It has the decorator, the host base or both.
#[derive(Clone, Copy, Debug)]
pub struct WrittenBehaviour {
    pub decorated: bool,
    /// Its own `extends` clause names the host base, not a class of the program.
    pub based: bool,
}
#[derive(Default)]
pub struct LibraryDeclarations {
    pub promise_then: Option<P<Node>>,
    pub promise_catch: Option<P<Node>>,
    pub promise_reject: Option<P<Node>>,
    /// Every method signature of `PromiseConstructor`, overloads included.
    pub promise_statics: Vec<P<Node>>,
    /// The signatures of `PromiseConstructor.resolve`.
    pub promise_resolves: Vec<P<Node>>,
    /// The signatures of `PromiseConstructor.all`.
    pub promise_alls: Vec<P<Node>>,
    /// The signatures of `PromiseConstructor.race`.
    pub promise_races: Vec<P<Node>>,
    pub promise_declarations: Vec<P<Node>>,
    pub string_constructor_declarations: Vec<P<Node>>,
    pub string_signatures: Vec<P<Node>>,
    pub array_declarations: Vec<P<Node>>,
    pub readonly_array_declarations: Vec<P<Node>>,
    pub function_operations: HashMap<P<Node>, FunctionOperation>,
    pub array_lengths: Vec<P<Node>>,
    pub array_slices: Vec<P<Node>>,
    pub array_concat: Vec<Vec<P<Node>>>,
    pub array_splice: Vec<P<Node>>,
    pub number_declarations: Vec<P<Node>>,
    pub parse_int_declarations: Vec<P<Node>>,
    /// The global `parseFloat` of the default library.
    pub parse_float_declarations: Vec<P<Node>>,
    /// `Number.parseInt` and `Number.parseFloat` of the default library.
    pub number_parse_int_declarations: Vec<P<Node>>,
    pub number_parse_float_declarations: Vec<P<Node>>,
    /// `Object.values` of the default library.
    pub object_values_declarations: Vec<P<Node>>,
    /// The global `Boolean` variable declarations of the default library.
    pub boolean_declarations: Vec<P<Node>>,
    pub number_signatures: Vec<P<Node>>,
    pub number_predicate_declarations: Vec<(P<Node>, NumberPredicate)>,
    /// `Number.prototype.toString` of the default library.
    pub number_to_string_declarations: Vec<P<Node>>,
    /// `Number.prototype.toFixed` of the default library.
    pub number_to_fixed_declarations: Vec<P<Node>>,
    /// `Object.keys` of the default library.
    pub object_keys_declarations: Vec<P<Node>>,
    /// `Object.is` of the default library.
    pub object_is_declarations: Vec<P<Node>>,
    pub object_conversion: conversion_members::ObjectConversion,
    /// `JSON.stringify` of the default library.
    pub json_stringify_declarations: Vec<P<Node>>,
    /// `Number.prototype.toExponential` and `toPrecision` of the default library.
    pub number_to_exponential_declarations: Vec<P<Node>>,
    pub number_to_precision_declarations: Vec<P<Node>>,
    /// The global `isNaN` and `isFinite`, which take a number and answer as `Number.isNaN` and
    /// `Number.isFinite` do.
    pub global_predicate_declarations: Vec<(P<Node>, NumberPredicate)>,
    /// The call signature of `BooleanConstructor`, which is `Boolean(value)`.
    pub boolean_call_declarations: Vec<P<Node>>,
    pub string_from_char_code_declarations: Vec<P<Node>>,
    pub string_from_code_point_declarations: Vec<P<Node>>,
    /// The default library's `RegExp.prototype.test` declarations.
    pub regexp_tests: Vec<P<Node>>,
    /// The default library's `RegExp.prototype.exec` declarations.
    pub regexp_execs: Vec<P<Node>>,
    /// The declarations of the default library's match-array interfaces.
    pub regexp_match_arrays: Vec<P<Node>>,
    /// The declarations of the authenticated default-library global `RegExp` class/interface.
    pub regexp_declarations: Vec<P<Node>>,
    /// The default library's global `RegExp` constructor declarations.
    pub regexp_constructor_declarations: Vec<P<Node>>,
    pub regexp_string_searches: Vec<P<Node>>,
    pub regexp_string_replaces: Vec<P<Node>>,
    pub regexp_string_replace_alls: Vec<P<Node>>,
    pub regexp_string_splits: Vec<P<Node>>,
    pub regexp_string_matches: Vec<P<Node>>,
    pub regexp_string_match_alls: Vec<P<Node>>,
    pub regexp_string_iterators: Vec<P<Node>>,
    pub regexp_metadata_index: Vec<P<Node>>,
    pub regexp_metadata_input: Vec<P<Node>>,
    pub regexp_metadata_groups: Vec<P<Node>>,
    /// The object members of the default-library match-array `groups` property type.
    pub regexp_groups_types: Vec<P<Type>>,
    pub regexp_value_members:
        HashMap<crate::check::regexp_patterns::RegExpValueMember, Vec<P<Node>>>,
    /// `BigInt.asUintN` and `BigInt.asIntN` (`true`).
    pub bigint_as_n_declarations: Vec<(P<Node>, bool)>,
    pub date_declarations: Vec<P<Node>>,
    pub date_signatures: Vec<P<Node>>,
    pub date_now_declarations: Vec<P<Node>>,
    /// The signatures of `Date.getTime` and `Date.valueOf`, each the time since the epoch.
    pub date_value_methods: Vec<P<Node>>,
    pub bigint_declarations: Vec<P<Node>>,
    pub bigint_signatures: Vec<P<Node>>,
    pub array_from_signatures: Vec<P<Node>>,
    pub array_of_signatures: Vec<P<Node>>,
    pub array_is_array_signatures: Vec<P<Node>>,
    pub array_constructor_interfaces: Vec<P<Node>>,
    pub array_length_signatures: Vec<P<Node>>,
    /// The library variadic generic Array signatures, only used for zero-item allocations.
    pub array_empty_item_signatures: Vec<P<Node>>,
    /// The library's non-generic call signature of `Array`, `(arrayLength?: number): any[]`.
    pub array_untyped_call_signatures: Vec<P<Node>>,
    pub contextual_array_length_signatures: Vec<P<Node>>,
    pub string_declarations: Vec<(P<Node>, StringMember)>,
    pub math: MathDeclarations,
    pub array_push: Option<P<Node>>,
    pub array_unshift: Option<P<Node>>,
    pub array_pop: Option<P<Node>>,
    pub array_shift: Option<P<Node>>,
    pub array_reverse: Option<P<Node>>,
    pub array_copy_within: Option<P<Node>>,
    pub array_fill: Option<P<Node>>,
    /// The `indexOf` signatures of `Array` and `ReadonlyArray`.
    pub array_index_of: Vec<P<Node>>,
    pub array_includes: Vec<P<Node>>,
    pub array_at: Vec<P<Node>>,
    pub array_flat: Vec<P<Node>>,
    pub array_last_index_of: Vec<P<Node>>,
    pub array_join: Vec<P<Node>>,
    pub array_iterators: Vec<(P<Node>, crate::check::ArrayIteration)>,
    pub array_callbacks: Vec<(P<Node>, ArrayCallbackMethod)>,
    pub descriptor_declaration: Option<P<Node>>,
    pub maps: maps::Declarations,
    pub sets: maps::Declarations,
    pub weak_maps: maps::Declarations,
}
impl LibraryDeclarations {
    /// The actual default-library CallableFunction member, not the spelling of
    /// an arbitrary function-valued object's property.
    pub(super) fn function_operation(
        &self,
        checker: &mut Checker,
        member: P<Node>,
    ) -> Option<FunctionOperation> {
        if member.kind() != Kind::PropertyAccessExpression {
            return None;
        }
        let symbol = checker.get_symbol_at_location_exported(member.name()?)?;
        let declarations = symbol.declarations();
        let operation = *self.function_operations.get(declarations.first()?)?;
        declarations
            .iter()
            .all(|d| self.function_operations.get(d) == Some(&operation))
            .then_some(operation)
    }

    /// Whether the symbol's declarations are all `Date.getTime` or `Date.valueOf`.
    pub fn declares_date_value(&self, declarations: &[P<Node>]) -> bool {
        !declarations.is_empty()
            && declarations
                .iter()
                .all(|declaration| self.date_value_methods.contains(declaration))
    }

    /// Whether `declaration`, the one a call resolves to, is a signature of the library's
    /// `Array.filter`.
    pub fn is_array_filter(&self, declaration: Option<P<Node>>) -> bool {
        declaration.is_some_and(|declaration| {
            self.array_callbacks.iter().any(|(member, method)| {
                *member == declaration && *method == ArrayCallbackMethod::Filter
            })
        })
    }

    /// Exact selected library handler member, preserving its rejection argument role.
    pub fn promise_handler_is_catch(
        &self,
        checker: &mut Checker,
        declaration: Option<P<Node>>,
        member: &super::registration::MemberAccess,
    ) -> Option<bool> {
        let declaration = declaration?;
        let catch = Some(declaration) == self.promise_catch;
        if !catch && Some(declaration) != self.promise_then {
            return None;
        }
        (member.symbol(checker)?.declarations() == [declaration]).then_some(catch)
    }

    /// Whether the symbol's declarations are all `PromiseConstructor.resolve`.
    pub fn declares_promise_resolve(&self, declarations: &[P<Node>]) -> bool {
        !declarations.is_empty()
            && declarations
                .iter()
                .all(|declaration| self.promise_resolves.contains(declaration))
    }

    /// The combinator the symbol's declarations are all the signatures of.
    pub fn promise_combinator(&self, declarations: &[P<Node>]) -> Option<PromiseCombinator> {
        let all = |list: &[P<Node>]| {
            !declarations.is_empty() && declarations.iter().all(|node| list.contains(node))
        };
        if all(&self.promise_alls) {
            Some(PromiseCombinator::All)
        } else if all(&self.promise_races) {
            Some(PromiseCombinator::Race)
        } else {
            None
        }
    }

    /// Whether the symbol's declarations are all the library's `length` of an array.
    pub(super) fn declares_array_length(&self, declarations: &[P<Node>]) -> bool {
        !declarations.is_empty()
            && declarations
                .iter()
                .all(|declaration| self.array_lengths.contains(declaration))
    }

    /// Whether the symbol's declarations are all the library's `length` of an array or a string.
    pub(super) fn declares_sequence_length(&self, declarations: &[P<Node>]) -> bool {
        !declarations.is_empty()
            && declarations.iter().all(|declaration| {
                self.array_lengths.contains(declaration)
                    || self.string_declarations.iter().any(|(seed, member)| {
                        seed == declaration && *member == StringMember::Length
                    })
            })
    }
}
#[derive(Default)]
pub struct CoreDeclarations {
    pub map_target: Option<P<Type>>,
    pub readonly_map_target: Option<P<Type>>,
    pub set_target: Option<P<Type>>,
    pub readonly_set_target: Option<P<Type>>,
    pub weak_map_target: Option<P<Type>>,
    /// The default library's `Iterable` interface declaration target.
    pub iterable_target: Option<P<Type>>,
    pub udon_byte: Option<P<Type>>,
    pub udon_int: Option<P<Type>>,
    pub udon_double: Option<P<Type>>,
    pub udon_float: Option<P<Type>>,
    pub udon_long: Option<P<Type>>,
    pub udon_uint: Option<P<Type>>,
    pub udon_ulong: Option<P<Type>>,
    pub string_symbol: Option<P<tsrs_ast::Symbol>>,
    pub regexp_constructor_symbol: Option<P<tsrs_ast::Symbol>>,
    pub number_symbol: Option<P<tsrs_ast::Symbol>>,
    pub boolean_symbol: Option<P<tsrs_ast::Symbol>>,
    pub date_symbol: Option<P<tsrs_ast::Symbol>>,
    pub bigint_symbol: Option<P<tsrs_ast::Symbol>>,
    pub parse_int_symbol: Option<P<tsrs_ast::Symbol>>,
    pub array_constructor_symbol: Option<P<tsrs_ast::Symbol>>,
    pub promise_symbol: Option<P<tsrs_ast::Symbol>>,
    pub math_symbol: Option<P<tsrs_ast::Symbol>>,
    pub array_targets: arrays::Targets,
    pub min_int64_method: Option<P<Node>>,
    pub byte_array_methods: Vec<(P<Node>, crate::hir::ByteArrayCall, HostSymbol)>,
    /// The `CreateNative` methods of the fixed byte array classes, which `byte_array_methods` also lists.
    pub native_byte_creates: Vec<P<Node>>,
    /// `UdonArray.empty`, the factory of an Inspector-filled array field's default.
    pub udon_array_empty: Vec<P<Node>>,
    /// The methods of `Debug` and `console` that write a log line, with their level and formatting.
    pub log_methods: Vec<(P<Node>, crate::hir::LogMethod)>,
    pub system_array_methods: Vec<(P<Node>, String, crate::hir::SystemArrayCall)>,
    pub bit_converter_methods: Vec<(P<Node>, crate::hir::ScalarKind)>,
    pub string_op_methods: Vec<(P<Node>, crate::hir::StringOp)>,
    pub convert_methods: Vec<(P<Node>, String, ConvertCall)>,
    pub mathf_methods: Vec<(P<Node>, MathfIntrinsic)>,
}
/// A linked class and its imported declaration can have different types
/// in the same checker. Only an authenticated original home links the two.
#[derive(Default)]
pub struct StorageTypes {
    originals: HashMap<String, (P<Node>, P<Symbol>)>,
    bindings: HashMap<P<Type>, P<Type>>,
}

impl StorageTypes {
    /// A selected method signature mentions local storage even when no
    /// annotation in the caller names it. Follow only authenticated type
    /// bindings, never the imported implementation.
    pub(super) fn mentions(
        &self,
        checker: &mut Checker,
        call: P<Node>,
        mut visit: impl FnMut(P<Symbol>),
    ) {
        if self.bindings.is_empty() || !tsrs_ast::is_call_expression(call) {
            return;
        }
        let signature = checker.get_resolved_signature_exported(call);
        if !signature
            .declaration()
            .is_some_and(tsrs_ast::is_method_declaration)
        {
            return;
        }
        let mut mention = |checker: &mut Checker, ty| {
            if let Some(symbol) = self
                .bindings
                .get(&checker.get_non_nullable_type(ty))
                .and_then(|ty| ty.symbol())
            {
                visit(symbol);
            }
        };
        for &parameter in signature.parameters() {
            let ty = checker.get_type_of_symbol_exported(parameter);
            mention(checker, ty);
        }
        let returned = checker.get_return_type_of_signature_exported(signature);
        mention(checker, returned);
    }

    pub(super) fn local(&self, checker: &mut Checker, ty: P<Type>) -> P<Type> {
        self.bindings
            .get(&checker.get_non_nullable_type(ty))
            .copied()
            .unwrap_or(ty)
    }
}

#[derive(Default)]
pub struct NativeDeclarations {
    pub native_types: Vec<(P<Type>, NativeKind)>,
    pub native_classes: Vec<(P<Node>, NativeKind)>,
    pub native_declarations: Vec<(P<Node>, NativeMember)>,
    pub native_constructors: Vec<(P<Node>, P<Node>, NativeKind, NativeConstructor)>,
    pub host_enums: Vec<(P<Type>, HostEnum)>,
    /// The host's `GameObject.GetComponent<T extends TypeUdonBehaviour>()`, which looks a project
    /// behaviour up by its type id instead of calling an extern for the class.
    pub behaviour_lookups: Vec<P<Node>>,
    /// The names of the handle types that are interfaces a program declares itself, which
    /// no class is projected from.
    pub behaviour_interfaces: Vec<&'static str>,
    /// The class of each projected or retained behaviour, by its linked declaration name, with the handle
    /// interfaces it implements: the lowering reads it from `CheckedSource::behaviour_classes`.
    pub behaviour_classes: crate::check::HashMap<String, &'static ExternalClass>,
    /// The checker arena owns these identities. A linked spelling is unique only at top level.
    pub behaviour_handles: HashMap<P<Type>, BehaviourHandle>,
    pub storage_types: StorageTypes,
    pub crossing_handles: HashSet<P<Type>>,
    /// Exact original written declarations, and the subset whose type is a handle.
    pub retained_handles: super::nominal_behaviours::RetainedHandleClasses,
}

#[derive(Clone, Copy)]
pub struct BehaviourHandle {
    pub declaration: P<Node>,
    pub class: &'static str,
    pub interface: bool,
}

/// One checked selection for both call registration and allocation transport.
/// The held class owns the export layout, the selected owner supplies the method
/// surface. Neither identity grants access to an implementation body.
pub struct BehaviourInvocation {
    pub held: BehaviourHandle,
    pub interface_method: Option<P<Node>>,
    pub name: String,
    pub owner: Option<String>,
    pub layout: Option<super::registration::behaviour_layout::ClassLayout>,
    pub signature: P<tsrs_checker::Signature>,
    pub retained: bool,
    pub overloaded: bool,
}

impl NativeDeclarations {
    /// Refuse escaping remote callables before local function inference
    /// tries to allocate a callable carrier in the caller.
    pub(super) fn remote_storage(
        &self,
        checker: &mut Checker,
        nodes: &[P<Node>],
    ) -> Result<Vec<P<Type>>> {
        let mut roots = Vec::new();
        if self.behaviour_handles.is_empty() {
            return Ok(roots);
        }
        for &node in nodes {
            if node.kind() == Kind::PropertyAccessExpression
                && let Some(member) = registration::MemberAccess::checked(node, checker)
                && let Some(declaration) = member.single_declaration(checker)
                && in_original_module(declaration)
                && declaration
                    .parent()
                    .is_some_and(|owner| self.is_behaviour_handle(owner))
                && !method_values::is_nameof_argument(checker, node)
            {
                if tsrs_ast::is_method_declaration(declaration) && value_flow::is_held(node) {
                    typeudon_hir::bail_unsupported!(
                        "only a method of a class that is not a behaviour can be held as a value"
                    );
                }
                // A declared field is read or written by its wire variable.
                // A function in that slot has no callable in this program.
                if tsrs_ast::is_property_declaration(declaration)
                    && tsrs_ast::get_source_file_of_node(declaration)
                        .is_some_and(|f| f.is_declaration_file())
                    && let Some(symbol) = member.symbol(checker)
                {
                    let ty = element_types::symbol_type(checker, symbol);
                    if registration::holds_function(
                        checker,
                        self,
                        false,
                        ty,
                        &mut HashSet::default(),
                    ) {
                        return Err(BehaviourField::unsupported_type(&member.name_text()));
                    }
                }
            }
            if node.kind() != Kind::CallExpression {
                continue;
            }
            let signature = checker.get_resolved_signature_exported(node);
            let Some(method) = signature.declaration() else {
                continue;
            };
            if method.kind() != Kind::MethodDeclaration
                || !method.parent().is_some_and(|owner| {
                    self.is_behaviour_handle(owner)
                        && !self.retained_handles.written.contains(&owner)
                })
            {
                continue;
            }
            let result = checker.get_return_type_of_signature_exported(signature);
            if let Some(name) = method.name().filter(|n| n.kind() == Kind::Identifier)
                && method.type_parameters().is_empty()
                && !method
                    .modifier_flags()
                    .contains(tsrs_ast::ModifierFlags::Async)
                && registration::holds_function(
                    checker,
                    self,
                    false,
                    result,
                    &mut HashSet::default(),
                )
            {
                typeudon_hir::bail_unsupported!(
                    "{} cannot be called: {}",
                    name.text(),
                    BehaviourCall::FUNCTION_VALUE_REFUSAL
                );
            }
            for &parameter in signature.parameters() {
                roots.push(element_types::symbol_type(checker, parameter));
            }
            roots.push(result);
        }
        Ok(roots)
    }

    pub fn is_behaviour_handle(&self, declaration: P<Node>) -> bool {
        self.behaviour_handles
            .values()
            .any(|handle| handle.declaration == declaration)
    }

    pub fn behaviour_invocation(
        &self,
        checker: &mut Checker,
        checked: &CheckedSource,
        call: P<Node>,
        receiver_type: P<Type>,
        member: &super::registration::MemberAccess,
        signature: P<tsrs_checker::Signature>,
    ) -> Option<BehaviourInvocation> {
        let held = *self.behaviour_handles.get(&receiver_type)?;
        if held.interface {
            // A serialized interface may inherit from a non-handle interface.
            let method = signature.declaration()?;
            if !tsrs_ast::is_method_signature_declaration(method) {
                return None;
            }
            return Some(BehaviourInvocation {
                held,
                interface_method: Some(method),
                name: method
                    .name()
                    .filter(|n| n.kind() == Kind::Identifier)?
                    .text()
                    .to_owned(),
                owner: method.parent()?.name().map(|name| name.text().to_owned()),
                layout: None,
                signature,
                retained: false,
                overloaded: member.single_declaration(checker) != Some(method),
            });
        }
        let name = member.name_text();
        // The receiver may also expose host APIs. Only a selection of an
        // authored class member belongs to project call registration.
        let selection = checked
            .generated
            .behaviour_classes
            .get(held.class)?
            .selections
            .get(&(member.name().global_end()?, call.global_end()?))
            .filter(|selection| selection.name == name)?;
        let layout =
            super::registration::behaviour_layout::layout_of(checked, held.class, selection)
                .filter(|_| {
                    if checked.generated.behaviour_classes[held.class]
                        .modules
                        .is_none()
                    {
                        return true;
                    }
                    let Some(method) = signature.declaration() else {
                        return false;
                    };
                    let Some(owner) = method.parent() else {
                        return false;
                    };
                    let Some(file) = tsrs_ast::get_source_file_of_node(method) else {
                        return false;
                    };
                    method.kind() == Kind::MethodDeclaration
                        && member.single_declaration(checker) == Some(method)
                        && self
                            .behaviour_handles
                            .values()
                            .any(|h| h.declaration == owner && h.class == selection.owner)
                        && method
                            .name()
                            .and_then(|n| n.global_pos())
                            .is_some_and(|start| {
                                tsrs_scanner::skip_trivia(file.text(), start)
                                    == selection.checked_start
                            })
                });
        Some(BehaviourInvocation {
            held,
            interface_method: None,
            name,
            owner: layout.as_ref().map(|layout| layout.owner.clone()),
            signature,
            retained: layout.as_ref().map_or_else(
                || self.retained_handles.written.contains(&held.declaration),
                |layout| layout.retained,
            ),
            overloaded: selection.overloaded,
            layout,
        })
    }
}

#[derive(Default)]
pub struct HostRegistry {
    pub host: HostDeclarations,
    pub library: LibraryDeclarations,
    pub core: CoreDeclarations,
    pub native: NativeDeclarations,
    libraries_collected: bool,
    promise_identity_prepared: bool,
}
/// The checked variable and its actual declared constructor type, both
/// wholly among the authenticated library declarations.
fn builtin_symbol(checker: &mut Checker, declarations: &[P<Node>]) -> Option<P<Symbol>> {
    let variable = *declarations
        .iter()
        .find(|node| node.kind() == Kind::VariableDeclaration)?;
    let constructor = checker
        .get_type_from_type_node_exported(variable.type_node()?)
        .symbol()?;
    if constructor.declarations().is_empty()
        || !constructor
            .declarations()
            .iter()
            .all(|node| declarations.contains(node))
    {
        return None;
    }
    let symbol = checker.get_symbol_at_location_exported(variable.name()?)?;
    (symbol.value_declaration() == Some(variable)
        && symbol
            .declarations()
            .iter()
            .all(|node| declarations.contains(node)))
    .then_some(symbol)
}

impl HostRegistry {
    pub(super) fn invocation_types(
        program: &tsrs_compiler::Program,
        checker: &mut Checker,
    ) -> Self {
        let mut registry = Self::default();
        let host = program
            .get_source_files()
            .iter()
            .find(|file| is_host_declaration(file.as_node()))
            .copied();
        registry.collect_host(host);
        registry.collect_promise(program);
        registry.authenticate_scalars(program, checker, false);
        registry.native_types_and_enums(checker);
        registry
    }

    /// The same authenticated Promise declarations and global identity before
    /// registration, for a checked source claim on its immediate reason.
    pub fn promise_receipts(program: &tsrs_compiler::Program, checker: &mut Checker) -> Self {
        let mut registry = Self::default();
        registry.collect_promise(program);
        registry.authenticate_promise(checker);
        registry
    }

    fn authenticate_promise(&mut self, checker: &mut Checker) {
        if !self.promise_identity_prepared {
            self.core.promise_symbol = builtin_symbol(checker, &self.library.promise_declarations);
            self.promise_identity_prepared = true;
        }
    }

    pub fn is_promise_reject(
        &self,
        checker: &mut Checker,
        declaration: Option<P<Node>>,
        callee: P<Node>,
    ) -> bool {
        if declaration.is_none()
            || declaration != self.library.promise_reject
            || callee.kind() != Kind::PropertyAccessExpression
        {
            return false;
        }
        let member = callee.as_property_access_expression();
        self.core.promise_symbol.is_some()
            && checker.symbol_at(member.expression()) == self.core.promise_symbol
            && checker
                .symbol_at(member.name())
                .is_some_and(|symbol| symbol.declarations() == [declaration.unwrap()])
    }

    /// Collect the trusted host declarations before source-safety validation. The
    /// same registry is completed after the source inventory is available.
    pub fn trusted(program: &tsrs_compiler::Program) -> Self {
        let mut result = Self::default();
        result.collect_host(program.get_source_file("/udon.d.ts"));
        result.authenticate_host_methods();
        result
    }

    pub fn complete(
        mut self,
        program: &tsrs_compiler::Program,
        checker: &mut Checker,
        input: &SourceInventory,
        metadata_error: &mut Option<anyhow::Error>,
        generated: &GeneratedNames,
        typed_regexp: bool,
    ) -> Self {
        if !self.libraries_collected {
            self.collect_libraries(program, checker, typed_regexp);
        }
        self.authenticate_scalars(program, checker, false);
        self.authenticate_arrays(program, checker, input, metadata_error);
        self.authenticate_numeric(checker);
        self.authenticate_native(program, checker, input, generated);
        self
    }

    /// Authenticate the default library's canonical Array/ReadonlyArray
    /// targets before the pre-registration wider-write pass needs them.
    pub fn prepare_source_arrays(
        &mut self,
        program: &tsrs_compiler::Program,
        checker: &mut Checker,
        typed_regexp: bool,
    ) {
        if !self.libraries_collected {
            self.collect_libraries(program, checker, typed_regexp);
        }
        self.authenticate_scalars(program, checker, true);
        self.core.array_targets = arrays::Targets::authenticate(
            checker,
            &self.library.array_declarations,
            &self.library.readonly_array_declarations,
        );
    }
    pub fn string_call(&self, checker: &mut Checker, node: P<Node>, callee: P<Node>) -> bool {
        callee.kind() == Kind::Identifier
            && self.core.string_symbol.is_some()
            && checker.symbol_at(callee) == self.core.string_symbol
            && checker
                .get_resolved_signature_exported(node)
                .declaration()
                .is_some_and(|d| self.library.string_signatures.contains(&d))
            && node.arguments().len() <= 1
    }

    fn collect_host(&mut self, host_file: Option<P<tsrs_ast::SourceFile>>) {
        self.host.trusted = Vec::new();
        self.host.converter_methods = Vec::new();
        self.host.number_long_methods = Vec::new();
        if let Some(host_file) = host_file {
            let mut host_nodes = Vec::new();
            collect_nodes(host_file.as_node(), &mut host_nodes);
            for node in host_nodes {
                if node.kind() == Kind::MethodDeclaration {
                    let capability = match node
                        .name()
                        .filter(|n| n.kind() == Kind::Identifier)
                        .map(|n| n.text())
                    {
                        Some("toUdonInt") => Some(UdonConverter::ToUdonInt),
                        Some("toUdonFloat") => Some(UdonConverter::ToUdonFloat),
                        Some("truncToUdonInt") => Some(UdonConverter::TruncToUdonInt),
                        Some("toUdonByte") => Some(UdonConverter::ToUdonByte),
                        Some("toUdonUInt") => Some(UdonConverter::ToUdonUInt),
                        Some("toUdonDouble") => Some(UdonConverter::ToUdonDouble),
                        Some("toUdonLong") => Some(UdonConverter::ToUdonLong),
                        Some("toUdonULong") => Some(UdonConverter::ToUdonULong),
                        _ => None,
                    };
                    if let Some(capability) = capability {
                        self.host.converter_methods.push((node, capability));
                    }
                    match node
                        .name()
                        .filter(|n| n.kind() == Kind::Identifier)
                        .map(|n| n.text())
                    {
                        Some("numberToUdonLong") => {
                            self.host.number_long_methods.push((node, false))
                        }
                        Some("numberToUdonULong") => {
                            self.host.number_long_methods.push((node, true))
                        }
                        _ => {}
                    }
                }
                if let Some(name) = node.name().filter(|name| name.kind() == Kind::Identifier) {
                    let host_symbol = match (node.kind(), name.text()) {
                        (Kind::TypeAliasDeclaration, "UdonInt") => Some(HostSymbol::UdonInt),
                        (Kind::TypeAliasDeclaration, "UdonLong") => Some(HostSymbol::UdonLong),
                        (Kind::TypeAliasDeclaration, "UdonUInt") => Some(HostSymbol::UdonUInt),
                        (Kind::TypeAliasDeclaration, "UdonULong") => Some(HostSymbol::UdonULong),
                        (Kind::TypeAliasDeclaration, "UdonByte") => Some(HostSymbol::UdonByte),
                        (Kind::ClassDeclaration, "SystemSingle") => Some(HostSymbol::SystemSingle),
                        (Kind::ClassDeclaration, "SystemInt32Array") => {
                            Some(HostSymbol::SystemInt32Array)
                        }
                        (Kind::ClassDeclaration, "SystemBooleanArray") => {
                            Some(HostSymbol::SystemBooleanArray)
                        }
                        (Kind::ClassDeclaration, "SystemSingleArray") => {
                            Some(HostSymbol::SystemSingleArray)
                        }
                        (Kind::ClassDeclaration, "SystemInt64Array") => {
                            Some(HostSymbol::SystemInt64Array)
                        }
                        (Kind::ClassDeclaration, "SystemByteArray") => {
                            Some(HostSymbol::SystemByteArray)
                        }
                        (Kind::TypeAliasDeclaration, "UdonDouble") => Some(HostSymbol::UdonDouble),
                        (Kind::TypeAliasDeclaration, "UdonFloat") => Some(HostSymbol::UdonFloat),
                        (Kind::ClassDeclaration, "Mathf") => Some(HostSymbol::Mathf),
                        (Kind::ClassDeclaration, "Vector3") => Some(HostSymbol::Vector3),
                        (Kind::ClassDeclaration, "Vector2") => Some(HostSymbol::Vector2),
                        (Kind::ClassDeclaration, "Convert") => Some(HostSymbol::Convert),
                        (Kind::ClassDeclaration, "SystemStringOps") => {
                            Some(HostSymbol::SystemStringOps)
                        }
                        (Kind::ClassDeclaration, "SystemBitConverter") => {
                            Some(HostSymbol::SystemBitConverter)
                        }
                        (Kind::ClassDeclaration, "SystemArray") => Some(HostSymbol::SystemArray),
                        (Kind::ClassDeclaration, "SystemMath") => Some(HostSymbol::SystemMath),
                        (Kind::ClassDeclaration, "UdonArray") => Some(HostSymbol::UdonArray),
                        (Kind::ClassDeclaration, "UdonList") => Some(HostSymbol::UdonList),
                        (Kind::TypeAliasDeclaration, "ValueType" | "DefaultGuard") => {
                            Some(HostSymbol::UdonListHelper)
                        }
                        (Kind::ClassDeclaration, "Type") => Some(HostSymbol::Type),
                        (Kind::ClassDeclaration, "UdonTypeConverters") => {
                            Some(HostSymbol::UdonTypeConverters)
                        }
                        (Kind::ClassDeclaration, "DataList") => Some(HostSymbol::DataList),
                        (Kind::TypeAliasDeclaration | Kind::VariableDeclaration, "DataToken") => {
                            Some(HostSymbol::DataToken)
                        }
                        (Kind::ClassDeclaration, "DataTokenMembers")
                        | (Kind::InterfaceDeclaration, "DataTokenConstructor") => {
                            Some(HostSymbol::DataTokenMembers)
                        }
                        (Kind::ClassDeclaration, "DataDictionary") => {
                            Some(HostSymbol::DataDictionary)
                        }
                        (Kind::ClassDeclaration, "Debug") => Some(HostSymbol::Debug),
                        (Kind::ClassDeclaration, class)
                            if EXTERNAL_TYPES
                                .iter()
                                .any(|(declared, ..)| *declared == class) =>
                        {
                            EXTERNAL_TYPES
                                .iter()
                                .find(|(declared, ..)| *declared == class)
                                .map(|(_, class)| HostSymbol::External(ExternalType(class)))
                        }
                        (Kind::EnumDeclaration, declared) => ENUM_TYPES
                            .iter()
                            .find(|(name, _)| *name == declared)
                            .map(|(_, udon)| HostSymbol::Enum(udon)),
                        (Kind::VariableDeclaration, "console") => Some(HostSymbol::Console),
                        (Kind::ClassDeclaration, _) if is_behaviour_base(node) => {
                            Some(HostSymbol::TypeUdonBehaviour)
                        }
                        (Kind::FunctionDeclaration, "SerializeField") => {
                            Some(HostSymbol::SerializeField)
                        }
                        (Kind::FunctionDeclaration, "SubBehaviour") => {
                            Some(HostSymbol::SubBehaviour)
                        }
                        (Kind::FunctionDeclaration, "Owner") => Some(HostSymbol::Owner),
                        (Kind::FunctionDeclaration, _) if super::nameof::is_intrinsic(node) => {
                            Some(HostSymbol::Nameof)
                        }
                        (Kind::FunctionDeclaration, "UdonStatic") => Some(HostSymbol::UdonStatic),
                        (Kind::FunctionDeclaration, "UdonSynced") => Some(HostSymbol::UdonSynced),
                        (Kind::FunctionDeclaration, "UdonBehaviour") => {
                            Some(HostSymbol::UdonBehaviour)
                        }
                        _ => None,
                    };
                    if let Some(host_symbol) = host_symbol {
                        self.host.trusted.push((node, host_symbol));
                    }
                }
            }
        }
    }
    fn collect_libraries(
        &mut self,
        program: &tsrs_compiler::Program,
        checker: &mut Checker,
        typed_regexp: bool,
    ) {
        self.libraries_collected = true;
        self.library.object_conversion =
            conversion_members::ObjectConversion::collect(program, checker);
        self.reset_library();
        self.collect_es5(program);
        self.collect_es2015_core(program);
        self.collect_es2017_object(program);
        self.collect_array_includes(program);
        self.collect_array_concat();
        self.collect_string_libraries(program);
        self.collect_iterable(program, checker);
        self.collect_bigint_and_wellknown(program);
        self.collect_collections(program, checker);
        self.collect_promise(program);
        self.collect_regexp(program, checker, typed_regexp);
    }

    /// The default library's `RegExp` and `RegExp.prototype.test`, authenticated as a single
    /// default-library declaration set so an authored or merged `RegExp` is not accepted.
    fn collect_regexp(
        &mut self,
        program: &tsrs_compiler::Program,
        checker: &mut Checker,
        typed_regexp: bool,
    ) {
        use super::library_identity::only_default_library_declarations;
        let regexp = checker.global_reg_exp_type;
        let Some(regexp_symbol) = regexp
            .symbol()
            .filter(|symbol| only_default_library_declarations(program, symbol.declarations()))
        else {
            return;
        };
        self.library
            .regexp_declarations
            .extend(regexp_symbol.declarations().iter().copied());
        for file in program
            .get_source_files()
            .iter()
            .filter(|file| program.is_source_file_default_library(file.path()))
        {
            collect_scalar_constructor_declarations(
                file.as_node(),
                "RegExp",
                &mut self.library.regexp_constructor_declarations,
                &mut Vec::new(),
            );
        }
        if let Some(test) = checker.get_property_of_type_exported(regexp, "test")
            && only_default_library_declarations(program, test.declarations())
        {
            self.library
                .regexp_tests
                .extend(test.declarations().iter().copied());
        }
        if let Some(exec) = checker.get_property_of_type_exported(regexp, "exec")
            && only_default_library_declarations(program, exec.declarations())
        {
            self.library
                .regexp_execs
                .extend(exec.declarations().iter().copied());
        }
        let string = checker.global_string_type;
        if let Some(search) = checker.get_property_of_type_exported(string, "search")
            && only_default_library_declarations(program, search.declarations())
        {
            self.library
                .regexp_string_searches
                .extend(search.declarations().iter().copied());
        }
        if let Some(replace) = checker.get_property_of_type_exported(string, "replace")
            && only_default_library_declarations(program, replace.declarations())
        {
            self.library
                .regexp_string_replaces
                .extend(replace.declarations().iter().copied());
        }
        if let Some(replace_all) = checker.get_property_of_type_exported(string, "replaceAll")
            && only_default_library_declarations(program, replace_all.declarations())
        {
            self.library
                .regexp_string_replace_alls
                .extend(replace_all.declarations().iter().copied());
        }
        if let Some(split) = checker.get_property_of_type_exported(string, "split")
            && only_default_library_declarations(program, split.declarations())
        {
            self.library
                .regexp_string_splits
                .extend(split.declarations().iter().copied());
        }
        if let Some(matched) = checker.get_property_of_type_exported(string, "match")
            && only_default_library_declarations(program, matched.declarations())
        {
            self.library
                .regexp_string_matches
                .extend(matched.declarations().iter().copied());
        }
        if let Some(matched_all) = checker.get_property_of_type_exported(string, "matchAll")
            && only_default_library_declarations(program, matched_all.declarations())
        {
            self.library
                .regexp_string_match_alls
                .extend(matched_all.declarations().iter().copied());
        }
        for (name, member) in crate::check::regexp_patterns::VALUE_MEMBERS {
            if let Some(property) = checker.get_property_of_type_exported(regexp, name)
                && only_default_library_declarations(program, property.declarations())
            {
                self.library
                    .regexp_value_members
                    .entry(member)
                    .or_default()
                    .extend(property.declarations().iter().copied());
            }
        }
        for file in program
            .get_source_files()
            .iter()
            .filter(|file| program.is_source_file_default_library(file.path()))
        {
            for name in crate::check::regexp_patterns::MATCH_ARRAYS {
                if let Some(symbol) =
                    checker.resolve_name_exported(name, file.as_node(), SymbolFlags::Type, false)
                    && only_default_library_declarations(program, symbol.declarations())
                {
                    self.library
                        .regexp_match_arrays
                        .extend(symbol.declarations().iter().copied());
                    for declaration in symbol.declarations() {
                        if declaration.kind() != Kind::InterfaceDeclaration {
                            continue;
                        }
                        for member in declaration.as_interface_declaration().members().nodes() {
                            if member.kind() != Kind::PropertySignature {
                                continue;
                            }
                            let Some(name) =
                                member.name().filter(|name| name.kind() == Kind::Identifier)
                            else {
                                continue;
                            };
                            match crate::check::regexp_patterns::metadata_member_index(name.text())
                            {
                                Some(0) => self.library.regexp_metadata_index.push(*member),
                                Some(1) => self.library.regexp_metadata_input.push(*member),
                                Some(2) => {
                                    self.library.regexp_metadata_groups.push(*member);
                                    if typed_regexp {
                                        let array =
                                            checker.get_declared_type_of_symbol_exported(symbol);
                                        if let Some(groups) =
                                            checker.get_property_of_type_exported(array, "groups")
                                        {
                                            let ty = crate::check::element_types::symbol_type(
                                                checker, groups,
                                            );
                                            collect_regexp_groups_members(
                                                ty,
                                                &mut self.library.regexp_groups_types,
                                            );
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                }
            }
            if let Some(symbol) = checker.resolve_name_exported(
                "RegExpStringIterator",
                file.as_node(),
                SymbolFlags::Type,
                false,
            ) && only_default_library_declarations(program, symbol.declarations())
            {
                self.library
                    .regexp_string_iterators
                    .extend(symbol.declarations().iter().copied());
            }
        }
    }

    fn reset_library(&mut self) {
        self.library.string_declarations = Vec::new();
        self.library.string_constructor_declarations = Vec::new();
        self.library.string_signatures = Vec::new();
        self.library.math = MathDeclarations::default();
        self.library.array_declarations = Vec::new();
        self.library.readonly_array_declarations = Vec::new();
        self.library.function_operations.clear();
        self.library.array_lengths = Vec::new();
        self.library.array_push = None;
        self.library.array_unshift = None;
        self.library.array_slices = Vec::new();
        self.library.array_concat = Vec::new();
        self.library.array_pop = None;
        self.library.array_shift = None;
        self.library.array_reverse = None;
        self.library.array_copy_within = None;
        self.library.array_fill = None;
        self.library.array_index_of = Vec::new();
        self.library.array_includes = Vec::new();
        self.library.array_at = Vec::new();
        self.library.array_flat = Vec::new();
        self.library.array_last_index_of = Vec::new();
        self.library.array_join = Vec::new();
        self.library.array_iterators = Vec::new();
        self.library.array_callbacks = Vec::new();
        self.library.array_splice = Vec::new();
        self.library.descriptor_declaration = None;
        self.library.number_declarations = Vec::new();
        self.library.number_predicate_declarations = Vec::new();
        self.library.number_to_string_declarations = Vec::new();
        self.library.number_to_fixed_declarations = Vec::new();
        self.library.object_keys_declarations = Vec::new();
        self.library.object_is_declarations = Vec::new();
        self.library.json_stringify_declarations = Vec::new();
        self.library.number_to_exponential_declarations = Vec::new();
        self.library.number_to_precision_declarations = Vec::new();
        self.library.global_predicate_declarations = Vec::new();
        self.library.boolean_call_declarations = Vec::new();
        self.library.string_from_char_code_declarations = Vec::new();
        self.library.string_from_code_point_declarations = Vec::new();
        self.library.regexp_tests = Vec::new();
        self.library.regexp_execs = Vec::new();
        self.library.regexp_match_arrays = Vec::new();
        self.library.regexp_declarations = Vec::new();
        self.library.regexp_constructor_declarations = Vec::new();
        self.library.regexp_string_searches = Vec::new();
        self.library.regexp_string_replaces = Vec::new();
        self.library.regexp_string_replace_alls = Vec::new();
        self.library.regexp_string_splits = Vec::new();
        self.library.regexp_string_matches = Vec::new();
        self.library.regexp_string_match_alls = Vec::new();
        self.library.regexp_string_iterators = Vec::new();
        self.library.regexp_metadata_index = Vec::new();
        self.library.regexp_metadata_input = Vec::new();
        self.library.regexp_metadata_groups = Vec::new();
        self.library.regexp_groups_types = Vec::new();
        self.library.regexp_value_members = HashMap::default();
        self.library.bigint_as_n_declarations = Vec::new();
        self.library.date_declarations = Vec::new();
        self.library.date_signatures = Vec::new();
        self.library.date_now_declarations = Vec::new();
        self.library.parse_int_declarations = Vec::new();
        self.library.parse_float_declarations = Vec::new();
        self.library.number_parse_int_declarations = Vec::new();
        self.library.number_parse_float_declarations = Vec::new();
        self.library.object_values_declarations = Vec::new();
        self.library.boolean_declarations = Vec::new();
        self.library.number_signatures = Vec::new();
        self.library.bigint_declarations = Vec::new();
        self.library.bigint_signatures = Vec::new();
    }

    fn collect_es5(&mut self, program: &tsrs_compiler::Program) {
        let string_lib_path = format!("{}/lib.es5.d.ts", bundled::lib_path());
        if let Some(lib) = program.get_source_file(&string_lib_path)
            && program.is_source_file_default_library(lib.path())
        {
            lib.as_node().for_each_child(&mut |node| {
                if node.kind() == Kind::InterfaceDeclaration
                    && node
                        .name()
                        .is_some_and(|name| name.text() == "CallableFunction")
                {
                    for &member in node.as_interface_declaration().members().nodes() {
                        let Some(name) = member.name() else { continue };
                        let operation = match name.text() {
                            "call" => FunctionOperation::Call,
                            "apply" => FunctionOperation::Apply,
                            "bind" => FunctionOperation::Bind,
                            _ => continue,
                        };
                        self.library.function_operations.insert(member, operation);
                    }
                }
                if node.kind() == Kind::FunctionDeclaration
                    && node.name().is_some_and(|name| name.text() == "parseInt")
                {
                    self.library.parse_int_declarations.push(node);
                }
                if node.kind() == Kind::FunctionDeclaration
                    && node.name().is_some_and(|name| name.text() == "parseFloat")
                {
                    self.library.parse_float_declarations.push(node);
                }
                if node.kind() == Kind::FunctionDeclaration
                    && let Some(name) = node.name()
                {
                    match name.text() {
                        "isNaN" => self
                            .library
                            .global_predicate_declarations
                            .push((node, NumberPredicate::Nan)),
                        "isFinite" => self
                            .library
                            .global_predicate_declarations
                            .push((node, NumberPredicate::Finite)),
                        _ => {}
                    }
                }
                if node.kind() == Kind::InterfaceDeclaration
                    && node
                        .name()
                        .is_some_and(|name| name.text() == "BooleanConstructor")
                {
                    for member in node.as_interface_declaration().members().nodes() {
                        if member.kind() == Kind::CallSignature {
                            self.library.boolean_call_declarations.push(*member);
                        }
                    }
                }
                if node.kind() == Kind::InterfaceDeclaration
                    && node
                        .name()
                        .is_some_and(|name| name.text() == "PropertyDescriptor")
                {
                    self.library.descriptor_declaration = Some(node);
                }
                false
            });
            collect_math_declarations(lib.as_node(), &mut self.library.math);
            collect_number_predicate_declarations(
                lib.as_node(),
                &mut self.library.number_predicate_declarations,
            );
            collect_number_to_string_declarations(
                lib.as_node(),
                &mut self.library.number_to_string_declarations,
            );
            collect_number_to_fixed_declarations(
                lib.as_node(),
                &mut self.library.number_to_fixed_declarations,
            );
            collect_object_keys_declarations(
                lib.as_node(),
                &mut self.library.object_keys_declarations,
            );
            collect_object_is_declarations(lib.as_node(), &mut self.library.object_is_declarations);
            collect_json_stringify_declarations(
                lib.as_node(),
                &mut self.library.json_stringify_declarations,
            );
            collect_number_to_exponential_declarations(
                lib.as_node(),
                &mut self.library.number_to_exponential_declarations,
            );
            collect_number_to_precision_declarations(
                lib.as_node(),
                &mut self.library.number_to_precision_declarations,
            );
            collect_string_from_char_code_declarations(
                lib.as_node(),
                &mut self.library.string_from_char_code_declarations,
            );
            collect_scalar_constructor_declarations(
                lib.as_node(),
                "Number",
                &mut self.library.number_declarations,
                &mut self.library.number_signatures,
            );
            collect_scalar_constructor_declarations(
                lib.as_node(),
                "Boolean",
                &mut self.library.boolean_declarations,
                &mut self.library.boolean_call_declarations,
            );
            collect_array_declarations(
                lib.as_node(),
                "Array",
                &mut self.library.array_declarations,
                &mut self.library.array_lengths,
            );
            collect_array_declarations(
                lib.as_node(),
                "ReadonlyArray",
                &mut self.library.readonly_array_declarations,
                &mut self.library.array_lengths,
            );
            strings::collect(lib.as_node(), &mut self.library.string_declarations);
        }
    }

    fn collect_es2015_core(&mut self, program: &tsrs_compiler::Program) {
        let math_core_path = format!("{}/lib.es2015.core.d.ts", bundled::lib_path());
        if let Some(lib) = program.get_source_file(&math_core_path)
            && program.is_source_file_default_library(lib.path())
        {
            strings::collect(lib.as_node(), &mut self.library.string_declarations);
            collect_math_declarations(lib.as_node(), &mut self.library.math);
            collect_constructor_member(
                lib.as_node(),
                "NumberConstructor",
                "parseInt",
                &mut self.library.number_parse_int_declarations,
            );
            collect_constructor_member(
                lib.as_node(),
                "NumberConstructor",
                "parseFloat",
                &mut self.library.number_parse_float_declarations,
            );
            collect_string_from_code_point_declarations(
                lib.as_node(),
                &mut self.library.string_from_code_point_declarations,
            );
            collect_number_predicate_declarations(
                lib.as_node(),
                &mut self.library.number_predicate_declarations,
            );
            collect_number_to_string_declarations(
                lib.as_node(),
                &mut self.library.number_to_string_declarations,
            );
            collect_number_to_fixed_declarations(
                lib.as_node(),
                &mut self.library.number_to_fixed_declarations,
            );
            collect_object_keys_declarations(
                lib.as_node(),
                &mut self.library.object_keys_declarations,
            );
            collect_object_is_declarations(lib.as_node(), &mut self.library.object_is_declarations);
            collect_json_stringify_declarations(
                lib.as_node(),
                &mut self.library.json_stringify_declarations,
            );
            collect_number_to_exponential_declarations(
                lib.as_node(),
                &mut self.library.number_to_exponential_declarations,
            );
            collect_number_to_precision_declarations(
                lib.as_node(),
                &mut self.library.number_to_precision_declarations,
            );
            collect_scalar_constructor_declarations(
                lib.as_node(),
                "Number",
                &mut self.library.number_declarations,
                &mut self.library.number_signatures,
            );
            collect_array_declarations(
                lib.as_node(),
                "Array",
                &mut self.library.array_declarations,
                &mut self.library.array_lengths,
            );
            collect_array_declarations(
                lib.as_node(),
                "ReadonlyArray",
                &mut self.library.readonly_array_declarations,
                &mut self.library.array_lengths,
            );
        }
    }

    fn collect_es2017_object(&mut self, program: &tsrs_compiler::Program) {
        // The one ES2017 Object member the target lowers; the host declarations carry it so the
        // ordinary check admits its call while the rest of that library stays absent.
        if let Some(host) = program
            .get_source_file("/udon.d.ts")
            .or_else(|| program.get_source_file("udon.d.ts"))
        {
            collect_constructor_member(
                host.as_node(),
                "ObjectConstructor",
                "values",
                &mut self.library.object_values_declarations,
            );
        }
    }

    fn collect_array_includes(&mut self, program: &tsrs_compiler::Program) {
        for name in [
            "lib.es2016.array.include.d.ts",
            "lib.es2019.array.d.ts",
            "lib.es2022.array.d.ts",
        ] {
            let include_path = format!("{}/{name}", bundled::lib_path());
            if let Some(lib) = program.get_source_file(&include_path)
                && program.is_source_file_default_library(lib.path())
            {
                collect_array_declarations(
                    lib.as_node(),
                    "Array",
                    &mut self.library.array_declarations,
                    &mut self.library.array_lengths,
                );
                collect_array_declarations(
                    lib.as_node(),
                    "ReadonlyArray",
                    &mut self.library.readonly_array_declarations,
                    &mut self.library.array_lengths,
                );
            }
        }
    }

    fn collect_array_concat(&mut self) {
        // Scanned after every library that adds Array members (`fill` is in es2015.core).
        for declaration in self
            .library
            .array_declarations
            .iter()
            .chain(&self.library.readonly_array_declarations)
        {
            if declaration.kind() == Kind::InterfaceDeclaration {
                let mut concat = Vec::new();
                for member in declaration.as_interface_declaration().members().nodes() {
                    if member.kind() == Kind::MethodSignature
                        && let Some(name) =
                            member.name().filter(|name| name.kind() == Kind::Identifier)
                    {
                        match name.text() {
                            "push" => self.library.array_push = Some(*member),
                            "unshift" => self.library.array_unshift = Some(*member),
                            "slice" => self.library.array_slices.push(*member),
                            "concat" => concat.push(*member),
                            "pop" => self.library.array_pop = Some(*member),
                            "shift" => self.library.array_shift = Some(*member),
                            "reverse" => self.library.array_reverse = Some(*member),
                            "copyWithin" => self.library.array_copy_within = Some(*member),
                            "fill" => self.library.array_fill = Some(*member),
                            "indexOf" => self.library.array_index_of.push(*member),
                            "includes" => self.library.array_includes.push(*member),
                            "at" => self.library.array_at.push(*member),
                            "flat" => self.library.array_flat.push(*member),
                            "lastIndexOf" => self.library.array_last_index_of.push(*member),
                            "join" => {
                                self.library.array_join.push(*member);
                                self.library
                                    .array_callbacks
                                    .push((*member, ArrayCallbackMethod::Join));
                            }
                            // `toString()` of an array is `join()` with the default separator.
                            "toString" => {
                                self.library.array_join.push(*member);
                                self.library
                                    .array_callbacks
                                    .push((*member, ArrayCallbackMethod::Join));
                            }
                            "forEach" => self
                                .library
                                .array_callbacks
                                .push((*member, ArrayCallbackMethod::ForEach)),
                            "some" => self
                                .library
                                .array_callbacks
                                .push((*member, ArrayCallbackMethod::Some)),
                            "every" => self
                                .library
                                .array_callbacks
                                .push((*member, ArrayCallbackMethod::Every)),
                            "filter" => self
                                .library
                                .array_callbacks
                                .push((*member, ArrayCallbackMethod::Filter)),
                            "findIndex" => self
                                .library
                                .array_callbacks
                                .push((*member, ArrayCallbackMethod::FindIndex)),
                            "find" => self
                                .library
                                .array_callbacks
                                .push((*member, ArrayCallbackMethod::Find)),
                            "reduce" => self
                                .library
                                .array_callbacks
                                .push((*member, ArrayCallbackMethod::Reduce)),
                            "reduceRight" => self
                                .library
                                .array_callbacks
                                .push((*member, ArrayCallbackMethod::ReduceRight)),
                            "map" => self
                                .library
                                .array_callbacks
                                .push((*member, ArrayCallbackMethod::Map)),
                            "flatMap" => self
                                .library
                                .array_callbacks
                                .push((*member, ArrayCallbackMethod::FlatMap)),
                            "sort" => self
                                .library
                                .array_callbacks
                                .push((*member, ArrayCallbackMethod::Sort)),
                            "splice" => self.library.array_splice.push(*member),
                            _ => {}
                        }
                    }
                }
                if !concat.is_empty() {
                    self.library.array_concat.push(concat);
                }
            }
        }
    }

    fn collect_string_libraries(&mut self, program: &tsrs_compiler::Program) {
        for name in [
            "lib.es2017.string.d.ts",
            "lib.es2019.string.d.ts",
            "lib.es2021.string.d.ts",
        ] {
            let path = format!("{}/{name}", bundled::lib_path());
            if let Some(lib) = program.get_source_file(&path)
                && program.is_source_file_default_library(lib.path())
            {
                strings::collect(lib.as_node(), &mut self.library.string_declarations);
            }
        }
    }

    fn collect_iterable(&mut self, program: &tsrs_compiler::Program, checker: &mut Checker) {
        let iterable_path = format!("{}/lib.es2015.iterable.d.ts", bundled::lib_path());
        if let Some(lib) = program.get_source_file(&iterable_path)
            && program.is_source_file_default_library(lib.path())
        {
            collect_array_declarations(
                lib.as_node(),
                "Array",
                &mut self.library.array_declarations,
                &mut self.library.array_lengths,
            );
            collect_array_declarations(
                lib.as_node(),
                "ReadonlyArray",
                &mut self.library.readonly_array_declarations,
                &mut self.library.array_lengths,
            );
        }
        // `keys`, `values` and `entries` are declared in the iterable library, which is collected after the members above.
        for declaration in self
            .library
            .array_declarations
            .iter()
            .chain(&self.library.readonly_array_declarations)
        {
            if declaration.kind() == Kind::InterfaceDeclaration {
                for member in declaration.as_interface_declaration().members().nodes() {
                    if member.kind() != Kind::MethodSignature {
                        continue;
                    }
                    if let Some(iteration) = array_iteration(*member) {
                        self.library.array_iterators.push((*member, iteration));
                    }
                }
            }
        }
        if let Some(symbol) =
            checker.get_global_symbol_exported("Iterable", SymbolFlags::Type, None)
        {
            let declarations = symbol.declarations();
            if !declarations.is_empty()
                && declarations
                    .iter()
                    .all(|declaration| declaration.kind() == Kind::InterfaceDeclaration)
                && super::library_identity::only_default_library_declarations(program, declarations)
            {
                self.core.iterable_target =
                    Some(checker.get_declared_type_of_symbol_exported(symbol));
            }
        }
    }

    fn collect_bigint_and_wellknown(&mut self, program: &tsrs_compiler::Program) {
        let bigint_path = format!("{}/lib.es2020.bigint.d.ts", bundled::lib_path());
        if let Some(lib) = program.get_source_file(&bigint_path)
            && program.is_source_file_default_library(lib.path())
        {
            collect_scalar_constructor_declarations(
                lib.as_node(),
                "BigInt",
                &mut self.library.bigint_declarations,
                &mut self.library.bigint_signatures,
            );
            collect_bigint_as_n_declarations(
                lib.as_node(),
                &mut self.library.bigint_as_n_declarations,
            );
            // `BigInt.prototype.toString` is declared here and not with `Number`'s.
            collect_constructor_member(
                lib.as_node(),
                "BigInt",
                "toString",
                &mut self.library.number_to_string_declarations,
            );
        }
        let wellknown_path = format!("{}/lib.es2015.symbol.wellknown.d.ts", bundled::lib_path());
        if let Some(lib) = program.get_source_file(&wellknown_path)
            && program.is_source_file_default_library(lib.path())
        {
            collect_array_declarations(
                lib.as_node(),
                "Array",
                &mut self.library.array_declarations,
                &mut self.library.array_lengths,
            );
            collect_array_declarations(
                lib.as_node(),
                "ReadonlyArray",
                &mut self.library.readonly_array_declarations,
                &mut self.library.array_lengths,
            );
            collect_math_declarations(lib.as_node(), &mut self.library.math);
            collect_number_predicate_declarations(
                lib.as_node(),
                &mut self.library.number_predicate_declarations,
            );
            collect_number_to_string_declarations(
                lib.as_node(),
                &mut self.library.number_to_string_declarations,
            );
            collect_number_to_fixed_declarations(
                lib.as_node(),
                &mut self.library.number_to_fixed_declarations,
            );
            collect_object_keys_declarations(
                lib.as_node(),
                &mut self.library.object_keys_declarations,
            );
            collect_object_is_declarations(lib.as_node(), &mut self.library.object_is_declarations);
            collect_json_stringify_declarations(
                lib.as_node(),
                &mut self.library.json_stringify_declarations,
            );
            collect_number_to_exponential_declarations(
                lib.as_node(),
                &mut self.library.number_to_exponential_declarations,
            );
            collect_number_to_precision_declarations(
                lib.as_node(),
                &mut self.library.number_to_precision_declarations,
            );
        }
    }

    fn collect_collections(&mut self, program: &tsrs_compiler::Program, checker: &mut Checker) {
        self.library.maps = maps::Declarations::named(maps::Collection::Map);
        self.library.sets = maps::Declarations::named(maps::Collection::Set);
        self.library.weak_maps = maps::Declarations::named(maps::Collection::WeakMap);
        for lib in collection_libraries(program) {
            self.library.maps.collect(lib.as_node());
            self.library.sets.collect(lib.as_node());
            self.library.weak_maps.collect(lib.as_node());
        }
        let map_targets = self.library.maps.targets(checker);
        self.core.map_target = map_targets[0];
        self.core.readonly_map_target = map_targets[1];
        let set_targets = self.library.sets.targets(checker);
        self.core.set_target = set_targets[0];
        self.core.readonly_set_target = set_targets[1];
        self.core.weak_map_target = self.library.weak_maps.target(checker);
    }

    fn collect_promise(&mut self, program: &tsrs_compiler::Program) {
        let es5 = format!("{}/lib.es5.d.ts", bundled::lib_path());
        if let Some(lib) = program.get_source_file(&es5)
            && program.is_source_file_default_library(lib.path())
        {
            (self.library.promise_then, self.library.promise_catch) =
                super::promise_handler_declarations(lib.as_node());
        }
        for lib in program.get_source_files() {
            if program.is_source_file_default_library(lib.path()) {
                collect_scalar_constructor_declarations(
                    lib.as_node(),
                    "Promise",
                    &mut self.library.promise_declarations,
                    &mut Vec::new(),
                );
                let promise = lib.as_node();
                collect_constructor_member(
                    promise,
                    "PromiseConstructor",
                    "resolve",
                    &mut self.library.promise_resolves,
                );
                collect_constructor_member(
                    promise,
                    "PromiseConstructor",
                    "all",
                    &mut self.library.promise_alls,
                );
                collect_constructor_member(
                    promise,
                    "PromiseConstructor",
                    "race",
                    &mut self.library.promise_races,
                );
            }
        }
        self.library.promise_reject = self
            .library
            .promise_declarations
            .iter()
            .copied()
            .filter(|node| {
                node.kind() == Kind::InterfaceDeclaration
                    && node
                        .name()
                        .is_some_and(|name| name.text() == "PromiseConstructor")
            })
            .flat_map(|node| {
                node.as_interface_declaration()
                    .members()
                    .nodes()
                    .iter()
                    .copied()
            })
            .find(|member| {
                member.kind() == Kind::MethodSignature
                    && member.name().is_some_and(|name| name.text() == "reject")
            });
        self.library.promise_statics = self
            .library
            .promise_declarations
            .iter()
            .copied()
            .filter(|node| {
                node.kind() == Kind::InterfaceDeclaration
                    && node
                        .name()
                        .is_some_and(|name| name.text() == "PromiseConstructor")
            })
            .flat_map(|node| {
                node.as_interface_declaration()
                    .members()
                    .nodes()
                    .iter()
                    .copied()
            })
            .filter(|member| member.kind() == Kind::MethodSignature)
            .collect();
    }
    /// String's authenticated call identity is needed before the class
    /// member role census. Other scalar identities remain in the complete
    /// registry phase; the same collector answers both callers.
    fn authenticate_scalars(
        &mut self,
        program: &tsrs_compiler::Program,
        checker: &mut Checker,
        string_only: bool,
    ) {
        if !string_only {
            self.core.udon_int = self
                .host
                .trusted
                .iter()
                .find(|(_, capability)| *capability == HostSymbol::UdonInt)
                .and_then(|(node, _)| {
                    let symbol = checker.get_symbol_at_location_exported(node.name()?)?;
                    (symbol.declarations() == [*node])
                        .then(|| checker.get_declared_type_of_symbol_exported(symbol))
                });
        }
        let collect_string = self.library.string_constructor_declarations.is_empty();
        for lib in program.get_source_files() {
            if program.is_source_file_default_library(lib.path()) {
                if collect_string {
                    collect_scalar_constructor_declarations(
                        lib.as_node(),
                        "String",
                        &mut self.library.string_constructor_declarations,
                        &mut self.library.string_signatures,
                    );
                }
                if string_only {
                    continue;
                }
                collect_scalar_constructor_declarations(
                    lib.as_node(),
                    "Date",
                    &mut self.library.date_declarations,
                    &mut self.library.date_signatures,
                );
                collect_constructor_member(
                    lib.as_node(),
                    "DateConstructor",
                    "now",
                    &mut self.library.date_now_declarations,
                );
                for member in ["getTime", "valueOf"] {
                    collect_constructor_member(
                        lib.as_node(),
                        "Date",
                        member,
                        &mut self.library.date_value_methods,
                    );
                }
            }
        }
        self.core.string_symbol =
            builtin_symbol(checker, &self.library.string_constructor_declarations);
        self.authenticate_promise(checker);
        if string_only {
            return;
        }
        self.core.regexp_constructor_symbol =
            builtin_symbol(checker, &self.library.regexp_constructor_declarations);
        self.core.number_symbol = builtin_symbol(checker, &self.library.number_declarations);
        self.core.boolean_symbol = builtin_symbol(checker, &self.library.boolean_declarations);
        self.core.date_symbol = builtin_symbol(checker, &self.library.date_declarations);
        self.core.bigint_symbol = builtin_symbol(checker, &self.library.bigint_declarations);
        self.core.parse_int_symbol =
            self.library
                .parse_int_declarations
                .first()
                .and_then(|declaration| {
                    let symbol = checker.get_symbol_at_location_exported(declaration.name()?)?;
                    (symbol.declarations() == self.library.parse_int_declarations.as_slice()
                        && symbol.value_declaration() == Some(*declaration))
                    .then_some(symbol)
                });
    }
    fn authenticate_arrays(
        &mut self,
        program: &tsrs_compiler::Program,
        checker: &mut Checker,
        input: &SourceInventory,
        metadata_error: &mut Option<anyhow::Error>,
    ) {
        let source_nodes = &input.source_nodes;
        self.core.array_targets = arrays::Targets::authenticate(
            checker,
            &self.library.array_declarations,
            &self.library.readonly_array_declarations,
        );
        self.library.array_from_signatures = Vec::new();
        self.library.array_of_signatures = Vec::new();
        self.library.array_is_array_signatures = Vec::new();
        self.library.array_constructor_interfaces = Vec::new();
        self.library.array_length_signatures = Vec::new();
        self.library.array_empty_item_signatures = Vec::new();
        self.library.array_untyped_call_signatures = Vec::new();
        self.library.contextual_array_length_signatures = Vec::new();
        for library in [
            "lib.es5.d.ts",
            "lib.es2015.core.d.ts",
            "lib.es2015.iterable.d.ts",
            "lib.es2015.symbol.wellknown.d.ts",
        ] {
            let path = format!("{}/{}", bundled::lib_path(), library);
            if let Some(lib) = program.get_source_file(&path)
                && program.is_source_file_default_library(lib.path())
            {
                lib.as_node().for_each_child(&mut |node| {
                    if node.kind() == Kind::InterfaceDeclaration
                        && node.name().is_some_and(|name| {
                            name.kind() == Kind::Identifier && name.text() == "ArrayConstructor"
                        })
                    {
                        self.library.array_constructor_interfaces.push(node);
                        self.library.array_from_signatures.extend(
                            node.as_interface_declaration()
                                .members()
                                .nodes()
                                .iter()
                                .filter(|member| {
                                    member.kind() == Kind::MethodSignature
                                        && member.name().is_some_and(|name| {
                                            name.kind() == Kind::Identifier && name.text() == "from"
                                        })
                                })
                                .copied(),
                        );
                        self.library.array_is_array_signatures.extend(
                            node.as_interface_declaration()
                                .members()
                                .nodes()
                                .iter()
                                .filter(|member| {
                                    member.kind() == Kind::MethodSignature
                                        && member.name().is_some_and(|name| {
                                            name.kind() == Kind::Identifier
                                                && name.text() == "isArray"
                                        })
                                })
                                .copied(),
                        );
                        self.library.array_of_signatures.extend(
                            node.as_interface_declaration()
                                .members()
                                .nodes()
                                .iter()
                                .filter(|member| {
                                    member.kind() == Kind::MethodSignature
                                        && member.name().is_some_and(|name| {
                                            name.kind() == Kind::Identifier && name.text() == "of"
                                        })
                                })
                                .copied(),
                        );
                        if library == "lib.es5.d.ts" {
                            for member in node.as_interface_declaration().members().nodes() {
                                if member.kind() == Kind::ConstructSignature
                                    && member
                                        .as_construct_signature_declaration()
                                        .type_parameters()
                                        .is_none()
                                    && let Some(parameters) =
                                        member.as_construct_signature_declaration().parameters()
                                    && let [parameter] = parameters.nodes()
                                    && parameter
                                        .type_node()
                                        .is_some_and(|ty| ty.kind() == Kind::NumberKeyword)
                                    && parameter
                                        .as_parameter_declaration()
                                        .dot_dot_dot_token()
                                        .is_none()
                                {
                                    self.library
                                        .contextual_array_length_signatures
                                        .push(*member);
                                }
                                if member.kind() == Kind::CallSignature
                                    && member
                                        .as_call_signature_declaration()
                                        .type_parameters()
                                        .is_none()
                                    && let Some(parameters) =
                                        member.as_call_signature_declaration().parameters()
                                    && let [parameter] = parameters.nodes()
                                    && parameter
                                        .type_node()
                                        .is_some_and(|ty| ty.kind() == Kind::NumberKeyword)
                                {
                                    self.library.array_untyped_call_signatures.push(*member);
                                }
                                // `Array<T>(n)` is `new Array<T>(n)` (ECMAScript calls the
                                // constructor either way), so its call signature counts too.
                                let type_parameters = match member.kind() {
                                    Kind::ConstructSignature => member
                                        .as_construct_signature_declaration()
                                        .type_parameters(),
                                    Kind::CallSignature => {
                                        member.as_call_signature_declaration().type_parameters()
                                    }
                                    _ => None,
                                };
                                if let Some(type_parameters) = type_parameters
                                    && let [type_parameter] = type_parameters.nodes()
                                {
                                    // Empty generic Array calls select the variadic item overload,
                                    // not the length overload. Authenticate its single T[] rest
                                    // parameter against this signature's own type parameter.
                                    if let [parameter] = member.parameters()
                                        && parameter
                                            .as_parameter_declaration()
                                            .dot_dot_dot_token()
                                            .is_some()
                                        && let Some(array_type) = parameter
                                            .type_node()
                                            .filter(|ty| ty.kind() == Kind::ArrayType)
                                        && let element =
                                            array_type.as_array_type_node().element_type()
                                        && element.kind() == Kind::TypeReference
                                        && let Some(name) = type_parameter.name()
                                        && let Some(symbol) =
                                            checker.get_symbol_at_location_exported(name)
                                        && checker.get_symbol_at_location_exported(
                                            element.as_type_reference_node().type_name(),
                                        ) == Some(symbol)
                                    {
                                        self.library.array_empty_item_signatures.push(*member);
                                    }
                                    let signature =
                                        checker.get_signature_from_declaration_exported(*member);
                                    if let [parameter] = signature.parameters()
                                        && crate::check::element_types::symbol_type(
                                            checker, *parameter,
                                        )
                                        .flags()
                                            == TypeFlags::Number
                                    {
                                        self.library.array_length_signatures.push(*member);
                                    }
                                }
                            }
                        }
                    }
                    false
                });
            }
        }
        let constructor_interfaces_valid = !self.library.array_constructor_interfaces.is_empty()
            && self
                .library
                .array_constructor_interfaces
                .iter()
                .all(|node| {
                    checker
                        .get_symbol_at_location_exported(node.name().unwrap())
                        .is_some_and(|symbol| {
                            symbol.declarations().iter().all(|declaration| {
                                self.library
                                    .array_constructor_interfaces
                                    .contains(declaration)
                            })
                        })
                });
        self.core.array_constructor_symbol = self
            .library
            .array_declarations
            .iter()
            .find(|node| node.kind() == Kind::VariableDeclaration)
            .and_then(|declaration| {
                let symbol = checker.get_symbol_at_location_exported(declaration.name()?)?;
                (constructor_interfaces_valid
                    && symbol
                        .declarations()
                        .iter()
                        .all(|node| self.library.array_declarations.contains(node))
                    && symbol.value_declaration() == Some(*declaration))
                .then_some(symbol)
            });
        // Diagnose unsafe allocation contracts before unrelated carrier lowering.
        // The source inventory includes unused declarations just like source type policy.
        if let Err(error) = allocations::validate(
            checker,
            &input.written_nodes,
            self.core.array_constructor_symbol,
            allocations::ArrayLibrary {
                signatures: &self.library.contextual_array_length_signatures,
                fill: self.library.array_fill,
            },
            self.core.array_targets,
            &self.library.maps,
            self.core.map_target,
        ) {
            metadata_error.get_or_insert(error);
        }
        if let Err(error) = allocations::validate_weak_maps(
            checker,
            source_nodes,
            &self.library.maps,
            &self.library.weak_maps,
        ) {
            metadata_error.get_or_insert(error);
        }
    }
    fn authenticate_numeric(&mut self, checker: &mut Checker) {
        self.authenticate_math_symbol(checker);
        self.authenticate_scalar_types(checker);
        self.authenticate_min_int64();
        self.authenticate_string_ops();
        self.authenticate_bit_converter();
        self.authenticate_fixed_arrays();
        self.authenticate_system_array(checker);
        self.authenticate_convert(checker);
        self.authenticate_mathf(checker);
    }
    fn authenticate_math_symbol(&mut self, checker: &mut Checker) {
        self.core.math_symbol = self.library.math.variable.and_then(|declaration| {
            let symbol = checker.get_symbol_at_location_exported(declaration.name()?)?;
            (symbol.value_declaration() == Some(declaration)
                && symbol
                    .declarations()
                    .iter()
                    .all(|node| self.library.math.globals.contains(node)))
            .then_some(symbol)
        });
    }
    fn authenticate_scalar_types(&mut self, checker: &mut Checker) {
        self.core.udon_byte = self.trusted_declared_type(checker, HostSymbol::UdonByte);
        self.core.udon_double = self.trusted_declared_type(checker, HostSymbol::UdonDouble);
        self.core.udon_float = self.trusted_declared_type(checker, HostSymbol::UdonFloat);
        self.core.udon_long = self.trusted_declared_type(checker, HostSymbol::UdonLong);
        self.core.udon_uint = self.trusted_declared_type(checker, HostSymbol::UdonUInt);
        self.core.udon_ulong = self.trusted_declared_type(checker, HostSymbol::UdonULong);
    }
    fn trusted_declared_type(&self, checker: &mut Checker, wanted: HostSymbol) -> Option<P<Type>> {
        self.host
            .trusted
            .iter()
            .find(|(_, kind)| *kind == wanted)
            .and_then(|(declaration, _)| {
                let symbol = checker.get_symbol_at_location_exported(declaration.name()?)?;
                (symbol.declarations() == [*declaration])
                    .then(|| checker.get_declared_type_of_symbol_exported(symbol))
            })
    }
    fn authenticate_min_int64(&mut self) {
        self.core.min_int64_method = None;
        for (declaration, kind) in &self.host.trusted {
            if *kind == HostSymbol::SystemMath {
                declaration.for_each_child(&mut |member| {
                    if member.kind() == Kind::MethodDeclaration
                        && member.modifier_flags().contains(ModifierFlags::Static)
                        && member.name().is_some_and(|name| {
                            name.kind() == Kind::Identifier && name.text() == "MinInt64"
                        })
                    {
                        self.core.min_int64_method = Some(member);
                    }
                    false
                });
            }
        }
    }
    fn authenticate_string_ops(&mut self) {
        self.core.string_op_methods = Vec::new();
        for (declaration, kind) in &self.host.trusted {
            if *kind != HostSymbol::SystemStringOps {
                continue;
            }
            declaration.for_each_child(&mut |member| {
                if member.kind() == Kind::MethodDeclaration
                    && member.modifier_flags().contains(ModifierFlags::Static)
                {
                    let operation = match member.name().map(|n| n.text()) {
                        Some("Length") => Some(crate::hir::StringOp::Length),
                        Some("Substring") => Some(crate::hir::StringOp::Substring),
                        Some("CharCodeAt") => Some(crate::hir::StringOp::CharCodeAt),
                        Some("Replace") => Some(crate::hir::StringOp::Replace),
                        _ => None,
                    };
                    if let Some(operation) = operation {
                        self.core.string_op_methods.push((member, operation));
                    }
                }
                false
            });
        }
    }
    fn authenticate_bit_converter(&mut self) {
        for (declaration, kind) in &self.host.trusted {
            if *kind != HostSymbol::SystemBitConverter {
                continue;
            }
            declaration.for_each_child(&mut |member| {
                if member.kind() == Kind::MethodDeclaration
                    && member.modifier_flags().contains(ModifierFlags::Static)
                {
                    let output = match member.name().map(|n| n.text()) {
                        Some("ToInt32") => Some(crate::hir::ScalarKind::UdonInt),
                        Some("ToUInt32") => Some(crate::hir::ScalarKind::UdonUInt),
                        Some("ToUInt64") => Some(crate::hir::ScalarKind::UdonULong),
                        _ => None,
                    };
                    if let Some(output) = output {
                        self.core.bit_converter_methods.push((member, output));
                    }
                }
                false
            });
        }
    }
    fn authenticate_host_methods(&mut self) {
        use crate::hir::{LogFormat, LogLevel, LogMethod};
        self.core.log_methods = Vec::new();
        self.core.udon_array_empty = Vec::new();
        for (declaration, kind) in &self.host.trusted {
            if *kind == HostSymbol::UdonArray {
                declaration.for_each_child(&mut |member| {
                    if member.kind() == Kind::MethodDeclaration
                        && member.modifier_flags().contains(ModifierFlags::Static)
                        && member.name().is_some_and(|name| name.text() == "empty")
                    {
                        self.core.udon_array_empty.push(member);
                    }
                    false
                });
                continue;
            }
            let (members, levels, format): (P<Node>, &[(&str, LogLevel)], LogFormat) = match kind {
                HostSymbol::Debug => (
                    *declaration,
                    &[
                        ("Log", LogLevel::Log),
                        ("LogWarning", LogLevel::Warning),
                        ("LogError", LogLevel::Error),
                    ],
                    LogFormat::Unity,
                ),
                HostSymbol::Console => {
                    let Some(literal) = declaration.type_node() else {
                        continue;
                    };
                    (
                        literal,
                        &[
                            ("log", LogLevel::Log),
                            ("info", LogLevel::Log),
                            ("debug", LogLevel::Log),
                            ("warn", LogLevel::Warning),
                            ("error", LogLevel::Error),
                        ],
                        LogFormat::Console,
                    )
                }
                _ => continue,
            };
            members.for_each_child(&mut |member| {
                if matches!(
                    member.kind(),
                    Kind::MethodDeclaration | Kind::MethodSignature
                ) && let Some(name) =
                    member.name().filter(|name| name.kind() == Kind::Identifier)
                    && let Some((_, level)) =
                        levels.iter().find(|(declared, _)| *declared == name.text())
                {
                    self.core.log_methods.push((
                        member,
                        LogMethod {
                            level: *level,
                            format,
                        },
                    ));
                }
                false
            });
        }
    }
    fn authenticate_fixed_arrays(&mut self) {
        self.core.byte_array_methods = Vec::new();
        for (declaration, kind) in &self.host.trusted {
            if !matches!(
                kind,
                HostSymbol::SystemByteArray
                    | HostSymbol::SystemInt32Array
                    | HostSymbol::SystemInt64Array
                    | HostSymbol::SystemBooleanArray
                    | HostSymbol::SystemSingleArray
            ) {
                continue;
            }
            declaration.for_each_child(&mut |member| {
                if member.kind() == Kind::MethodDeclaration
                    && member.modifier_flags().contains(ModifierFlags::Static)
                    && let Some(name) = member.name().filter(|name| name.kind() == Kind::Identifier)
                {
                    use crate::hir::ByteArrayCall as Op;
                    let operation = match name.text() {
                        "Create" => Some(Op::Create),
                        "CreateNative" => {
                            self.core.native_byte_creates.push(member);
                            Some(Op::Create)
                        }
                        "Get" => Some(Op::Get),
                        "Set" => Some(Op::Set),
                        "Length" => Some(Op::Length),
                        _ => None,
                    };
                    if let Some(operation) = operation {
                        self.core
                            .byte_array_methods
                            .push((member, operation, *kind));
                    }
                }
                false
            });
        }
    }
    fn authenticate_system_array(&mut self, checker: &mut Checker) {
        self.core.system_array_methods = Vec::new();
        for (declaration, kind) in &self.host.trusted {
            if *kind != HostSymbol::SystemArray {
                continue;
            }
            declaration.for_each_child(&mut |member| {
                if member.kind() == Kind::MethodDeclaration
                    && member.modifier_flags().contains(ModifierFlags::Static)
                    && let Some(name) = member.name().filter(|name| name.kind() == Kind::Identifier)
                {
                    use crate::hir::SystemArrayCall as Op;
                    let signature = checker.get_signature_from_declaration_exported(member);
                    let operation = match (name.text(), signature.parameters().len()) {
                        ("CopyNative", 5) => Some(Op::CopyNative),
                        ("Copy", 3) => Some(Op::Copy),
                        ("Copy", 5) => Some(Op::CopyRange),
                        ("ConstrainedCopy", 5) => Some(Op::ConstrainedCopy),
                        ("Clear", 3) => Some(Op::Clear),
                        ("Reverse", 1) => Some(Op::Reverse),
                        ("Reverse", 3) => Some(Op::ReverseRange),
                        _ => None,
                    };
                    if let Some(operation) = operation {
                        self.core.system_array_methods.push((
                            member,
                            name.text().to_owned(),
                            operation,
                        ));
                    }
                }
                false
            });
        }
    }
    fn authenticate_convert(&mut self, checker: &mut Checker) {
        self.core.convert_methods = Vec::new();
        for (declaration, kind) in &self.host.trusted {
            if *kind != HostSymbol::Convert {
                continue;
            }
            declaration.for_each_child(&mut |member| {
                if member.kind() == Kind::MethodDeclaration
                    && member.modifier_flags().contains(ModifierFlags::Static)
                    && let Some(name) = member.name().filter(|name| name.kind() == Kind::Identifier)
                {
                    let output = match name.text() {
                        "ToInt32" => Some((ScalarKind::UdonInt, self.core.udon_int)),
                        "ToInt64" => Some((ScalarKind::UdonLong, self.core.udon_long)),
                        "ToUInt32" => Some((ScalarKind::UdonUInt, self.core.udon_uint)),
                        "ToUInt64" => Some((ScalarKind::UdonULong, self.core.udon_ulong)),
                        "ToDouble" => Some((ScalarKind::Number, self.core.udon_double)),
                        "ToSingle" => Some((ScalarKind::Single, self.core.udon_float)),
                        "ToBoolean" => Some((ScalarKind::Boolean, None)),
                        _ => None,
                    };
                    let signature = checker.get_signature_from_declaration_exported(member);
                    if let Some((output, expected)) = output
                        && let [parameter] = signature.parameters()
                        && {
                            let returned = checker.get_return_type_of_signature_exported(signature);
                            if output == ScalarKind::Boolean {
                                returned.flags().intersects(TypeFlags::Boolean)
                            } else {
                                is_udon_int(returned, expected)
                            }
                        }
                    {
                        let ty = crate::check::element_types::symbol_type(checker, *parameter);
                        let input = [
                            (ScalarKind::UdonByte, self.core.udon_byte),
                            (ScalarKind::UdonInt, self.core.udon_int),
                            (ScalarKind::UdonLong, self.core.udon_long),
                            (ScalarKind::UdonUInt, self.core.udon_uint),
                            (ScalarKind::UdonULong, self.core.udon_ulong),
                            (ScalarKind::Single, self.core.udon_float),
                            (ScalarKind::Number, self.core.udon_double),
                        ]
                        .into_iter()
                        .find_map(|(kind, expected)| is_udon_int(ty, expected).then_some(kind));
                        if let Some(input) = input
                            && (output != ScalarKind::UdonLong
                                || matches!(
                                    input,
                                    ScalarKind::UdonByte
                                        | ScalarKind::UdonInt
                                        | ScalarKind::UdonUInt
                                        | ScalarKind::UdonULong
                                ))
                            && (output != ScalarKind::UdonUInt || input == ScalarKind::UdonByte)
                            && (output != ScalarKind::UdonULong || input == ScalarKind::UdonByte)
                            // The published ToBoolean overloads cover the numeric inputs the VM
                            // implements; UInt32 has none.
                            && (output != ScalarKind::Boolean || input != ScalarKind::UdonUInt)
                        {
                            self.core.convert_methods.push((
                                member,
                                name.text().to_owned(),
                                ConvertCall { input, output },
                            ));
                        }
                    }
                }
                false
            });
        }
    }
    fn authenticate_mathf(&mut self, checker: &mut Checker) {
        self.core.mathf_methods = Vec::new();
        let udon_int = self.core.udon_int;
        for (declaration, kind) in &self.host.trusted {
            if !matches!(
                kind,
                HostSymbol::Mathf | HostSymbol::SystemSingle | HostSymbol::SystemMath
            ) {
                continue;
            }
            declaration.for_each_child(&mut |member| {
                if member.kind() == Kind::MethodDeclaration
                    && member.modifier_flags().contains(ModifierFlags::Static)
                {
                    let signature = checker.get_signature_from_declaration_exported(member);
                    let integer_overload = signature.parameters().first().is_some_and(|first| {
                        let ty = crate::check::element_types::symbol_type(checker, *first);
                        is_udon_int(ty, udon_int)
                    });
                    let intrinsic = match member
                        .name()
                        .filter(|name| name.kind() == Kind::Identifier)
                        .map(|name| name.text())
                    {
                        Some("Add") if *kind == HostSymbol::SystemSingle => {
                            Some(MathfIntrinsic::SingleAdd)
                        }
                        Some("Subtract") if *kind == HostSymbol::SystemSingle => {
                            Some(MathfIntrinsic::SingleSubtract)
                        }
                        Some("Multiply") if *kind == HostSymbol::SystemSingle => {
                            Some(MathfIntrinsic::SingleMultiply)
                        }
                        Some("Divide") if *kind == HostSymbol::SystemSingle => {
                            Some(MathfIntrinsic::SingleDivide)
                        }
                        Some("LessThan") if *kind == HostSymbol::SystemSingle => {
                            Some(MathfIntrinsic::SingleLessThan)
                        }
                        Some("LessThanOrEqual") if *kind == HostSymbol::SystemSingle => {
                            Some(MathfIntrinsic::SingleLessThanOrEqual)
                        }
                        Some("GreaterThan") if *kind == HostSymbol::SystemSingle => {
                            Some(MathfIntrinsic::SingleGreaterThan)
                        }
                        Some("GreaterThanOrEqual") if *kind == HostSymbol::SystemSingle => {
                            Some(MathfIntrinsic::SingleGreaterThanOrEqual)
                        }
                        _ if *kind == HostSymbol::SystemSingle => None,
                        // System.Math is .NET notation: only the double overloads the
                        // published stub declares, never the Mathf (Single) intrinsics.
                        Some("Abs") if *kind == HostSymbol::SystemMath => {
                            Some(MathfIntrinsic::SystemAbs)
                        }
                        Some("Truncate") if *kind == HostSymbol::SystemMath => {
                            Some(MathfIntrinsic::SystemTruncate)
                        }
                        Some("Pow") if *kind == HostSymbol::SystemMath => {
                            Some(MathfIntrinsic::SystemPow)
                        }
                        _ if *kind == HostSymbol::SystemMath => None,
                        Some("IsPowerOfTwo") if integer_overload => {
                            Some(MathfIntrinsic::IsPowerOfTwo)
                        }
                        Some("NextPowerOfTwo") if integer_overload => {
                            Some(MathfIntrinsic::NextPowerOfTwo)
                        }
                        Some("ClosestPowerOfTwo") if integer_overload => {
                            Some(MathfIntrinsic::ClosestPowerOfTwo)
                        }
                        Some(name @ ("Clamp" | "Min" | "Max" | "Abs")) if integer_overload => {
                            Some(match name {
                                "Abs" => MathfIntrinsic::AbsInt,
                                "Clamp" => MathfIntrinsic::ClampInt,
                                "Min" => MathfIntrinsic::MinInt,
                                _ => MathfIntrinsic::MaxInt,
                            })
                        }
                        Some("Clamp") => Some(MathfIntrinsic::Clamp),
                        Some("Clamp01") => Some(MathfIntrinsic::Clamp01),
                        Some("Lerp") => Some(MathfIntrinsic::Lerp),
                        Some("Pow") => Some(MathfIntrinsic::Pow),
                        Some("CeilToInt") => Some(MathfIntrinsic::CeilToInt),
                        Some("FloorToInt") => Some(MathfIntrinsic::FloorToInt),
                        Some("RoundToInt") => Some(MathfIntrinsic::RoundToInt),
                        Some("Abs") => Some(MathfIntrinsic::Abs),
                        Some("Floor") => Some(MathfIntrinsic::Floor),
                        Some("Ceil") => Some(MathfIntrinsic::Ceil),
                        Some("Min") => Some(MathfIntrinsic::Min),
                        Some("Max") => Some(MathfIntrinsic::Max),
                        Some("Sqrt") => Some(MathfIntrinsic::Sqrt),
                        Some("Sin") => Some(MathfIntrinsic::Sin),
                        Some("Cos") => Some(MathfIntrinsic::Cos),
                        Some("Tan") => Some(MathfIntrinsic::Tan),
                        Some("SmoothStep") => Some(MathfIntrinsic::SmoothStep),
                        Some("MoveTowards") => Some(MathfIntrinsic::MoveTowards),
                        Some("InverseLerp") => Some(MathfIntrinsic::InverseLerp),
                        Some("LerpUnclamped") => Some(MathfIntrinsic::LerpUnclamped),
                        Some("Repeat") => Some(MathfIntrinsic::Repeat),
                        Some("PingPong") => Some(MathfIntrinsic::PingPong),
                        Some("DeltaAngle") => Some(MathfIntrinsic::DeltaAngle),
                        Some("LerpAngle") => Some(MathfIntrinsic::LerpAngle),
                        Some("MoveTowardsAngle") => Some(MathfIntrinsic::MoveTowardsAngle),
                        Some("Approximately") => Some(MathfIntrinsic::Approximately),
                        Some("Atan2") => Some(MathfIntrinsic::Atan2),
                        Some("Atan") => Some(MathfIntrinsic::Atan),
                        Some("Asin") => Some(MathfIntrinsic::Asin),
                        Some("Acos") => Some(MathfIntrinsic::Acos),
                        Some("Log") if signature.parameters().len() == 2 => {
                            Some(MathfIntrinsic::LogBase)
                        }
                        Some("Log") => Some(MathfIntrinsic::Log),
                        Some("Log10") => Some(MathfIntrinsic::Log10),
                        Some("Exp") => Some(MathfIntrinsic::Exp),
                        Some("GammaToLinearSpace") => Some(MathfIntrinsic::GammaToLinearSpace),
                        Some("LinearToGammaSpace") => Some(MathfIntrinsic::LinearToGammaSpace),
                        Some("PerlinNoise") => Some(MathfIntrinsic::PerlinNoise),
                        Some("PerlinNoise1D") => Some(MathfIntrinsic::PerlinNoise1D),
                        Some("Sign") => Some(MathfIntrinsic::Sign),
                        Some("Round") => Some(MathfIntrinsic::Round),
                        _ => None,
                    };
                    if let Some(intrinsic) = intrinsic {
                        self.core.mathf_methods.push((member, intrinsic));
                    }
                }
                false
            });
        }
    }
}

/// Maps a declared TypeScript type to its Udon ABI spelling and value type.
fn external_operand(
    checker: &mut Checker,
    core: &CoreDeclarations,
    native_types: &[(P<Type>, NativeKind)],
    ty: P<Type>,
) -> Option<(ValueType, String)> {
    if ty.flags() == TypeFlags::Void {
        return None;
    }
    // `unknown` is the host's `object`: a value the program can hold and hand back, not read.
    if ty.flags() == TypeFlags::Unknown {
        return Some((ValueType::UNKNOWN, "SystemObject".into()));
    }
    if super::types::is_udon_int(ty, core.udon_int) {
        return Some((ValueType::plain(ScalarKind::UdonInt), "SystemInt32".into()));
    }
    if Some(ty) == core.udon_float {
        return Some((ValueType::plain(ScalarKind::Single), "SystemSingle".into()));
    }
    if Some(ty) == core.udon_double {
        return Some((ValueType::plain(ScalarKind::Number), "SystemDouble".into()));
    }
    if let Some(kind) = super::types::native_kind(checker, ty, native_types)
        && !matches!(kind, NativeKind::List)
    {
        return Some((ValueType::native(kind), kind.udon_type().into()));
    }
    if let Some(value) = super::types::nullable_external(checker, ty, native_types) {
        return Some((value, value.payload.and_then(external_udon_type)?.into()));
    }
    match super::types::value_type(ty, core.udon_int).ok()? {
        value if value == ValueType::plain(ScalarKind::Boolean) => {
            Some((value, "SystemBoolean".into()))
        }
        // A string the host may answer with null (`string | null`) is still a SystemString.
        value
            if value.payload == Some(PayloadKind::Scalar(ScalarKind::String))
                && !value.undefined =>
        {
            Some((value, "SystemString".into()))
        }
        _ => None,
    }
}

/// The external class whose instance type is `ty`.
fn external_instance_class(
    native_types: &[(P<Type>, NativeKind)],
    ty: P<Type>,
) -> Option<ExternalType> {
    native_types.iter().find_map(|(declared, kind)| match kind {
        NativeKind::External(class) if *declared == ty => Some(*class),
        _ => None,
    })
}

/// The external class a parameter of type `typeof Class` names.
fn external_class(
    checker: &mut Checker,
    native_types: &[(P<Type>, NativeKind)],
    ty: P<Type>,
) -> Option<ExternalType> {
    let symbol = ty.symbol()?;
    if !symbol.flags().contains(tsrs_ast::SymbolFlags::Class)
        || crate::check::element_types::symbol_type(checker, symbol) != ty
    {
        return None;
    }
    let instance = checker.get_declared_type_of_symbol_exported(symbol);
    native_types.iter().find_map(|(declared, kind)| match kind {
        NativeKind::External(class) if *declared == instance => Some(*class),
        _ => None,
    })
}

fn external_udon_type(payload: crate::hir::PayloadKind) -> Option<&'static str> {
    match payload {
        crate::hir::PayloadKind::Native(kind @ NativeKind::External(_)) => Some(kind.udon_type()),
        _ => None,
    }
}

fn external_constructor(
    checker: &mut Checker,
    core: &CoreDeclarations,
    native_types: &[(P<Type>, NativeKind)],
    class: ExternalType,
    member: P<Node>,
) -> Option<NativeConstructor> {
    let signature = checker.get_signature_from_declaration_exported(member);
    let mut arguments = Vec::new();
    let mut spelled = Vec::new();
    for parameter in signature.parameters() {
        let ty = crate::check::element_types::symbol_type(checker, *parameter);
        let (value, udon) = external_operand(checker, core, native_types, ty)?;
        arguments.push(value);
        spelled.push(udon);
    }
    let owner = class.0.udon;
    Some(NativeConstructor::External(external(
        class,
        true,
        ExternalAccess::Constructor {
            signature: format!("{owner}.__ctor__{}__{owner}", spelled.join("_")),
            arguments,
        },
    )))
}

/// The CLR name of a member whose published TypeScript spelling differs from it, so a stub can
/// keep the lowerCamelCase property name its callers already write.
fn udon_member_name<'a>(owner: &str, name: &'a str) -> &'a str {
    match (owner, name) {
        ("SystemTextStringBuilder", "length") => "Length",
        _ => name,
    }
}

/// The type that declares the receiver's externs, which is the receiver's own Udon type except for
/// the behaviour, whose members come from the event receiver interface it implements.
fn member_owner(receiver: ExternalType) -> &'static str {
    if std::ptr::eq(receiver.0, &UDON_BEHAVIOUR) {
        "VRCUdonCommonInterfacesIUdonEventReceiver"
    } else {
        receiver.0.udon
    }
}

/// Whether the host declares the class `name` as a Unity object: a reference that may be `null`.
pub fn is_unity_object_class(name: &str) -> bool {
    EXTERNAL_TYPES.iter().any(|(declared, class)| {
        *declared == name && class.unity_object && !class.struct_storage.is_some()
    })
}

/// Whether `this` is the receiver of the class's instance members: the behaviour handle is bound by
/// the VM, so the program reads it as its owner instead of evaluating the object.
pub fn is_behaviour_handle(receiver: ExternalType) -> bool {
    std::ptr::eq(receiver.0, &UDON_BEHAVIOUR)
}

/// The component array of the behaviours of an object, and the class of the object that has them.
pub fn behaviour_array_type() -> ExternalType {
    ExternalType(&tables::UDON_BEHAVIOUR_ARRAY)
}

pub fn system_type() -> ExternalType {
    ExternalType(&tables::SYSTEM_TYPE)
}

pub fn game_object_type() -> ExternalType {
    ExternalType(&tables::GAME_OBJECT)
}

/// The class of a behaviour handle, whose members the event receiver interface declares.
pub fn behaviour_handle_type() -> ExternalType {
    ExternalType(&UDON_BEHAVIOUR)
}

/// An external member with what the shared extern table says about it.
fn external(
    receiver: ExternalType,
    is_static: bool,
    access: ExternalAccess,
) -> &'static ExternalMember {
    ExternalMember {
        receiver,
        is_static,
        runs_no_program_code: typeudon_externs::host_effects::runs_no_program_code(&access),
        access,
    }
    .intern()
}

/// The owner read that stands for `this` in a behaviour handle member.
pub fn behaviour_owner() -> &'static ExternalMember {
    external(ExternalType(&UDON_BEHAVIOUR), false, ExternalAccess::Owner)
}

/// The physical pair of an owner-bound allocation reference. This names the
/// actual owning component and the opaque allocation carrier, not a source
/// object's permission to publish or a callback method's dispatch authority.
#[derive(Clone, Copy)]
pub struct OwnerReferenceTransport {
    owner: &'static ExternalMember,
}
impl OwnerReferenceTransport {
    pub fn owner_read(self) -> &'static ExternalMember {
        self.owner
    }
    pub fn owner_type(self) -> ValueType {
        ValueType::native(NativeKind::External(self.owner.receiver))
    }
    /// A receiving slot may not yet hold a reference. Resolution checks this
    /// before reading the actual allocation's private lifetime stamp.
    pub fn allocation_type(self) -> ValueType {
        ValueType {
            null: true,
            ..crate::hir::owner_reference_wire_type()
        }
    }
}
pub fn owner_reference_transport() -> OwnerReferenceTransport {
    OwnerReferenceTransport {
        owner: behaviour_owner(),
    }
}

fn external_member(
    checker: &mut Checker,
    core: &CoreDeclarations,
    native_types: &[(P<Type>, NativeKind)],
    host_enums: &[(P<Type>, HostEnum)],
    receiver: ExternalType,
    member: P<Node>,
) -> Option<NativeMember> {
    let is_static = member.modifier_flags().contains(ModifierFlags::Static);
    let name = member
        .name()
        .filter(|name| name.kind() == Kind::Identifier)?
        .text();
    let access = match member.kind() {
        Kind::PropertyDeclaration => {
            let symbol = checker.get_symbol_at_location_exported(member.name()?)?;
            let ty = crate::check::element_types::symbol_type(checker, symbol);
            let host_enum = host_enums
                .iter()
                .find(|(declared, _)| *declared == ty)
                .map(|(_, host_enum)| host_enum.clone());
            let (value, udon) = match &host_enum {
                Some(host_enum) => (
                    ValueType::plain(ScalarKind::Number),
                    host_enum.udon.to_owned(),
                ),
                None => external_operand(checker, core, native_types, ty)?,
            };
            let owner = member_owner(receiver);
            let name = udon_member_name(owner, name);
            ExternalAccess::Property {
                getter: format!("{owner}.__get_{name}__{udon}"),
                setter: (!member.modifier_flags().contains(ModifierFlags::Readonly)).then(|| {
                    // `enabled` and `name` come from Behaviour and Object, whose properties keep the void ABI.
                    let returns = if receiver.0.field_members && !matches!(name, "enabled" | "name")
                    {
                        ""
                    } else {
                        "__SystemVoid"
                    };
                    format!("{owner}.__set_{name}__{udon}{returns}")
                }),
                value,
                host_enum,
            }
        }
        Kind::MethodDeclaration => {
            let signature = checker.get_signature_from_declaration_exported(member);
            let mut arguments = Vec::new();
            let mut enums = Vec::new();
            let mut spelled = Vec::new();
            let mut type_argument = None;
            // `Lookup<T extends Class>()` names its class by the constraint of its one type
            // parameter; the extern still takes it as a leading System.Type.
            let type_parameters = member.type_parameters();
            if let [parameter] = type_parameters.iter().collect::<Vec<_>>().as_slice() {
                let constraint = parameter.as_type_parameter_declaration().constraint()?;
                let constraint = checker.get_type_from_type_node_exported(constraint);
                let class = external_instance_class(native_types, constraint)?;
                type_argument = Some((0, class.0.clr, true));
                spelled.push("SystemType".to_owned());
            } else if !type_parameters.is_empty() {
                return None;
            }
            let mut optional_enums = 0;
            for (position, parameter) in signature.parameters().iter().enumerate() {
                let ty = crate::check::element_types::symbol_type(checker, *parameter);
                let optional = parameter
                    .declarations()
                    .first()
                    .is_some_and(|declaration| declaration.question_token().is_some());
                let ty = if optional {
                    checker.get_non_nullable_type(ty)
                } else {
                    ty
                };
                // A trailing optional host enum may be left out, and the call site then supplies
                // its zero member. Other optional parameters keep their existing meaning.
                let host_enum = host_enums.iter().find(|(declared, _)| *declared == ty);
                if optional && let Some((_, host_enum)) = host_enum {
                    if !host_enum.values.contains(&0) {
                        return None;
                    }
                    optional_enums += 1;
                } else if optional_enums > 0 {
                    return None;
                }
                if let Some((_, host_enum)) =
                    host_enums.iter().find(|(declared, _)| *declared == ty)
                {
                    arguments.push(ValueType::plain(ScalarKind::Number));
                    enums.push(Some(host_enum.clone()));
                    spelled.push(host_enum.udon.to_owned());
                    continue;
                }
                if let Some(class) = external_class(checker, native_types, ty) {
                    // One System.Type parameter is the only class-valued form Udon has.
                    if type_argument
                        .replace((position, class.0.clr, false))
                        .is_some()
                    {
                        return None;
                    }
                    spelled.push("SystemType".to_owned());
                    continue;
                }
                let (value, udon) = external_operand(checker, core, native_types, ty)?;
                arguments.push(value);
                enums.push(None);
                spelled.push(udon);
            }
            let returned = checker.get_return_type_of_signature_exported(signature);
            // The authenticated SDK declaration determines the out-result contract.
            // Do not admit an optional scalar as a normal input or an ordinary extern result.
            let out_policy = tables::by_reference_result(receiver, name);
            let (result, mut returned) = if out_policy == Some(ByRefResult::UndefinedOnFailure) {
                let [player, key] = arguments.as_slice() else {
                    return None;
                };
                if !is_static
                    || type_argument.is_some()
                    || signature.parameters().len() != 2
                    || !signature.parameters().iter().all(|parameter| {
                        parameter
                            .declarations()
                            .first()
                            .is_some_and(|declaration| declaration.question_token().is_none())
                    })
                    || *player != ValueType::native(NativeKind::External(ExternalType(&PLAYER_API)))
                    || *key != ValueType::plain(ScalarKind::String)
                {
                    return None;
                }
                let optional_int = ValueType {
                    undefined: true,
                    ..ValueType::plain(ScalarKind::UdonInt)
                };
                if super::types::value_type(returned, core.udon_int).ok()? != optional_int {
                    return None;
                }
                (Some(optional_int), "SystemInt32".into())
            } else {
                match external_operand(checker, core, native_types, returned) {
                    Some((value, udon)) => (Some(value), udon),
                    None if returned.flags() == TypeFlags::Void => (None, "SystemVoid".into()),
                    None => return None,
                }
            };
            // A component lookup returns the Component base whatever class it was asked for.
            let returns_array = matches!(
                result.and_then(|value| value.payload),
                Some(crate::hir::PayloadKind::Native(NativeKind::External(class)))
                    if class.0.component_array
            );
            let component_result = result.is_some()
                && !returns_array
                && (type_argument.is_some() || (receiver.0.component_array && name == "Get"));
            if component_result {
                returned = "UnityEngineComponent".into();
            }
            // The extern answers an `object` whatever variable it was asked for. The result slot
            // is declared with the variable's own type, and the result is stored under its own
            // type whatever the slot declares (checked through public APIs), so
            // the read is a narrowing by declaration and needs no cast.
            if name == "GetProgramVariable" && std::ptr::eq(receiver.0, &UDON_BEHAVIOUR) {
                returned = "SystemObject".into();
            }
            let owner = member_owner(receiver);
            // A struct's arithmetic is an Udon operator, whose operands include the receiver; the
            // method names are the ones the Vector3 declaration already uses.
            // The value to write is an `object` in the extern, whatever the variable's own type.
            if name == "SetProgramVariable"
                && std::ptr::eq(receiver.0, &UDON_BEHAVIOUR)
                && let Some(value) = spelled.last_mut()
            {
                *value = "SystemObject".into();
            }
            let operator = if receiver.0.struct_storage.is_some() && !is_static {
                match name {
                    "Add" => Some("op_Addition"),
                    "Subtract" => Some("op_Subtraction"),
                    "Multiply" => Some("op_Multiply"),
                    "Divide" => Some("op_Division"),
                    _ => None,
                }
            } else {
                None
            };
            if operator.is_some() {
                spelled.insert(0, owner.to_owned());
            }
            let name = operator.unwrap_or(name);
            // Spell the payload as the last parameter, and the success flag as the ABI result.
            let result_by_reference = out_policy.filter(|_| result.is_some());
            if result_by_reference.is_some() {
                spelled.push(format!("{returned}Ref"));
                returned = "SystemBoolean".into();
            }
            let parameters = spelled.join("_");
            ExternalAccess::Method {
                signature: if parameters.is_empty() {
                    format!("{owner}.__{name}__{returned}")
                } else {
                    format!("{owner}.__{name}__{parameters}__{returned}")
                },
                result_by_reference,
                arguments,
                result,
                type_argument,
                component_result,
                enums,
                optional_enums,
            }
        }
        _ => return None,
    };
    Some(NativeMember::External(external(
        receiver, is_static, access,
    )))
}

/// The object members of a match-array `groups` property type, without its `undefined` arm.
fn collect_regexp_groups_members(ty: P<Type>, out: &mut Vec<P<Type>>) {
    if ty.flags().intersects(TypeFlags::Union) {
        for member in ty.types() {
            collect_regexp_groups_members(*member, out);
        }
    } else if !nullability::is_nullish(ty) && !out.contains(&ty) {
        out.push(ty);
    }
}
