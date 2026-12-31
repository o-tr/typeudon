//! The declared type of a synchronized `string[]` field: `(string | null)[]`.
//!
//! A string array that arrives over the network can hold CLR `null`, which a `string` element does
//! not allow, so the checker is told that the field holds what the array can hold. Every use of the
//! field then follows from the type checker's rules for a nullable element (an element read is
//! `string | null`, a `for...of` binding is too, an alias or a parameter of the array has the same
//! type), and the lowering needs no rule of its own for the field. Why a declared type of the
//! checker and not a fact of the lowering: the checker types an expression by its TypeScript type,
//! so only the declaration the program checks against makes a read and every alias of it agree.
//! The text as written is checked separately (`diagnose_as_written`), where storing `null` in an
//! element is still the error TypeScript reports.
//!
//! Which fields: by the resolved type of the annotation and the binding of the decorator. Why not
//! the spelling: `string[]`, `Array<string>`, `(string)[]` and an alias of either are one type, and
//! a decorator is `@UdonSynced` when it resolves to the host's declaration, whatever name an import
//! gave it. A field whose decorator is something else keeps its type and is refused later as an
//! unsupported synchronized array.
use super::*;
use tsrs_compiler::Program;

/// Makes `checker` see each synchronized `string[]` field of the program as `(string | null)[]`.
/// Every checker of the program needs it: the types belong to the checker that made them.
pub(crate) fn declare(checker: &mut Checker, program: &Program) {
    let Some(file) = program.get_source_file(&crate::check::input_path()) else {
        return;
    };
    if !crate::spelled_names::may_spell(file.text(), "UdonSynced") {
        return;
    }
    let fields = fields(checker, program, file.as_node());
    if fields.is_empty() {
        return;
    }
    let null = checker.get_null_type();
    let string = checker.string_type;
    let element = checker.get_union_type_exported(&[string, null]);
    let array = checker.create_array_type(element);
    checker
        .type_node_instance
        .extend(fields.into_iter().map(|annotation| (annotation, array)));
}

/// Whether the program has a field `declare` retypes, so that its text also needs a check as
/// written.
pub fn declares(source: &str) -> bool {
    if !crate::spelled_names::may_spell(source, "UdonSynced") {
        return false;
    }
    let program = input_program(source);
    let Some(file) = program.get_source_file(&crate::check::input_path()) else {
        return false;
    };
    let checker = program.get_type_checker_for_file(&program.context, file);
    !checker.type_node_instance.is_empty()
}

/// The annotation of each instance field decorated with the host's `@UdonSynced` whose declared type
/// is the library's `Array<string>`.
fn fields(checker: &mut Checker, program: &Program, file: P<Node>) -> Vec<P<Node>> {
    let Some(host_file) = program.get_source_file("/udon.d.ts") else {
        return Vec::new();
    };
    let mut nodes = Vec::new();
    collect_nodes(file, &mut nodes);
    let mut result = Vec::new();
    for node in &nodes {
        if node.kind() != Kind::PropertyDeclaration
            || node.modifier_flags().contains(ModifierFlags::Static)
        {
            continue;
        }
        let Some(annotation) = node.type_node() else {
            continue;
        };
        let decorated = node.decorators().iter().any(|decorator| {
            let Some(mut callee) = decorator.expression() else {
                return false;
            };
            if callee.kind() == Kind::CallExpression
                && let Some(inner) = callee.expression()
            {
                callee = inner;
            }
            if callee.kind() != Kind::Identifier {
                return false;
            }
            let Some(mut symbol) = checker.get_symbol_at_location_exported(callee) else {
                return false;
            };
            if symbol.flags().contains(SymbolFlags::Alias) {
                symbol = checker.get_aliased_symbol(symbol);
            }
            matches!(symbol.declarations(), [only]
                if only.kind() == Kind::FunctionDeclaration
                    && only.name().is_some_and(|name| name.text() == "UdonSynced")
                    && in_file(*only, host_file.as_node()))
        });
        if !decorated || !is_string_array(checker, annotation, &nodes) {
            continue;
        }
        result.push(annotation);
    }
    result
}

fn is_string_array(checker: &mut Checker, annotation: P<Node>, input: &[P<Node>]) -> bool {
    let ty = crate::check::element_types::type_at(checker, annotation);
    if ty.flags() != TypeFlags::Object || ty.target() != Some(checker.global_array_type) {
        return false;
    }
    let Some(symbol) = ty.symbol() else {
        return false;
    };
    !symbol.declarations().is_empty()
        && symbol.declarations().iter().all(|d| !input.contains(d))
        && matches!(
            crate::type_arguments(checker, ty),
            [element] if element.flags() == TypeFlags::String
        )
}

/// Whether `node` is inside `file`. Why a parent walk and not a search of the file: the host file
/// is large and this runs for every source that names the decorator.
fn in_file(mut node: P<Node>, file: P<Node>) -> bool {
    while let Some(parent) = node.parent() {
        node = parent;
    }
    node == file
}
