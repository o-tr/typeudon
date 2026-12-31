//! Which functions of a program are the compiler's own: the declarations of the helper sources
//! the driver linked (`NUMBER_TEXT_SOURCE`, `BIGINT_TEXT_SOURCE`, `STRING_TEXT_SOURCE`) and the
//! functions of the regular-expression matcher the normalization appended.
use crate::{CompileOptions, hir as h};
use oxc_allocator::Allocator;
use oxc_ast::ast::{BindingPattern, Declaration, Program, Statement};
use oxc_parser::Parser;
use oxc_semantic::SemanticBuilder;
use oxc_span::SourceType;
use oxc_syntax::symbol::SymbolFlags;
use std::{collections::HashSet, sync::OnceLock};

/// The name a top-level statement of a helper source declares: its function's, or the one binding
/// of its constant.
fn declared_name<'a>(statement: &'a Statement<'_>) -> Option<&'a str> {
    let function = |declaration: &'a Declaration<'_>| match declaration {
        Declaration::FunctionDeclaration(function) => {
            function.id.as_ref().map(|id| id.name.as_str())
        }
        Declaration::VariableDeclaration(variable) => match variable.declarations.as_slice() {
            [declarator] => match &declarator.id {
                BindingPattern::BindingIdentifier(id) => Some(id.name.as_str()),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    };
    match statement {
        Statement::FunctionDeclaration(declaration) => {
            declaration.id.as_ref().map(|id| id.name.as_str())
        }
        Statement::VariableDeclaration(variable) => match variable.declarations.as_slice() {
            [declarator] => match &declarator.id {
                BindingPattern::BindingIdentifier(id) => Some(id.name.as_str()),
                _ => None,
            },
            _ => None,
        },
        Statement::ClassDeclaration(class) => class.id.as_ref().map(|id| id.name.as_str()),
        Statement::ExportDeclaration(export) => function(&export.declaration),
        _ => None,
    }
}

/// One compiler-owned source: the names it declares and the names it reserves.
struct Inventory {
    source: &'static str,
    declared: HashSet<String>,
    reserved: HashSet<String>,
}

impl Inventory {
    fn new(source: &'static str) -> Self {
        let allocator = Allocator::default();
        let parsed = Parser::new(&allocator, source, SourceType::ts()).parse();
        let bound = SemanticBuilder::new().build(&parsed.program);
        let scoping = bound.semantic.scoping();
        let root = scoping.root_scope_id();
        let declared = parsed
            .program
            .body
            .iter()
            .filter_map(declared_name)
            .map(str::to_owned)
            .collect();
        let reserved = scoping
            .symbol_ids()
            .filter(|symbol| scoping.symbol_scope_id(*symbol) == root)
            .map(|symbol| scoping.symbol_name(symbol).to_string())
            .chain(
                scoping
                    .root_unresolved_references()
                    .keys()
                    .map(ToString::to_string),
            )
            .collect();
        Self {
            source,
            declared,
            reserved,
        }
    }
}

/// The top-level declarations a dynamic helper source names.
fn declared_of(source: &str) -> HashSet<String> {
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, source, SourceType::ts()).parse();
    parsed
        .program
        .body
        .iter()
        .filter_map(declared_name)
        .map(str::to_owned)
        .collect()
}

fn number() -> &'static Inventory {
    static INVENTORY: OnceLock<Inventory> = OnceLock::new();
    INVENTORY.get_or_init(|| Inventory::new(crate::NUMBER_TEXT_SOURCE))
}
fn bigint() -> &'static Inventory {
    static INVENTORY: OnceLock<Inventory> = OnceLock::new();
    INVENTORY.get_or_init(|| Inventory::new(crate::BIGINT_TEXT_SOURCE))
}
fn strings() -> &'static Inventory {
    static INVENTORY: OnceLock<Inventory> = OnceLock::new();
    INVENTORY.get_or_init(|| Inventory::new(crate::STRING_TEXT_SOURCE))
}

/// The names a helper source declares or reads from the global scope, which the linker gives no
/// declaration of the program.
pub(crate) fn taken() -> &'static HashSet<String> {
    static TAKEN: OnceLock<HashSet<String>> = OnceLock::new();
    TAKEN.get_or_init(|| {
        // The regular-expression helpers read the global scope too.
        let regexp = [
            typeudon_frontend_regexp::regexp_test::AUTOMATON,
            crate::regexp_value::VALUE_SOURCE,
            crate::regexp_value::FUNCTION_HELPERS,
        ]
        .map(Inventory::new);
        [number(), bigint(), strings()]
            .into_iter()
            .chain(&regexp)
            .flat_map(|inventory| inventory.reserved.iter().cloned())
            .collect()
    })
}

fn linked_inventories(options: &CompileOptions<'_>) -> impl Iterator<Item = &'static Inventory> {
    type LoadInventory = fn() -> &'static Inventory;
    let sources: [(bool, LoadInventory); 3] = [
        (options.links_number_source(), number),
        (options.bigint_helpers, bigint),
        (options.string_helpers, strings),
    ];
    sources
        .into_iter()
        .filter(|(enabled, _)| *enabled)
        .map(|(_, load)| load())
}

/// The sources `text` holds that `options` does not link, which the lowering drops from the fully
/// checked text. A family the text leaves out is not dropped: a declaration of its names is the
/// author's own function.
pub(crate) fn unlinked(text: &Text, options: &CompileOptions<'_>) -> Vec<&'static HashSet<String>> {
    [
        (options.links_number_source(), number()),
        (options.bigint_helpers, bigint()),
        (options.string_helpers, strings()),
    ]
    .into_iter()
    .zip(text.present)
    .filter(|((linked, _), present)| *present && !linked)
    .map(|((_, inventory), _)| &inventory.declared)
    .collect()
}

/// The helper sources the check reads for `source`, and the name by which the author's text
/// collides with a family, if it does. Why also a family the attempt does not link: the check is
/// most of an attempt, and a retry that changed the text would redo it, so a family the program
/// may ask for (`helper_demand`) is read from the first attempt on. Why not a family the
/// author's names collide with: a program may declare `Math` or a helper's name while no helper is
/// needed, so such a family stays out of the text and is refused only when an attempt links it.
pub(crate) fn text(source: &str, options: &CompileOptions<'_>) -> Result<Text, String> {
    let families = [
        (options.links_number_source(), number()),
        (options.bigint_helpers, bigint()),
        (options.string_helpers, strings()),
    ];
    let (collisions, reads) = reserved_collisions(source, &[number(), bigint(), strings()]);
    let asked = crate::shared_parse::with_recovered(source, |syntax| {
        crate::helper_demand::may_ask(&syntax.program)
    });
    let mut text = String::new();
    let mut present = [false; 3];
    for (index, ((linked, inventory), collision)) in
        families.into_iter().zip(collisions).enumerate()
    {
        match collision {
            Some(name) if linked => return Err(name),
            Some(_) => {}
            // A program that names a helper itself keeps the family out until an attempt links it,
            // so that the name is unknown, as it is to any program that links no helper.
            None if (reads[index] || !asked[index]) && !linked => {}
            None => {
                present[index] = true;
                text.push('\n');
                text.push_str(inventory.source);
            }
        }
    }
    let mut regexp_declared = HashSet::new();
    let mut regexp_value_class = None;
    let mut regexp_matchers = Vec::new();
    if let Some((prefix, uses_values)) = crate::regexp_lower::lowerable_prefix(source) {
        let (mut runtime, names) = crate::regexp_code::automaton(source, &prefix);
        if uses_values {
            runtime
                .push_str(&crate::regexp_value::VALUE_SOURCE.replace("__typeudon_regex", &prefix));
            runtime.push('\n');
            runtime.push_str(
                &crate::regexp_value::FUNCTION_HELPERS.replace("__typeudon_regex", &prefix),
            );
            regexp_value_class = Some(crate::regexp_lower::value_class_name(&prefix));
        }
        regexp_matchers = names;
        regexp_declared = declared_of(&runtime);
        text.push('\n');
        text.push_str(&runtime);
    }
    Ok(Text {
        text,
        present,
        regexp_declared,
        regexp_value_class,
        regexp_matchers,
    })
}

/// The helper text of one attempt and which families it holds, in the order number, bigint,
/// strings, and the regular-expression matcher when its lowering is chosen.
pub(crate) struct Text {
    pub text: String,
    present: [bool; 3],
    regexp_declared: HashSet<String>,
    regexp_value_class: Option<String>,
    regexp_matchers: Vec<String>,
}

impl Text {
    /// The exact declarations of the checked regular-expression helper source, when it is present.
    pub(crate) fn regexp_declarations(&self) -> &HashSet<String> {
        &self.regexp_declared
    }

    /// Whether the text holds the Number printer's source.
    pub(crate) fn holds_number(&self) -> bool {
        self.present[0]
    }

    /// Whether the text holds the bigint helper source.
    pub(crate) fn holds_bigint(&self) -> bool {
        self.present[1]
    }

    /// The names the linked helper sources declare at the top level.
    pub(crate) fn declared_names(&self) -> typeudon_hir::HashSet<String> {
        [number(), bigint(), strings()]
            .into_iter()
            .zip(self.present)
            .filter(|(_, present)| *present)
            .flat_map(|(inventory, _)| inventory.declared.iter())
            .chain(&self.regexp_declared)
            .cloned()
            .collect()
    }

    /// The names of the matchers written for constant patterns.
    pub(crate) fn regexp_matchers(&self) -> &[String] {
        &self.regexp_matchers
    }

    pub(crate) fn regexp_value_class(&self) -> Option<&str> {
        self.regexp_value_class.as_deref()
    }
}

/// Whether `statement` declares a function or a constant that one of `sources` declares.
pub fn declared_by(statement: &Statement<'_>, sources: &[&HashSet<String>]) -> bool {
    declared_name(statement).is_some_and(|name| sources.iter().any(|names| names.contains(name)))
}

/// The functions of `program` that a linked helper source declares, or the regular-expression
/// source written for this program (`regexp`, the names `Text::regexp_declarations` recorded).
/// Why by name: the text was reprinted since the driver appended the sources, so no offset marks
/// where they begin. A name is the helper's whenever its source is linked, because a second
/// declaration of it is refused as a duplicate.
pub fn linked(
    program: &Program<'_>,
    options: &CompileOptions<'_>,
    regexp: &h::HashSet<String>,
) -> h::HashSet<h::FunctionId> {
    let sources: Vec<&HashSet<String>> = linked_inventories(options)
        .map(|inventory| &inventory.declared)
        .collect();
    if sources.is_empty() && regexp.is_empty() {
        return h::HashSet::default();
    }
    program
        .body
        .iter()
        .filter_map(|statement| match statement {
            Statement::FunctionDeclaration(function) => function.id.as_ref(),
            _ => None,
        })
        .filter(|name| {
            regexp.contains(name.name.as_str())
                || sources
                    .iter()
                    .any(|names| names.contains(name.name.as_str()))
        })
        .map(|name| h::FunctionId(name.span.start))
        .collect()
}

/// The functions of the Number printer source when `options` links it.
pub fn linked_number(
    program: &Program<'_>,
    options: &CompileOptions<'_>,
) -> h::HashSet<h::FunctionId> {
    if !options.links_number_source() {
        return h::HashSet::default();
    }
    let names = &number().declared;
    program
        .body
        .iter()
        .filter_map(|statement| match statement {
            Statement::FunctionDeclaration(function) => function.id.as_ref(),
            _ => None,
        })
        .filter(|name| names.contains(name.name.as_str()))
        .map(|name| h::FunctionId(name.span.start))
        .collect()
}

/// The generated RegExp class is compiler-owned too, not an author-written collection of
/// methods that must all survive the backend's unused-body validation. The class identity
/// comes from the same AST declaration that lowering used for its receiver shape. Keep
/// constructors, whose identities also occur in layout metadata.
pub fn linked_object_methods(
    program: &Program<'_>,
    ir: &h::Program,
    class_name: Option<&str>,
    helpers: &mut h::HashSet<h::FunctionId>,
) {
    let Some(class_name) = class_name else {
        return;
    };
    let Some(shape) = program.body.iter().find_map(|statement| match statement {
        Statement::ClassDeclaration(class) => class
            .id
            .as_ref()
            .filter(|id| id.name.as_str() == class_name)
            .map(|id| h::ShapeId(id.span.start)),
        _ => None,
    }) else {
        return;
    };
    helpers.extend(
        ir.functions
            .values()
            .filter(|function| {
                function.kind == h::CallableKind::ObjectMethod
                    && function.object_shape == Some(shape)
            })
            .map(|function| function.id),
    );
}

/// For each of `inventories`, whether the source reads a name it declares, and the first top-level name of `source` that its helper source also
/// declares or reads from the global scope (`Infinity`, `Math`), if any.
/// Why a diagnostic of its own: the helpers are appended to the author's text, where such a name
/// is otherwise refused only as a duplicate declaration at the helper, or, for a global, silently
/// read by the helper as the author's binding.
fn reserved_collisions(
    source: &str,
    inventories: &[&Inventory; 3],
) -> ([Option<String>; 3], [bool; 3]) {
    crate::shared_parse::with_recovered(source, |syntax| {
        let scoping = syntax.scoping_recovered();
        let root = scoping.root_scope_id();
        let names: Vec<String> = scoping
            .symbol_ids()
            .filter(|symbol| scoping.symbol_scope_id(*symbol) == root)
            .filter(|symbol| {
                // An interface or type alias lives in type space and shadows no value.
                let flags = scoping.symbol_flags(*symbol);
                !(flags.intersects(SymbolFlags::Interface | SymbolFlags::TypeAlias)
                    && !flags.intersects(SymbolFlags::Value | SymbolFlags::Import))
            })
            .map(|symbol| scoping.symbol_name(symbol).to_string())
            .collect();
        let collisions = inventories.map(|inventory| {
            names
                .iter()
                .find(|name| inventory.reserved.contains(*name))
                .cloned()
        });
        let reads = inventories.map(|inventory| {
            scoping
                .root_unresolved_references()
                .keys()
                .any(|name| inventory.declared.contains(name.as_str()))
        });
        (collisions, reads)
    })
}
