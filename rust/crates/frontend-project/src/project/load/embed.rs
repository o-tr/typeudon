//! A behaviour class that another module builds with `new` is compiled into that program as a
//! plain helper class: `private readonly lz4 = new Lz4()` owns its own instance, which is exactly
//! what Node does, so the dependency needs no second component and no Inspector wiring.
//!
//! The rewrite blanks the class's decorator, its `extends TypeUdonBehaviour` and a leading
//! `super();` in place, so every byte offset of the file stays what it was written as. It runs on
//! the graph of one compile, so the class's own program, compiled from its own entry, still sees
//! the behaviour.
//!
//! Why not a class with another class decorator: it may run code at load or replace the class, and
//! blanking it would hide that from the checks that refuse it.
//!
//! Why not a class that redeclares a member of the host base: the rewrite removes the base before
//! the project is type-checked, so TypeScript would no longer see an incompatible override such as
//! `private InteractionText = "x"`. Only a plain event override (`Start(): void`) keeps its meaning.
//!
//! The same holds for an interface merged into the class and for an event whose inferred result is
//! not `void`.
//!
//! Why not a class that declares a decorated member: an Inspector field or a synchronized
//! variable needs a component to live in, and a helper has none; the class keeps its decorator and
//! the later stages refuse the construction as before.
use super::*;
use crate::project::HOST;
use oxc_ast_visit::{Visit, walk};
use oxc_semantic::{Scoping, SymbolId};
use oxc_span::{GetSpan, Span};
use std::collections::BTreeMap;
use std::sync::OnceLock;
use typeudon_frontend_registration::top_level;
use typeudon_frontend_support::host_import_bindings::HostImport;
use typeudon_semantics::property_name::property_name;

struct Constructions<'s> {
    scoping: &'s Scoping,
    symbols: HashSet<SymbolId>,
}

impl<'a> Visit<'a> for Constructions<'_> {
    fn visit_new_expression(&mut self, expression: &NewExpression<'a>) {
        if let Expression::Identifier(name) = &expression.callee
            && let Some(symbol) = self.scoping.get_reference(name.reference_id()).symbol_id()
        {
            self.symbols.insert(symbol);
        }
        walk::walk_new_expression(self, expression);
    }
}

struct ValueReturns(bool);

impl<'a> Visit<'a> for ValueReturns {
    fn visit_return_statement(&mut self, statement: &ReturnStatement<'a>) {
        self.0 |= statement.argument.is_some();
    }
}

/// Whether an interface in the module is merged into the class. Its members are not in the class
/// body, so the redeclaration check cannot see them.
fn merged_with_interface(program: &Program<'_>, name: &str) -> bool {
    program.body.iter().any(|statement| match statement {
        Statement::TSInterfaceDeclaration(interface) => interface.id.name == name,
        Statement::ExportDeclaration(export) => matches!(&export.declaration,
            Declaration::TSInterfaceDeclaration(interface) if interface.id.name == name),
        _ => false,
    })
}

/// The members that `UdonBehaviour` and `TypeUdonBehaviour` declare in the host declarations.
struct HostMembers<'h> {
    names: &'h mut HashSet<String>,
}

impl<'a> Visit<'a> for HostMembers<'_> {
    fn visit_class(&mut self, class: &Class<'a>) {
        if class
            .id
            .as_ref()
            .is_some_and(|id| matches!(id.name.as_str(), "UdonBehaviour" | "TypeUdonBehaviour"))
        {
            for member in &class.body.body {
                let key = match member {
                    ClassElement::MethodDefinition(method) if !method.r#static => &method.key,
                    ClassElement::PropertyDefinition(property) if !property.r#static => {
                        &property.key
                    }
                    _ => continue,
                };
                if let Some(name) = property_name(key).map(std::borrow::Cow::into_owned) {
                    self.names.insert(name);
                }
            }
        }
        walk::walk_class(self, class);
    }
}

pub(super) fn host_members() -> &'static HashSet<String> {
    static NAMES: OnceLock<HashSet<String>> = OnceLock::new();
    NAMES.get_or_init(|| {
        let allocator = Allocator::default();
        let parsed = Parser::new(&allocator, HOST, SourceType::d_ts()).parse();
        let mut names = HashSet::default();
        HostMembers { names: &mut names }.visit_program(&parsed.program);
        names
    })
}

/// Whether the class declares an instance member that the host base also declares (or a computed one whose name is not a literal), other than an
/// event method written as `Name(): void` that the host declares with that same shape.
fn redeclares_host_member(class: &Class<'_>) -> bool {
    class.body.body.iter().any(|member| {
        let (key, is_static, computed) = match member {
            ClassElement::MethodDefinition(method)
                if method.kind != MethodDefinitionKind::Constructor =>
            {
                (&method.key, method.r#static, method.computed)
            }
            ClassElement::PropertyDefinition(property) => {
                (&property.key, property.r#static, property.computed)
            }
            ClassElement::AccessorProperty(property) => {
                (&property.key, property.r#static, property.computed)
            }
            _ => return false,
        };
        let name = property_name(key);
        let name = name.as_deref();
        // A computed key that is not a literal may name a host member through a constant, which
        // only the type checker resolves, so it is refused rather than guessed.
        if !is_static && computed && name.is_none() {
            return true;
        }
        if is_static || !name.is_some_and(|name| host_members().contains(name)) {
            return false;
        }
        let ClassElement::MethodDefinition(method) = member else {
            return true;
        };
        let function = &method.value;
        // Without an annotation the result is inferred, so a value `return` (even in a nested
        // function, which is over-cautious) keeps the class a behaviour.
        let void_result = match &function.return_type {
            Some(annotation) => matches!(annotation.type_annotation, TSType::TSVoidKeyword(_)),
            None => {
                let mut returns = ValueReturns(false);
                if let Some(body) = &function.body {
                    returns.visit_function_body(body);
                }
                !returns.0
            }
        };
        !(method.kind == MethodDefinitionKind::Method
            && method
                .accessibility
                .is_none_or(|access| access == TSAccessibility::Public)
            && !method.optional
            && matches!(
                name,
                Some("Start" | "Update" | "LateUpdate" | "FixedUpdate" | "Interact")
            )
            && function.params.items.is_empty()
            && function.params.rest.is_none()
            && function.type_parameters.is_none()
            && !function.r#async
            && !function.generator
            && void_result)
    })
}

fn blank(text: &mut String, span: Span) {
    let (start, end) = (span.start as usize, span.end as usize);
    // One space per byte keeps every offset of the file; line breaks stay for the line numbers.
    let padded: String = text[start..end]
        .chars()
        .flat_map(|c| {
            let fill = if c == '\n' || c == '\r' { c } else { ' ' };
            std::iter::repeat_n(fill, c.len_utf8())
        })
        .collect();
    text.replace_range(start..end, &padded);
}

/// The imported names of `program` that `new` builds, with the module each comes from. The
/// callee is matched to the import by binding, not by spelling.
fn built_imports(program: &Program<'_>, scoping: &Scoping) -> Vec<(String, String)> {
    let mut found = Constructions {
        scoping,
        symbols: HashSet::default(),
    };
    found.visit_program(program);
    let mut out = vec![];
    for statement in &program.body {
        let Statement::ImportDeclaration(import) = statement else {
            continue;
        };
        for specifier in import.specifiers.iter().flatten() {
            if let ImportDeclarationSpecifier::ImportSpecifier(specifier) = specifier
                && found.symbols.contains(&specifier.local.symbol_id())
            {
                out.push((
                    import.source.value.display().to_string(),
                    specifier.imported.name().to_string(),
                ));
            }
        }
    }
    out
}

/// What a module exports under a name: a class it declares, or the export of another module.
enum Exported {
    Class(String),
    From(String, String),
}

fn exported(program: &Program<'_>, name: &str) -> Option<Exported> {
    let local = program.body.iter().find_map(|statement| match statement {
        Statement::ExportDeclaration(export) => match &export.declaration {
            Declaration::ClassDeclaration(class) => class
                .id
                .as_ref()
                .filter(|id| id.name == name)
                .map(|id| Ok(id.name.to_string())),
            _ => None,
        },
        Statement::ExportFromDeclaration(export) => export
            .specifiers
            .iter()
            .find(|specifier| specifier.exported.name() == name)
            .map(|specifier| {
                Err(Exported::From(
                    export.source.value.display().to_string(),
                    specifier.local.name().to_string(),
                ))
            }),
        Statement::ExportNamedDeclaration(export) => export
            .specifiers
            .iter()
            .find(|specifier| specifier.exported.name() == name)
            .map(|specifier| Ok(specifier.local.name().to_string())),
        _ => None,
    })?;
    let local = match local {
        Ok(local) => local,
        Err(from) => return Some(from),
    };
    // A name exported by its own module's `export { ... }` is a class here or an import.
    if top_level::classes(program).any(|class| {
        class
            .id
            .as_ref()
            .is_some_and(|id| id.name == local.as_str())
    }) {
        return Some(Exported::Class(local));
    }
    program.body.iter().find_map(|statement| {
        let Statement::ImportDeclaration(import) = statement else {
            return None;
        };
        import.specifiers.iter().flatten().find_map(|specifier| {
            let ImportDeclarationSpecifier::ImportSpecifier(specifier) = specifier else {
                return None;
            };
            (specifier.local.name == local.as_str()).then(|| {
                Exported::From(
                    import.source.value.display().to_string(),
                    specifier.imported.name().to_string(),
                )
            })
        })
    })
}

/// Whether `name` is the host's `TypeUdonBehaviour`, imported from its stub module.
fn is_host_base(program: &Program<'_>, scoping: &Scoping, name: &IdentifierReference<'_>) -> bool {
    HostImport::TYPE_UDON_BEHAVIOUR.names(program, scoping, name)
}

impl Graph {
    /// The module that declares the class `from` imports as `name` from `specifier`, and the name
    /// it declares it by, through any re-exports.
    fn declaring_class(
        &self,
        from: &Path,
        specifier: &str,
        name: &str,
    ) -> Option<(PathBuf, String)> {
        let mut seen: HashSet<(PathBuf, String)> = HashSet::default();
        let mut path = self.resolve(from, specifier).ok()?;
        let mut name = name.to_owned();
        while seen.insert((path.clone(), name.clone())) {
            let allocator = Allocator::default();
            let parsed =
                Parser::new(&allocator, &self.files.get(&path)?.source, SourceType::ts()).parse();
            match exported(&parsed.program, &name)? {
                Exported::Class(class) => return Some((path, class)),
                Exported::From(specifier, imported) => {
                    path = self.resolve(&path, &specifier).ok()?;
                    name = imported;
                }
            }
        }
        None
    }

    pub(super) fn embed_constructed_behaviours(&mut self, entry: &Path) -> Result<()> {
        let mut wanted: BTreeMap<PathBuf, BTreeSet<String>> = BTreeMap::new();
        // Only modules the entry runs can trigger an embedding: a type-only or scanned-in file that
        // builds the class is no part of this program.
        let mut reached = vec![entry.to_owned()];
        let mut seen: HashSet<PathBuf> = HashSet::default();
        while let Some(path) = reached.pop() {
            if !seen.insert(path.clone()) {
                continue;
            }
            if let Some(file) = self.files.get(&path) {
                reached.extend(
                    file.edges
                        .iter()
                        .filter(|e| e.runtime)
                        .map(|e| e.target.clone()),
                );
            }
        }
        let reachable: Vec<(&PathBuf, &str)> = self
            .files
            .iter()
            .filter(|(path, _)| seen.contains(*path))
            .map(|(path, file)| (path, file.source.as_str()))
            .collect();
        let built = super::par_map(&reachable, |(_, source)| {
            let allocator = Allocator::default();
            let parsed = Parser::new(&allocator, source, SourceType::ts()).parse();
            let semantic = SemanticBuilder::new().build(&parsed.program);
            built_imports(&parsed.program, semantic.semantic.scoping())
        });
        for ((path, _), built) in reachable.iter().zip(built) {
            for (specifier, name) in built {
                if let Some((target, class)) = self.declaring_class(path, &specifier, &name)
                    && target != entry
                {
                    wanted.entry(target).or_default().insert(class);
                }
            }
        }
        for (path, names) in wanted {
            // Embedding blanks the class's decorator in the source of the whole graph, which would
            // make the `@SubBehaviour` field's class a plain class too.
            if let Some((_, _, name)) =
                self.sub_behaviours.iter().find(|(from, specifier, name)| {
                    self.declaring_class(from, specifier, name)
                        .is_some_and(|(target, class)| target == path && names.contains(&class))
                })
            {
                typeudon_hir::bail_unsupported!(
                    "{name} is used as a @SubBehaviour and also built with new elsewhere: a behaviour class is either a component or compiled into its owner"
                );
            }
            let mut text = self.files[&path].source.clone();
            let allocator = Allocator::default();
            let parsed = Parser::new(&allocator, &text, SourceType::ts()).parse();
            let semantic = SemanticBuilder::new().build(&parsed.program);
            let scoping = semantic.semantic.scoping();
            let mut edits = vec![];
            for class in top_level::classes(&parsed.program) {
                let Some(id) = &class.id else { continue };
                if !names.contains(id.name.as_str())
                    || class.decorators.len() != 1
                    || !plain_behaviour_decorator(&parsed.program, scoping, &class.decorators[0])
                    || class
                        .heritage
                        .as_ref()
                        .is_some_and(|heritage| heritage.type_arguments.is_some())
                    || class.type_parameters.is_some()
                    || !constructor_is_plain(class)
                    || class.body.body.iter().any(member_is_decorated)
                    || redeclares_host_member(class)
                    || merged_with_interface(&parsed.program, id.name.as_str())
                {
                    continue;
                }
                let Some(Expression::Identifier(base)) =
                    class.heritage.as_ref().map(|heritage| &heritage.expression)
                else {
                    continue;
                };
                if !is_host_base(&parsed.program, scoping, base) {
                    continue;
                }
                for decorator in &class.decorators {
                    edits.push(decorator.span());
                }
                // From the end of the name (or its type parameters) to the end of the base, so a
                // comment between them goes too and no keyword is searched for in the text.
                let from = class
                    .type_parameters
                    .as_ref()
                    .map_or(id.span.end, |parameters| parameters.span.end);
                edits.push(Span::new(from, base.span.end));
                if let Some(span) = leading_super(class) {
                    edits.push(span);
                }
            }
            for span in edits {
                blank(&mut text, span);
            }
            self.files.get_mut(&path).unwrap().source = text;
        }
        Ok(())
    }
}

/// The classes of `source` that carry a decorator: the roots. A class without one that extends
/// `TypeUdonBehaviour` is a sub-behaviour, which only a `@SubBehaviour` field holds. Why any
/// decorator and not only the plain `@UdonBehaviour()`: a root in another form is refused where it
/// is compiled, and must not pass here as a sub-behaviour.
pub fn declared_roots(source: &str) -> Vec<String> {
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, source, SourceType::ts()).parse();
    roots_of(&parsed.program)
}

/// `declared_roots` of a module that is parsed already.
pub fn roots_of(program: &Program<'_>) -> Vec<String> {
    top_level::classes(program)
        .filter(|class| !class.decorators.is_empty())
        .filter_map(|class| class.id.as_ref().map(|id| id.name.to_string()))
        .collect()
}

/// `@UdonBehaviour()` or `@UdonBehaviour({ ... })` with literal options, the decorator imported
/// from the host's stub module. Any other form may run code that erasing would hide.
fn plain_behaviour_decorator(
    program: &Program<'_>,
    scoping: &Scoping,
    decorator: &Decorator<'_>,
) -> bool {
    let Expression::CallExpression(call) = &decorator.expression else {
        return false;
    };
    let Expression::Identifier(name) = &call.callee else {
        return false;
    };
    let from_host = HostImport::BEHAVIOUR_DECORATOR.names(program, scoping, name);
    if call.type_arguments.is_some() {
        return false;
    }
    let literal_options = match call.arguments.as_slice() {
        [] => true,
        [Argument::ObjectExpression(options)] => {
            // Each option at most once, spelled as an identifier or a string like any object key.
            let (mut sync_mode, mut namespace) = (false, false);
            options.properties.iter().all(|property| {
                let ObjectPropertyKind::ObjectProperty(property) = property else {
                    return false;
                };
                let Some(key) = property_name(&property.key) else {
                    return false;
                };
                let value = match &property.value {
                    Expression::StringLiteral(text) => text.value.as_str(),
                    _ => None,
                };
                !property.computed
                    && !property.method
                    && !property.shorthand
                    && if key == "syncMode" {
                        !std::mem::replace(&mut sync_mode, true)
                            && matches!(value, Some("None" | "Continuous" | "Manual"))
                    } else if key == "namespace" {
                        !std::mem::replace(&mut namespace, true)
                            && value.is_some_and(typeudon_hir::is_csharp_namespace)
                    } else {
                        false
                    }
            })
        }
        _ => false,
    };
    from_host && literal_options
}

fn member_is_decorated(member: &ClassElement<'_>) -> bool {
    match member {
        ClassElement::MethodDefinition(method) => !method.decorators.is_empty(),
        ClassElement::PropertyDefinition(property) => !property.decorators.is_empty(),
        ClassElement::AccessorProperty(property) => !property.decorators.is_empty(),
        _ => false,
    }
}

/// Whether the class has no constructor, or one that begins with a `super()` without arguments,
/// which the rewrite removes with the base.
fn constructor_is_plain(class: &Class<'_>) -> bool {
    let has_constructor = class.body.body.iter().any(|member| {
        matches!(member, ClassElement::MethodDefinition(method)
            if method.kind == MethodDefinitionKind::Constructor)
    });
    let no_parameters = class.body.body.iter().all(|member| {
        !matches!(member, ClassElement::MethodDefinition(method)
            if method.kind == MethodDefinitionKind::Constructor
                && !method.value.params.items.is_empty())
    });
    no_parameters && (!has_constructor || leading_super(class).is_some())
}

/// The `super();` that begins a constructor.
fn leading_super(class: &Class<'_>) -> Option<Span> {
    class.body.body.iter().find_map(|member| {
        let ClassElement::MethodDefinition(method) = member else {
            return None;
        };
        if method.kind != MethodDefinitionKind::Constructor {
            return None;
        }
        match method.value.body.as_ref()?.statements.first()? {
            Statement::ExpressionStatement(statement)
                if matches!(
                    &statement.expression,
                    Expression::CallExpression(call)
                        if matches!(call.callee, Expression::Super(_))
                            && call.arguments.is_empty()
                            && call.type_arguments.is_none()
                ) =>
            {
                Some(statement.span)
            }
            _ => None,
        }
    })
}
