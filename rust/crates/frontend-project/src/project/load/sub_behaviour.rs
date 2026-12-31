//! A `@SubBehaviour` field is written as an ordinary field built with `new`:
//! `@SubBehaviour private readonly decoder = new Decoder();`. The class is a component the importer
//! attaches, so the program never builds it; the later stages see the field as an exported behaviour
//! handle, `private readonly decoder!: Decoder`.
//!
//! The rewrite turns the initializer into the definite-assignment form in place, so every byte
//! offset of the file stays what it was written as (an array literal is the exception: it is longer
//! than what it replaces, so a diagnostic that names a byte offset after one is shifted, while its
//! line stays) (`new X()` is always longer than the `!:` and
//! the class name that replace it, and the line breaks it spanned stay). It runs before the embedding pass, which would otherwise see the
//! construction and compile the class into its owner.
//!
//! A field of a helper class (no decorator, no base) becomes `: Decoder=null!` instead, which the
//! link accepts; the `tsnormalize::sub_behaviour_helpers` AST pass turns it into a constructor
//! parameter of the helper.
//!
//! Why `readonly` is required and kept: the importer wires the field once, so a later assignment
//! would name an object that is no component of this owner, and TypeScript rejects the assignment
//! of a `readonly` field.
use super::*;
use oxc_ast_visit::{Visit, walk};
use oxc_semantic::{Scoping, SemanticBuilder, SymbolId};
use oxc_span::GetSpan;
use std::cell::Cell;
use std::rc::Rc;
use typeudon_frontend_registration::edit_set::EditSet;
use typeudon_frontend_registration::top_level;
use typeudon_frontend_support::syntax_effects::writes_a_literal_type;
use typeudon_hir::HashMap;

use typeudon_frontend_support::host_import_bindings::{HostImport, HostImportBindings};

/// One rewritten field: where its initializer goes and which class it builds.
struct Site {
    from: u32,
    to: u32,
    class: String,
    /// The annotation reads `Class | null`, which the rewritten field keeps.
    nullable: bool,
    symbol: oxc_semantic::SymbolId,
    /// The field is declared in a helper class, whose sub-behaviours become constructor
    /// parameters once the project is linked (`tsnormalize::sub_behaviour_helpers`).
    helper: Option<String>,
    /// The program-variable name of each sub-behaviour the field stands for and the source text
    /// of its constructor arguments, every one a literal: one entry, named by the field, for
    /// `new X(...)`, and one per element, named `<field>__<index>`, for an array literal.
    elements: Vec<(String, Vec<String>)>,
    /// For an array literal: the whole field, the field's name and the decorator as written.
    array: Option<(u32, u32, String, String)>,
}

struct Fields<'s> {
    scoping: &'s Scoping,
    decorators: HostImportBindings,
    sites: Vec<Site>,
    error: Option<String>,
    /// For each class being walked, whether it is a helper: no decorator and no base.
    classes: Vec<bool>,
    source: &'s str,
    /// The slot names given to array elements so far.
    slots: HashSet<String>,
    members: Members<'s>,
    /// Where each class being walked starts, which is how `members` knows it.
    owners: Vec<u32>,
    /// Only module-level named helpers can be projected by the linked rewrite.
    helper_names: HashMap<u32, String>,
}

/// The text of the module a specifier names, seen from another module, and its path.
pub(super) type Load<'l> = dyn Fn(&Path, &str) -> Option<(PathBuf, String)> + 'l;

/// A class, interface or type alias of a module: its binding, the bindings it extends or implements
/// and the names it declares. Bindings and not names, so that a nested declaration shadowing a base is another one.
struct Declared {
    start: u32,
    binding: Option<SymbolId>,
    bases: Vec<SymbolId>,
    /// The last names of the qualified types it names (`View` of `Types.View`). Every declaration
    /// of such a name in the module counts as a base. Why not resolve the namespace path: merged
    /// and nested namespaces make that a resolver of its own, to spare a `_` in a rare slot name.
    qualified: Vec<String>,
    members: Vec<String>,
}

struct Declarations<'s> {
    scoping: &'s Scoping,
    found: Vec<Declared>,
}

/// The declarations of a module, found by position, by binding and by a binding they extend.
struct Index {
    found: Vec<Declared>,
    start: HashMap<u32, usize>,
    bound: HashMap<SymbolId, Vec<usize>>,
    extending: HashMap<SymbolId, Vec<usize>>,
}

impl Index {
    fn bound(&self, binding: SymbolId) -> impl Iterator<Item = &Declared> {
        let found = self.bound.get(&binding).into_iter().flatten();
        found.map(|&at| &self.found[at])
    }

    fn extending(&self, binding: SymbolId) -> impl Iterator<Item = &Declared> {
        let found = self.extending.get(&binding).into_iter().flatten();
        found.map(|&at| &self.found[at])
    }
}

impl<'s> Declarations<'s> {
    fn of(scoping: &'s Scoping, program: &Program<'_>) -> Index {
        let mut declarations = Self {
            scoping,
            found: vec![],
        };
        declarations.visit_program(program);
        let mut by_name: HashMap<&str, Vec<SymbolId>> = HashMap::default();
        for declared in &declarations.found {
            if let Some(binding) = declared.binding {
                let named = by_name.entry(scoping.symbol_name(binding)).or_default();
                if !named.contains(&binding) {
                    named.push(binding);
                }
            }
        }
        for declared in &mut declarations.found {
            for name in &declared.qualified {
                declared
                    .bases
                    .extend(by_name.get(name.as_str()).into_iter().flatten());
            }
        }
        let mut index = Index {
            found: declarations.found,
            start: HashMap::default(),
            bound: HashMap::default(),
            extending: HashMap::default(),
        };
        for (at, declared) in index.found.iter().enumerate() {
            index.start.insert(declared.start, at);
            if let Some(binding) = declared.binding {
                index.bound.entry(binding).or_default().push(at);
            }
            for &base in &declared.bases {
                index.extending.entry(base).or_default().push(at);
            }
        }
        index
    }

    fn referenced(&self, name: &IdentifierReference<'_>) -> Option<SymbolId> {
        self.scoping.get_reference(name.reference_id()).symbol_id()
    }

    fn named(&self, name: &TSTypeName<'_>, bases: &mut Vec<SymbolId>, qualified: &mut Vec<String>) {
        match name {
            TSTypeName::IdentifierReference(name) => bases.extend(self.referenced(name)),
            TSTypeName::QualifiedName(name) => qualified.push(name.right.name.to_string()),
            _ => {}
        }
    }

    /// The members a type writes and the types it names, as far as it is written as an object
    /// type, a name or an intersection of those. What a computed type declares is not found, and a
    /// slot colliding with it fails the type check.
    fn shape(&self, written: &TSType<'_>, into: &mut Declared) {
        match written {
            TSType::TSTypeLiteral(literal) => {
                let members = literal.members.iter().filter_map(signature_name);
                into.members.extend(members);
            }
            TSType::TSTypeReference(reference) => {
                self.named(&reference.type_name, &mut into.bases, &mut into.qualified)
            }
            TSType::TSIntersectionType(intersection) => {
                for part in &intersection.types {
                    self.shape(part, into);
                }
            }
            TSType::TSParenthesizedType(inner) => self.shape(&inner.type_annotation, into),
            _ => {}
        }
    }
}

/// A property key written as a name, escapes decoded.
fn key_name(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(name) => Some(name.name.to_string()),
        PropertyKey::StringLiteral(literal) => literal.value.as_str().map(str::to_owned),
        PropertyKey::TemplateLiteral(template) if template.expressions.is_empty() => template
            .quasis
            .first()
            .and_then(|quasi| quasi.value.cooked.as_ref())
            .and_then(|cooked| cooked.as_str().map(str::to_owned)),
        _ => None,
    }
}

fn signature_name(signature: &TSSignature<'_>) -> Option<String> {
    match signature {
        TSSignature::TSPropertySignature(property) => key_name(&property.key),
        TSSignature::TSMethodSignature(method) => key_name(&method.key),
        _ => None,
    }
}

impl<'a> Visit<'a> for Declarations<'_> {
    fn visit_class(&mut self, class: &Class<'a>) {
        let mut members = vec![];
        for element in &class.body.body {
            match element {
                ClassElement::PropertyDefinition(field) => members.extend(key_name(&field.key)),
                ClassElement::AccessorProperty(field) => members.extend(key_name(&field.key)),
                ClassElement::MethodDefinition(method) => {
                    members.extend(key_name(&method.key));
                    if method.kind == MethodDefinitionKind::Constructor {
                        members.extend(
                            method
                                .value
                                .params
                                .items
                                .iter()
                                .filter(|parameter| parameter.has_modifier())
                                .filter_map(|parameter| parameter.pattern.get_binding_identifier())
                                .map(|name| name.name.to_string()),
                        );
                    }
                }
                _ => {}
            }
        }
        let mut bases: Vec<SymbolId> = class
            .heritage
            .as_ref()
            .and_then(
                |heritage| match heritage.expression.get_inner_expression() {
                    Expression::Identifier(name) => self.referenced(name),
                    _ => None,
                },
            )
            .into_iter()
            .collect();
        let mut qualified = vec![];
        for implemented in &class.implements {
            self.named(&implemented.expression, &mut bases, &mut qualified);
        }
        self.found.push(Declared {
            start: class.span.start,
            binding: class.id.as_ref().map(|id| id.symbol_id()),
            bases,
            qualified,
            members,
        });
        walk::walk_class(self, class);
    }

    /// An interface merges with the class of its name, so its members are the class's too.
    fn visit_ts_interface_declaration(&mut self, interface: &TSInterfaceDeclaration<'a>) {
        let members = interface
            .body
            .body
            .iter()
            .filter_map(signature_name)
            .collect();
        let (mut bases, mut qualified) = (vec![], vec![]);
        for heritage in &interface.extends {
            self.named(&heritage.type_name, &mut bases, &mut qualified);
        }
        self.found.push(Declared {
            start: interface.span.start,
            binding: Some(interface.id.symbol_id()),
            bases,
            qualified,
            members,
        });
        walk::walk_ts_interface_declaration(self, interface);
    }

    /// A class may implement an object type written as a type alias.
    fn visit_ts_type_alias_declaration(&mut self, alias: &TSTypeAliasDeclaration<'a>) {
        let mut declared = Declared {
            start: alias.span.start,
            binding: Some(alias.id.symbol_id()),
            bases: vec![],
            qualified: vec![],
            members: vec![],
        };
        self.shape(&alias.type_annotation, &mut declared);
        self.found.push(declared);
        walk::walk_ts_type_alias_declaration(self, alias);
    }
}

/// The specifier and exported name a binding of the module is imported under.
fn imported(program: &Program<'_>, local: SymbolId) -> Option<(String, String)> {
    program.body.iter().find_map(|statement| {
        let Statement::ImportDeclaration(import) = statement else {
            return None;
        };
        import
            .specifiers
            .iter()
            .flatten()
            .find_map(|specifier| match specifier {
                ImportDeclarationSpecifier::ImportSpecifier(specifier)
                    if specifier.local.symbol_id() == local =>
                {
                    Some((
                        import.source.value.display().to_string(),
                        specifier.imported.name().to_string(),
                    ))
                }
                _ => None,
            })
    })
}

/// Adds to `out` the member names of the classes and interfaces `locals` bind and of those they
/// extend in this module, and returns the imports through which they leave it.
fn inherited(
    declarations: &Index,
    program: &Program<'_>,
    mut locals: Vec<SymbolId>,
    out: &mut HashSet<String>,
) -> Vec<(String, String)> {
    let mut visited = HashSet::default();
    let mut imports = vec![];
    while let Some(local) = locals.pop() {
        if !visited.insert(local) {
            continue;
        }
        let mut found = false;
        for declared in declarations.bound(local) {
            found = true;
            out.extend(declared.members.iter().cloned());
            locals.extend(&declared.bases);
        }
        if !found {
            imports.extend(imported(program, local));
        }
    }
    imports
}

/// What the walks into other modules have read, over one whole project load. The walks run ahead of
/// the loader's project limits, so they are held to the same totals together: a limit on each walk
/// would be multiplied by the classes and modules that start one. A slot that collides with a name
/// past these bounds fails the type check.
#[derive(Clone, Copy, Default)]
pub(super) struct Walked {
    modules: usize,
    bytes: u64,
}

/// Adds to `out` the member names of what the modules export under the `pending` imports (the
/// importing module, the specifier and the name) and of what those extend. A work list, so that a
/// long chain of modules holds neither the stack nor more than one parsed module.
fn exported_members(
    load: &Load<'_>,
    walked: &Cell<Walked>,
    mut pending: Vec<(PathBuf, String, String)>,
    out: &mut HashSet<String>,
) {
    let mut seen: HashSet<(PathBuf, String)> = HashSet::default();
    while let Some((from, specifier, name)) = pending.pop() {
        let mut spent = walked.get();
        if spent.modules >= super::MAX_FILES || spent.bytes >= super::MAX_TOTAL_BYTES {
            return;
        }
        // Every read is charged, also of a module this walk has seen: it was read to learn that.
        let loaded = load(&from, &specifier);
        spent.modules += 1;
        spent.bytes += loaded.as_ref().map_or(0, |(_, source)| source.len() as u64);
        walked.set(spent);
        let Some((path, source)) = loaded else {
            continue;
        };
        if !seen.insert((path.clone(), name.clone())) {
            continue;
        }
        let allocator = Allocator::default();
        let parsed = Parser::new(&allocator, &source, SourceType::ts()).parse();
        // A module nested too deeply to walk is refused when it is collected.
        if !parsed.diagnostics.is_empty()
            || crate::nesting::ensure_shallow(&parsed.program).is_err()
        {
            continue;
        }
        let semantic = SemanticBuilder::new().build(&parsed.program);
        let scoping = semantic.semantic.scoping();
        // An exported name stands for a binding of the module's own scope.
        let root = |local: &str| scoping.get_root_binding(local.into());
        let mut locals = vec![];
        for statement in &parsed.program.body {
            match statement {
                Statement::ExportDeclaration(export) => {
                    let declared = match &export.declaration {
                        Declaration::ClassDeclaration(class) => class.id.as_ref(),
                        Declaration::TSInterfaceDeclaration(interface) => Some(&interface.id),
                        Declaration::TSTypeAliasDeclaration(alias) => Some(&alias.id),
                        _ => None,
                    };
                    if let Some(id) = declared.filter(|id| id.name == name.as_str()) {
                        locals.push(id.symbol_id());
                    }
                }
                Statement::ExportNamedDeclaration(export) => {
                    for specifier in &export.specifiers {
                        if specifier.exported.name() == name.as_str() {
                            locals.extend(root(specifier.local.name().as_ref()));
                        }
                    }
                }
                Statement::ExportFromDeclaration(export) => {
                    for specifier in &export.specifiers {
                        if specifier.exported.name() == name.as_str() {
                            pending.push((
                                path.clone(),
                                export.source.value.display().to_string(),
                                specifier.local.name().to_string(),
                            ));
                        }
                    }
                }
                _ => {}
            }
        }
        if locals.is_empty() {
            continue;
        }
        let declarations = Declarations::of(scoping, &parsed.program);
        pending.extend(
            inherited(&declarations, &parsed.program, locals, out)
                .into_iter()
                .map(|(specifier, name)| (path.clone(), specifier, name)),
        );
    }
}

/// The names a slot of a class must stay clear of.
struct Members<'s> {
    program: &'s Program<'s>,
    declarations: Index,
    path: &'s Path,
    load: &'s Load<'s>,
    walked: &'s Cell<Walked>,
    /// The names found for each class, so its further arrays walk nothing again.
    found: HashMap<u32, Rc<HashSet<String>>>,
}

impl Members<'_> {
    /// The names declared by the class starting at `start`, by what it and the interfaces merged
    /// with it extend, wherever that is declared, and by the classes of this module that extend it:
    /// a slot is a private member, which none of them may declare again.
    fn of(&mut self, start: u32) -> Rc<HashSet<String>> {
        if let Some(found) = self.found.get(&start) {
            return Rc::clone(found);
        }
        let found = Rc::new(self.collect(start));
        self.found.insert(start, Rc::clone(&found));
        found
    }

    fn collect(&self, start: u32) -> HashSet<String> {
        let mut related: HashSet<SymbolId> = HashSet::default();
        let mut out = HashSet::default();
        let mut bases = vec![];
        let Some(&own) = self.declarations.start.get(&start) else {
            return out;
        };
        let mut pending: Vec<&Declared> = vec![&self.declarations.found[own]];
        while let Some(declared) = pending.pop() {
            out.extend(declared.members.iter().cloned());
            bases.extend(&declared.bases);
            let Some(binding) = declared.binding else {
                continue;
            };
            if !related.insert(binding) {
                continue;
            }
            pending.extend(self.declarations.bound(binding));
            pending.extend(self.declarations.extending(binding));
        }
        let imports = inherited(&self.declarations, self.program, bases, &mut out)
            .into_iter()
            .map(|(specifier, name)| (self.path.to_owned(), specifier, name))
            .collect();
        exported_members(self.load, self.walked, imports, &mut out);
        out
    }
}

const ARRAY: &str = "a @SubBehaviour array is a non-empty literal of `new Class(...)` elements of one class: `@SubBehaviour private readonly children = [new Class(), new Class()];`";

const FORM: &str = "a @SubBehaviour field is built with new: declare it `@SubBehaviour private readonly child = new Class();`, with literal arguments if its constructor takes any";

/// The text of a constructor argument that is a literal: a number (optionally negated), a string,
/// a boolean, `null`, or a template with no substitution. Why not any constant expression: the
/// argument becomes the default of a constructor parameter in a program of its own, where a name
/// the owner's module binds would mean something else.
fn literal_argument(argument: &Argument<'_>, source: &str) -> Option<String> {
    let expression = argument.as_expression()?;
    let accepted =
        writes_a_literal_type(expression) || matches!(expression, Expression::NullLiteral(_));
    accepted.then(|| {
        source[expression.span().start as usize..expression.span().end as usize].to_owned()
    })
}

impl<'a> Visit<'a> for Fields<'_> {
    fn visit_class(&mut self, class: &Class<'a>) {
        self.classes
            .push(class.decorators.is_empty() && class.heritage.is_none());
        self.owners.push(class.span.start);
        walk::walk_class(self, class);
        self.owners.pop();
        self.classes.pop();
    }

    fn visit_property_definition(&mut self, field: &PropertyDefinition<'a>) {
        let marked = field.decorators.iter().any(|decorator| {
            matches!(&decorator.expression, Expression::Identifier(name)
                if self.decorators.names(self.scoping, name))
        });
        if marked && self.error.is_none() {
            self.error = self.site(field).err();
        }
        walk::walk_property_definition(self, field);
    }
}

fn without_parentheses<'a, 'b>(mut ty: &'b TSType<'a>) -> &'b TSType<'a> {
    while let TSType::TSParenthesizedType(inner) = ty {
        ty = &inner.type_annotation;
    }
    ty
}

impl Fields<'_> {
    fn site(&mut self, field: &PropertyDefinition<'_>) -> std::result::Result<(), String> {
        let (news, array) = match &field.value {
            Some(Expression::NewExpression(new)) => (vec![new.as_ref()], false),
            Some(Expression::ArrayExpression(array)) => {
                let mut news = vec![];
                for element in &array.elements {
                    match element {
                        ArrayExpressionElement::NewExpression(new) => news.push(new.as_ref()),
                        _ => return Err(ARRAY.to_owned()),
                    }
                }
                if news.is_empty() {
                    return Err(ARRAY.to_owned());
                }
                (news, true)
            }
            _ => return Err(FORM.to_owned()),
        };
        let mut callees = vec![];
        for new in &news {
            let Expression::Identifier(callee) = &new.callee else {
                return Err(FORM.to_owned());
            };
            if new.type_arguments.is_some() {
                return Err(FORM.to_owned());
            }
            callees.push(callee);
        }
        let callee = callees[0];
        if callees.iter().any(|other| other.name != callee.name) {
            return Err(ARRAY.to_owned());
        }
        if field.decorators.len() != 1
            || field.r#static
            || field.computed
            || field.definite
            || field.optional
            || !field.readonly
            || !matches!(field.accessibility, Some(TSAccessibility::Private))
        {
            return Err(FORM.to_owned());
        }
        // A child is a Unity object, so its annotation may say it reads as `null` once destroyed.
        let mut nullable = false;
        if let Some(annotation) = field.type_annotation.as_ref() {
            let named = |ty: &TSType<'_>| {
                matches!(ty, TSType::TSTypeReference(reference)
                    if reference.type_arguments.is_none()
                        && matches!(&reference.type_name,
                            TSTypeName::IdentifierReference(name) if name.name == callee.name))
            };
            let held = |ty: &TSType<'_>| match without_parentheses(ty) {
                TSType::TSUnionType(union) => match union.types.as_slice() {
                    [value, TSType::TSNullKeyword(_)] | [TSType::TSNullKeyword(_), value] => {
                        named(value).then_some(true)
                    }
                    _ => None,
                },
                ty => named(ty).then_some(false),
            };
            let accepted = if array {
                // `Class[]` or `readonly Class[]`: the field becomes a read-only list of the handles.
                match &annotation.type_annotation {
                    TSType::TSArrayType(list) => held(&list.element_type),
                    TSType::TSTypeOperatorType(operator)
                        if operator.operator == TSTypeOperatorOperator::Readonly =>
                    {
                        match &operator.type_annotation {
                            TSType::TSArrayType(list) => held(&list.element_type),
                            _ => None,
                        }
                    }
                    _ => None,
                }
            } else {
                held(&annotation.type_annotation)
            };
            let Some(accepted) = accepted else {
                return Err(
                    "a @SubBehaviour field's annotation must name the class it builds, with or \
                     without `| null`"
                        .to_owned(),
                );
            };
            nullable = accepted;
        }
        let Some(symbol) = self
            .scoping
            .get_reference(callee.reference_id())
            .symbol_id()
        else {
            return Err(FORM.to_owned());
        };
        let helper = self.classes.last().copied().unwrap_or(false);
        if helper && !matches!(field.key, PropertyKey::StaticIdentifier(_)) {
            return Err(FORM.to_owned());
        }
        let PropertyKey::StaticIdentifier(key) = &field.key else {
            return Err(FORM.to_owned());
        };
        let taken = match self.owners.last() {
            Some(start) if array => self.members.of(*start),
            _ => Rc::default(),
        };
        let mut elements = vec![];
        for (index, new) in news.iter().enumerate() {
            let mut arguments = vec![];
            for argument in &new.arguments {
                let Some(text) = literal_argument(argument, self.source) else {
                    return Err("a @SubBehaviour constructor argument must be a number, string, boolean or null literal".to_owned());
                };
                arguments.push(text);
            }
            let name = if array {
                // A slot must not take the name of a member the class declares or of another
                // slot: the duplicate would fail where the same source compiles in Node.
                let mut name = format!("{}__{index}", key.name);
                while taken.contains(&name) || !self.slots.insert(name.clone()) {
                    name.push('_');
                }
                name
            } else {
                key.name.to_string()
            };
            elements.push((name, arguments));
        }
        if array && helper {
            return Err("a @SubBehaviour array cannot be a field of a helper class yet: declare it in the behaviour itself".to_owned());
        }
        let helper = if helper {
            Some(
                self.owners
                    .last()
                    .and_then(|start| self.helper_names.get(start))
                    .cloned()
                    .ok_or_else(|| {
                        "a sub-behaviour helper must be a named module-level class".to_owned()
                    })?,
            )
        } else {
            None
        };
        let decorator = &field.decorators[0];
        self.sites.push(Site {
            helper,
            elements,
            array: array.then(|| {
                (
                    field.span.start,
                    field.span.end,
                    key.name.to_string(),
                    self.source[decorator.span.start as usize..decorator.span.end as usize]
                        .to_owned(),
                )
            }),
            from: field.key.span().end,
            to: news.last().map_or(0, |new| new.span.end),
            class: callee.name.to_string(),
            nullable,
            symbol,
        });
        Ok(())
    }
}

/// Finds a read of an array literal's field that makes the getter observable: the getter lists the
/// handles in a new array on each read, where Node reads one array, so only a use that never keeps
/// or compares the array itself is accepted: an index, a member (`length`, `map`), the right of a
/// `for of`, or a spread. Why not one array in a field: a field of host objects is filled by the
/// Inspector, so a list of handles cannot be kept in one.
struct ArrayReads<'k> {
    /// The array fields and where they are declared, so a class reads only its own.
    declared: &'k [(u32, String)],
    /// The array fields of the class being visited.
    keys: HashSet<String>,
    found: Option<String>,
}

impl ArrayReads<'_> {
    fn is_list(&self, expression: &Expression<'_>) -> Option<String> {
        match expression.get_inner_expression() {
            Expression::StaticMemberExpression(member)
                if matches!(
                    member.object.get_inner_expression(),
                    Expression::ThisExpression(_)
                ) && self.keys.contains(member.property.name.as_str()) =>
            {
                Some(member.property.name.to_string())
            }
            _ => None,
        }
    }
}

impl<'a> Visit<'a> for ArrayReads<'_> {
    fn visit_class(&mut self, class: &Class<'a>) {
        let own = self
            .declared
            .iter()
            .filter(|(at, _)| class.span.start <= *at && *at < class.span.end)
            .map(|(_, key)| key.clone())
            .collect();
        let outer = std::mem::replace(&mut self.keys, own);
        walk::walk_class(self, class);
        self.keys = outer;
    }

    fn visit_method_definition(&mut self, method: &MethodDefinition<'a>) {
        let keys = method.r#static.then(|| std::mem::take(&mut self.keys));
        for decorator in &method.decorators {
            self.visit_decorator(decorator);
        }
        self.visit_property_key(&method.key);
        // The value is walked here, not through `visit_function`, which treats a function as one
        // that binds a `this` of its own.
        walk::walk_function(self, &method.value, oxc_syntax::scope::ScopeFlags::Function);
        if let Some(keys) = keys {
            self.keys = keys;
        }
    }

    fn visit_function(&mut self, function: &Function<'a>, flags: oxc_syntax::scope::ScopeFlags) {
        // A function of its own binds `this` to something other than the instance.
        let keys = std::mem::take(&mut self.keys);
        walk::walk_function(self, function, flags);
        self.keys = keys;
    }

    fn visit_property_definition(&mut self, field: &PropertyDefinition<'a>) {
        let keys = field.r#static.then(|| std::mem::take(&mut self.keys));
        walk::walk_property_definition(self, field);
        if let Some(keys) = keys {
            self.keys = keys;
        }
    }

    fn visit_static_block(&mut self, block: &StaticBlock<'a>) {
        let keys = std::mem::take(&mut self.keys);
        walk::walk_static_block(self, block);
        self.keys = keys;
    }

    fn visit_static_member_expression(&mut self, member: &StaticMemberExpression<'a>) {
        if self.is_list(&member.object).is_some() {
            return;
        }
        if matches!(
            member.object.get_inner_expression(),
            Expression::ThisExpression(_)
        ) {
            if self.keys.contains(member.property.name.as_str()) {
                self.found.get_or_insert(member.property.name.to_string());
            }
            return;
        }
        walk::walk_static_member_expression(self, member);
    }

    fn visit_computed_member_expression(&mut self, member: &ComputedMemberExpression<'a>) {
        if self.is_list(&member.object).is_some() {
            self.visit_expression(&member.expression);
            return;
        }
        // `this["name"]` reads the same property as `this.name`; it is refused rather than
        // read as an element access of a list, which only the dotted spelling is.
        if let (Expression::ThisExpression(_), Expression::StringLiteral(key)) = (
            member.object.get_inner_expression(),
            member.expression.get_inner_expression(),
        ) && let Some(name) = key.value.as_str()
            && self.keys.contains(name)
        {
            self.found.get_or_insert(name.to_string());
            return;
        }
        if matches!(
            member.object.get_inner_expression(),
            Expression::ThisExpression(_)
        ) {
            self.visit_expression(&member.expression);
            return;
        }
        walk::walk_computed_member_expression(self, member);
    }

    /// `this` outside a member access can be kept under another name (`const owner = this;`),
    /// through which a read of the array cannot be told from any other read.
    fn visit_this_expression(&mut self, _: &ThisExpression) {
        if let Some(key) = self.keys.iter().min() {
            self.found.get_or_insert(key.clone());
        }
    }

    fn visit_for_of_statement(&mut self, statement: &ForOfStatement<'a>) {
        if self.is_list(&statement.right).is_some() {
            self.visit_for_statement_left(&statement.left);
            self.visit_statement(&statement.body);
            return;
        }
        walk::walk_for_of_statement(self, statement);
    }

    fn visit_spread_element(&mut self, spread: &SpreadElement<'a>) {
        if self.is_list(&spread.argument).is_none() {
            walk::walk_spread_element(self, spread);
        }
    }
}

/// A `@SubBehaviour` field of a behaviour class, with its constructor arguments (none for
/// `new Class()`): the class it builds as the import
/// specifier and imported name, and the source text of each argument.
pub(super) struct ArgumentSite {
    pub field: String,
    pub helper: Option<String>,
    pub specifier: String,
    pub class: String,
    pub arguments: Vec<String>,
}

pub(super) struct Rewritten {
    pub text: String,
    /// The classes the fields build, as the import specifier and imported name.
    pub built: Vec<(String, String)>,
    pub with_arguments: Vec<ArgumentSite>,
}

/// Rewrites every `@SubBehaviour` field of one module and returns the classes they build as the
/// import specifier and imported name, so the embedding pass can refuse a class used both ways.
///
/// It runs when the module is read, before its imports are classified: once `new Class()` is gone
/// the import of `Class` is type-only, which is what a held behaviour handle needs.
pub(super) fn rewrite_source(
    path: &Path,
    source: String,
    load: &Load<'_>,
    walked: &Cell<Walked>,
) -> Result<Rewritten> {
    let unchanged = |source| Rewritten {
        text: source,
        built: vec![],
        with_arguments: vec![],
    };
    if !typeudon_frontend_registration::spelled_names::may_spell(&source, "SubBehaviour") {
        return Ok(unchanged(source));
    }
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, &source, SourceType::ts()).parse();
    // The loader reports a syntax error from the text as written.
    if !parsed.diagnostics.is_empty() {
        return Ok(unchanged(source));
    }
    let semantic = SemanticBuilder::new().build(&parsed.program);
    let scoping = semantic.semantic.scoping();
    let mut fields = Fields {
        scoping,
        decorators: HostImport::SUB_BEHAVIOUR.symbols(&parsed.program),
        sites: vec![],
        error: None,
        classes: vec![],
        source: &source,
        slots: HashSet::default(),
        members: Members {
            program: &parsed.program,
            declarations: Declarations::of(scoping, &parsed.program),
            path,
            load,
            walked,
            found: HashMap::default(),
        },
        owners: vec![],
        helper_names: parsed
            .program
            .body
            .iter()
            .filter_map(|statement| {
                let class = top_level::declared_class(statement)?;
                Some((class.span.start, class.id.as_ref()?.name.to_string()))
            })
            .collect(),
    };
    if fields.decorators.is_empty() {
        return Ok(unchanged(source));
    }
    fields.visit_program(&parsed.program);
    if let Some(message) = fields.error {
        typeudon_hir::bail_unsupported!("{message}");
    }
    let declared: Vec<(u32, String)> = fields
        .sites
        .iter()
        .filter_map(|site| {
            site.array
                .as_ref()
                .map(|(start, _, key, _)| (*start, key.clone()))
        })
        .collect();
    if !declared.is_empty() {
        let mut reads = ArrayReads {
            declared: &declared,
            keys: HashSet::default(),
            found: None,
        };
        reads.visit_program(&parsed.program);
        if let Some(key) = reads.found {
            typeudon_hir::bail_unsupported!(
                "the @SubBehaviour array {key} can only be indexed, iterated, measured or spread: read as a value it would be a new array on every read, where Node reads one"
            );
        }
    }
    let mut edits = EditSet::new();
    for site in &fields.sites {
        let (held, element) = if site.nullable {
            (
                format!("{}|null", site.class),
                format!("({}|null)", site.class),
            )
        } else {
            (site.class.clone(), site.class.clone())
        };
        if let Some((start, end, key, decorator)) = &site.array {
            // One component field per element, and a getter in place of the field that lists their
            // handles. Why not a field: a field of host objects is filled by the Inspector, and the
            // list of the handles is a local array, which the getter makes where it is read. The line breaks
            // of the field stay, so the line of every later diagnostic is what was written.
            let region = &source[*start as usize..*end as usize];
            let mut members = String::new();
            for (name, _) in &site.elements {
                members.push_str(&format!("{decorator} private readonly {name}!: {held}; "));
            }
            let handles: Vec<String> = site
                .elements
                .iter()
                .map(|(name, _)| format!("this.{name}"))
                .collect();
            members.push_str(&format!(
                "private get {key}(): readonly {element}[] {{ return [{}]; }}",
                handles.join(", ")
            ));
            members.extend(region.chars().filter(|c| matches!(c, '\n' | '\r')));
            edits.replace(*start as usize..*end as usize, members);
            continue;
        }
        // `!: X` takes the place of the key's tail up to the end of `new X()`. The line breaks of
        // that stretch stay (after it), so the line of every later diagnostic is what was written.
        let region = &source[site.from as usize..site.to as usize];
        // A helper's field keeps an initializer of the declared type that the link accepts and
        // the checked AST pass `sub_behaviour_helpers` replaces: `!:` would be refused at the
        // link, since no method of the helper assigns the field. `=null!` is five bytes, so the
        // form fits the region of a `new X()` on one line.
        let mut padded = if site.helper.is_some() {
            format!(":{held}=null!")
        } else {
            format!("!: {held}")
        };
        padded.extend(region.chars().filter(|c| matches!(c, '\n' | '\r')));
        // Why it may stay longer: a line break can stand where the form needs a byte, as in a
        // helper's `=new` broken before `Dec`. Only later byte offsets move then, as for an array.
        padded.extend(std::iter::repeat_n(
            ' ',
            region.len().saturating_sub(padded.len()),
        ));
        edits.replace(site.from as usize..site.to as usize, padded);
    }
    let text = edits.apply(&source)?;
    let mut built = vec![];
    let mut with_arguments = vec![];
    for site in &fields.sites {
        for statement in &parsed.program.body {
            let Statement::ImportDeclaration(import) = statement else {
                continue;
            };
            for specifier in import.specifiers.iter().flatten() {
                if let ImportDeclarationSpecifier::ImportSpecifier(specifier) = specifier
                    && specifier.local.symbol_id() == site.symbol
                {
                    let imported = (
                        import.source.value.display().to_string(),
                        specifier.imported.name().to_string(),
                    );
                    for (field, arguments) in &site.elements {
                        with_arguments.push(ArgumentSite {
                            field: field.clone(),
                            helper: site.helper.clone(),
                            specifier: imported.0.clone(),
                            class: imported.1.clone(),
                            arguments: arguments.clone(),
                        });
                    }
                    built.push(imported);
                }
            }
        }
    }
    Ok(Rewritten {
        text,
        built,
        with_arguments,
    })
}
