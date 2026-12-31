//! A `namespace` flattened into the module that declares it. Its declarations become
//! declarations of the module under names of their own, and every use is renamed with them: a
//! use inside the namespace by the binding it resolves to, a use through the namespace
//! (`Util.twice`, `Util.Mode.B`, the type `Util.Point`) by the member it names. The namespace's
//! header, closing brace and each member's `export` are blanked, and no other byte is written
//! anew. This runs before the type check, which then sees ordinary module declarations.
//! Why before it and not on the checked tree: the checker's analyses follow references by
//! matching identifiers, so a member read as `Util.twice` would be missed by them, which can
//! give a wrong result and not only a refusal.
//! Why every member is renamed: the module's text is joined with helper sources and read
//! beside the globals, which a member left as `Math` or `parseInt` would take the place of.
use anyhow::Result;
use oxc_allocator::Allocator;
use oxc_ast::ast::*;
use oxc_ast_visit::{Visit, walk};
use oxc_parser::Parser;
use oxc_semantic::{Scoping, SemanticBuilder};
use oxc_span::{GetSpan, SourceType, Span};
use oxc_syntax::{line_terminator::is_line_terminator, scope::ScopeFlags, symbol::SymbolId};
use std::collections::{HashMap, HashSet};
use typeudon_frontend_registration::edit_set::EditSet;
use typeudon_frontend_registration::syntax_effects::is_constant;

/// The names a declaration binds, with their symbols. A destructuring declaration, an
/// import-equals and an ambient or nested namespace bind nothing a namespace member may be.
fn bindings<'s, 'a>(declaration: &'s Declaration<'a>) -> Result<Vec<(&'s str, Option<SymbolId>)>> {
    let one = |id: &'s BindingIdentifier<'a>| (id.name.as_str(), id.symbol_id.get());
    Ok(match declaration {
        Declaration::VariableDeclaration(variables) => {
            let mut names = Vec::new();
            for declarator in &variables.declarations {
                let BindingPattern::BindingIdentifier(id) = &declarator.id else {
                    typeudon_hir::bail_unsupported!(
                        "a namespace declares a variable by a plain name"
                    );
                };
                names.push(one(id));
            }
            names
        }
        Declaration::FunctionDeclaration(function) => {
            vec![one(function
                .id
                .as_ref()
                .expect("a declared function has a name"))]
        }
        Declaration::ClassDeclaration(class) => {
            vec![one(class.id.as_ref().expect("a declared class has a name"))]
        }
        Declaration::TSEnumDeclaration(enumeration) => vec![one(&enumeration.id)],
        Declaration::TSInterfaceDeclaration(interface) => vec![one(&interface.id)],
        Declaration::TSTypeAliasDeclaration(alias) => vec![one(&alias.id)],
        _ => typeudon_hir::bail_unsupported!(
            "a namespace holds variables, functions, classes, enums, interfaces and type aliases"
        ),
    })
}

struct Namespace {
    symbol: SymbolId,
    /// Where the declaration begins: the namespace object exists from there on.
    start: u32,
    /// The exported members by name, with the name each gets in the module and where the
    /// member is declared.
    exported: HashMap<String, (String, u32)>,
    /// Nothing in the body runs when the namespace is created: every initializer is a literal.
    inert: bool,
    /// Where the first statement that runs code begins; members from there on are not assigned
    /// yet while it runs.
    live: u32,
}

struct Names {
    used: HashSet<String>,
}
impl<'a> Visit<'a> for Names {
    fn visit_binding_identifier(&mut self, it: &BindingIdentifier<'a>) {
        self.used.insert(it.name.to_string());
    }
    fn visit_identifier_reference(&mut self, it: &IdentifierReference<'a>) {
        self.used.insert(it.name.to_string());
    }
}

struct Rename<'s> {
    source: &'s str,
    scoping: &'s Scoping,
    renames: HashMap<SymbolId, String>,
    namespaces: &'s [Namespace],
    edits: EditSet<'static>,
    /// A value of a namespace is read before the namespace is declared.
    early: bool,
    /// How many function bodies enclose the node being visited.
    functions: usize,
}

impl Rename<'_> {
    fn namespace_of(&self, name: &IdentifierReference<'_>) -> Option<&Namespace> {
        let symbol = self
            .scoping
            .get_reference(name.reference_id.get()?)
            .symbol_id()?;
        self.namespaces
            .iter()
            .find(|namespace| namespace.symbol == symbol)
    }

    fn write(&mut self, range: std::ops::Range<usize>, text: String) {
        self.edits.replace(range, text);
    }

    /// Spaces in place of `range`, its line breaks kept; `first` in place of its first byte.
    fn blank(&mut self, start: u32, end: u32, first: char) {
        let range = start as usize..end as usize;
        let mut text = String::with_capacity(range.len());
        for (at, byte) in self.source[range.clone()].bytes().enumerate() {
            text.push(match byte {
                _ if at == 0 => first,
                _ if byte.is_ascii_control() => byte as char,
                _ => ' ',
            });
        }
        self.write(range, text);
    }

    /// Writes the new name of the binding or reference at `span`, if `symbol` has one.
    fn rename(&mut self, span: Span, written: &str, symbol: Option<SymbolId>, shorthand: bool) {
        let Some(name) = symbol.and_then(|symbol| self.renames.get(&symbol)) else {
            return;
        };
        // `{ name }` says the property too, which keeps its name.
        let name = if shorthand {
            format!("{written}: {name}")
        } else {
            name.clone()
        };
        // The span of a binding covers its annotation in places, and an escape makes a name
        // longer than it reads.
        let start = span.start as usize;
        let end = match self.source[start..].starts_with(written) {
            true => start + written.len(),
            false => span.end as usize,
        };
        self.write(start..end, name);
    }

    fn referenced(&self, name: &IdentifierReference<'_>) -> Option<SymbolId> {
        self.scoping
            .get_reference(name.reference_id.get()?)
            .symbol_id()
    }

    /// Writes `Util.member` as the member's name in the module: `range` is the whole access and
    /// `member` where the member's name begins in it.
    fn member(&mut self, range: Span, member: Span, name: &str) {
        let prefix = &self.source[range.start as usize..member.start as usize];
        // A line break before the name could end a `return` once the namespace is blanked.
        if prefix.chars().any(is_line_terminator) || !prefix.is_ascii() {
            self.write(range.start as usize..range.end as usize, name.to_owned());
            return;
        }
        self.blank(range.start, member.start, ' ');
        self.write(member.start as usize..member.end as usize, name.to_owned());
    }
}

impl<'a> Visit<'a> for Rename<'_> {
    fn visit_binding_identifier(&mut self, it: &BindingIdentifier<'a>) {
        self.rename(it.span, it.name.as_str(), it.symbol_id.get(), false);
    }
    fn visit_identifier_reference(&mut self, it: &IdentifierReference<'a>) {
        self.rename(it.span, it.name.as_str(), self.referenced(it), false);
    }
    fn visit_object_property(&mut self, it: &ObjectProperty<'a>) {
        if it.shorthand
            && let Expression::Identifier(value) = &it.value
            && let Some(symbol) = self.referenced(value)
            && self.renames.contains_key(&symbol)
        {
            self.rename(value.span, value.name.as_str(), Some(symbol), true);
            return;
        }
        walk::walk_object_property(self, it);
    }
    fn visit_function(&mut self, it: &Function<'a>, flags: ScopeFlags) {
        self.functions += 1;
        walk::walk_function(self, it, flags);
        self.functions -= 1;
    }
    fn visit_arrow_function_expression(&mut self, it: &ArrowFunctionExpression<'a>) {
        self.functions += 1;
        walk::walk_arrow_function_expression(self, it);
        self.functions -= 1;
    }
    /// Why expressions only: a write to `Util.name` itself stays, and finds no namespace.
    fn visit_expression(&mut self, expression: &Expression<'a>) {
        if let Expression::StaticMemberExpression(member) = expression
            && !member.optional
            && let Expression::Identifier(object) = &member.object
            && let Some(namespace) = self.namespace_of(object)
            && let Some((name, declared)) = namespace.exported.get(member.property.name.as_str())
        {
            // In JavaScript the namespace object is created where the declaration is, and a member
            // is assigned to it where it is declared, so a read before either finds nothing; the
            // flattened declarations exist from the start of the module. Code that runs while the
            // namespace is created can read a member early, so for such a namespace a read must not
            // come before the member, and a function body, which that code may call, must not read
            // a member that is not assigned before the code runs.
            let early = member.span.start < namespace.start
                || (!namespace.inert
                    && (member.span.start < *declared
                        || (self.functions > 0 && *declared >= namespace.live)));
            let name = name.clone();
            self.early |= early;
            self.member(member.span, member.property.span, &name);
            return;
        }
        walk::walk_expression(self, expression);
    }
    fn visit_ts_qualified_name(&mut self, qualified: &TSQualifiedName<'a>) {
        if let TSTypeName::IdentifierReference(left) = &qualified.left
            && let Some(namespace) = self.namespace_of(left)
            && let Some((name, _)) = namespace.exported.get(qualified.right.name.as_str())
        {
            let name = name.clone();
            self.member(qualified.span, qualified.right.span, &name);
            return;
        }
        walk::walk_ts_qualified_name(self, qualified);
    }
}

/// The names the flattening gave the members.
pub struct Members {
    /// The name each member was written by (`Namespace.member`), under the name it was given.
    pub written: HashMap<String, String>,
    /// The member's own name, under the name it was given: what `nameof` gives.
    pub member_names: HashMap<String, String>,
    /// The given names, one list for each namespace. The module's evaluation reads them: a
    /// function member exists only from where its namespace is created, although it is now a
    /// declaration the module hoists.
    pub namespaces: Vec<Vec<String>>,
}

/// The flattened text and the names of its members.
pub fn normalize(source: &str) -> Result<Option<(String, Members)>> {
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, source, SourceType::ts()).parse();
    if !parsed.diagnostics.is_empty() {
        // The next stage reports the syntax error with its own positions.
        return Ok(None);
    }
    let program = parsed.program;
    let namespace_of = |statement: &Statement<'_>| -> bool {
        matches!(statement, Statement::TSNamespaceDeclaration(_))
            || matches!(
                statement,
                Statement::ExportDeclaration(export)
                    if matches!(export.declaration, Declaration::TSNamespaceDeclaration(_))
            )
    };
    if !program.body.iter().any(namespace_of) {
        return Ok(None);
    }
    let semantic = SemanticBuilder::new().build(&program);
    let scoping = semantic.semantic.into_scoping();
    let mut names = Names {
        used: HashSet::new(),
    };
    names.visit_program(&program);

    let mut renames = HashMap::new();
    let mut written = HashMap::new();
    let mut member_names = HashMap::new();
    let mut namespaces = Vec::new();
    let mut groups = Vec::new();
    for statement in &program.body {
        let declaration = match statement {
            Statement::TSNamespaceDeclaration(declaration) => declaration.as_ref(),
            Statement::ExportDeclaration(export) => match &export.declaration {
                Declaration::TSNamespaceDeclaration(declaration) => declaration.as_ref(),
                _ => continue,
            },
            _ => continue,
        };
        typeudon_hir::ensure_supported!(
            !declaration.declare && declaration.kind == TSNamespaceDeclarationKind::Namespace,
            "an ambient namespace and a module declaration are unsupported"
        );
        let TSNamespaceDeclarationBody::TSModuleBlock(block) = &declaration.body else {
            typeudon_hir::bail_unsupported!("a dotted namespace name is unsupported");
        };
        let symbol = declaration
            .id
            .symbol_id
            .get()
            .expect("a declared namespace has a symbol");
        // Another declaration of the name is an error TypeScript reports, or a merge (with a
        // class, function or enum) that flattening would not keep; both would be hidden below.
        typeudon_hir::ensure_supported!(
            scoping.symbol_redeclarations(symbol).is_empty(),
            "a namespace's name is declared once"
        );
        let mut exported = HashMap::new();
        let mut group = Vec::new();
        for member in &block.body {
            let exports = matches!(member, Statement::ExportDeclaration(_));
            let inner = match member {
                Statement::ExportDeclaration(export) => &export.declaration,
                Statement::VariableDeclaration(_)
                | Statement::FunctionDeclaration(_)
                | Statement::ClassDeclaration(_)
                | Statement::TSEnumDeclaration(_)
                | Statement::TSInterfaceDeclaration(_)
                | Statement::TSTypeAliasDeclaration(_) => {
                    // A member that is not exported is hidden inside the namespace.
                    renames_for(
                        member,
                        &declaration.id,
                        &mut names.used,
                        &mut renames,
                        &mut written,
                        &mut member_names,
                        &mut group,
                    )?;
                    continue;
                }
                _ => typeudon_hir::bail_unsupported!(
                    "a namespace holds declarations only: a statement there would run when the namespace is first used"
                ),
            };
            for (name, symbol) in bindings(inner)? {
                let symbol = symbol.expect("a declared member has a symbol");
                let new = fresh(
                    &declaration.id.name,
                    name,
                    &mut names.used,
                    &mut written,
                    &mut member_names,
                );
                renames.insert(symbol, new.clone());
                group.push(new.clone());
                if exports {
                    exported.insert(name.to_owned(), (new, member_start(member)));
                }
            }
        }
        groups.push(group);
        namespaces.push(Namespace {
            symbol,
            start: declaration.span.start,
            exported,
            inert: block.body.iter().all(inert),
            live: block
                .body
                .iter()
                .find(|statement| !inert(statement))
                .map_or(u32::MAX, |statement| statement.span().start),
        });
    }
    let mut rename = Rename {
        source,
        scoping: &scoping,
        renames,
        namespaces: &namespaces,
        edits: EditSet::new(),
        early: false,
        functions: 0,
    };
    rename.visit_program(&program);
    typeudon_hir::ensure_supported!(
        !rename.early,
        "a namespace is used after its declaration: its object does not exist before"
    );

    // The members stay where they are, without what makes them members.
    for statement in &program.body {
        let declaration = match statement {
            Statement::TSNamespaceDeclaration(declaration) => declaration.as_ref(),
            Statement::ExportDeclaration(export) => match &export.declaration {
                Declaration::TSNamespaceDeclaration(declaration) => declaration.as_ref(),
                _ => continue,
            },
            _ => continue,
        };
        let TSNamespaceDeclarationBody::TSModuleBlock(block) = &declaration.body else {
            unreachable!("checked above")
        };
        // The semicolons keep the statements around it apart.
        rename.blank(statement.span().start, block.span.start + 1, ';');
        rename.blank(block.span.end - 1, block.span.end, ';');
        // A directive means nothing in the module, where it would be a statement.
        for directive in &block.directives {
            rename.blank(directive.span.start, directive.span.end, ';');
        }
        for member in &block.body {
            if let Statement::ExportDeclaration(export) = member {
                let keyword = export.span.start;
                rename.blank(keyword, keyword + "export".len() as u32, ' ');
            }
        }
    }
    let members = Members {
        written,
        member_names,
        namespaces: groups,
    };
    Ok(Some((rename.edits.apply(source)?, members)))
}

fn fresh(
    namespace: &str,
    member: &str,
    used: &mut HashSet<String>,
    written: &mut HashMap<String, String>,
    member_names: &mut HashMap<String, String>,
) -> String {
    let mut candidate = format!("__tu_ns_{namespace}_{member}");
    while !used.insert(candidate.clone()) {
        candidate.push('_');
    }
    written.insert(candidate.clone(), format!("{namespace}.{member}"));
    member_names.insert(candidate.clone(), member.to_owned());
    candidate
}

fn renames_for(
    member: &Statement<'_>,
    namespace: &BindingIdentifier<'_>,
    used: &mut HashSet<String>,
    renames: &mut HashMap<SymbolId, String>,
    written: &mut HashMap<String, String>,
    member_names: &mut HashMap<String, String>,
    group: &mut Vec<String>,
) -> Result<()> {
    let names: Vec<(String, Option<SymbolId>)> = match member {
        Statement::VariableDeclaration(variables) => {
            let mut names = Vec::new();
            for declarator in &variables.declarations {
                let BindingPattern::BindingIdentifier(id) = &declarator.id else {
                    typeudon_hir::bail_unsupported!(
                        "a namespace declares a variable by a plain name"
                    );
                };
                names.push((id.name.to_string(), id.symbol_id.get()));
            }
            names
        }
        Statement::FunctionDeclaration(function) => function
            .id
            .iter()
            .map(|id| (id.name.to_string(), id.symbol_id.get()))
            .collect(),
        Statement::ClassDeclaration(class) => class
            .id
            .iter()
            .map(|id| (id.name.to_string(), id.symbol_id.get()))
            .collect(),
        Statement::TSEnumDeclaration(item) => {
            vec![(item.id.name.to_string(), item.id.symbol_id.get())]
        }
        Statement::TSInterfaceDeclaration(item) => {
            vec![(item.id.name.to_string(), item.id.symbol_id.get())]
        }
        Statement::TSTypeAliasDeclaration(item) => {
            vec![(item.id.name.to_string(), item.id.symbol_id.get())]
        }
        _ => return Ok(()),
    };
    for (name, symbol) in names {
        let symbol = symbol.expect("a declared member has a symbol");
        let new = fresh(&namespace.name, &name, used, written, member_names);
        group.push(new.clone());
        renames.insert(symbol, new);
    }
    Ok(())
}

/// Where a namespace member begins.
fn member_start(statement: &Statement<'_>) -> u32 {
    oxc_span::GetSpan::span(statement).start
}

/// Whether creating the namespace runs nothing for this member: a variable with a constant
/// initializer runs no code, and neither does a function, an enum or a type. A class does: its
/// static fields, static blocks and computed keys run when the class is defined.
fn inert(statement: &Statement<'_>) -> bool {
    if typeudon_frontend_registration::top_level::declared_class(statement).is_some() {
        return false;
    }
    let variables = match statement {
        Statement::VariableDeclaration(variables) => variables,
        Statement::ExportDeclaration(export) => match &export.declaration {
            Declaration::VariableDeclaration(variables) => variables,
            _ => return true,
        },
        _ => return true,
    };
    variables
        .declarations
        .iter()
        .all(|declarator| declarator.init.as_ref().is_none_or(is_constant))
}
