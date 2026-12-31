//! Executable TypeScript projection of an authenticated nominal enum home.
//! The lowering tree uses a unique internal module binding so the existing
//! enum inventory and erasure stay authoritative. TypeScript enum compatibility
//! also observes the declared name, so the printable clone gets a distinct
//! qualified namespace home containing that same original name.
use super::*;
use oxc_allocator::{Address, UnstableAddress};
use oxc_ast_visit::{Visit, walk};
use oxc_span::GetSpan;
use oxc_syntax::reference::ReferenceId;

#[derive(Clone)]
pub(super) struct QualifiedHome {
    pub binding: Span,
    pub fragments: std::vec::Vec<Span>,
    pub original: String,
    pub internal: String,
}

struct ActiveHome<'a> {
    proof: QualifiedHome,
    symbol: SymbolId,
    namespace: String,
    fragments: std::vec::Vec<Statement<'a>>,
}

struct Projection<'a> {
    homes: std::vec::Vec<ActiveHome<'a>>,
    declarations: HashMap<Span, usize>,
    references: HashMap<ReferenceId, usize>,
    namespace_bindings: HashMap<Address, usize>,
    namespace_reads: HashMap<Address, usize>,
    failed: bool,
}

fn missing() -> anyhow::Error {
    typeudon_hir::Unsupported::reject(
        "a printable qualified enum home could not authenticate every declaration and reference"
            .to_owned(),
    )
}

impl<'a> Projection<'a> {
    fn prove(
        program: &Program<'a>,
        scoping: &Scoping,
        proofs: &[QualifiedHome],
    ) -> anyhow::Result<Self> {
        let mut declarations = HashMap::default();
        let mut references = HashMap::default();
        let mut homes = std::vec::Vec::new();
        let mut roots = HashMap::default();
        for statement in &program.body {
            if let Statement::TSEnumDeclaration(declaration) = statement
                && roots.insert(declaration.span, Some(declaration)).is_some()
            {
                roots.insert(declaration.span, None);
            }
        }
        for proof in proofs {
            let fragments: HashSet<_> = proof.fragments.iter().copied().collect();
            if fragments.len() != proof.fragments.len() {
                return Err(missing());
            }
            let index = homes.len();
            let mut symbol = None;
            let mut found = HashSet::default();
            for fragment in &proof.fragments {
                let declaration = roots
                    .get(fragment)
                    .and_then(|entry| *entry)
                    .ok_or_else(missing)?;
                let current = declaration.id.symbol_id.get().ok_or_else(missing)?;
                if declaration.id.name.as_str() != proof.internal
                    || scoping.symbol_scope_id(current) != scoping.root_scope_id()
                    || scoping.symbol_span(current) != proof.binding
                    || symbol.is_some_and(|symbol| symbol != current)
                    || !found.insert(declaration.span)
                    || declarations.insert(declaration.span, index).is_some()
                {
                    return Err(missing());
                }
                symbol = Some(current);
            }
            let symbol = symbol.ok_or_else(missing)?;
            if found != fragments || scoping.symbol_declarations(symbol).count() != fragments.len()
            {
                return Err(missing());
            }
            for reference in scoping.get_resolved_reference_ids(symbol) {
                if references.insert(*reference, index).is_some() {
                    return Err(missing());
                }
            }
            homes.push(ActiveHome {
                proof: proof.clone(),
                symbol,
                namespace: String::new(),
                fragments: std::vec::Vec::new(),
            });
        }
        Ok(Self {
            homes,
            declarations,
            references,
            namespace_bindings: HashMap::default(),
            namespace_reads: HashMap::default(),
            failed: false,
        })
    }

    fn take_reference(
        &mut self,
        identifier: &IdentifierReference<'a>,
        ctx: &TraverseCtx<'a, ()>,
    ) -> Option<usize> {
        let reference = identifier.reference_id.get()?;
        let index = *self.references.get(&reference)?;
        if ctx.scoping().get_reference(reference).symbol_id() != Some(self.homes[index].symbol) {
            self.failed = true;
            return None;
        }
        self.references.remove(&reference);
        Some(index)
    }

    fn type_left(
        &mut self,
        span: Span,
        index: usize,
        ctx: &TraverseCtx<'a, ()>,
    ) -> (TSTypeName<'a>, IdentifierName<'a>) {
        let home = &self.homes[index];
        let left = TSTypeName::new_identifier_reference(
            span,
            ctx.allocator().alloc_str(&home.namespace),
            ctx,
        );
        if let TSTypeName::IdentifierReference(identifier) = &left {
            self.namespace_reads
                .insert((**identifier).unstable_address(), index);
        }
        let right = IdentifierName::new(span, ctx.allocator().alloc_str(&home.proof.original), ctx);
        (left, right)
    }

    fn collect_fragments(&mut self, program: &mut Program<'a>, ctx: &TraverseCtx<'a, ()>) {
        let statements = std::mem::replace(&mut program.body, Vec::new_in(ctx));
        for mut statement in statements {
            let Statement::TSEnumDeclaration(declaration) = &mut statement else {
                program.body.push(statement);
                continue;
            };
            let Some(index) = self.declarations.remove(&declaration.span) else {
                program.body.push(statement);
                continue;
            };
            let home = &mut self.homes[index];
            if declaration.id.symbol_id.get() != Some(home.symbol) {
                self.failed = true;
                program.body.push(statement);
                continue;
            }
            declaration.id.name = ctx.allocator().alloc_str(&home.proof.original).into();
            let Statement::TSEnumDeclaration(declaration) = statement else {
                unreachable!("selected enum statement")
            };
            let span = declaration.span;
            home.fragments.push(Statement::new_export_declaration(
                span,
                Declaration::TSEnumDeclaration(declaration),
                ctx,
            ));
        }
    }

    fn write_namespaces(&mut self, program: &mut Program<'a>, ctx: &TraverseCtx<'a, ()>) {
        let mut namespaces = std::vec::Vec::new();
        for (index, home) in self.homes.iter_mut().enumerate() {
            home.fragments.sort_by_key(|fragment| fragment.span().start);
            let mut body = Vec::new_in(ctx);
            body.extend(std::mem::take(&mut home.fragments));
            let declaration = Statement::new_ts_namespace_declaration(
                SPAN,
                BindingIdentifier::new(SPAN, ctx.allocator().alloc_str(&home.namespace), ctx),
                TSNamespaceDeclarationBody::new_ts_module_block(SPAN, Vec::new_in(ctx), body, ctx),
                TSNamespaceDeclarationKind::Namespace,
                false,
                ctx,
            );
            if let Statement::TSNamespaceDeclaration(namespace) = &declaration {
                self.namespace_bindings
                    .insert(namespace.id.unstable_address(), index);
            }
            namespaces.push(declaration);
        }
        let position = program
            .body
            .iter()
            .take_while(|statement| matches!(statement, Statement::ImportDeclaration(_)))
            .count();
        program.body.splice(position..position, namespaces);
    }
}

impl<'a> Traverse<'a, ()> for Projection<'a> {
    fn enter_program(&mut self, _: &mut Program<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        for home in &mut self.homes {
            home.namespace = ctx.generate_uid_name("enum_home").as_str().to_owned();
        }
    }

    fn exit_expression(&mut self, expression: &mut Expression<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        let Expression::Identifier(identifier) = expression else {
            return;
        };
        let Some(index) = self.take_reference(identifier, ctx) else {
            return;
        };
        let span = identifier.span;
        let home = &self.homes[index];
        let object =
            Expression::new_identifier(span, ctx.allocator().alloc_str(&home.namespace), ctx);
        if let Expression::Identifier(identifier) = &object {
            self.namespace_reads
                .insert((**identifier).unstable_address(), index);
        }
        *expression = Expression::new_static_member_expression(
            span,
            object,
            IdentifierName::new(span, ctx.allocator().alloc_str(&home.proof.original), ctx),
            false,
            ctx,
        );
    }

    fn exit_ts_type_name(&mut self, name: &mut TSTypeName<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        let TSTypeName::IdentifierReference(identifier) = name else {
            return;
        };
        let Some(index) = self.take_reference(identifier, ctx) else {
            return;
        };
        let span = identifier.span;
        let (left, right) = self.type_left(span, index, ctx);
        *name = TSTypeName::new_qualified_name(span, left, right, ctx);
    }

    fn exit_ts_type_query_expr_name(
        &mut self,
        name: &mut TSTypeQueryExprName<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        let TSTypeQueryExprName::IdentifierReference(identifier) = name else {
            return;
        };
        let Some(index) = self.take_reference(identifier, ctx) else {
            return;
        };
        let span = identifier.span;
        let (left, right) = self.type_left(span, index, ctx);
        *name = TSTypeQueryExprName::new_qualified_name(span, left, right, ctx);
    }

    fn exit_program(&mut self, program: &mut Program<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        self.collect_fragments(program, ctx);
        self.write_namespaces(program, ctx);
    }
}

/// Check the new actual namespace bindings and every generated qualified
/// receiver after rebuilding semantics. No spelling-only lookup is sufficient.
fn verify(projected: Projection<'_>, program: &mut Program<'_>) -> anyhow::Result<()> {
    if projected.failed || !projected.references.is_empty() || !projected.declarations.is_empty() {
        return Err(missing());
    }
    let scoping = typeudon_frontend_registration::site::rebuild_semantic(program)?;
    let mut symbols = HashMap::default();
    for statement in &program.body {
        let Statement::TSNamespaceDeclaration(namespace) = statement else {
            continue;
        };
        let Some(index) = projected
            .namespace_bindings
            .get(&namespace.id.unstable_address())
        else {
            continue;
        };
        let symbol = namespace.id.symbol_id.get().ok_or_else(missing)?;
        if scoping.symbol_scope_id(symbol) != scoping.root_scope_id()
            || symbols.insert(*index, symbol).is_some()
        {
            return Err(missing());
        }
        let TSNamespaceDeclarationBody::TSModuleBlock(block) = &namespace.body else {
            return Err(missing());
        };
        let home = &projected.homes[*index].proof;
        let mut fragments = HashSet::default();
        let mut enum_symbol = None;
        for statement in &block.body {
            let Statement::ExportDeclaration(export) = statement else {
                return Err(missing());
            };
            let Declaration::TSEnumDeclaration(declaration) = &export.declaration else {
                return Err(missing());
            };
            let symbol = declaration.id.symbol_id.get().ok_or_else(missing)?;
            if declaration.id.name.as_str() != home.original
                || scoping.symbol_span(symbol) != home.binding
                || enum_symbol.is_some_and(|known| known != symbol)
                || !fragments.insert(declaration.span)
            {
                return Err(missing());
            }
            enum_symbol = Some(symbol);
        }
        if fragments != home.fragments.iter().copied().collect() {
            return Err(missing());
        }
    }
    if symbols.len() != projected.homes.len() {
        return Err(missing());
    }
    struct Reads<'s> {
        scoping: &'s Scoping,
        symbols: &'s HashMap<usize, SymbolId>,
        expected: HashMap<Address, usize>,
        failed: bool,
    }
    impl<'a> Visit<'a> for Reads<'_> {
        fn visit_identifier_reference(&mut self, identifier: &IdentifierReference<'a>) {
            let Some(index) = self.expected.remove(&identifier.unstable_address()) else {
                return;
            };
            let symbol = identifier
                .reference_id
                .get()
                .and_then(|reference| self.scoping.get_reference(reference).symbol_id());
            self.failed |= symbol != self.symbols.get(&index).copied();
        }
    }
    let mut reads = Reads {
        scoping: &scoping,
        symbols: &symbols,
        expected: projected.namespace_reads,
        failed: false,
    };
    walk::walk_program(&mut reads, program);
    if reads.failed || !reads.expected.is_empty() {
        return Err(missing());
    }
    Ok(())
}

pub(super) fn materialize<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    homes: &[QualifiedHome],
) -> anyhow::Result<()> {
    if homes.is_empty() {
        return Ok(());
    }
    let scoping = typeudon_frontend_registration::site::rebuild_semantic(program)?;
    let mut projection = Projection::prove(program, &scoping, homes)?;
    traverse_mut(&mut projection, allocator, program, scoping, ());
    verify(projection, program)
}
