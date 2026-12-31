//! Exact retained authored syntax for source-owned type/flow receipts. This
//! compares content only; every consumer must separately authenticate lexical
//! identities and the actual current execution/use sites.
use super::*;
use crate::check::SourceSpan;
use crate::hir::{PayloadKind, ShapeId, ValueType};
use oxc_span::{ContentEq, GetSpan, SourceType};
use typeudon_frontend_registration::site::{Ident, InstanceSpan, Site};
use typeudon_frontend_registration::top_level;
use typeudon_frontend_support::generics::CopyOrigins;

/// Shared checker-to-retained semantic identity for a type-only reference.
/// Both moved type homes and expanded scalar alias receipts ask this source
/// authority rather than matching a type name.
pub(super) fn type_home_reference(
    checked: &CheckedSource,
    scoping: &Scoping,
    identifier: &IdentifierReference<'_>,
) -> Option<(oxc_syntax::reference::ReferenceId, SymbolId, SourceOffset)> {
    use typeudon_frontend_registration::site::Site as CheckedSite;
    let reference = identifier.reference_id.get()?;
    if reference.index() >= scoping.references_len() {
        return None;
    }
    let resolved = scoping.get_reference(reference);
    let symbol = resolved.symbol_id()?;
    if symbol.index() >= scoping.symbols_len()
        || resolved.node_id() != identifier.node_id.get()
        || resolved.node_id() == oxc_syntax::node::NodeId::DUMMY
    {
        return None;
    }
    let identity = *checked
        .references
        .type_home_identities
        .get(&CheckedSite::of_oxc_ident(identifier))?;
    (checked
        .erased
        .type_home_declarations
        .get(&CheckedSite::of_oxc_ident_span(scoping.symbol_span(symbol)))
        == Some(&identity))
    .then_some((reference, symbol, identity))
}

/// Both actual type and value declaration bindings must be the exact same
/// resolved semantic symbol. Callers separately prove lexical scope and count.
pub(super) fn same_type_value_symbol(
    symbol: SymbolId,
    ty: Option<SymbolId>,
    value: Option<SymbolId>,
) -> bool {
    ty == Some(symbol) && value == Some(symbol)
}

mod scalar_dependencies;
pub(super) use scalar_dependencies::{DependencyValue, ScalarAliasInventory};

fn text(source: &str, span: SourceSpan) -> Option<&str> {
    let width = span.end.checked_sub(span.start)?;
    (width <= 65_536)
        .then(|| source.get(span.start as usize..span.end as usize))
        .flatten()
}

pub(super) fn expression_matches<'a>(
    allocator: &'a Allocator,
    source: &str,
    span: SourceSpan,
    actual: &Expression<'a>,
) -> bool {
    let Some(text) = text(source, span) else {
        return false;
    };
    let Ok(original) =
        oxc_parser::Parser::new(allocator, text, SourceType::ts()).parse_expression()
    else {
        return false;
    };
    actual.content_eq(&original)
}

/// A named generated closure origin retains its actual authored declaration.
pub(super) fn function_declaration_matches<'a>(
    allocator: &'a Allocator,
    source: &str,
    span: SourceSpan,
    actual: &Function<'a>,
) -> bool {
    let Some(text) = text(source, span) else {
        return false;
    };
    let parsed = oxc_parser::Parser::new(allocator, text, SourceType::ts()).parse();
    if !parsed.diagnostics.is_empty() {
        return false;
    }
    let [Statement::FunctionDeclaration(original)] = parsed.program.body.as_slice() else {
        return false;
    };
    actual.content_eq(original.as_ref())
}

pub(super) fn annotation_matches<'a>(
    allocator: &'a Allocator,
    source: &str,
    span: SourceSpan,
    actual: &TSType<'a>,
) -> bool {
    let Some(text) = text(source, span) else {
        return false;
    };
    annotation_text_matches(allocator, text, actual)
}

fn annotation_text_matches<'a>(allocator: &'a Allocator, text: &str, actual: &TSType<'a>) -> bool {
    let text = allocator.alloc_str(&format!("type __Retained = {text};"));
    let parsed = oxc_parser::Parser::new(allocator, text, SourceType::ts()).parse();
    if !parsed.diagnostics.is_empty() {
        return false;
    }
    let [Statement::TSTypeAliasDeclaration(alias)] = parsed.program.body.as_slice() else {
        return false;
    };
    actual.content_eq(&alias.type_annotation)
}

/// The actual authored direct statement, independently of lexical placement.
/// After a runtime representation pass only its statement/outer expression
/// shape is retained here; before it the complete AST must still match.
pub(super) fn statement_matches<'a>(
    allocator: &'a Allocator,
    source: &str,
    span: SourceSpan,
    actual: &Statement<'a>,
    complete: bool,
) -> bool {
    let Some(text) = text(source, span) else {
        return false;
    };
    let parsed = oxc_parser::Parser::new(allocator, text, SourceType::ts()).parse();
    if !parsed.diagnostics.is_empty() {
        return false;
    }
    let [original] = parsed.program.body.as_slice() else {
        return false;
    };
    (!complete || actual.content_eq(original))
        && retained_statement_shape(actual, original, span.start)
}

// Closure conversion changes assignment RHSs. Keep the original control
// edges and the identity and order of each nested statement on those edges.
fn retained_statement_shape<'a>(
    actual: &Statement<'a>,
    original: &Statement<'a>,
    offset: u32,
) -> bool {
    if actual.span().start != original.span().start + offset
        || actual.span().end != original.span().end + offset
    {
        return false;
    }
    if std::mem::discriminant(actual) != std::mem::discriminant(original) {
        return false;
    }
    match (actual, original) {
        (Statement::BlockStatement(a), Statement::BlockStatement(b)) => {
            a.body.len() == b.body.len()
                && a.body
                    .iter()
                    .zip(&b.body)
                    .all(|(a, b)| retained_statement_shape(a, b, offset))
        }
        (Statement::IfStatement(a), Statement::IfStatement(b)) => {
            a.test.content_eq(&b.test)
                && retained_statement_shape(&a.consequent, &b.consequent, offset)
                && match (&a.alternate, &b.alternate) {
                    (Some(a), Some(b)) => retained_statement_shape(a, b, offset),
                    (None, None) => true,
                    _ => false,
                }
        }
        (Statement::ExpressionStatement(actual), Statement::ExpressionStatement(original)) => {
            std::mem::discriminant(&actual.expression)
                == std::mem::discriminant(&original.expression)
        }
        (Statement::VariableDeclaration(actual), Statement::VariableDeclaration(original)) => {
            actual.kind == original.kind && actual.declarations.len() == original.declarations.len()
        }
        _ => true,
    }
}

/// Exact authored root type names used by generated annotations. Capture the
/// checker receipts before the cell and lift passes replace their value types.
/// The generated type reference retains the declaration span as its identity;
/// spelling alone never proves a name remains available at the new home.
#[derive(Default)]
pub(super) struct RootTypes {
    bindings: HashMap<Span, RootBinding>,
    enums: HashMap<Span, RootEnumBinding>,
    names: HashSet<String>,
    generated_owners: HashMap<ShapeId, crate::check::type_projection::PrintableType>,
    classes: HashMap<ShapeId, Option<crate::check::type_projection::PrintableType>>,
}

struct RootBinding {
    name: String,
    flags: SymbolFlags,
}

struct RootEnumBinding {
    name: String,
    members: HashSet<(String, Span)>,
    valid: bool,
}

impl RootTypes {
    pub(super) fn capture(
        program: &Program<'_>,
        scoping: &Scoping,
        checked: &CheckedSource,
        copies: Option<&typeudon_frontend_support::generics::ProgramCopies>,
        origins: Option<&typeudon_frontend_support::generics::CopyOrigins>,
    ) -> Self {
        let mut roots = Self::default();
        for projection in checked
            .function_tags
            .local_functions
            .values()
            .flat_map(|f| &f.captures)
            .chain(
                checked
                    .function_tags
                    .closure_functions
                    .values()
                    .flat_map(|f| &f.captures),
            )
            .filter_map(|capture| capture.printable.as_ref())
            .chain(
                checked
                    .function_tags
                    .closure_functions
                    .values()
                    .filter_map(|function| function.owner_printable.as_ref()),
            )
            .chain(
                checked
                    .project_calls
                    .generator_results
                    .values()
                    .filter_map(|result| result.source.as_ref()),
            )
            .chain(checked.locals.printable_record_storage.values())
            .chain(
                checked
                    .references
                    .type_query_projections
                    .values()
                    .filter_map(|query| query.ty.as_ref()),
            )
            .chain(
                checked
                    .function_tags
                    .signatures
                    .iter()
                    .map(|group| &group.exact_parameters)
                    .chain(
                        checked
                            .function_tags
                            .closures
                            .iter()
                            .map(|group| &group.exact_parameters),
                    )
                    .chain(checked.function_tags.exact_own_parameters.values())
                    .flatten()
                    .flatten(),
            )
        {
            roots.add(projection);
        }
        if let (Some(copies), Some(origins)) = (copies, origins) {
            roots.capture_generated_owners(program, scoping, checked, copies, origins);
        }
        roots
    }

    /// Only actual checked ordinary owner captures may ask the existing
    /// generic copy producer to resolve their retained generated class home.
    fn capture_generated_owners(
        &mut self,
        program: &Program<'_>,
        scoping: &Scoping,
        checked: &CheckedSource,
        copies: &typeudon_frontend_support::generics::ProgramCopies,
        origins: &typeudon_frontend_support::generics::CopyOrigins,
    ) {
        use crate::check::type_projection::PrintableType;
        let wanted: HashMap<_, _> = checked
            .function_tags
            .closure_functions
            .values()
            .filter(|function| function.owner_printable.is_none())
            .filter_map(|function| function.owner)
            .filter(|owner| {
                owner.source.is_none() && owner.carrier == ValueType::object(owner.shape)
            })
            .map(|owner| (owner.shape, owner))
            .collect();
        if wanted.is_empty() {
            return;
        }
        let mut retained = HashMap::default();
        for statement in &program.body {
            let Some(class) = top_level::declared_class(statement) else {
                continue;
            };
            let Some(id) = class.id.as_ref() else {
                continue;
            };
            let shape = ShapeId(id.span.start);
            let Some(&owner) = wanted.get(&shape) else {
                continue;
            };
            let projection = copies
                .retained_class_copy(origins, class)
                .and_then(|_| PrintableType::retained_generic_owner(owner, class, scoping));
            retained
                .entry(shape)
                .and_modify(|known| *known = None)
                .or_insert(projection);
        }
        for (shape, projection) in retained {
            if let Some(projection) = projection {
                self.add(&projection);
                self.generated_owners.insert(shape, projection);
            }
        }
    }

    pub(super) fn owner_projection(
        &self,
        owner: crate::check::ClosureOwner,
        authored: Option<crate::check::type_projection::PrintableType>,
    ) -> Option<crate::check::type_projection::PrintableType> {
        authored.or_else(|| {
            if owner.source.is_some() || owner.carrier != ValueType::object(owner.shape) {
                return None;
            }
            self.generated_owners.get(&owner.shape).cloned()
        })
    }

    /// Reuse an already authenticated class root for the exact present
    /// physical carrier. A spelling or a structural shape match cannot
    /// supply this receipt; conflicting roots leave no projection.
    pub(super) fn class_projection(
        &self,
        carrier: ValueType,
    ) -> Option<&crate::check::type_projection::PrintableType> {
        let Some(PayloadKind::Object(shape)) = carrier.payload else {
            return None;
        };
        if carrier.nullable() {
            return None;
        }
        self.classes.get(&shape)?.as_ref()
    }

    fn add(&mut self, projection: &crate::check::type_projection::PrintableType) {
        use crate::check::type_projection::PrintableType;
        let (home, flags) = match projection {
            PrintableType::RootInterface(receipt) => (receipt.home(), SymbolFlags::Interface),
            PrintableType::RootClass(receipt) => {
                self.classes
                    .entry(receipt.shape())
                    .and_modify(|known| {
                        if known.as_ref() != Some(projection) {
                            *known = None;
                        }
                    })
                    .or_insert_with(|| Some(projection.clone()));
                (receipt.home(), SymbolFlags::Class)
            }
            PrintableType::RootScalar(receipt) => (
                receipt.home(),
                if receipt.imported() {
                    SymbolFlags::Import | SymbolFlags::TypeImport
                } else {
                    SymbolFlags::TypeAlias
                },
            ),
            PrintableType::RootEnum(receipt) => {
                let (start, end) = receipt.home().binding_span();
                let home = Span::new(start, end);
                let (member_start, member_end) = receipt.member().binding_span();
                let member = (
                    receipt.member().name().to_string(),
                    Span::new(member_start, member_end),
                );
                self.names.insert(receipt.home().name().to_string());
                let entry = self.enums.entry(home).or_insert_with(|| RootEnumBinding {
                    name: receipt.home().name().to_string(),
                    members: HashSet::default(),
                    valid: true,
                });
                if entry.name != receipt.home().name() {
                    entry.valid = false;
                }
                entry.members.insert(member);
                return;
            }
            PrintableType::Union(parts) => {
                for part in parts {
                    self.add(part);
                }
                return;
            }
            PrintableType::RegisteredCallableRecord(record) => {
                for field in record.fields() {
                    self.add(&field.ty);
                }
                for method in record.methods() {
                    for parameter in &method.parameters {
                        self.add(&parameter.ty);
                    }
                    if let Some(returned) = &method.returned {
                        self.add(returned);
                    }
                }
                return;
            }
            _ => return,
        };
        self.add_binding(home, flags);
    }

    fn add_binding(
        &mut self,
        home: &crate::check::type_projection::RootTypeHome,
        flags: SymbolFlags,
    ) {
        let (start, end) = home.binding_span();
        self.names.insert(home.name().to_string());
        self.bindings.insert(
            Span::new(start, end),
            RootBinding {
                name: home.name().to_string(),
                flags,
            },
        );
    }

    /// Render a checked root nominal in an existing lexical scope. The
    /// exact binding must be visible there, not merely present by name.
    /// Register the generated reference with the same final root-home proof.
    pub(super) fn visible_nominal_annotation<'a>(
        &mut self,
        projection: &crate::check::type_projection::PrintableType,
        carrier: ValueType,
        scoping: &Scoping,
        scope: ScopeId,
        builder: &oxc_ast::builder::AstBuilder<'a>,
    ) -> Option<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>> {
        use crate::check::type_projection::PrintableType;
        let (home, flags) = match projection {
            PrintableType::RootClass(receipt) => (receipt.home(), SymbolFlags::Class),
            PrintableType::RootInterface(receipt) => (receipt.home(), SymbolFlags::Interface),
            _ => return None,
        };
        let (start, end) = home.binding_span();
        let name = home.name().into();
        let symbol = scoping.find_binding(scope, name)?;
        if scoping.get_binding(scoping.root_scope_id(), name) != Some(symbol)
            || scoping.symbol_span(symbol) != Span::new(start, end)
            || !scoping.symbol_flags(symbol).intersects(flags)
        {
            return None;
        }
        let annotation =
            super::synthesized_functions::exact_annotation(projection, carrier, builder)?;
        self.add_binding(home, flags);
        Some(annotation)
    }

    // Tagged functions are emitted after the last scope rebuild. Resolve
    // their generated annotations in the destination scope so the ordinary
    // root-home check can reject a shadowed or missing declaration.
    pub(super) fn bind_generated<'a>(
        &self,
        reference: &TSTypeReference<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        if reference.span != SPAN {
            return;
        }
        let name = match &reference.type_name {
            TSTypeName::IdentifierReference(name) if self.bindings.contains_key(&name.span) => name,
            TSTypeName::QualifiedName(qualified) => match &qualified.left {
                TSTypeName::IdentifierReference(name) if self.enums.contains_key(&name.span) => {
                    name
                }
                _ => return,
            },
            _ => return,
        };
        if name.reference_id.get().is_none() {
            let id = ctx.create_reference_in_current_scope(
                name.name,
                oxc_syntax::reference::ReferenceFlags::Type,
            );
            name.reference_id.set(Some(id));
        }
    }

    pub(super) fn verify(&self, program: &Program<'_>, scoping: &Scoping) -> anyhow::Result<()> {
        use oxc_ast_visit::{Visit, walk};
        if self.bindings.is_empty() && self.enums.is_empty() {
            return Ok(());
        }
        struct EnumDeclarations<'r> {
            expected: &'r HashMap<Span, RootEnumBinding>,
            found: HashSet<Span>,
            valid: bool,
        }
        impl<'a> Visit<'a> for EnumDeclarations<'_> {
            fn visit_ts_enum_declaration(&mut self, declaration: &TSEnumDeclaration<'a>) {
                if let Some(expected) = self.expected.get(&declaration.id.span) {
                    if !self.found.insert(declaration.id.span)
                        || !expected.valid
                        || declaration.declare
                        || declaration.r#const
                        || expected.name != declaration.id.name.as_str()
                    {
                        self.valid = false;
                    }
                    for (name, span) in &expected.members {
                        let found = declaration.body.members.iter().any(|member| {
                            matches!(&member.id, TSEnumMemberName::Identifier(id)
                                if id.name.as_str() == name && id.span == *span)
                        });
                        self.valid &= found;
                    }
                }
                walk::walk_ts_enum_declaration(self, declaration);
            }
        }
        let mut declarations = EnumDeclarations {
            expected: &self.enums,
            found: HashSet::default(),
            valid: true,
        };
        declarations.visit_program(program);
        if !declarations.valid || declarations.found.len() != self.enums.len() {
            typeudon_hir::bail_unsupported!(
                "an authenticated generated enum type must retain its exact authored declaration and member"
            );
        }
        struct References<'r> {
            types: &'r RootTypes,
            scoping: &'r Scoping,
            valid: bool,
        }
        impl<'a> Visit<'a> for References<'_> {
            fn visit_ts_type_reference(&mut self, reference: &TSTypeReference<'a>) {
                if reference.span == SPAN {
                    match &reference.type_name {
                        TSTypeName::IdentifierReference(name)
                            if self.types.bindings.contains_key(&name.span)
                                || self.types.names.contains(name.name.as_str()) =>
                        {
                            let valid =
                                self.types.bindings.get(&name.span).is_some_and(|expected| {
                                    expected.name == name.name.as_str()
                                        && reference.type_arguments.is_none()
                                        && name
                                            .reference_id
                                            .get()
                                            .and_then(|id| {
                                                self.scoping.get_reference(id).symbol_id()
                                            })
                                            .is_some_and(|symbol| {
                                                self.scoping.get_binding(
                                                    self.scoping.root_scope_id(),
                                                    name.name,
                                                ) == Some(symbol)
                                                    && self.scoping.symbol_span(symbol) == name.span
                                                    && self
                                                        .scoping
                                                        .symbol_flags(symbol)
                                                        .intersects(expected.flags)
                                            })
                                });
                            self.valid &= valid;
                        }
                        TSTypeName::QualifiedName(qualified) => {
                            if let TSTypeName::IdentifierReference(left) = &qualified.left
                                && (self.types.enums.contains_key(&left.span)
                                    || self.types.names.contains(left.name.as_str()))
                            {
                                let valid =
                                    self.types.enums.get(&left.span).is_some_and(|expected| {
                                        expected.valid
                                            && expected.name == left.name.as_str()
                                            && reference.type_arguments.is_none()
                                            && left
                                                .reference_id
                                                .get()
                                                .and_then(|id| {
                                                    self.scoping.get_reference(id).symbol_id()
                                                })
                                                .is_some_and(|symbol| {
                                                    self.scoping.get_binding(
                                                        self.scoping.root_scope_id(),
                                                        left.name,
                                                    ) == Some(symbol)
                                                        && self.scoping.symbol_span(symbol)
                                                            == left.span
                                                        && self
                                                            .scoping
                                                            .symbol_flags(symbol)
                                                            .intersects(SymbolFlags::RegularEnum)
                                                })
                                            && expected.members.contains(&(
                                                qualified.right.name.to_string(),
                                                qualified.right.span,
                                            ))
                                    });
                                self.valid &= valid;
                            }
                        }
                        _ => {}
                    }
                }
                walk::walk_ts_type_reference(self, reference);
            }
        }
        let mut references = References {
            types: self,
            scoping,
            valid: true,
        };
        references.visit_program(program);
        if !references.valid {
            typeudon_hir::bail_unsupported!(
                "an authenticated generated type reference must retain its exact authored root declaration"
            );
        }
        Ok(())
    }
}

pub(super) fn authored_declaration(
    copy_origins: Option<&CopyOrigins>,
    site: SourceSpan,
) -> SourceSpan {
    let Some(copy_origins) = copy_origins else {
        return site;
    };
    let origin = typeudon_hir::Origin {
        start: site.start,
        end: site.end,
    };
    copy_origins
        .original(origin)
        .map_or(site, |original| SourceSpan {
            start: original.start,
            end: original.end,
        })
}

pub(super) fn source_span(span: Span) -> SourceSpan {
    InstanceSpan::from_oxc(span).map_or_else(
        || ident_source_span(span),
        |site| SourceSpan {
            start: site.start.offset,
            end: site.end,
        },
    )
}

fn ident_source_span(span: Span) -> SourceSpan {
    let site = Site::<Ident>::of_oxc_ident_span(span);
    SourceSpan {
        start: site.start(),
        end: site.end(),
    }
}
