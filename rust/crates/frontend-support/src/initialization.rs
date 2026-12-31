mod uses;
use anyhow::Result;
use oxc_ast::ast::*;
use oxc_ast_visit::{Visit, walk};
use oxc_semantic::{Scoping, SemanticBuilder};
use oxc_syntax::{scope::ScopeFlags, symbol::SymbolId};
use typeudon_frontend_registration::files::at_node;
use typeudon_frontend_registration::site::Site;
use typeudon_frontend_registration::statement_order::initialized_declaration;
use typeudon_frontend_registration::wrappers;
use typeudon_hir::HashSet;
use uses::Uses;

/// The bindings that `prove` admits without a value.
pub type Certificates = HashSet<Site<typeudon_frontend_registration::site::Ident>>;

/// The `let` bindings without a value that may start from `undefined`.
///
/// The type check refuses a read on a path that has not assigned the local (TS2454), but its
/// paths follow narrowed types, which a write can have made stale, so no local is taken to be
/// assigned here: each starts from `undefined`, and the presence analysis judges every read. A
/// read from a nested function may run at any time, so a captured binding is left out.
pub fn prove(source: &str) -> Result<Certificates> {
    crate::shared_parse::with(source, |syntax| {
        let Some(syntax) = syntax else {
            return Err(crate::check::TypeScriptDiagnostics::new(
                "initialization proof requires valid syntax".to_owned(),
            )
            .into());
        };
        let semantic = SemanticBuilder::new().build(&syntax.program);
        if !semantic.diagnostics.is_empty() {
            return Err(crate::check::TypeScriptDiagnostics::new(
                "initialization proof requires valid bindings".to_owned(),
            )
            .into());
        }
        let scoping = semantic.semantic.into_scoping();
        let mut proof = Blocks {
            scoping: &scoping,
            certified: HashSet::default(),
        };
        proof.visit_program(&syntax.program);
        Ok(proof.certified)
    })
}

pub fn certify(
    checked: &mut crate::check::CheckedSource,
    certificates: &Certificates,
) -> Result<()> {
    for &binding in certificates {
        if let Some(ty) = checked.locals.local_types.get_mut(&binding)
            && !ty.undefined
        {
            *ty = ty.join(crate::hir::ValueType::UNDEFINED)?;
        }
    }
    Ok(())
}

struct Blocks<'s> {
    scoping: &'s Scoping,
    certified: Certificates,
}
impl Blocks<'_> {
    fn analyze(&mut self, statements: &[Statement<'_>]) {
        for statement in statements {
            let Some(declaration) =
                initialized_declaration(statement).map(|entry| entry.declaration())
            else {
                continue;
            };
            if declaration.kind != VariableDeclarationKind::Let || declaration.declare {
                continue;
            }
            for variable in &declaration.declarations {
                let BindingPattern::BindingIdentifier(binding) = &variable.id else {
                    continue;
                };
                if variable.init.is_some()
                    || variable.definite
                    || variable.type_annotation.is_none()
                {
                    continue;
                }
                let Some(symbol) = binding.symbol_id.get() else {
                    continue;
                };
                let mut uses = Uses {
                    scoping: self.scoping,
                    symbol,
                    references: 0,
                    reads: 0,
                    writes: false,
                    capture: false,
                    nested: 0,
                };
                for statement in statements {
                    uses.visit_statement(statement);
                }
                if !uses.capture
                    && uses.writes
                    && uses.reads > 0
                    && uses.references
                        == self
                            .scoping
                            .get_resolved_reference_ids(symbol)
                            .iter()
                            .filter(|id| self.scoping.get_reference(**id).is_value())
                            .count()
                {
                    self.certified.insert(Site::of_oxc_binding(binding));
                }
            }
        }
    }
}
impl<'a> Visit<'a> for Blocks<'_> {
    fn visit_function_body(&mut self, body: &FunctionBody<'a>) {
        self.analyze(&body.statements);
        walk::walk_function_body(self, body);
    }
    fn visit_block_statement(&mut self, block: &BlockStatement<'a>) {
        self.analyze(&block.body);
        walk::walk_block_statement(self, block);
    }
}

/// The declaration an identifier names, after an import alias.
fn declaration_of(
    checker: &mut tsrs_checker::Checker,
    expression: tsrs_core::P<tsrs_ast::Node>,
) -> Option<tsrs_core::P<tsrs_ast::Symbol>> {
    let expression = wrappers::skip_outer_expressions(expression, wrappers::ANY);
    if expression.kind() != tsrs_ast::Kind::Identifier {
        return None;
    }
    let symbol = checker.get_symbol_at_location_exported(expression)?;
    Some(if symbol.flags().contains(tsrs_ast::SymbolFlags::Alias) {
        checker.get_aliased_symbol(symbol)
    } else {
        symbol
    })
}

fn resolves_to(
    checker: &mut tsrs_checker::Checker,
    expression: tsrs_core::P<tsrs_ast::Node>,
    wanted: Option<tsrs_core::P<tsrs_ast::Node>>,
) -> bool {
    declaration_of(checker, expression)
        .is_some_and(|symbol| wanted.is_some_and(|host| symbol.declarations() == [host]))
}

/// Whether the `extends` chain of the class reaches the host's `TypeUdonBehaviour`, through any
/// number of project classes: the same lineage the type-only projection uses.
pub fn extends_host_behaviour(
    checker: &mut tsrs_checker::Checker,
    class: tsrs_core::P<tsrs_ast::Node>,
    host_base: Option<tsrs_core::P<tsrs_ast::Node>>,
) -> bool {
    crate::check::inheritance::chain(checker, class)
        .into_iter()
        .any(|class| {
            crate::check::inheritance::extends_expression(class)
                .is_some_and(|base| resolves_to(checker, base, host_base))
        })
}

pub fn validate(
    checker: &mut tsrs_checker::Checker,
    inventory: &[tsrs_core::P<tsrs_ast::Node>],
    source: &str,
    certificates: &Certificates,
) -> Result<()> {
    use anyhow::Context as _;
    use tsrs_ast::Kind;
    for &node in inventory {
        if node.kind() != Kind::VariableDeclaration || node.initializer().is_some() {
            continue;
        }
        if node
            .parent()
            .is_some_and(|parent| parent.kind() == Kind::CatchClause)
            || node
                .parent()
                .and_then(|parent| parent.parent())
                .is_some_and(|parent| {
                    matches!(parent.kind(), Kind::ForOfStatement | Kind::ForInStatement)
                })
        {
            continue;
        }
        let symbol = node
            .name()
            .and_then(|name| checker.get_symbol_at_location_exported(name))
            .context("uninitialized binding lacks declaration identity")?;
        let ty = checker.get_type_of_symbol_exported(symbol);
        let proved = typeudon_frontend_registration::check::nullability::states_undefined(ty)
            || node
                .name()
                .and_then(|name| Site::of_tsrs_ident(source, name))
                .is_some_and(|site| certificates.contains(&site));
        // Why not the local-variable message: an ambient binding is not a local the program
        // forgot to initialize, it is a value that only a host outside the program could provide.
        if !proved && node.flags().intersects(tsrs_ast::NodeFlags::Ambient) {
            let name = node.name().map_or("name", |name| name.text());
            return Err(at_node(
                typeudon_hir::Unsupported::reject(format!(
                    "an ambient declaration (`declare global`, `declare const`) is unsupported: nothing outside the program provides its value. Declare it with a value instead, `export const {name} = <value>;` in a project module, and import it where it is used"
                )),
                node,
            ));
        }
        if !proved {
            return Err(at_node(
                typeudon_hir::Unsupported::reject(
                    "uninitialized local requires an explicit undefined carrier".to_string(),
                ),
                node,
            ));
        }
    }
    Ok(())
}
