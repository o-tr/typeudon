//! A function of the module given by name as the comparison of `sort`, or a `function` expression
//! given there, written as an arrow in place after the type check.
//!
//! `xs.sort(byRank)` with `function byRank(a: Tile, b: Tile): number { ... }` (or a module-level
//! `const byRank = (a: Tile, b: Tile): number => ...`) is `xs.sort((a: Tile, b: Tile): number =>
//! { ... })`. Why a rewrite: the sort loop inlines the comparison, which needs its body, and no
//! function value exists to call. Why the copy keeps the spans of the function: every fact the
//! checker gave the body is keyed by them. `this` and `arguments` mean something else in an arrow,
//! and a name the body reads must mean at the call the binding it means where it is written. A local
//! captured scalar can move only with its authored occurrence and initialized lexical home proved
//! in both contexts. Whether the body is a comparison the loop may
//! inline is decided afterwards by the sort lowering, which refuses any other body.
use super::capture_transport::{CaptureHomes, CaptureUpdates};
use super::certified_read_copies::{HeldKind, ReadCopies};
use super::lexical_identity::LexicalDeclaration;
use super::lexical_timeline::{
    InitializedRead, InvocationReads, initialized_reads_with_invocations,
};
use super::ordinary_scalar_reads::SourceReads;
use super::sort_scopes::{FreeReads, Reads, Scopes};
use super::*;
use crate::check::ArrayCallbackMethod;
use oxc_allocator::{Address, CloneIn, GetAddress, UnstableAddress};
use oxc_ast_visit::{Visit, VisitMut, walk_mut};

/// Returns whether a call was rewritten; the scoping is then stale.
pub(super) fn normalize<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    scoping: &Scoping,
    checked: &mut CheckedSource,
    copies: &mut ReadCopies,
    source: Option<&SourceReads<'a>>,
) -> anyhow::Result<bool> {
    let comparisons = comparisons(allocator, program, scoping, copies, source);
    let holder_symbols: HashSet<_> = comparisons
        .iter()
        .filter_map(|(symbol, comparison)| comparison.holder.map(|_| *symbol))
        .collect();
    let capture_reads: HashSet<_> = comparisons
        .values()
        .flat_map(|comparison| comparison.captures.iter().map(|(read, _)| *read))
        .collect();
    let wanted_declarations = comparisons
        .values()
        .flat_map(|comparison| {
            comparison
                .holder
                .into_iter()
                .chain(comparison.captures.iter().map(|(_, binding)| *binding))
        })
        .collect();
    let initialized = initialized_reads_with_invocations(
        program,
        Some(InvocationReads {
            allocator,
            checked,
            holders: &holder_symbols,
        }),
        scoping,
        wanted_declarations,
        |address, symbol| holder_symbols.contains(&symbol) || capture_reads.contains(&address),
        |read| source.is_some_and(|source| source.undefined_read(read)),
    );
    let homes = if capture_reads.is_empty() {
        CaptureHomes::default()
    } else {
        CaptureHomes::of(program)
    };
    let mut calls = Calls {
        allocator,
        scoping,
        checked,
        comparisons: &comparisons,
        initialized: &initialized,
        copies,
        scopes: Scopes::default(),
        homes: &homes,
        source,
        updates: CaptureUpdates::default(),
        rewritten: false,
    };
    calls.visit_program(program);
    let rewritten = calls.rewritten;
    let updates = std::mem::take(&mut calls.updates);
    drop(calls);
    updates.apply(checked)?;
    Ok(rewritten)
}

/// A comparison and the names its body reads that are not its own.
struct Comparison<'a> {
    reads: FreeReads,
    arrow: Expression<'a>,
    holder: Option<Address>,
    captures: std::vec::Vec<(Address, Address)>,
    capture_home: Option<typeudon_frontend_registration::site::InstanceSpan>,
}

/// The arrow that stands for each function of the module that qualifies, by its symbol.
fn comparisons<'a>(
    allocator: &'a Allocator,
    program: &Program<'a>,
    scoping: &Scoping,
    copies: &mut ReadCopies,
    source: Option<&SourceReads<'a>>,
) -> HashMap<SymbolId, Comparison<'a>> {
    let mut found = HashMap::default();
    let mut locals = LocalArrows {
        allocator,
        scoping,
        found: &mut found,
        copies,
        source,
    };
    locals.visit_program(program);
    for statement in &program.body {
        let Statement::FunctionDeclaration(function) = statement else {
            continue;
        };
        let (Some(id), Some(body)) = (&function.id, &function.body) else {
            continue;
        };
        let Some(symbol) = id.symbol_id.get() else {
            continue;
        };
        // Overload signatures give the call other types than the implementation's.
        if function.r#async
            || function.generator
            || function.type_parameters.is_some()
            || function.this_param.is_some()
            || scoping.symbol_redeclarations(symbol).len() > 1
            || !two_plain_parameters(&function.params)
        {
            continue;
        }
        // The existing ordinary module-function owner establishes actual initialized lexical
        // identity. A retained authored home and exact free-read proof are additional requirements
        // for transporting scalar receipts; the older rewrite keeps its unproved clone otherwise.
        let certified = source
            .filter(|source| source.hoisted_home(function))
            .and_then(|_| LexicalDeclaration::of_function(function, scoping))
            .and_then(|_| module_reads(function, scoping));
        let (reads, holder, body) = if let Some(reads) = certified
            && let Some(copied) = copies.clone_hoisted_body(function, allocator)
        {
            (reads, Some(function.address()), copied)
        } else {
            let mut movable = Reads::new(scoping);
            movable.visit_function(function, oxc_semantic::ScopeFlags::Function);
            if !movable.ok {
                continue;
            }
            (movable.finish(), None, body.clone_in(allocator))
        };
        found.insert(
            symbol,
            Comparison {
                reads,
                holder,
                captures: std::vec::Vec::new(),
                capture_home: None,
                arrow: Expression::new_arrow_function_expression(
                    copy_span(&function.params),
                    false,
                    None,
                    function.params.clone_in(allocator),
                    function.return_type.clone_in(allocator),
                    ArrowFunctionBody::FunctionBody(body),
                    &oxc_ast::builder::AstBuilder::new(allocator),
                ),
            },
        );
    }
    found
}

fn module_reads(function: &Function<'_>, scoping: &Scoping) -> Option<FreeReads> {
    let mut reads = Reads::within(scoping, function.scope_id.get()?);
    reads.visit_function(function, oxc_semantic::ScopeFlags::Function);
    if !reads.ok {
        return None;
    }
    let reads = reads.finish();
    reads.captures.is_empty().then_some(reads)
}

/// The arrows held by constants, wherever they are declared.
struct LocalArrows<'s, 'f, 'a> {
    allocator: &'a Allocator,
    scoping: &'s Scoping,
    found: &'f mut HashMap<SymbolId, Comparison<'a>>,
    copies: &'f mut ReadCopies,
    source: Option<&'s SourceReads<'a>>,
}

impl<'a> Visit<'a> for LocalArrows<'_, '_, 'a> {
    fn visit_variable_declaration(&mut self, variable: &VariableDeclaration<'a>) {
        oxc_ast_visit::walk::walk_variable_declaration(self, variable);
        if variable.kind != VariableDeclarationKind::Const {
            return;
        }
        for declarator in &variable.declarations {
            let (
                BindingPattern::BindingIdentifier(id),
                Some(Expression::ArrowFunctionExpression(arrow)),
            ) = (&declarator.id, &declarator.init)
            else {
                continue;
            };
            let Some(symbol) = id.symbol_id.get() else {
                continue;
            };
            // An annotation of the constant types the parameters the arrow leaves bare, which
            // the copy would no longer have.
            if arrow.r#async
                || arrow.type_parameters.is_some()
                || (declarator.type_annotation.is_some()
                    && arrow
                        .params
                        .items
                        .iter()
                        .any(|parameter| parameter.type_annotation.is_none()))
                || !two_plain_parameters(&arrow.params)
            {
                continue;
            }
            // A local of an enclosing function read by the body need not mean the same, or be
            // the same, where the comparison moves to.
            let Some(scope) = arrow.scope_id.get() else {
                continue;
            };
            let mut movable = Reads::within(self.scoping, scope);
            movable.visit_arrow_function_expression(arrow);
            if movable.ok {
                let reads = movable.finish();
                let module = self.scoping.symbol_scope_id(symbol) == self.scoping.root_scope_id();
                let kind = if module {
                    HeldKind::Module
                } else {
                    HeldKind::Local
                };
                let home = module
                    || self
                        .source
                        .is_some_and(|source| source.held_home(declarator, kind));
                // Unlike the existing no-capture rewrite, a closure with enclosing-local reads
                // may move only with a proof of each actual original scalar occurrence and an
                // authenticated local holder. The common current timeline checks those below.
                let captures: Option<std::vec::Vec<_>> = reads
                    .captures
                    .iter()
                    .map(|&read| {
                        self.source
                            .and_then(|source| source.declaration(read))
                            .map(|binding| (read, binding))
                    })
                    .collect();
                let Some(captures) = captures else {
                    continue;
                };
                if !captures.is_empty() && (!home || module) {
                    continue;
                }
                let holder = home.then_some(id.address());
                let body = if holder.is_some() {
                    self.copies
                        .clone_held_body(declarator, kind, self.allocator)
                        .unwrap_or_else(|| arrow.body.clone_in(self.allocator))
                } else {
                    arrow.body.clone_in(self.allocator)
                };
                self.found.insert(
                    symbol,
                    Comparison {
                        reads,
                        holder,
                        captures,
                        capture_home: typeudon_frontend_registration::site::InstanceSpan::from_oxc(
                            arrow.span,
                        ),
                        arrow: Expression::new_arrow_function_expression(
                            copy_span(&arrow.params),
                            false,
                            None,
                            arrow.params.clone_in(self.allocator),
                            arrow.return_type.clone_in(self.allocator),
                            body,
                            &oxc_ast::builder::AstBuilder::new(self.allocator),
                        ),
                    },
                );
            }
        }
    }
}

/// The arrow that says what an anonymous `function` expression with two plain parameters says:
/// one that reads no `this`, `arguments` or `new.target` of its own.
fn arrow_of_expression<'a>(
    allocator: &'a Allocator,
    scoping: &Scoping,
    argument: &Expression<'a>,
    copies: &mut ReadCopies,
) -> Option<Expression<'a>> {
    let Expression::FunctionExpression(function) = argument.without_parentheses() else {
        return None;
    };
    let body = function.body.as_ref()?;
    if function.id.is_some()
        || function.r#async
        || function.generator
        || function.type_parameters.is_some()
        || function.this_param.is_some()
        || !two_plain_parameters(&function.params)
    {
        return None;
    }
    let mut own = Reads::new(scoping);
    own.visit_function_body(body);
    own.ok.then(|| {
        Expression::new_arrow_function_expression(
            copy_span(&function.params),
            false,
            None,
            function.params.clone_in(allocator),
            function.return_type.clone_in(allocator),
            ArrowFunctionBody::FunctionBody(copies.clone_body(body, allocator)),
            &oxc_ast::builder::AstBuilder::new(allocator),
        )
    })
}

/// The span of the copy of a function, empty. Why not the span of the function or of its arrow: the
/// checker's facts about a function value are keyed by it, and the copy is not that function.
fn copy_span(parameters: &FormalParameters<'_>) -> oxc_span::Span {
    oxc_span::Span::new(parameters.span.start, parameters.span.start)
}

fn two_plain_parameters(parameters: &FormalParameters<'_>) -> bool {
    parameters.rest.is_none()
        && parameters.items.len() == 2
        && parameters.items.iter().all(|parameter| {
            matches!(parameter.pattern, BindingPattern::BindingIdentifier(_))
                && parameter.initializer.is_none()
        })
}

struct Calls<'s, 'a> {
    allocator: &'a Allocator,
    scoping: &'s Scoping,
    checked: &'s CheckedSource,
    comparisons: &'s HashMap<SymbolId, Comparison<'a>>,
    initialized: &'s HashMap<Address, InitializedRead>,
    copies: &'s mut ReadCopies,
    scopes: Scopes,
    homes: &'s CaptureHomes,
    source: Option<&'s SourceReads<'a>>,
    updates: CaptureUpdates,
    rewritten: bool,
}

impl<'a> VisitMut<'a> for Calls<'_, 'a> {
    fn visit_call_expression(&mut self, call: &mut CallExpression<'a>) {
        if let Expression::StaticMemberExpression(member) = &call.callee
            && !call.optional
            && self
                .checked
                .host_calls
                .array_callback_calls
                .get(&typeudon_frontend_registration::site::Site::of_oxc(member))
                .is_some_and(|fact| fact.method == ArrayCallbackMethod::Sort)
            && let [argument] = call.arguments.as_mut_slice()
            && let Some(arrow) = argument.as_expression().and_then(|argument| {
                arrow_of_expression(self.allocator, self.scoping, argument, self.copies)
            })
        {
            *argument = Argument::from(arrow);
            self.rewritten = true;
        } else if let Expression::StaticMemberExpression(member) = &call.callee
            && !call.optional
            && self
                .checked
                .host_calls
                .array_callback_calls
                .get(&typeudon_frontend_registration::site::Site::of_oxc(member))
                .is_some_and(|fact| fact.method == ArrayCallbackMethod::Sort)
            && let [argument] = call.arguments.as_mut_slice()
            && let Some(Expression::Identifier(name)) = argument.as_expression()
            && let Some(reference) = name.reference_id.get()
            && let Some(symbol) = self.scoping.get_reference(reference).symbol_id()
            && let Some(comparison) = self.comparisons.get(&symbol)
            && self.scopes.same_meaning(self.scoping, &comparison.reads)
        {
            let holder = comparison.holder.and_then(|holder| {
                self.initialized
                    .get(&name.unstable_address())
                    .filter(|proof| proof.declaration == holder)
            });
            // The captured declarations are initialized before this held function is created,
            // and its actual holder precedes this use; the free-read scope comparison above
            // preserves the exact enclosing binding. A move across an execution home would
            // also need a new caller capture proof, not the old holder's capture list.
            if !comparison.captures.is_empty()
                && !holder.is_some_and(|holder| {
                    holder.same_execution(self.scoping)
                        && comparison.captures.iter().all(|(read, binding)| {
                            self.initialized.get(read).is_some_and(|capture| {
                                capture.declaration == *binding
                                    && capture.same_declaration_execution(holder, self.scoping)
                            })
                        })
                })
            {
                let proposed = holder.and_then(|holder| {
                    self.homes.plan(
                        holder,
                        comparison.capture_home?,
                        &comparison.captures,
                        self.initialized,
                        self.source?,
                        self.checked,
                        self.scoping,
                    )
                });
                let Some(proposed) = proposed else {
                    walk_mut::walk_call_expression(self, call);
                    return;
                };
                if !self.updates.extend(proposed) {
                    walk_mut::walk_call_expression(self, call);
                    return;
                }
            }
            let certified = holder.is_some();
            let arrow = if certified {
                self.copies
                    .clone_expression(&comparison.arrow, self.allocator)
            } else {
                comparison.arrow.clone_in(self.allocator)
            };
            *argument = Argument::from(arrow);
            self.rewritten = true;
        }
        walk_mut::walk_call_expression(self, call);
    }

    fn enter_scope(&mut self, _: ScopeFlags, scope: &std::cell::Cell<Option<ScopeId>>) {
        self.scopes.enter(scope);
    }

    fn leave_scope(&mut self) {
        self.scopes.leave();
    }
}
