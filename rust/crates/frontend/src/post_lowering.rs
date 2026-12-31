//! The stage after lowering: refusals and pruning on the lowered program. They need the analyses
//! that sit above the frontend, so the lowering reaches them through `PostLowering` and not
//! through a dependency on `typeudon-analysis`.
use crate::frontend::{Pending, PostLowering, Verdict};
use crate::hir as h;
use anyhow::Result;
use typeudon_hir::HashSet;

pub(crate) struct Stage<'a> {
    budget: &'a h::budget::CompilationBudget,
}

impl<'a> Stage<'a> {
    pub(crate) fn new(budget: &'a h::budget::CompilationBudget) -> Self {
        Self { budget }
    }
}

impl PostLowering for Stage<'_> {
    fn prepare(&self, program: &mut h::Program, pending: &mut Pending) -> Result<()> {
        let entries = typeudon_hir_passes::lift_promise_handlers::ResolverEntries::collect(program);
        h::call_graph::retain_demanded_methods(program, &entries.view_helpers());
        if pending.adopted_empty_fulfillment {
            typeudon_analysis::exception_flow::refine_adopted_fulfillment_reads(program);
        }
        let rejection_domains = typeudon_analysis::exception_flow::rejection_entry_domains(
            program,
            &pending.deferred_reason_claims,
        );
        for (binding, ty) in &pending.deferred_reason_claims {
            typeudon_hir::ensure_supported!(
                rejection_domains.get(binding) == Some(&h::RejectionEntry::Value(*ty)),
                "a deferred rejection reason claim requires a proved actual async rejection payload domain"
            );
        }
        typeudon_hir_passes::lift_promise_handlers::lift(program, &rejection_domains, entries)?;
        typeudon_analysis::exception_flow::refine_held_fulfillment_reads(program);
        let mut copies = typeudon_hir_passes::split_entries::Copies::default();
        typeudon_hir_passes::static_receivers::resolve(
            program,
            &mut copies,
            &pending.rest_parameters,
        )?;
        pending.remap_copies(program, &copies)?;
        typeudon_hir_passes::static_fields::resolve(program)?;
        let mut copies = typeudon_hir_passes::split_entries::Copies::default();
        typeudon_hir_passes::inherit_members::inherit(
            program,
            &mut copies,
            &pending.rest_parameters,
        )?;
        pending.remap_copies(program, &copies)?;
        typeudon_hir_passes::lower_views::lower(program)?;
        typeudon_analysis::array_mutation::include_foreign_changes(program);
        // The resolved program owns the same authenticated events and now has its
        // final call/primitive exception effects, before pruning or optimization.
        let receiver_initializers = std::mem::take(&mut pending.receiver_initializers);
        typeudon_analysis::constructor_flow::verify_receiver_initializers(
            program,
            receiver_initializers,
        )?;
        pending.advance_ids(program)?;
        Ok(())
    }

    fn constructor_values(&self, program: &h::Program) -> Box<dyn Fn(&h::Expr) -> bool> {
        Box::new(typeudon_analysis::constructor_effects::constructor_values(
            program,
            self.budget,
        ))
    }

    fn resolve_record_orders(
        &self,
        program: &h::Program,
        requests: &[h::RecordOrderRequest],
    ) -> Result<Vec<h::RecordOrderResult>> {
        typeudon_analysis::record_order::prove(program, requests)
    }

    fn finish(&self, program: &mut h::Program, mut pending: Pending) -> Result<Verdict> {
        typeudon_analysis::exception_flow::verify_lifted_error_members(program)?;
        let caught_objects = typeudon_analysis::exception_flow::verify_rejection_reason_reads(
            program,
            &pending.deferred_reason_claims,
        )?;
        typeudon_analysis::exception_flow::verify_quiet_cleanups(program)?;
        let sorts = pending.sort_loops.iter().map(|&(loops, _)| loops).collect();
        typeudon_analysis::order_only::check(
            program,
            &sorts,
            &pending.sort_comparisons,
            &pending.assumed_ends,
            &pending.function_dispatches,
        )?;
        // After `order_only`, whose refusal names what a comparison does besides ordering.
        typeudon_analysis::comparator_order::check(program, &pending.sort_comparisons)?;
        if let Some(reason) = pending.construct.iter().find_map(|&(construct, extended)| {
            typeudon_analysis::construction_timing::sensitive(&*program, h::FunctionId(construct))
                .or_else(|| {
                    extended
                        .then(|| {
                            typeudon_analysis::construction_timing::calls_instance_before_subclass(
                                &*program,
                                h::FunctionId(construct),
                            )
                        })
                        .flatten()
                        .map(str::to_owned)
                })
        }) {
            typeudon_hir::bail_unsupported!(
                "a behaviour constructor reaches {reason}: it runs at the first event and not at construction, so it would see or do something else than in Node"
            );
        }
        // A slot that holds `null` until the constructor stores into it must never be read before
        // that. The constructors run in chain order, each on what those above it assigned.
        let constructors: Vec<h::FunctionId> = pending
            .construct
            .iter()
            .map(|&(construct, _)| h::FunctionId(construct))
            .collect();
        let unassigned: Vec<h::FieldId> = pending
            .construct_assigned
            .iter()
            .map(|(field, _)| *field)
            .collect();
        if let Some(field) = typeudon_analysis::constructor_effects::read_before_assigned(
            program,
            &constructors,
            &unassigned,
        )? && let Some((_, name)) = pending
            .construct_assigned
            .iter()
            .find(|(candidate, _)| *candidate == field)
        {
            typeudon_hir::bail_unsupported!(
                "a behaviour constructor may leave `{name}` unassigned or read it before it assigns it: assign it before calling code that reads it, or give it a starting value"
            );
        }
        if let Some(name) =
            typeudon_analysis::constructor_effects::read_off_this(program, &pending.asserted)
        {
            typeudon_hir::bail_unsupported!(
                "the `!` field `{name}` is used on something other than `this` in its class (another instance, `object[\"{name}\"]`, or code that reads every field, such as `JSON.stringify`), where the assignment is not proved: declare it `T | null` or give it a starting value"
            );
        }
        let starts = program
            .fields
            .iter()
            .filter(|field| pending.below_body.contains(&field.identity))
            .filter_map(|field| match &field.initializer {
                h::FieldInitializer::Runtime(value) => Some(&**value),
                _ => None,
            })
            .chain(
                program
                    .objects
                    .persistent
                    .iter()
                    .filter(|field| pending.below_body.contains(&field.identity))
                    .filter_map(|field| field.initializer.as_ref()),
            );
        for value in starts {
            typeudon_hir::ensure_supported!(
                typeudon_analysis::construction_timing::starting_value_runs_nothing(
                    &*program, value
                ),
                "a field of a class below one whose behaviour constructor has a body may start only from a value that runs nothing (a literal, an empty Map or Set, or `new` of a class whose constructor only stores into the object it builds): the order of its effects against that body would change"
            );
        }
        let rejected = typeudon_analysis::handover::refused_returns(
            &*program,
            &pending.result_tree_candidates,
            &pending.export_wrappers,
            &pending.export_roots,
            &pending.assumed_ends,
        );
        let kept = typeudon_analysis::handover::kept_parameters(
            &*program,
            &pending.copy_candidates,
            &pending.export_wrappers,
            &pending.export_roots,
        );
        if rejected.is_empty() && kept.is_empty() {
            let nonreturning = verify_nonreturning(
                &*program,
                &pending.assumed_ends,
                &pending.nonreturning_calls,
            )?;
            let mut unreachable = typeudon_analysis::completion_flow::unreachable_statements(
                &*program,
                &nonreturning,
                &pending.assumed_ends,
                false,
            );
            if !pending.never_bindings.is_empty()
                || !pending.never_parameters.is_empty()
                || !pending.assumed_ends.is_subset(&unreachable)
            {
                unreachable.extend(typeudon_analysis::completion_flow::unreachable_statements(
                    &*program,
                    &nonreturning,
                    &pending.assumed_ends,
                    true,
                ));
                unreachable.extend(typeudon_analysis::refine::runtime_unreachable(
                    &*program,
                    &pending.assumed_ends,
                    &nonreturning,
                ));
            }
            if !pending.assumed_ends.is_subset(&unreachable)
                && !pending.unreferenced_methods.is_empty()
            {
                // A source-only inventory cannot see generated entrances. Count even calls
                // from dead bodies and initializers, and certify only the final marker.
                let index = h::flow::Index::build(program);
                let mut entered = h::call_graph::entered_functions(&index);
                entered.extend(&pending.export_roots);
                entered.extend(&pending.export_wrappers);
                for id in pending.unreferenced_methods.difference(&entered) {
                    if let Some(function) = program.functions.get(id)
                        && matches!(
                            function.kind,
                            h::CallableKind::StaticMethod | h::CallableKind::ObjectMethod
                        )
                        && !function.is_async
                        && let Some(end) = function.body.statements.last()
                        && pending.assumed_ends.contains(&end.id)
                    {
                        unreachable.insert(end.id);
                    }
                }
            }
            if !pending.assumed_ends.is_subset(&unreachable) {
                unreachable.extend(typeudon_analysis::element_values::certified_ends(
                    &*program,
                    &nonreturning,
                    &pending.assumed_ends,
                ));
            }
            typeudon_hir::ensure_supported!(
                pending.assumed_ends.is_subset(&unreachable),
                "a checker-derived path ending requires an independent runtime reachability proof"
            );
            if caught_objects {
                typeudon_analysis::exception_flow::verify_caught_object_reads(
                    program,
                    self.budget,
                    &pending.assumed_ends,
                )?;
            }
            prune_never_regions(
                program,
                &unreachable,
                &pending.never_bindings,
                &pending.never_parameters,
                &mut pending.next_stmt,
                &mut pending.next_expr,
            );
            lower_abrupt_arguments(
                program,
                &nonreturning,
                &mut pending.next_stmt,
                &mut pending.next_expr,
            );
            crate::runtime_field_calls::check_runtime_field_calls(
                program,
                &mut pending.next_expr,
                &pending.declaration_initialized,
                &pending.early_owner_fields,
                &pending.ordinary_constructors,
                &constructors,
            )?;
            typeudon_analysis::handover::record_borrowed_inputs(
                program,
                &pending.export_wrappers,
                &pending.export_roots,
            );
            refuse_changed_frozen_arrays(program)?;
            crate::list_alias::refuse_resizing_callbacks(&*program, &pending.list_callback_loops)?;
        }
        Ok(Verdict { rejected, kept })
    }
}

/// The rewrite of a tagged template passes an ordinary array where Node passes a frozen one, so a
/// program compiles only where nothing changes it or hands it to code that could.
fn refuse_changed_frozen_arrays(program: &h::Program) -> Result<()> {
    if program.module_origins.frozen.is_empty() {
        return Ok(());
    }
    let unchanged = typeudon_analysis::escape::Escape::unchanged_module_array_trees(program);
    typeudon_hir::ensure_supported!(
        program
            .module_origins
            .frozen
            .iter()
            .all(|binding| unchanged.contains(binding)),
        "a tag can only read its strings array: Node passes a frozen array and the rewrite passes an ordinary one, so a write through anything that holds it would differ, and nothing shows that no write reaches it"
    );
    Ok(())
}

/// The checker may request the never representation, but only a runtime
/// completion proof may authorize treating a call as non-returning.
fn verify_nonreturning(
    program: &h::Program,
    assumed_ends: &HashSet<h::StmtId>,
    calls: &HashSet<h::FunctionId>,
) -> Result<HashSet<h::FunctionId>> {
    let mut candidates = calls.clone();
    candidates.extend(program.functions.values().filter(|f| f.never).map(|f| f.id));
    if candidates.is_empty() {
        return Ok(candidates);
    }
    let proven =
        typeudon_analysis::completion_flow::proven_nonreturning(program, &candidates, assumed_ends);
    typeudon_hir::ensure_supported!(
        candidates.is_subset(&proven),
        "a never-typed callable requires a runtime proof that it cannot return normally"
    );
    Ok(proven)
}

/// A call with a proven abruptly completing argument evaluates its prefix but
/// never invokes its target. The prefix is collected only through unconditional
/// evaluation positions, in ECMAScript evaluation order; a position the
/// collection cannot order (a conditional arm, a handler body, a field store)
/// leaves the statement unchanged, and the backend then refuses it.
fn lower_abrupt_arguments(
    program: &mut h::Program,
    nonreturning: &HashSet<h::FunctionId>,
    next_stmt: &mut u32,
    next_expr: &mut u32,
) {
    if nonreturning.is_empty() {
        return;
    }
    struct Lower<'a> {
        nonreturning: &'a HashSet<h::FunctionId>,
        next_stmt: &'a mut u32,
        next_expr: &'a mut u32,
    }
    impl Lower<'_> {
        fn fresh_expr(&mut self, origin: h::Origin) -> h::Expr {
            let expr = h::Expr {
                id: h::ExprId(*self.next_expr),
                origin,
                kind: h::ExprKind::Literal(h::Literal::Undefined),
            };
            *self.next_expr += 1;
            expr
        }
        fn fresh_stmt(&mut self, origin: h::Origin, kind: h::StmtKind) -> h::Stmt {
            let stmt = h::Stmt {
                id: h::StmtId(*self.next_stmt),
                origin,
                kind,
            };
            *self.next_stmt += 1;
            stmt
        }
    }
    impl h::visit_mut::VisitMut for Lower<'_> {
        fn stmt(&mut self, statement: &mut h::Stmt) {
            h::visit_mut::walk_stmt(self, statement);
            let origin = statement.origin;
            // Collection consumes the tree it inspects, so it runs on a clone;
            // on failure the statement stays exactly as lowered.
            let cloned = match &statement.kind {
                h::StmtKind::Eval(expression)
                | h::StmtKind::Return(Some(expression))
                | h::StmtKind::Throw(expression) => expression.clone(),
                _ => return,
            };
            if !contains_abrupt(&cloned, self.nonreturning) {
                return;
            }
            let Some(prefix) = collect_prefix(cloned, self.nonreturning) else {
                return;
            };
            let mut statements: Vec<_> = prefix
                .into_iter()
                .map(|argument| {
                    let stmt_origin = argument.origin;
                    self.fresh_stmt(stmt_origin, h::StmtKind::Eval(argument))
                })
                .collect();
            let end = self.fresh_expr(origin);
            statements.push(self.fresh_stmt(origin, h::StmtKind::Throw(end)));
            statement.kind = h::StmtKind::Block(h::Block {
                bindings: Vec::new(),
                statements,
            });
        }
    }
    h::visit_mut::program(
        &mut Lower {
            nonreturning,
            next_stmt,
            next_expr,
        },
        program,
    );
}

fn is_direct_abrupt(expression: &h::Expr, nonreturning: &HashSet<h::FunctionId>) -> bool {
    matches!(&expression.kind,
        h::ExprKind::Call { target: h::CallTarget::Project { function, .. }, .. }
            if nonreturning.contains(function))
}

/// Whether any project call in the tree has a proven abruptly completing
/// direct argument.
fn contains_abrupt(expression: &h::Expr, nonreturning: &HashSet<h::FunctionId>) -> bool {
    struct Search<'a> {
        nonreturning: &'a HashSet<h::FunctionId>,
        found: bool,
    }
    impl h::visit::Visit for Search<'_> {
        fn expr(&mut self, expression: &h::Expr) {
            if let h::ExprKind::Call {
                target: h::CallTarget::Project { .. },
                arguments,
                ..
            } = &expression.kind
            {
                self.found |= arguments
                    .iter()
                    .any(|argument| is_direct_abrupt(argument, self.nonreturning));
            }
            if !self.found {
                h::visit::walk_expr(self, expression);
            }
        }
    }
    let mut search = Search {
        nonreturning,
        found: false,
    };
    h::visit::Visit::expr(&mut search, expression);
    search.found
}

fn collect_pair(
    first: h::Expr,
    second: h::Expr,
    nonreturning: &HashSet<h::FunctionId>,
) -> Option<Vec<h::Expr>> {
    if is_direct_abrupt(&first, nonreturning) {
        return Some(vec![first]);
    }
    if contains_abrupt(&first, nonreturning) {
        return collect_prefix(first, nonreturning);
    }
    if is_direct_abrupt(&second, nonreturning) {
        return Some(vec![first, second]);
    }
    if contains_abrupt(&second, nonreturning) {
        let mut prefix = vec![first];
        prefix.extend(collect_prefix(second, nonreturning)?);
        return Some(prefix);
    }
    None
}

fn collect_list(
    expressions: Vec<h::Expr>,
    nonreturning: &HashSet<h::FunctionId>,
) -> Option<Vec<h::Expr>> {
    let mut prefix = Vec::new();
    for expression in expressions {
        if is_direct_abrupt(&expression, nonreturning) {
            prefix.push(expression);
            return Some(prefix);
        }
        if contains_abrupt(&expression, nonreturning) {
            prefix.extend(collect_prefix(expression, nonreturning)?);
            return Some(prefix);
        }
        prefix.push(expression);
    }
    None
}

fn collect_call(
    target: h::CallTarget,
    receiver: Option<Box<h::Expr>>,
    arguments: Vec<h::Expr>,
    nonreturning: &HashSet<h::FunctionId>,
) -> Option<Vec<h::Expr>> {
    let mut prefix = Vec::new();
    if let Some(receiver) = receiver {
        if is_direct_abrupt(&receiver, nonreturning) {
            return Some(vec![*receiver]);
        }
        if contains_abrupt(&receiver, nonreturning) {
            prefix.extend(collect_prefix(*receiver, nonreturning)?);
            return Some(prefix);
        }
        // Why a project receiver must be `this`: evaluating any other receiver
        // whole would skip the callee property read ECMAScript performs
        // before the arguments, and its fault (a nullish receiver) would be
        // reordered after the argument prefix. A `this` method lookup is
        // static. A host receiver has no user property read, so it may stand
        // whole.
        if matches!(target, h::CallTarget::Project { .. })
            && !matches!(receiver.kind, h::ExprKind::This)
        {
            return None;
        }
        if !matches!(receiver.kind, h::ExprKind::This) {
            prefix.push(*receiver);
        }
    }
    prefix.extend(collect_list(arguments, nonreturning)?);
    Some(prefix)
}

/// The expressions ECMAScript evaluates, in order, up to and including the
/// first proven abruptly completing call, when every step to it is
/// unconditional. `None` for any other shape.
fn collect_prefix(
    expression: h::Expr,
    nonreturning: &HashSet<h::FunctionId>,
) -> Option<Vec<h::Expr>> {
    match expression.kind {
        h::ExprKind::Call {
            target,
            receiver,
            arguments,
        } => collect_call(target, receiver, arguments, nonreturning),
        h::ExprKind::New { arguments, .. } => collect_list(arguments, nonreturning),
        h::ExprKind::Binary { left, right, .. } => collect_pair(*left, *right, nonreturning),
        // Why a logical right side is never collected: it runs only when the left
        // side allows it, so a prefix ending in it would not be unconditional.
        h::ExprKind::Logical { left, .. } => {
            if is_direct_abrupt(&left, nonreturning) {
                Some(vec![*left])
            } else if contains_abrupt(&left, nonreturning) {
                collect_prefix(*left, nonreturning)
            } else {
                None
            }
        }
        h::ExprKind::Conditional { test, .. } => {
            if is_direct_abrupt(&test, nonreturning) {
                Some(vec![*test])
            } else if contains_abrupt(&test, nonreturning) {
                collect_prefix(*test, nonreturning)
            } else {
                None
            }
        }
        h::ExprKind::Unary { argument, .. } => collect_prefix(*argument, nonreturning),
        h::ExprKind::Await(argument) => collect_prefix(*argument, nonreturning),
        h::ExprKind::Template { expressions, .. } => collect_list(expressions, nonreturning),
        h::ExprKind::Array { items, .. } => {
            let mut prefix = Vec::new();
            let mut conditional = false;
            for item in items {
                match item {
                    h::ArrayItem::Element(expression) | h::ArrayItem::Spread(expression) => {
                        if is_direct_abrupt(&expression, nonreturning) {
                            if conditional {
                                return None;
                            }
                            prefix.push(expression);
                            return Some(prefix);
                        }
                        if contains_abrupt(&expression, nonreturning) {
                            if conditional {
                                return None;
                            }
                            prefix.extend(collect_prefix(expression, nonreturning)?);
                            return Some(prefix);
                        }
                        prefix.push(expression);
                    }
                    h::ArrayItem::Guarded { test, value, .. } => {
                        if is_direct_abrupt(&test, nonreturning) {
                            if conditional {
                                return None;
                            }
                            prefix.push(test);
                            return Some(prefix);
                        }
                        if contains_abrupt(&test, nonreturning) {
                            if conditional {
                                return None;
                            }
                            prefix.extend(collect_prefix(test, nonreturning)?);
                            return Some(prefix);
                        }
                        prefix.push(test);
                        if is_direct_abrupt(&value, nonreturning)
                            || contains_abrupt(&value, nonreturning)
                        {
                            return None;
                        }
                        conditional = true;
                    }
                }
            }
            None
        }
        h::ExprKind::Record { fields, .. } => {
            let expressions = fields
                .into_iter()
                .map(|field| match field {
                    h::RecordItem::Field(_, expression)
                    | h::RecordItem::Presence(_, expression) => expression,
                    h::RecordItem::Spread { value, .. } => value,
                })
                .collect();
            collect_list(expressions, nonreturning)
        }
        h::ExprKind::Index(typeudon_hir::IndexRead { array, index, .. }) => {
            collect_pair(*array, *index, nonreturning)
        }
        h::ExprKind::Get {
            receiver: Some(receiver),
            ..
        } => collect_prefix(*receiver, nonreturning),
        h::ExprKind::ViewIs { value, .. }
        | h::ExprKind::ViewUpcast { value, .. }
        | h::ExprKind::ViewDowncast { value, .. }
        | h::ExprKind::MixedNarrow { value, .. } => collect_prefix(*value, nonreturning),
        h::ExprKind::Assign {
            target: h::Place::Local(_) | h::Place::Module(_),
            value,
            ..
        } => collect_prefix(*value, nonreturning),
        _ => None,
    }
}

/// A never annotation requests a carrier the VM cannot always materialize.
/// Keep the complete body and its call origins until independent reachability
/// proves a region dead. No unknown code is hidden from the proof.
fn prune_never_regions(
    program: &mut h::Program,
    unreachable: &HashSet<h::StmtId>,
    never_bindings: &HashSet<h::BindingId>,
    never_parameters: &HashSet<h::FunctionId>,
    next_stmt: &mut u32,
    next_expr: &mut u32,
) {
    if never_bindings.is_empty() && never_parameters.is_empty() {
        return;
    }
    struct Relevant<'a> {
        bindings: &'a HashSet<h::BindingId>,
        functions: &'a HashSet<h::FunctionId>,
        found: bool,
    }
    impl h::visit::Visit for Relevant<'_> {
        fn stmt(&mut self, statement: &h::Stmt) {
            if let h::StmtKind::Declare(declarations) = &statement.kind
                && declarations
                    .iter()
                    .any(|d| self.bindings.contains(&d.binding.id))
            {
                self.found = true;
            }
            if !self.found {
                h::visit::walk_stmt(self, statement);
            }
        }
        fn expr(&mut self, expression: &h::Expr) {
            self.found |= match &expression.kind {
                h::ExprKind::Local(binding) => self.bindings.contains(binding),
                h::ExprKind::Call {
                    target: h::CallTarget::Project { function, .. },
                    ..
                } => self.functions.contains(function),
                _ => false,
            };
            if !self.found {
                h::visit::walk_expr(self, expression);
            }
        }
    }
    struct Prune<'a> {
        unreachable: &'a HashSet<h::StmtId>,
        bindings: &'a HashSet<h::BindingId>,
        functions: &'a HashSet<h::FunctionId>,
        next_expr: &'a mut u32,
    }
    impl h::visit_mut::VisitMut for Prune<'_> {
        fn stmt(&mut self, statement: &mut h::Stmt) {
            if self.unreachable.contains(&statement.id) {
                let mut relevant = Relevant {
                    bindings: self.bindings,
                    functions: self.functions,
                    found: false,
                };
                h::visit::Visit::stmt(&mut relevant, statement);
                if relevant.found {
                    statement.kind = h::StmtKind::Throw(h::Expr {
                        id: h::ExprId(*self.next_expr),
                        origin: statement.origin,
                        kind: h::ExprKind::Literal(h::Literal::Undefined),
                    });
                    *self.next_expr += 1;
                    return;
                }
            }
            h::visit_mut::walk_stmt(self, statement);
        }
    }
    h::visit_mut::program(
        &mut Prune {
            unreachable,
            bindings: never_bindings,
            functions: never_parameters,
            next_expr,
        },
        program,
    );

    // A callable with no remaining call origin and no open entry cannot
    // execute even if its never-typed parameter would have no supported use.
    // An exported method is entered through its wrapper's call, so it is in
    // `entered`; a constructor is entered by `new`, which no call site names.
    // The backend symbolically validates all definitions, including these.
    let open = typeudon_analysis::call_graph::open_functions(program);
    let index = h::flow::Index::build(program);
    let entered: HashSet<_> = program
        .functions
        .keys()
        .flat_map(|id| index.calls(*id))
        .chain(index.module_calls())
        .chain(index.initialiser_calls())
        .chain(index.ready_calls())
        .map(|site| site.callee)
        .collect();
    drop(index);
    for id in never_parameters {
        if open.contains(id) || entered.contains(id) {
            continue;
        }
        let Some(function) = program.functions.get_mut(id) else {
            continue;
        };
        if function.kind == h::CallableKind::Constructor {
            continue;
        }
        let origin = function
            .body
            .statements
            .first()
            .map_or(h::Origin::default(), |s| s.origin);
        let end = h::Stmt {
            id: h::StmtId(*next_stmt),
            origin,
            kind: h::StmtKind::Throw(h::Expr {
                id: h::ExprId(*next_expr),
                origin,
                kind: h::ExprKind::Literal(h::Literal::Undefined),
            }),
        };
        *next_stmt += 1;
        *next_expr += 1;
        function.body = h::Block {
            bindings: Vec::new(),
            statements: vec![end],
        };
    }
}
