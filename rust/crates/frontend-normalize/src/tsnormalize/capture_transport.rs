//! Capture plan updates for an authenticated read moved across execution homes.
//! The source checker remains the authority for the binding and its carrier.
//! A lexical name or a copied span alone cannot authorize a new capture.
mod entries;
use super::lexical_timeline::InitializedRead;
use super::ordinary_scalar_reads::SourceReads;
use super::*;
use crate::check::ClosureCapture;
pub(super) use entries::RetainedEntries;
use oxc_allocator::{Address, UnstableAddress};
use oxc_ast_visit::{Visit, walk};
use typeudon_frontend_registration::{
    site::{InstancePosition, InstanceSpan},
    statement_order::execution_scope,
};

/// Exact allocations issued by the existing all-entrance local-function lift plan.
/// The final normalization will still verify their bindings, and HIR will check
/// every actual invocation before a parameter can contribute a value.
#[derive(Default)]
pub(super) struct CaptureOrigins {
    pub(super) parameters: HashMap<Address, Option<ParameterOrigin>>,
    pub(super) arguments: HashMap<Address, Option<Address>>,
    pub(super) calls: HashMap<Address, Option<crate::hir::FunctionId>>,
    pub(super) functions: HashSet<crate::hir::FunctionId>,
}

#[derive(Clone, Copy)]
pub(super) struct ParameterOrigin {
    pub(super) declaration: Address,
    pub(super) function: crate::hir::FunctionId,
    pub(super) ordinal: usize,
}

impl CaptureOrigins {
    /// Checked source declarations whose exact allocation the ordinary lift
    /// can transport. An ordinary scalar witness already owns an address;
    /// a closed tag binding owns the authored declaration identity which
    /// must still be the actual uniquely retained binding.
    pub(super) fn source_binding(
        identifier: &BindingIdentifier<'_>,
        symbol: SymbolId,
        exact_binding: bool,
        checked: &CheckedSource,
        scoping: &Scoping,
        scalar_declarations: &HashSet<Address>,
        tagged_cells: &HashSet<InstancePosition>,
    ) -> bool {
        scalar_declarations.contains(&identifier.unstable_address())
            || exact_binding
                && scoping.symbol_span(symbol) == identifier.span
                && !scoping.symbol_is_mutated(symbol)
                && (checked
                    .function_tags
                    .tagged_bindings
                    .contains_key(&InstancePosition::from_oxc(identifier.span.start))
                    || tagged_cells.contains(&InstancePosition::from_oxc(identifier.span.start))
                    || checked
                        .function_tags
                        .record_return_sources
                        .contains(&InstancePosition::from_oxc(identifier.span.start)))
    }

    fn ordinary_scalar(capture: &ClosureCapture) -> bool {
        !capture.cell && !capture.deferred && capture.ty.ordinary_capture_payload()
    }

    pub(super) fn ordinary(capture: &ClosureCapture) -> bool {
        Self::ordinary_scalar(capture) && !capture.ty.nullable()
    }

    /// Authenticated binding transport also records the exact immutable
    /// present record capture for result-layout consumers. It does not imply
    /// an ordinary scalar capture entry or any HIR scalar narrowing.
    pub(super) fn retained_binding(capture: &ClosureCapture) -> bool {
        Self::ordinary(capture)
            || (capture.cell && !capture.deferred)
            || (!capture.cell
                && !capture.deferred
                && !capture.ty.nullable()
                && matches!(capture.ty.payload, Some(crate::hir::PayloadKind::Object(_)))
                && capture.printable.as_ref().is_some_and(|projection| {
                    use crate::check::type_projection::PrintableType;
                    let fields = match projection {
                        PrintableType::Record(fields) => Some(fields.as_slice()),
                        _ => projection
                            .registered_record_members()
                            .map(|(fields, _)| fields),
                    };
                    projection.compatible_with(capture.ty)
                        && fields.is_some_and(|fields| {
                            fields
                                .iter()
                                .any(|field| matches!(field.ty, PrintableType::TaggedFunction(_)))
                        })
                }))
    }

    /// A promoted source projection can nominate an ordinary direct call
    /// for presence analysis without changing its nullable storage or adding
    /// a constant witness. The actual HIR arguments must still prove presence.
    pub(super) fn guarded_presence(capture: &ClosureCapture) -> bool {
        Self::ordinary_scalar(capture)
            && capture.ty.null
            && !capture.ty.undefined
            && capture.printable.as_ref().is_some_and(|projection| {
                projection.present_ordinary_scalar_projection(capture.ty.present())
            })
    }

    pub(super) fn record_argument(&mut self, address: Address, declaration: Address) {
        self.arguments
            .entry(address)
            .and_modify(|old| *old = None)
            .or_insert(Some(declaration));
    }

    pub(super) fn record_parameter(&mut self, address: Address, origin: ParameterOrigin) {
        self.record_function(origin.function);
        self.parameters
            .entry(address)
            .and_modify(|old| *old = None)
            .or_insert(Some(origin));
    }

    pub(super) fn record_function(&mut self, function: crate::hir::FunctionId) {
        self.functions.insert(function);
    }

    pub(super) fn record_call(&mut self, address: Address, function: crate::hir::FunctionId) {
        self.calls
            .entry(address)
            .and_modify(|old| *old = None)
            .or_insert(Some(function));
    }
}

#[derive(Clone, Copy, Eq, PartialEq, Hash)]
struct Home(InstanceSpan);

#[derive(Default)]
pub(super) struct CaptureHomes {
    homes: HashMap<ScopeId, Option<Home>>,
    repeated: HashSet<Home>,
    seen: HashSet<Home>,
}

/// An independently authenticated update for one actual checked function home.
pub(super) struct CaptureUpdate(Home, ClosureCapture);

impl CaptureHomes {
    pub(super) fn of(program: &Program<'_>) -> Self {
        let mut homes = Self::default();
        homes.visit_program(program);
        homes
    }

    fn record(&mut self, scope: Option<ScopeId>, span: Span) {
        let Some(scope) = scope else {
            return;
        };
        if span.start == span.end {
            return;
        }
        let Some(span) = InstanceSpan::from_oxc(span) else {
            return;
        };
        let home = Home(span);
        if !self.seen.insert(home) {
            self.repeated.insert(home);
        }
        self.homes
            .entry(scope)
            .and_modify(|old| *old = None)
            .or_insert(Some(home));
    }

    fn captures<'a>(&self, home: Home, checked: &'a CheckedSource) -> Option<&'a [ClosureCapture]> {
        if !self.seen.contains(&home) || self.repeated.contains(&home) {
            return None;
        }
        match (
            checked.function_tags.local_functions.get(&home.0),
            checked.function_tags.closure_functions.get(&home.0),
            checked
                .function_tags
                .functions
                .contains_key(&home.0.oxc_source_span()),
        ) {
            (Some(function), None, false) => Some(&function.captures),
            (None, Some(function), false) if function.resolver.is_none() => {
                Some(&function.captures)
            }
            // A checked tag has no runtime captures. Its immutable source literal can
            // only be transported below if the exact ordinary read and literal-elision
            // receipt independently identify the original binding.
            (None, None, true) => Some(&[]),
            _ => None,
        }
    }

    /// Exact retained held-value execution containing the read and an enclosing
    /// checked local-lift home that would leave the declaration behind. This is
    /// only a lexical transport boundary, not authorization to lift any function.
    pub(super) fn held_literal_home(
        &self,
        proof: &InitializedRead,
        declaration: InstancePosition,
        checked: &CheckedSource,
        scoping: &Scoping,
    ) -> Option<ScopeId> {
        let read = execution_scope(scoping, proof.read_scope());
        let owner = execution_scope(scoping, proof.declaration_scope());
        let home = self.unique_home(read)?;
        let tags = &checked.function_tags;
        let captures = self.captures(home, checked)?;
        if tags.local_functions.contains_key(&home.0)
            || !(tags.functions.contains_key(&home.0.oxc_source_span())
                || tags.closure_functions.contains_key(&home.0))
            || captures
                .iter()
                .any(|capture| capture.declaration == declaration)
        {
            return None;
        }
        let mut crossed = false;
        for scope in scoping.scope_ancestors(read).skip(1) {
            if scope == owner {
                return crossed.then_some(read);
            }
            if execution_scope(scoping, scope) != scope {
                continue;
            }
            let home = self.unique_home(scope)?;
            if !tags.local_functions.contains_key(&home.0)
                || tags.functions.contains_key(&home.0.oxc_source_span())
                || tags.closure_functions.contains_key(&home.0)
            {
                return None;
            }
            crossed = true;
        }
        None
    }

    fn unique_home(&self, scope: ScopeId) -> Option<Home> {
        let home = self.homes.get(&scope).copied().flatten()?;
        (!self.repeated.contains(&home)).then_some(home)
    }

    /// A checked holder's original capture can be transported only to actually enclosed
    /// execution homes where its immutable declaration is already available. The caller
    /// supplies the exact held read/lexical identity and the original scalar occurrence proof.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn plan(
        &self,
        holder: &InitializedRead,
        original_home: InstanceSpan,
        captured: &[(Address, Address)],
        initialized: &HashMap<Address, InitializedRead>,
        source: &SourceReads<'_>,
        checked: &CheckedSource,
        scoping: &Scoping,
    ) -> Option<std::vec::Vec<CaptureUpdate>> {
        let original = self.captures(Home(original_home), checked)?;
        let holder_execution = execution_scope(scoping, holder.declaration_scope());
        let destination = execution_scope(scoping, holder.read_scope());
        let mut updates = std::vec::Vec::new();
        for &(read, declaration) in captured {
            let proof = initialized.get(&read)?;
            if proof.declaration != declaration
                || !scoping
                    .scope_ancestors(holder.declaration_scope())
                    .any(|scope| scope == proof.declaration_scope())
            {
                return None;
            }
            let (declared, read_site) = source.capture_sites(read)?;
            let position = InstancePosition {
                instance: declared.instance(),
                offset: declared.start(),
            };
            let occurrence = InstanceSpan::authored(read_site.start(), read_site.end())
                .in_instance(read_site.instance());
            let mut candidates = original.iter().filter(|capture| {
                capture.declaration == position && capture.reads.contains(&occurrence)
            });
            let capture = if let Some(capture) = candidates.next() {
                if candidates.next().is_some() || !CaptureOrigins::ordinary(capture) {
                    return None;
                }
                // Transport only this authenticated ordinary occurrence. An original
                // holder's other read facts or source annotation need independent proof
                // before they can describe a different caller's generated parameter.
                ClosureCapture {
                    body_guarded: false,
                    declaration: position,
                    cell: false,
                    deferred: false,
                    ty: capture.ty,
                    printable: None,
                    reads: vec![occurrence],
                }
            } else {
                // The checker intentionally omits a capture for a literal constant. Its
                // existing checked declaration/read proof still gives the ordinary carrier;
                // moving through a direct local lift needs an explicit capture of that value.
                use crate::hir::{ScalarKind, ValueType};
                use typeudon_hir::constant::Constant;
                let kind = match source.elided_literal(read, checked)? {
                    Constant::Number(_) => ScalarKind::Number,
                    Constant::Boolean(_) => ScalarKind::Boolean,
                    Constant::String(_) => ScalarKind::String,
                    _ => return None,
                };
                ClosureCapture {
                    body_guarded: false,
                    declaration: position,
                    cell: false,
                    deferred: false,
                    ty: ValueType::plain(kind),
                    printable: None,
                    reads: vec![occurrence],
                }
            };
            let mut passed_holder = false;
            let mut reached_owner = false;
            let owner = execution_scope(scoping, proof.declaration_scope());
            for scope in scoping.scope_ancestors(destination) {
                if scope == holder_execution {
                    passed_holder = true;
                }
                if scope == owner {
                    reached_owner = true;
                    break;
                }
                if execution_scope(scoping, scope) != scope {
                    continue;
                }
                let &Some(home) = self.homes.get(&scope)? else {
                    return None;
                };
                let existing = self.captures(home, checked)?;
                if let Some(value) = existing.iter().find(|value| value.declaration == position) {
                    if value.cell || value.deferred || value.ty != capture.ty {
                        return None;
                    }
                    updates.push(CaptureUpdate(home, capture.clone()));
                } else if passed_holder {
                    // An intervening source execution home already transported the holder's
                    // capture. We cannot invent a capture there retroactively.
                    return None;
                } else {
                    if !checked.function_tags.local_functions.contains_key(&home.0) {
                        return None;
                    }
                    updates.push(CaptureUpdate(home, capture.clone()));
                }
            }
            if !passed_holder || !reached_owner {
                return None;
            }
        }
        Some(updates)
    }
}

impl<'a> Visit<'a> for CaptureHomes {
    fn visit_arrow_function_expression(&mut self, arrow: &ArrowFunctionExpression<'a>) {
        self.record(arrow.scope_id.get(), arrow.span);
        walk::walk_arrow_function_expression(self, arrow);
    }
    fn visit_function(&mut self, function: &Function<'a>, flags: ScopeFlags) {
        self.record(function.scope_id.get(), function.span);
        walk::walk_function(self, function, flags);
    }
}

#[derive(Default)]
pub(super) struct CaptureUpdates {
    ordered: std::vec::Vec<CaptureUpdate>,
    positions: HashMap<(Home, InstancePosition), usize>,
}

fn same_carrier(left: &ClosureCapture, right: &ClosureCapture) -> bool {
    left.ty == right.ty && left.cell == right.cell && left.deferred == right.deferred
}

fn extend_reads(target: &mut ClosureCapture, other: ClosureCapture) {
    for read in other.reads {
        if !target.reads.contains(&read) {
            target.reads.push(read);
        }
    }
}

impl CaptureUpdates {
    /// Validate the whole proposed addition before committing any part of it.
    pub(super) fn extend(&mut self, proposed: std::vec::Vec<CaptureUpdate>) -> bool {
        let mut group = Self::default();
        for CaptureUpdate(home, capture) in proposed {
            let key = (home, capture.declaration);
            if let Some(&index) = self.positions.get(&key)
                && !same_carrier(&self.ordered[index].1, &capture)
            {
                return false;
            }
            if let Some(&index) = group.positions.get(&key) {
                if !same_carrier(&group.ordered[index].1, &capture) {
                    return false;
                }
                extend_reads(&mut group.ordered[index].1, capture);
            } else {
                group.positions.insert(key, group.ordered.len());
                group.ordered.push(CaptureUpdate(home, capture));
            }
        }
        for CaptureUpdate(home, capture) in group.ordered {
            let key = (home, capture.declaration);
            if let Some(&index) = self.positions.get(&key) {
                extend_reads(&mut self.ordered[index].1, capture);
            } else {
                self.positions.insert(key, self.ordered.len());
                self.ordered.push(CaptureUpdate(home, capture));
            }
        }
        true
    }

    pub(super) fn apply(self, checked: &mut CheckedSource) -> anyhow::Result<()> {
        for CaptureUpdate(home, capture) in self.ordered {
            let target = if let Some(function) =
                checked.function_tags.local_functions.get_mut(&home.0)
            {
                &mut function.captures
            } else if let Some(function) = checked.function_tags.closure_functions.get_mut(&home.0)
            {
                &mut function.captures
            } else {
                typeudon_hir::bail_unsupported!(
                    "a moved read lost its checked caller capture home"
                );
            };
            if let Some(value) = target
                .iter_mut()
                .find(|value| value.declaration == capture.declaration)
            {
                if !same_carrier(value, &capture) {
                    typeudon_hir::bail_unsupported!(
                        "a moved read disagrees with its checked caller capture carrier"
                    );
                }
                extend_reads(value, capture);
            } else {
                target.push(capture);
            }
        }
        Ok(())
    }
}
