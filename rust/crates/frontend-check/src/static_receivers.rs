//! The `this` of a static member that is the class: where it stands, and which class it is.
//!
//! ECMAScript runs a static method, getter or setter with the object it was reached through as
//! `this`, and a static field initializer or static block with the class. The stages that decide
//! what a class's name may be used for and the checker's registration of static members must
//! treat such a `this` as the class that holds it, before the HIR pass `static_receivers` copies a
//! body for another receiver class.
use crate::check::{CheckedSource, SourceOffset};
use crate::hir::ShapeId;
use oxc_allocator::{Address, UnstableAddress};
use oxc_ast::{AstKind, ast::*};
use oxc_ast_visit::{Visit, walk};
use oxc_semantic::{ReferenceId, ScopeFlags, Scoping, SymbolId};
use oxc_span::{GetSpan, Span};
use std::collections::{BTreeMap, HashMap, HashSet};

/// Each `this` that is a class, by where it starts. A class without a name has none: no text can
/// stand for it, which `static_this` refuses.
pub fn find(program: &Program<'_>) -> HashMap<u32, SymbolId> {
    let mut found = Receivers {
        owner: Owner::Other,
        definition_owner: Owner::Other,
        reads: Reads::Find(HashMap::new()),
    };
    found.visit_program(program);
    let Reads::Find(found) = found.reads else {
        unreachable!("the receiver census records named classes");
    };
    found
}

/// The lexical static class binding survives when a static member still owns the
/// read, even for a class with no name. A named receiver is needed only by the
/// source census's class-identity answer.
#[derive(Clone, Copy)]
enum Owner {
    Other,
    Static(Option<SymbolId>, Option<ShapeId>),
    Lift(u32),
}

enum Reads<'s> {
    Find(HashMap<u32, SymbolId>),
    Lift(LiftScan<'s>),
    Record {
        checked: &'s crate::hir::HashMap<SourceOffset, ShapeId>,
        sites: HashSet<SourceOffset>,
        private: &'s PrivateLexical,
        private_sites: HashMap<Span, Option<PrivateOwner>>,
    },
    Verify {
        checked: &'s CheckedSource,
        private_sites: HashMap<Span, Option<PrivateOwner>>,
        lost: Option<Span>,
    },
}

struct Receivers<'s> {
    /// Set while the code of a static member is read, where `this` is the class.
    owner: Owner,
    /// Decorators belong to the class definition, including those of parameters.
    definition_owner: Owner,
    reads: Reads<'s>,
}

impl Receivers<'_> {
    fn record_private(&mut self, span: Span, name: &str, renamed: bool) {
        let (private, sites) = match &mut self.reads {
            Reads::Record {
                private,
                private_sites,
                ..
            } => (*private, private_sites),
            Reads::Verify {
                checked,
                private_sites,
                ..
            } => (&checked.private_lexical, private_sites),
            _ => return,
        };
        let original = if renamed {
            private.original(span, name, PrivateNameRole::Access)
        } else {
            Some(name)
        };
        if let Some(owner) = private.reference_owner(span, original) {
            merge_private(sites, span, owner);
        }
    }

    fn member(&mut self, owner: Owner, read: impl FnOnce(&mut Self)) {
        let outer = std::mem::replace(&mut self.owner, owner);
        read(self);
        self.owner = outer;
    }
}

impl<'a> Visit<'a> for Receivers<'_> {
    fn visit_this_expression(&mut self, this: &ThisExpression) {
        match &mut self.reads {
            Reads::Find(found) => {
                if let Owner::Static(Some(class), _) = self.owner {
                    found.insert(this.span.start, class);
                }
            }
            Reads::Lift(scan) => {
                let at = SourceOffset(this.span.start);
                if let Some(&class) = scan.checked.get(&at) {
                    match self.owner {
                        Owner::Lift(function)
                            if scan
                                .direct
                                .reads
                                .get(&function)
                                .is_some_and(|sites| sites.contains(&at)) =>
                        {
                            scan.reads
                                .push((function, this.unstable_address(), class, this.span))
                        }
                        Owner::Lift(_) => {
                            scan.lost.get_or_insert(this.span);
                        }
                        Owner::Other
                            if scan.active.is_some() || scan.direct.witnessed.contains(&at) =>
                        {
                            scan.lost.get_or_insert(this.span);
                        }
                        _ => {}
                    }
                }
            }
            Reads::Record { checked, sites, .. } => {
                let at = SourceOffset(this.span.start);
                if checked.contains_key(&at) {
                    sites.insert(at);
                }
            }
            Reads::Verify { checked, lost, .. } => {
                let at = SourceOffset(this.span.start);
                if matches!(self.owner, Owner::Other)
                    && checked.references.static_this_receivers.contains_key(&at)
                    && !checked.references.static_initializer_this.contains(&at)
                {
                    lost.get_or_insert(this.span);
                }
            }
        }
    }
    // A function that is not an arrow has a `this` of its own.
    fn visit_function(&mut self, function: &Function<'a>, flags: ScopeFlags) {
        let mut owner = Owner::Other;
        let mut each = None;
        if let Reads::Lift(scan) = &mut self.reads
            && let Some(id) = &function.id
            && scan.direct.functions.contains(&id.span.start)
        {
            owner = Owner::Lift(id.span.start);
            each = Some(scan.active.replace(id.span.start));
            scan.declarations.entry(id.span.start).or_default().push((
                function.unstable_address(),
                id.symbol_id.get(),
                id.span,
            ));
        }
        self.member(owner, |this| walk::walk_function(this, function, flags));
        if let Reads::Lift(scan) = &mut self.reads
            && let Some(previous) = each
        {
            scan.active = previous;
        }
    }
    fn visit_private_identifier(&mut self, id: &PrivateIdentifier<'a>) {
        if let Reads::Lift(scan) = &mut self.reads
            && scan.direct.expects_private(id.span)
        {
            scan.private_occurrences
                .push((scan.active, id.unstable_address(), id.span));
        }
        self.record_private(id.span, id.name.as_str(), false);
    }

    fn visit_static_member_expression(&mut self, member: &StaticMemberExpression<'a>) {
        let name = &member.property;
        self.record_private(name.span, name.name.as_str(), true);
        walk::walk_static_member_expression(self, member);
    }

    fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
        if let Reads::Lift(scan) = &mut self.reads
            && let Expression::Identifier(id) = &call.callee
            && let Some(&function) = scan.direct.calls.get(&id.span.start)
        {
            scan.sites.push(LiftCall {
                owner: self.owner,
                function,
                address: call.unstable_address(),
                reference: id.reference_id.get(),
                span: call.span,
            });
        }
        walk::walk_call_expression(self, call);
    }
    fn visit_decorator(&mut self, decorator: &Decorator<'a>) {
        self.member(self.definition_owner, |this| {
            walk::walk_decorator(this, decorator);
        });
    }
    fn visit_class(&mut self, class: &Class<'a>) {
        // The `extends` expression and the computed names of a class are read with the `this`
        // around the class; what else its members hold has their own.
        let around = self.owner;
        let outer_definition = std::mem::replace(&mut self.definition_owner, around);
        for decorator in &class.decorators {
            self.visit_decorator(decorator);
        }
        let symbol = class.id.as_ref().and_then(|id| id.symbol_id.get());
        let shape = class.id.as_ref().map(|id| ShapeId(id.span.start));
        if let Reads::Lift(scan) = &mut self.reads
            && let (Some(shape), Some(symbol)) = (shape, symbol)
        {
            scan.class_symbols.entry(shape).or_default().push(symbol);
        }
        if let Some(heritage) = &class.heritage {
            self.visit_expression(&heritage.expression);
        }
        for element in &class.body.body {
            let decorators = match element {
                ClassElement::MethodDefinition(method) => method.decorators.as_slice(),
                ClassElement::PropertyDefinition(field) => field.decorators.as_slice(),
                ClassElement::AccessorProperty(accessor) => accessor.decorators.as_slice(),
                ClassElement::StaticBlock(_) | ClassElement::TSIndexSignature(_) => &[],
            };
            for decorator in decorators {
                self.visit_decorator(decorator);
            }
            if element.computed()
                && let Some(key) = element.property_key()
            {
                self.visit_property_key(key);
            }
            self.owner = Owner::Other;
            match element {
                ClassElement::MethodDefinition(method) if method.r#static => {
                    // Not `visit_function`: this function's `this` is the class.
                    self.member(Owner::Static(symbol, shape), |this| {
                        walk::walk_function(this, &method.value, ScopeFlags::Function);
                    });
                }
                ClassElement::MethodDefinition(method) => {
                    self.visit_function(&method.value, ScopeFlags::Function);
                }
                ClassElement::PropertyDefinition(field) => {
                    if let Some(value) = &field.value {
                        if field.r#static {
                            self.member(Owner::Static(symbol, shape), |this| {
                                this.visit_expression(value)
                            });
                        } else {
                            self.visit_expression(value);
                        }
                    }
                }
                ClassElement::StaticBlock(block) => {
                    self.member(Owner::Static(symbol, shape), |this| {
                        this.visit_static_block(block)
                    });
                }
                ClassElement::AccessorProperty(accessor) => {
                    if let Some(value) = &accessor.value {
                        if accessor.r#static {
                            self.member(Owner::Static(symbol, shape), |this| {
                                this.visit_expression(value)
                            });
                        } else {
                            self.visit_expression(value);
                        }
                    }
                }
                ClassElement::TSIndexSignature(_) => {}
            }
            self.owner = around;
        }
        self.owner = around;
        self.definition_owner = outer_definition;
    }
}

/// A held closure's actual moved body is evaluated with the closure object, or
/// by a free helper. Neither is the dynamic class receiver of its authored
/// enclosing static member. Retained nested static binders are still checked
/// by the same lexical receiver census used for tag materialization.
pub fn verify_closure_receiver(
    parameters: &FormalParameters<'_>,
    body: &FunctionBody<'_>,
    checked: &CheckedSource,
) -> anyhow::Result<()> {
    if checked.references.static_this_receivers.is_empty() {
        return Ok(());
    }
    let mut verifier = Receivers {
        owner: Owner::Other,
        definition_owner: Owner::Other,
        reads: Reads::Verify {
            checked,
            lost: None,
            private_sites: HashMap::new(),
        },
    };
    verifier.visit_formal_parameters(parameters);
    verifier.visit_function_body(body);
    let Reads::Verify { lost, .. } = verifier.reads else {
        unreachable!()
    };
    if let Some(span) = lost {
        return Err(crate::check::unsupported(
            "a function held as a value reads a lexical static class receiver that its closure does not carry".to_owned(),
            span,
        ));
    }
    Ok(())
}

/// The actual direct-lift declarations and rewritten callee offsets, issued by
/// the existing local-function plan. No generated spelling is an identity.
#[derive(Default)]
pub struct DirectLifts {
    pub functions: crate::hir::HashSet<u32>,
    pub calls: crate::hir::HashMap<u32, u32>,
    reads: HashMap<u32, HashSet<SourceOffset>>,
    witnessed: HashSet<SourceOffset>,
    private: HashMap<Span, Option<PrivateOwner>>,
    tag_private: HashSet<Span>,
    private_by_lift: HashMap<u32, HashSet<Span>>,
}

impl DirectLifts {
    /// Compares the authored static receiver facts with the actual bodies moved to
    /// module functions by numeric-tag materialization. A checked lexical receiver
    /// still appearing as bare `this` without a static class binder was not captured.
    /// Check every surviving occurrence: a valid copy cannot justify a second copy
    /// of the same source site that lost its binding. The fixed class of a static
    /// initializer and the other materialization routes have their own authority.
    pub fn verify_tag_materializations(
        &mut self,
        program: &Program<'_>,
        checked: &CheckedSource,
        materialized: impl Fn(SourceOffset) -> bool,
    ) -> anyhow::Result<()> {
        if checked.references.static_this_receivers.is_empty()
            && checked.private_lexical.references.is_empty()
        {
            return Ok(());
        }
        let mut verifier = Receivers {
            owner: Owner::Other,
            definition_owner: Owner::Other,
            reads: Reads::Verify {
                checked,
                lost: None,
                private_sites: HashMap::new(),
            },
        };
        for statement in &program.body {
            if let Statement::FunctionDeclaration(function) = statement
                && function
                    .id
                    .as_ref()
                    .is_some_and(|id| materialized(SourceOffset(id.span.start)))
            {
                verifier.visit_function(function, ScopeFlags::Function);
            }
        }
        let Reads::Verify {
            lost,
            private_sites,
            ..
        } = verifier.reads
        else {
            unreachable!()
        };
        if let Some(span) = lost {
            return Err(crate::check::unsupported(
                "a function held as a value reads a lexical static class receiver that its numeric tag does not carry".to_owned(),
                span,
            ));
        }
        // A tag can require lexical verification but cannot issue a direct call
        // or authorize moving the function into a class.
        for (span, owner) in private_sites {
            self.tag_private.insert(span);
            merge_private(&mut self.private, span, owner);
        }
        Ok(())
    }

    /// Issue the receiver occurrence receipt from the actual moved declaration,
    /// before any further transformation can duplicate or relocate its body.
    pub fn record_moved(
        &mut self,
        function: &Function<'_>,
        start: u32,
        checked: &crate::hir::HashMap<SourceOffset, ShapeId>,
        private: &PrivateLexical,
    ) {
        self.functions.insert(start);
        if checked.is_empty() && private.references.is_empty() {
            return;
        }
        let mut census = Receivers {
            owner: Owner::Other,
            definition_owner: Owner::Other,
            reads: Reads::Record {
                checked,
                sites: HashSet::new(),
                private,
                private_sites: HashMap::new(),
            },
        };
        census.visit_function(function, ScopeFlags::Function);
        let Reads::Record {
            sites,
            private_sites,
            ..
        } = census.reads
        else {
            unreachable!()
        };
        self.witnessed.extend(sites.iter().copied());
        if !sites.is_empty() {
            self.reads.entry(start).or_default().extend(sites);
        }
        for (span, owner) in private_sites {
            self.private_by_lift.entry(start).or_default().insert(span);
            merge_private(&mut self.private, span, owner);
        }
    }

    pub fn has_private(&self) -> bool {
        !self.private.is_empty()
    }

    pub fn expects_private(&self, span: Span) -> bool {
        self.private.contains_key(&span)
    }

    pub fn lost_private(span: Span) -> anyhow::Error {
        crate::check::unsupported(
            "a directly lifted function lost the lexical declaration of an ECMAScript-private name"
                .to_owned(),
            span,
        )
    }

    /// The receiver object does not carry an ECMAScript class's private names.
    /// Keep the actual lexical declaration of every moved private reference,
    /// including a reference in a nested class. If that declaration was lost,
    /// printing the helper would otherwise make even module evaluation fail.
    pub fn verify_private(&self, semantic: &oxc_semantic::Semantic<'_>) -> anyhow::Result<()> {
        if self.private.is_empty() {
            return Ok(());
        }
        let actual = private_owners(semantic);
        for node in semantic.nodes().iter() {
            if let AstKind::PrivateIdentifier(id) = node.kind()
                && let Some(expected) = self.private.get(&id.span)
                && (expected.is_none()
                    || actual.references.get(&id.unstable_address()) != expected.as_ref())
            {
                return Err(Self::lost_private(id.span));
            }
        }
        Ok(())
    }
}

#[derive(Clone, PartialEq, Eq)]
struct PrivateOwner {
    class: Span,
    members: Vec<Span>,
}

#[derive(Default)]
pub struct PrivateOwners {
    references: HashMap<Address, PrivateOwner>,
    sites: HashSet<Span>,
    declared_homes: HashMap<Address, PrivateOwner>,
}

fn merge_private<T: PartialEq>(sites: &mut HashMap<Span, Option<T>>, span: Span, owner: Option<T>) {
    sites
        .entry(span)
        .and_modify(|previous| {
            if *previous != owner {
                *previous = None;
            }
        })
        .or_insert(owner);
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PrivateNameRole {
    Access,
    Key,
}

#[derive(Clone, PartialEq, Eq)]
struct PrivateReference {
    name: String,
    owner: Option<PrivateOwner>,
}

#[derive(Clone, PartialEq, Eq)]
struct RenamedPrivate {
    original: String,
    renamed: String,
    role: PrivateNameRole,
}

/// The private lexical facts issued at the one native-name conversion. These
/// authored sites survive the symbolic AST and its printable clone; no arena
/// address is reused after the issuing semantic tree is gone.
#[derive(Clone, Default)]
pub struct PrivateLexical {
    references: HashMap<Span, Option<PrivateReference>>,
    renamed: HashMap<Span, Option<RenamedPrivate>>,
}

impl PrivateLexical {
    pub fn capture(semantic: &oxc_semantic::Semantic<'_>) -> Self {
        let owners = private_owners(semantic);
        let mut lexical = Self::default();
        for node in semantic.nodes().iter() {
            if let AstKind::PrivateIdentifier(id) = node.kind()
                && owners.sites.contains(&id.span)
            {
                let reference = PrivateReference {
                    name: id.name.to_string(),
                    owner: owners.references.get(&id.unstable_address()).cloned(),
                };
                merge_private(&mut lexical.references, id.span, Some(reference));
            }
        }
        lexical
    }

    /// Only the actual native-name conversion issues this inverse receipt.
    pub fn record_renamed(
        &mut self,
        name: &PrivateIdentifier<'_>,
        renamed: &str,
        role: PrivateNameRole,
    ) {
        merge_private(
            &mut self.renamed,
            name.span,
            Some(RenamedPrivate {
                original: name.name.to_string(),
                renamed: renamed.to_owned(),
                role,
            }),
        );
    }

    pub fn original(&self, span: Span, actual: &str, role: PrivateNameRole) -> Option<&str> {
        let name = self.renamed.get(&span)?.as_ref()?;
        (name.role == role && name.renamed == actual).then_some(name.original.as_str())
    }

    fn reference_owner(&self, span: Span, original: Option<&str>) -> Option<Option<PrivateOwner>> {
        self.references.get(&span).map(|reference| {
            reference
                .as_ref()
                .filter(|reference| Some(reference.name.as_str()) == original)
                .and_then(|reference| reference.owner.clone())
        })
    }
}

/// Oxc's class table supplies the lexical class and the actual private
/// reference allocation. Its nearest enclosing private declaration, not the
/// object receiver or a same-spelled member outside that lexical home, owns
/// the reference. Keep the actual declaration key spans across printing.
pub fn private_owners(semantic: &oxc_semantic::Semantic<'_>) -> PrivateOwners {
    private_owners_with_homes(semantic, None)
}

fn private_owners_with_homes(
    semantic: &oxc_semantic::Semantic<'_>,
    expected: Option<&HashMap<Span, Option<PrivateOwner>>>,
) -> PrivateOwners {
    let mut result = PrivateOwners::default();
    let classes = semantic.classes();
    // The class table has no entry for a reference already outside a class.
    // The semantic AST's exact reference role is the same one used by Oxc's
    // class-table builder. Such a site must remain unresolved, not disappear.
    let mut identifiers = Vec::new();
    for node in semantic.nodes().iter() {
        if let AstKind::PrivateIdentifier(id) = node.kind() {
            let parent = semantic.nodes().parent_kind(node.id());
            if parent.is_member_expression_kind()
                || matches!(parent, AstKind::PrivateInExpression(_))
            {
                result.sites.insert(id.span);
                identifiers.push(id);
            }
        }
    }
    // Unique actual class declaration identities. A copied class allocation
    // with the same offsets does not authenticate a second class.
    let mut class_ids = HashMap::new();
    for (class, declaration) in classes.iter_enumerated() {
        let span = semantic.nodes().get_node(*declaration).span();
        merge_private(&mut class_ids, span, Some(class));
    }
    // The same class-table owner receipt answers a bound reference and a
    // requested original home whose declaration still exists.
    let identify = |owner, name| {
        let class = semantic.nodes().get_node(classes.get_node_id(owner)).span();
        if class.is_empty() || class_ids.get(&class) != Some(&Some(owner)) {
            return None;
        }
        let mut members: Vec<_> = classes
            .get_element_ids(owner, name, true)
            .into_iter()
            .map(|member| classes.elements[owner][member].span)
            .collect();
        members.sort_by_key(|span| (span.start, span.end));
        let matching = classes.elements[owner]
            .iter()
            .filter(|member| member.is_private && member.name == name)
            .count();
        if members.is_empty()
            || members.len() != matching
            || members.iter().any(|span| span.is_empty())
            || members.windows(2).any(|pair| pair[0] == pair[1])
        {
            return None;
        }
        Some(PrivateOwner { class, members })
    };
    for (class, _) in classes.iter_enumerated() {
        for reference in classes.iter_private_identifiers(class) {
            let Some(owner) = classes
                .ancestors(class)
                .find(|class| classes.has_private_definition(*class, reference.name))
            else {
                continue;
            };
            let AstKind::PrivateIdentifier(id) = semantic.nodes().kind(reference.id) else {
                continue;
            };
            if let Some(owner) = identify(owner, reference.name) {
                result.references.insert(id.unstable_address(), owner);
            }
        }
    }
    if let Some(expected) = expected {
        for id in identifiers {
            let Some(Some(wanted)) = expected.get(&id.span) else {
                continue;
            };
            let Some(Some(home)) = class_ids.get(&wanted.class) else {
                continue;
            };
            if let Some(actual) = identify(*home, id.name)
                && actual == *wanted
            {
                result.declared_homes.insert(id.unstable_address(), actual);
            }
        }
    }
    result
}

/// The receiver argument a printable call needs at its actual allocation.
#[derive(Clone, Copy)]
pub enum LiftArgument {
    This,
    Parameter,
}

/// Ephemeral evidence in the same printable arena. A copy must be checked
/// again; a duplicate source offset is not proof of another occurrence.
#[derive(Default)]
pub struct LiftReceiverPlan {
    pub declarations: HashMap<Address, Option<u32>>,
    /// Root lexical class bindings in stable checked-shape order, so the
    /// printable module can issue type-only names without parameter shadowing.
    pub class_names: BTreeMap<u32, String>,
    pub reads: HashSet<Address>,
    pub calls: HashMap<Address, LiftArgument>,
}

struct LiftCall {
    owner: Owner,
    function: u32,
    address: Address,
    reference: Option<ReferenceId>,
    span: Span,
}

struct LiftScan<'s> {
    direct: &'s DirectLifts,
    checked: &'s crate::hir::HashMap<SourceOffset, ShapeId>,
    declarations: HashMap<u32, Vec<(Address, Option<SymbolId>, Span)>>,
    class_symbols: HashMap<ShapeId, Vec<SymbolId>>,
    /// A checked lexical receiver inside an ordinary function nested in an
    /// actual lift has no authenticated receiver in that inner function.
    active: Option<u32>,
    lost: Option<Span>,
    reads: Vec<(u32, Address, ShapeId, Span)>,
    sites: Vec<LiftCall>,
    private_occurrences: Vec<(Option<u32>, Address, Span)>,
}

fn scan_lifts<'s>(
    program: &Program<'_>,
    direct: &'s DirectLifts,
    checked: &'s crate::hir::HashMap<SourceOffset, ShapeId>,
) -> LiftScan<'s> {
    let mut collector = Receivers {
        owner: Owner::Other,
        definition_owner: Owner::Other,
        reads: Reads::Lift(LiftScan {
            direct,
            checked,
            declarations: HashMap::new(),
            class_symbols: HashMap::new(),
            active: None,
            lost: None,
            reads: Vec::new(),
            sites: Vec::new(),
            private_occurrences: Vec::new(),
        }),
    };
    collector.visit_program(program);
    let Reads::Lift(scan) = collector.reads else {
        unreachable!()
    };
    scan
}

impl LiftScan<'_> {
    fn callers(&self) -> HashMap<u32, Vec<&LiftCall>> {
        let mut callers: HashMap<u32, Vec<_>> = HashMap::new();
        for site in &self.sites {
            callers.entry(site.function).or_default().push(site);
        }
        callers
    }

    /// The actual direct-lift declaration, and every resolved reference must
    /// be the issued direct call at its actual allocation.
    fn exact_calls(
        &self,
        scoping: &Scoping,
        function: u32,
        callers: &[&LiftCall],
        refuse: &impl Fn(Span) -> anyhow::Error,
    ) -> anyhow::Result<Address> {
        let Some(declarations) = self.declarations.get(&function) else {
            return Err(refuse(Span::new(function, function)));
        };
        let [(address, Some(symbol), span)] = declarations.as_slice() else {
            return Err(refuse(Span::new(function, function)));
        };
        if scoping.symbol_scope_id(*symbol) != scoping.root_scope_id()
            || scoping.symbol_is_mutated(*symbol)
            || scoping.symbol_declarations(*symbol).count() != 1
        {
            return Err(refuse(*span));
        }
        let mut observed = HashSet::new();
        for site in callers {
            let Some(reference) = site.reference else {
                return Err(refuse(site.span));
            };
            if scoping.get_reference(reference).symbol_id() != Some(*symbol)
                || !observed.insert(reference)
            {
                return Err(refuse(site.span));
            }
        }
        let references = scoping.get_resolved_reference_ids(*symbol);
        if references.len() != observed.len() || references.iter().any(|id| !observed.contains(id))
        {
            return Err(refuse(*span));
        }
        Ok(*address)
    }
}

/// The HIR carries the lexical class symbolically; executable ECMAScript must
/// instead pass the actual class reached by the caller. Inventory the existing
/// direct-lift plan in the printable tree, and prove all its surviving calls
/// can supply that same lexical receiver. A function tag is not such a call.
pub fn plan_lift_receivers(
    program: &Program<'_>,
    scoping: &Scoping,
    direct: &DirectLifts,
    checked: &crate::hir::HashMap<SourceOffset, ShapeId>,
) -> anyhow::Result<LiftReceiverPlan> {
    let scan = scan_lifts(program, direct, checked);
    let mut plan = LiftReceiverPlan::default();
    let refuse = |span| {
        crate::check::unsupported(
        "a directly lifted function lacks a complete lexical static class receiver at its calls".to_owned(),
        span,
    )
    };
    if let Some(span) = scan.lost {
        return Err(refuse(span));
    }
    // A surviving call of a receiver-bearing declaration must still have
    // that exact declaration even if its last receiver read was simplified.
    for site in &scan.sites {
        if direct.reads.contains_key(&site.function)
            && scan
                .declarations
                .get(&site.function)
                .is_none_or(|declared| declared.len() != 1)
        {
            return Err(refuse(site.span));
        }
    }
    if scan.reads.is_empty() {
        return Ok(plan);
    }
    let mut classes = HashMap::new();
    let mut pending = Vec::new();
    let require =
        |function, class, span, classes: &mut HashMap<u32, ShapeId>, pending: &mut Vec<u32>| {
            if let Some(&known) = classes.get(&function) {
                if known != class {
                    return Err(refuse(span));
                }
            } else {
                classes.insert(function, class);
                pending.push(function);
            }
            Ok(())
        };
    for &(function, address, class, span) in &scan.reads {
        require(function, class, span, &mut classes, &mut pending)?;
        plan.reads.insert(address);
    }
    let callers = scan.callers();
    while let Some(function) = pending.pop() {
        let class = classes[&function];
        let sites = callers
            .get(&function)
            .map(Vec::as_slice)
            .unwrap_or_default();
        let address = scan.exact_calls(scoping, function, sites, &refuse)?;
        let Some([symbol]) = scan.class_symbols.get(&class).map(Vec::as_slice) else {
            return Err(refuse(Span::new(function, function)));
        };
        let name = scoping.symbol_name(*symbol);
        let root_type = if scoping.symbol_scope_id(*symbol) == scoping.root_scope_id() {
            if scoping.get_binding(scoping.root_scope_id(), name.into()) != Some(*symbol)
                || scoping.symbol_declarations(*symbol).count() != 1
            {
                return Err(refuse(Span::new(function, function)));
            }
            plan.class_names.insert(class.0, name.to_owned());
            Some(class.0)
        } else {
            // A non-root class is not a printable module type home. Keep the
            // runtime-call evidence separate: the canonical class checker
            // still owns refusal of unsupported local class declarations.
            None
        };
        plan.declarations.insert(address, root_type);
        for site in sites {
            let argument = match site.owner {
                Owner::Static(Some(actual), Some(owner)) if owner == class && actual == *symbol => {
                    LiftArgument::This
                }
                Owner::Lift(caller) => {
                    require(caller, class, site.span, &mut classes, &mut pending)?;
                    LiftArgument::Parameter
                }
                _ => return Err(refuse(site.span)),
            };
            if plan.calls.insert(site.address, argument).is_some() {
                return Err(refuse(site.span));
            }
        }
    }
    Ok(plan)
}

/// A move between two actual module declarations in the same printable tree.
/// The validation clone and the edited tree have identical statement order;
/// the consumer checks both syntax identities again before moving either.
pub struct PrivateHomeMove {
    pub function_index: usize,
    pub function_start: u32,
    pub class_index: usize,
    pub class_span: Span,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct ModuleHome {
    index: usize,
    class: Span,
    shape: ShapeId,
}

/// The named declaration is evaluated once by the checked module, not on a
/// later function invocation. Computed keys were evaluated by the shared
/// class-evaluation normalization; a remaining decorator or computed key
/// would make the timing of the first static block insufficient evidence.
fn module_home(program: &Program<'_>, scoping: &Scoping, span: Span) -> Option<ModuleHome> {
    let mut declarations = program
        .body
        .iter()
        .enumerate()
        .filter_map(|(index, statement)| {
            let class = crate::top_level::declared_class(statement)?;
            (class.span == span).then_some((index, class))
        });
    let (index, class) = declarations.next()?;
    if declarations.next().is_some() || !class.decorators.is_empty() {
        return None;
    }
    for element in &class.body.body {
        if element.computed() {
            return None;
        }
        let exposed = match element {
            ClassElement::MethodDefinition(method) => {
                !method.decorators.is_empty()
                    || method
                        .value
                        .params
                        .items
                        .iter()
                        .any(|p| !p.decorators.is_empty())
            }
            ClassElement::PropertyDefinition(field) => !field.decorators.is_empty(),
            ClassElement::AccessorProperty(field) => !field.decorators.is_empty(),
            ClassElement::StaticBlock(_) | ClassElement::TSIndexSignature(_) => false,
        };
        if exposed {
            return None;
        }
    }
    let id = class.id.as_ref()?;
    let symbol = id.symbol_id.get()?;
    if scoping.symbol_scope_id(symbol) != scoping.root_scope_id()
        || scoping.symbol_is_mutated(symbol)
        || scoping.symbol_declarations(symbol).count() != 1
    {
        return None;
    }
    Some(ModuleHome {
        index,
        class: span,
        shape: ShapeId(id.span.start),
    })
}

/// Only surviving lost occurrences in the exact issued lift can request a
/// home. A valid nested binder stays where it was. An ambiguous duplicate
/// site cannot authorize relocating another declaration.
fn lost_homes(
    program: &Program<'_>,
    scoping: &Scoping,
    direct: &DirectLifts,
    scan: &LiftScan<'_>,
    actual: &PrivateOwners,
) -> anyhow::Result<HashMap<u32, ModuleHome>> {
    let mut counts = HashMap::new();
    for &(_, _, span) in &scan.private_occurrences {
        *counts.entry(span).or_insert(0usize) += 1;
    }
    let mut homes = HashMap::new();
    for &(active, address, span) in &scan.private_occurrences {
        let Some(Some(expected)) = direct.private.get(&span) else {
            return Err(DirectLifts::lost_private(span));
        };
        if actual.references.get(&address) == Some(expected) {
            continue;
        }
        if direct.tag_private.contains(&span) {
            return Err(crate::check::unsupported(
                "a function held as a value lost the lexical declaration of an ECMAScript-private name".to_owned(),
                span,
            ));
        }
        let function = active.ok_or_else(|| DirectLifts::lost_private(span))?;
        if counts.get(&span) != Some(&1)
            || !direct
                .private_by_lift
                .get(&function)
                .is_some_and(|sites| sites.contains(&span))
            || actual.declared_homes.get(&address) != Some(expected)
        {
            return Err(DirectLifts::lost_private(span));
        }
        let home = module_home(program, scoping, expected.class)
            .ok_or_else(|| DirectLifts::lost_private(span))?;
        if homes
            .insert(function, home)
            .is_some_and(|other| other != home)
        {
            return Err(DirectLifts::lost_private(span));
        }
    }
    for (&function, home) in &homes {
        if direct.private_by_lift[&function].iter().any(|site| {
            !matches!(direct.private.get(site), Some(Some(owner)) if owner.class == home.class)
        }) {
            return Err(DirectLifts::lost_private(Span::new(function, function)));
        }
    }
    Ok(homes)
}

fn module_lift_index(program: &Program<'_>, address: Address) -> Option<usize> {
    let mut matches = program
        .body
        .iter()
        .enumerate()
        .filter_map(|(index, statement)| {
            let Statement::FunctionDeclaration(function) = statement else {
                return None;
            };
            (function.unstable_address() == address).then_some(index)
        });
    let at = matches.next()?;
    matches.next().is_none().then_some(at)
}

/// Source module evaluation checks heritage/computed names/decorators before
/// its inner class binding exists, and static initializers in declaration
/// order. A first static block in the unique module class creates the helper
/// without running its body. Every actual direct use must be in that class's
/// static context or a direct-lift path rooted there; no class value or
/// function escape can reach the generated binding before assignment.
fn home_call_graph(
    program: &Program<'_>,
    scoping: &Scoping,
    scan: &LiftScan<'_>,
    selected: &HashMap<u32, ModuleHome>,
) -> anyhow::Result<Vec<PrivateHomeMove>> {
    let mut required = selected.clone();
    let mut pending: Vec<_> = selected.keys().copied().collect();
    let mut rooted = HashSet::new();
    let mut edges: HashMap<u32, Vec<u32>> = HashMap::new();
    let mut moves = Vec::new();
    let callers = scan.callers();
    let refuse = DirectLifts::lost_private;
    while let Some(function) = pending.pop() {
        let home = required[&function];
        let sites = callers
            .get(&function)
            .map(Vec::as_slice)
            .unwrap_or_default();
        let address = scan.exact_calls(scoping, function, sites, &refuse)?;
        let index = module_lift_index(program, address)
            .ok_or_else(|| refuse(Span::new(function, function)))?;
        if let Some(home) = selected.get(&function) {
            if index >= home.index {
                return Err(refuse(Span::new(function, function)));
            }
            moves.push(PrivateHomeMove {
                function_index: index,
                function_start: function,
                class_index: home.index,
                class_span: home.class,
            });
        }
        for site in sites {
            match site.owner {
                Owner::Static(_, Some(shape)) if shape == home.shape => {
                    rooted.insert(function);
                }
                Owner::Lift(caller) => {
                    if let Some(old) = required.get(&caller) {
                        if *old != home {
                            return Err(refuse(site.span));
                        }
                    } else {
                        required.insert(caller, home);
                        pending.push(caller);
                    }
                    edges.entry(caller).or_default().push(function);
                }
                _ => return Err(refuse(site.span)),
            }
        }
    }
    // A cycle with no checked static anchor is not initialization evidence.
    let mut pending: Vec<_> = rooted.iter().copied().collect();
    while let Some(caller) = pending.pop() {
        for &callee in edges.get(&caller).into_iter().flatten() {
            if rooted.insert(callee) {
                pending.push(callee);
            }
        }
    }
    if let Some(&missing) = required.keys().find(|function| !rooted.contains(function)) {
        return Err(refuse(Span::new(missing, missing)));
    }
    moves.sort_by_key(|m| (m.class_index, m.function_index));
    Ok(moves)
}

/// Plan only a final printable tree, after exact native private-name inverse
/// projection on its validation copy. The existing direct-lift and class
/// tables, not a generated spelling, supply all declaration and call identity.
pub fn plan_private_homes(
    program: &Program<'_>,
    semantic: &oxc_semantic::Semantic<'_>,
    direct: &DirectLifts,
) -> anyhow::Result<Vec<PrivateHomeMove>> {
    if !direct.has_private() {
        return Ok(Vec::new());
    }
    let checked = crate::hir::HashMap::default();
    let scan = scan_lifts(program, direct, &checked);
    let actual = private_owners_with_homes(semantic, Some(&direct.private));
    let selected = lost_homes(program, semantic.scoping(), direct, &scan, &actual)?;
    home_call_graph(program, semantic.scoping(), &scan, &selected)
}
