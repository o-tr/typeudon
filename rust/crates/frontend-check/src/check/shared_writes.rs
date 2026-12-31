//! Writes through a wider type into a value whose narrower type is relied on.
//!
//! TypeScript lets one value be held under a type that takes more than its own (`"a"[]` as
//! `string[]`, a library method taking `"a"` as one taking `string`), and every read through the first type
//! then trusts what a write through the second can break. [`validate`] finds each expression that
//! hands a value to such a type and follows the value to every place that can write it.
//!
//! Why follow the value instead of refusing the type: handing a value to a wider type that only
//! reads it is sound and common. Why the flow refuses what it does not recognise: a use it cannot
//! follow may write.

use super::*;
use crate::check::member_writes::WrittenNames;
use crate::check::value_flow::Unshared;
use tsrs_checker::Type;

pub(super) use widening::spread_length;
pub use widening::spread_parameters;
pub mod flow;
pub mod generics;
mod mistaken;
pub mod widening;

/// What the program declares, and what it gives its type parameters.
#[derive(Default)]
pub struct Declared {
    nodes: HashSet<P<Node>>,
    /// The default library's files.
    libraries: HashSet<P<Node>>,
    /// `None` where nothing read it: what a parameter is given there can't be told, and every
    /// question about it takes the answer that refuses.
    record: Option<generics::Record>,
    /// What the program writes. `None` as for `record`.
    written: Option<WrittenNames>,
    /// The tests that can take an object for one of another type.
    tests: Vec<mistaken::Tested>,
    /// The types that assertions and predicates take a value for.
    assumed: HashSet<P<Type>>,
    /// Exact checked arrow occurrences carrying outstanding source claims.
    deferred_reasons: HashMap<P<Node>, ValueType>,
}

impl Declared {
    /// The declarations alone, for a walk that judges no program.
    fn of(nodes: &[P<Node>]) -> Self {
        Self {
            nodes: nodes.iter().copied().collect(),
            ..Self::default()
        }
    }

    /// [`Self::of`], with what the tests and assertions of the program take objects for.
    fn with_tests(checker: &mut Checker, nodes: &[P<Node>]) -> Self {
        let mut tests = Vec::new();
        let mut assumed = HashSet::default();
        for &node in nodes {
            tests.extend(mistaken::tests_of(checker, node));
            assumed.extend(mistaken::assumed_by(checker, node));
        }
        let of_nodes = Self::of(nodes);
        let mut flow = flow::Flow::new(checker, nodes, &of_nodes, None);
        for test in &mut tests {
            test.open = flow.mentions_parameter(test.held);
        }
        Self {
            tests,
            assumed,
            ..of_nodes
        }
    }

    fn contains(&self, node: &P<Node>) -> bool {
        self.nodes.contains(node)
    }
}

/// What one object of the program can be held as, for a check beside this one.
#[derive(Default)]
pub struct Holders {
    declared: Declared,
}

impl Holders {
    pub fn of(checker: &mut Checker, nodes: &[P<Node>]) -> Self {
        Self {
            declared: Declared::with_tests(checker, nodes),
        }
    }

    /// The types of the objects in `nodes` that can be held as one of `views`. `None` where those
    /// are not all known.
    pub fn objects_held_as(
        &self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        views: &[P<Type>],
    ) -> Option<Vec<P<Type>>> {
        let mut flow = flow::Flow::new(checker, nodes, &self.declared, None);
        let mut held = Vec::new();
        for &view in views {
            held.extend(flow.objects_held_as(view)?.iter().copied());
        }
        Some(held)
    }

    /// Whether an object made as one of `made` can be held as `view`.
    pub fn any_reaches(
        &self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        made: &[P<Type>],
        view: P<Type>,
    ) -> bool {
        let mut flow = flow::Flow::new(checker, nodes, &self.declared, None);
        made.iter().any(|&made| flow.may_reach(made, view))
    }
}

/// The parameters of `function` that the arguments of a call are given to, in order: `this` is
/// declared first and takes none of them.
fn taken_parameters(function: P<Node>) -> &'static [P<Node>] {
    let parameters = function.parameters();
    match parameters.first() {
        Some(&first) if tsrs_ast::is_this_parameter(first) => &parameters[1..],
        Some(_) | None => parameters,
    }
}

fn deferred_reason_occurrences(
    nodes: &[P<Node>],
    source: &str,
    deferred: &[crate::unsafe_assertions::DeferredReasonClaim],
) -> HashMap<P<Node>, ValueType> {
    if deferred.is_empty() {
        return HashMap::default();
    }
    let claims: HashMap<_, _> = deferred
        .iter()
        .map(|claim| (claim.origin(), claim.ty()))
        .collect();
    nodes
        .iter()
        .filter_map(|&node| {
            if node.kind() != Kind::ArrowFunction {
                return None;
            }
            let site = crate::site::Site::<crate::site::ArrowFn>::of_tsrs_node(source, node)?;
            let origin = crate::hir::Origin {
                start: site.start(),
                end: site.end(),
            };
            Some((node, *claims.get(&origin)?))
        })
        .collect()
}

/// Refuses a program in which a write can reach a value through a wider type and give it what its
/// own type excludes.
pub(super) fn validate(
    checker: &mut Checker,
    nodes: &[P<Node>],
    libraries: HashSet<P<Node>>,
    dead_deletes: HashSet<P<Node>>,
    host: &super::host_registry::HostRegistry,
    source: &str,
    deferred: &[crate::unsafe_assertions::DeferredReasonClaim],
) -> Result<()> {
    let mut written = WrittenNames::default();
    for &node in nodes {
        written.record(checker, node);
    }
    let anything = checker.get_unknown_type();
    let of_nodes = Declared::with_tests(checker, nodes);
    let mut flow = flow::Flow::new(checker, nodes, &of_nodes, Some(host));
    // Why anything for a type parameter: one call of its function can give it more than another.
    written.retype(|place| {
        if flow.mentions_parameter(place) {
            anything
        } else {
            place
        }
    });
    let declared = Declared {
        libraries,
        written: Some(written),
        deferred_reasons: deferred_reason_occurrences(nodes, source, deferred),
        ..of_nodes
    };
    let (declared, instances) = generics::Instances::of(checker, nodes, declared);
    let declared = &declared;
    if let Some((given, constraint)) = instances.called {
        typeudon_hir::bail_unsupported!(
            "`{}` is given where `{}` is called with an argument that its parameter can write \
             what that type excludes; declare both parameters the same",
            checker.type_to_string_exported(given),
            checker.type_to_string_exported(constraint)
        );
    }
    if let Some(ty) = instances.unread {
        typeudon_hir::bail_unsupported!(
            "`{}` is nested too deeply to tell what a type parameter is given; write a type with \
             fewer levels",
            checker.type_to_string_exported(ty)
        );
    }
    let mut unshared = Unshared::default();
    let mut flow = flow::Flow::new(checker, nodes, declared, Some(host));
    flow.dead_deletes = dead_deletes;
    for given in instances.passed {
        // Why any node of the program for a refusal: no one expression hands the value over.
        if let Some(&site) = nodes.first() {
            flow.follow_received(site, given)?;
        }
    }
    for &node in nodes {
        overloads(flow.checker, node, declared)?;
        if node.kind() == Kind::CallExpression {
            flow.follow_assign(node)?;
            flow.follow_receiver(node)?;
            flow.follow_given(node)?;
        }
        let mut known = widening::Known {
            nodes,
            unshared: &mut unshared,
        };
        if let Some(narrow) = widening::upcast(flow.checker, node, declared, &mut known)? {
            flow.follow(node, narrow)?;
        }
        if let Some(operand) = widening::spread_over_hidden(flow.checker, node, &mut known) {
            return Err(flow::refusal(
                operand,
                "the spread also copies the members that this type leaves out, over those \
                 written before it",
            ));
        }
        let passed = match widening::takes_wider(flow.checker, node, declared) {
            Ok(passed) => passed,
            Err(widening::CallFailure::Unfollowed) => {
                let reason = flow::unfollowed(node.parent().unwrap_or(node));
                return Err(flow::refusal(node, &reason));
            }
            Err(widening::CallFailure::Setter) => {
                typeudon_hir::bail_unsupported!(
                    "`{}` is assigned through a type whose value its setter can write what that type \
                     excludes; declare the setter with the same type",
                    tsrs_scanner::get_text_of_node(node)
                );
            }
        };
        for given in passed {
            flow.follow_received(node, given)?;
        }
        if node.kind() == Kind::BindingElement {
            flow.follow_defaulted(node)?;
        }
        if node.kind() == Kind::ClassDeclaration {
            flow.follow_inherited_this(node)?;
        }
    }
    for narrowed in instances.narrowed {
        flow.follow_type_parameter(&narrowed)?;
    }
    for &node in nodes {
        if !flow.instantiations_read(node) {
            let name = node.name().map_or_else(
                || "a generic function".to_string(),
                tsrs_scanner::get_text_of_node,
            );
            typeudon_hir::bail_unsupported!(
                "what the type parameters of `{name}` are given can't be told: use it only by a \
                 call or `new` that names it, without overloads"
            );
        }
    }
    // Why last: a value handed to a wider type is named by the refusal above, which says more.
    for &node in nodes {
        flow.direct(node)?;
    }
    Ok(())
}

/// What a call of a value of `ty` takes and answers, or `new` where `ty` is a class.
fn called_signature(checker: &mut Checker, ty: P<Type>) -> Option<P<tsrs_checker::Signature>> {
    let ty = checker.get_non_nullable_type(ty);
    [
        tsrs_checker::SignatureKind::Call,
        tsrs_checker::SignatureKind::Construct,
    ]
    .into_iter()
    .find_map(|kind| {
        checker
            .get_signatures_of_type_exported(ty, kind)
            .first()
            .copied()
    })
}

/// Refuses a body whose overload signature types what it takes or answers otherwise in a way that
/// breaks either.
fn overloads(checker: &mut Checker, body: P<Node>, declared: &Declared) -> Result<()> {
    // A method of an object literal or a class, a function or a constructor.
    if body.body().is_none()
        || !matches!(
            body.kind(),
            Kind::FunctionDeclaration | Kind::MethodDeclaration | Kind::Constructor
        )
    {
        return Ok(());
    }
    let Some(symbol) = checker.get_symbol_of_declaration_exported(body) else {
        return Ok(());
    };
    for declaration in symbol.declarations().to_vec() {
        if declaration == body || declaration.kind() != body.kind() || declaration.body().is_some()
        {
            continue;
        }
        let own = checker.get_signature_from_declaration_exported(body);
        let seen = checker.get_signature_from_declaration_exported(declaration);
        if widening::Walk::new(checker, declared).overload_breaks(own, seen) {
            typeudon_hir::bail_unsupported!(
                "the overload `{}` and its implementation type an argument or the result so that \
                 one can break the other; give both the same types",
                tsrs_scanner::get_text_of_node(declaration)
            );
        }
    }
    Ok(())
}

// Why the check alone: the whole compiler refuses these programs for other reasons, which say
// nothing of a write once they are gone.
