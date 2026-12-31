//! The typed array class each proven `ArrayLike<number>` parameter stands for, as a
//! per-declaration representation view.
//!
//! `ArrayLike<number>` has no value type: it answers for a plain array, a typed array and any
//! object with a `length`, and every type-to-representation lookup of the checker is keyed by the
//! type, which is the same `ArrayLike<number>` for every parameter. Two parameters called with
//! different typed arrays therefore cannot share a type-keyed representation. The view keeps the
//! source checker identity unchanged and answers, for one declaration or one use of it, the
//! carrier the callers prove: the consumers of a parameter, local or call-result carrier ask this
//! view instead of asking only for the type. A parameter is in the view only when every caller
//! passes one authenticated typed array class (through the parameters that hand the value on),
//! no default or write inside the program can put another representation in it, and it is not a
//! parameter of a method another declaration can be called through. Why no program-wide class:
//! two parameters may be called with different typed arrays.
use super::value_flow::{ElementReads, Source, Sources, Written};
use super::*;
use crate::files::GlobalPosition as _;
use crate::hir::TypedArrayKind;
use crate::wrappers;

/// The checker authenticates concrete classes, but a forwarded parameter has no
/// class of its own until all call edges have been joined.
enum Origin {
    Parameter(P<Node>),
    Class(TypedArrayKind),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Query {
    Read,
    Transfer,
    Relay,
}

/// The proven carrier of each `ArrayLike<number>` parameter, with the library declarations a use
/// of such a parameter resolves its members to (`length` and `toString` as written).
/// Why the declarations are kept: the member a body reads is the `ArrayLike` interface's, not the
/// typed array class's, but the value that arrives is an instance of the class, so its `length`
/// is the class's and its `toString` is the class's text.
#[derive(Clone, Default)]
pub struct View {
    pub carried: Option<std::sync::Arc<Carried>>,
    sources: Sources,
    targets: typed_arrays::Targets,
    kinds: HashMap<P<Node>, TypedArrayKind>,
    length_declarations: HashSet<P<Node>>,
    text_declarations: HashSet<P<Node>>,
}

impl View {
    /// The carrier of the parameter declaration `declaration`, when the proof gave it one.
    pub fn declaration_kind(&self, declaration: P<Node>) -> Option<TypedArrayKind> {
        self.kinds.get(&declaration).copied()
    }

    /// The carrier of the value `expression` reads, when every source of it is a parameter
    /// proven to hold one class, or is made of that class.
    pub(super) fn expression_kind(
        &self,
        checker: &mut Checker,
        expression: P<Node>,
    ) -> Option<TypedArrayKind> {
        // Why first: most programs prove no parameter, and their consumers ask here for
        // every receiver and operand; an empty view answers without a checker query.
        if self.kinds.is_empty() {
            return None;
        }
        self.resolve(checker, expression, false, Query::Read, |_| {})
    }

    /// The one class held by every element of a nonempty, unmodified literal.
    pub(super) fn array_literal_kind(
        &self,
        checker: &mut Checker,
        expression: P<Node>,
    ) -> Option<TypedArrayKind> {
        if self.kinds.is_empty() {
            return None;
        }
        self.resolve(checker, expression, true, Query::Read, |_| {})
    }

    /// The one class all the sources of `expression` are of, or those of its elements. All
    /// edges require equality, so a single class must explain every one.
    fn resolve(
        &self,
        checker: &mut Checker,
        expression: P<Node>,
        elements: bool,
        query: Query,
        mut depends_on: impl FnMut(P<Node>),
    ) -> Option<TypedArrayKind> {
        let mut class = None;
        self.origins(checker, expression, elements, query, |origin| {
            let kind = match origin {
                Origin::Class(kind) => kind,
                Origin::Parameter(declaration) => {
                    let kind = self.declaration_kind(declaration)?;
                    depends_on(declaration);
                    kind
                }
            };
            if class.is_some_and(|known| known != kind) {
                return None;
            }
            class = Some(kind);
            Some(())
        })?;
        class
    }

    /// The parameters and classes behind the sources of `expression`.
    fn origins(
        &self,
        checker: &mut Checker,
        expression: P<Node>,
        elements: bool,
        query: Query,
        mut visit: impl FnMut(Origin) -> Option<()>,
    ) -> Option<()> {
        // A read of a possibly absent element or an indirect field cannot establish an
        // unconditional argument contract for another callable.
        let relayed = query == Query::Relay;
        self.sources.of(
            checker,
            expression,
            elements,
            if relayed {
                ElementReads::Refused
            } else {
                ElementReads::Followed
            },
            query == Query::Transfer,
            |checker, source, after_write| {
                let found = match source {
                    Source::Parameter(declaration) => {
                        if after_write
                            && declaration.modifier_flags().is_empty()
                            && let Some(annotation) = declaration.type_node()
                            && let Some(kind) = self
                                .targets
                                .kind(crate::check::element_types::type_at(checker, annotation))
                        {
                            // Only an independent concrete contract, not a narrowed flow type.
                            Origin::Class(kind)
                        } else {
                            Origin::Parameter(declaration)
                        }
                    }
                    Source::Member(declaration) if !relayed => Origin::Parameter(declaration),
                    Source::Made(value) if after_write => Origin::Class(
                        self.targets
                            .kind(crate::check::element_types::type_at(checker, value))?,
                    ),
                    Source::Member(_) | Source::Made(_) | Source::Reassigned => return None,
                };
                visit(found)
            },
        )
    }

    /// Whether `declaration` is the `length` the written `ArrayLike<number>` type declares.
    pub(super) fn is_length_declaration(&self, declaration: P<Node>) -> bool {
        self.length_declarations.contains(&declaration)
    }

    /// Whether `declaration` is the `toString` the written type resolves to
    /// `Object.prototype`'s, whose call on a typed array instance is the class's text.
    pub(super) fn is_text_declaration(&self, declaration: P<Node>) -> bool {
        self.text_declarations.contains(&declaration)
    }
}

/// A bound checker can change an argument's type even outside the generic
/// declaration: the argument (or an alias of it) can itself call that generic.
/// Carry the sites to query, never the outcome of a call or an arena pointer.
#[derive(Debug, Default)]
pub struct Carried {
    candidates: Vec<(usize, u32)>,
    calls: Vec<(usize, u32)>,
}

impl Carried {
    fn collect(nodes: &[P<Node>]) -> Self {
        let mut sites = Self::default();
        for (index, &node) in nodes.iter().enumerate() {
            let offsets = || (index, node.global_end().expect("source node"));
            // An alias can depend on a type query through another declaration.
            // Only a keyword annotation is independent of every binding.
            if node.kind() == Kind::Parameter
                && node
                    .type_node()
                    .is_some_and(|ty| !tsrs_ast::is_keyword(ty.kind()))
            {
                sites.candidates.push(offsets());
            } else if is_call(node) {
                sites.calls.push(offsets());
            }
        }
        sites
    }
}

/// Pruning or slicing may shift traversal ordinals. If any site moved,
/// use the current inventory instead. Neither operation adds new sites.
fn bind<'a>(
    nodes: &'a [P<Node>],
    sites: Option<&[(usize, u32)]>,
    accepts: impl Fn(P<Node>) -> bool,
) -> std::borrow::Cow<'a, [P<Node>]> {
    if let Some(sites) = sites {
        let bound: Option<Vec<_>> = sites
            .iter()
            .map(|&(index, end)| {
                nodes
                    .get(index)
                    .copied()
                    .filter(|&node| accepts(node) && node.global_end() == Some(end))
            })
            .collect();
        if let Some(bound) = bound {
            return bound.into();
        }
    }
    nodes.into()
}

fn is_call(node: P<Node>) -> bool {
    matches!(node.kind(), Kind::CallExpression | Kind::NewExpression)
}

pub fn prove(
    checker: &mut Checker,
    input: &source::SourceInventory,
    targets: typed_arrays::Targets,
    libraries: &[P<Node>],
    array_lengths: &[P<Node>],
    seed: Option<&Carried>,
) -> View {
    let nodes = &input.source_nodes;
    let carried = crate::site::active_instance_number()
        .is_none()
        .then(|| std::sync::Arc::new(Carried::collect(&input.written_nodes)));
    // Only use the library name to find the canonical target. A source merge would
    // extend its contract, so authenticate the entire declaration set before comparing
    // instantiations. An alias of the interface has the same target as the original.
    let declarations: HashSet<_> = libraries
        .iter()
        .flat_map(|library| library.statements())
        .copied()
        .filter(|node| {
            node.kind() == Kind::InterfaceDeclaration
                && node.name().is_some_and(|name| name.text() == "ArrayLike")
        })
        .collect();
    let Some(array_like) = declarations
        .iter()
        .find_map(|node| checker.get_symbol_at_location_exported(node.name()?))
        .filter(|symbol| {
            symbol
                .declarations()
                .iter()
                .all(|node| declarations.contains(node))
        })
        .map(|symbol| checker.get_declared_type_of_symbol_exported(symbol))
    else {
        return View::default();
    };
    let candidates = bind(nodes, seed.map(|s| s.candidates.as_slice()), |node| {
        node.kind() == Kind::Parameter
    });
    let parameters: Vec<P<Node>> = candidates
        .iter()
        .copied()
        .filter(|node| {
            if node.kind() != Kind::Parameter {
                return false;
            }
            let Some(annotation) = node.type_node() else {
                return false;
            };
            let ty = crate::check::element_types::type_at(checker, annotation);
            ty.flags() == TypeFlags::Object
                && ty.target() == Some(array_like)
                && matches!(crate::type_arguments(checker, ty), [only] if only.flags() == TypeFlags::Number)
        })
        .collect();
    if parameters.is_empty() {
        return View {
            carried,
            ..View::default()
        };
    }
    let indices: HashMap<_, _> = parameters
        .iter()
        .copied()
        .enumerate()
        .map(|(index, node)| (node, index))
        .collect();
    let index_of = |declaration: P<Node>| indices.get(&declaration).copied();
    // Union-find over the parameters that pass a value on to one another.
    let mut group: Vec<usize> = (0..parameters.len()).collect();
    fn root(group: &mut [usize], mut at: usize) -> usize {
        while group[at] != at {
            group[at] = group[group[at]];
            at = group[at];
        }
        at
    }
    let mut seen: Vec<Option<TypedArrayKind>> = vec![None; parameters.len()];
    let mut spoiled = vec![false; parameters.len()];
    let mut relay_writes = Vec::new();
    // Why the parameters of a method that is overridden, implemented or declared on an interface
    // are left alone: a call through the base or the interface reaches the other declaration,
    // which would then receive an argument of another representation than the class its own
    // callers pass, and the type check does not compare representations.
    let related = super::inheritance::in_heritage(checker, nodes);
    for (at, parameter) in parameters.iter().enumerate() {
        let method = parameter.parent();
        let virtual_method = method.is_some_and(|method| match method.kind() {
            Kind::MethodSignature => true,
            Kind::MethodDeclaration => method
                .parent()
                .is_some_and(|owner| related.contains(&owner)),
            _ => false,
        });
        spoiled[at] |= virtual_method;
    }
    let mut view = View {
        carried,
        sources: Sources::new(checker, nodes, array_lengths),
        targets,
        ..View::default()
    };
    let calls = bind(nodes, seed.map(|s| s.calls.as_slice()), is_call);
    for node in calls.iter() {
        if !is_call(*node) {
            continue;
        }
        let Some(declaration) = checker.get_resolved_signature_exported(*node).declaration() else {
            continue;
        };
        let arguments = node.arguments();
        let first_spread = arguments
            .iter()
            .position(|argument| argument.kind() == Kind::SpreadElement);
        // A `this` parameter is not written at the call.
        let skipped = declaration
            .parameters()
            .first()
            .is_some_and(|first| tsrs_ast::is_this_parameter(*first));
        for (position, parameter) in declaration
            .parameters()
            .iter()
            .skip(usize::from(skipped))
            .enumerate()
        {
            let Some(target) = index_of(*parameter) else {
                continue;
            };
            if first_spread.is_some_and(|spread| position >= spread) {
                spoiled[target] = true;
                continue;
            }
            let Some(argument) = arguments.get(position) else {
                // A missing optional argument supplies undefined unless there is a default.
                spoiled[target] |= parameter.initializer().is_none();
                continue;
            };
            let argument = wrappers::skip_outer_expressions(*argument, wrappers::TYPED);
            // Preserve a directly declared parameter edge even if flow analysis
            // narrowed this occurrence. A local relay instead needs *all* of its
            // origins: checking just the initializer misses reseats through cycles.
            let provider = (argument.kind() == Kind::Identifier)
                .then(|| registration::use_symbol(checker, argument))
                .flatten()
                .and_then(|symbol| symbol.value_declaration())
                .and_then(index_of);
            if let Some(provider) = provider {
                let (a, b) = (root(&mut group, target), root(&mut group, provider));
                group[a] = b;
                continue;
            }
            if let Some(class) =
                targets.kind(crate::check::element_types::type_at(checker, argument))
            {
                spoiled[target] |= seen[target].is_some_and(|known| known != class);
                seen[target] = Some(class);
                continue;
            }
            // Commit the links only once the entire transfer has been proved.
            // A failed relay must not contaminate unrelated source groups.
            let mut providers = Vec::new();
            let proof = view.origins(checker, argument, false, Query::Relay, |origin| {
                match origin {
                    Origin::Parameter(provider) => providers.push(index_of(provider)?),
                    Origin::Class(kind) => relay_writes.push((target, kind)),
                }
                Some(())
            });
            if proof.is_none() || providers.is_empty() {
                spoiled[target] = true;
                continue;
            }
            for provider in providers {
                let (a, b) = (root(&mut group, target), root(&mut group, provider));
                group[a] = b;
            }
        }
    }
    let mut class_of: Vec<Option<TypedArrayKind>> = vec![None; parameters.len()];
    let mut broken = vec![false; parameters.len()];
    for at in 0..parameters.len() {
        let top = root(&mut group, at);
        broken[top] |= spoiled[at];
        if let Some(class) = seen[at] {
            match class_of[top] {
                Some(known) if known != class => broken[top] = true,
                _ => class_of[top] = Some(class),
            }
        }
    }
    // A write can constrain a relay but must not seed an otherwise uncalled
    // parameter group. Its initializer still needs an independent caller.
    for (target, kind) in relay_writes {
        let top = root(&mut group, target);
        broken[top] |= class_of[top] != Some(kind);
    }
    for (at, parameter) in parameters.iter().enumerate() {
        let top = root(&mut group, at);
        if let (Some(class), false) = (class_of[top], broken[top]) {
            view.kinds.insert(*parameter, class);
        }
    }
    // A transfer from a provisional parameter depends on its entire group. A later
    // rejection must invalidate all consumers, including through aliases and cycles.
    let mut consumers = vec![Vec::new(); parameters.len()];
    for (at, parameter) in parameters.iter().enumerate() {
        let top = root(&mut group, at);
        let Some(kind) = view.declaration_kind(*parameter) else {
            continue;
        };
        let defaults = parameter.initializer().map(Written::Value);
        let assignments = view.sources.writes(*parameter).to_vec();
        for rhs in defaults.into_iter().chain(assignments) {
            let class = match rhs {
                Written::Value(value) => {
                    view.resolve(checker, value, false, Query::Transfer, |provider| {
                        let index = index_of(provider).expect("a proven parameter has a group");
                        consumers[root(&mut group, index)].push(top);
                    })
                }
                Written::Unspelled(_) => None,
            };
            if class != Some(kind) {
                broken[top] = true;
                break;
            }
        }
    }
    propagate_invalidations(&mut broken, &consumers);
    view.kinds.retain(|parameter, _| {
        !broken[root(
            &mut group,
            index_of(*parameter).expect("a proven parameter is one of the parameters"),
        )]
    });
    // The member declarations the written type resolves to, for the parameters that stay
    // proven: a use of one of them reads these, and the value behind it is the class's.
    for parameter in parameters
        .iter()
        .filter(|parameter| view.kinds.contains_key(parameter))
    {
        let Some(annotation) = parameter.type_node() else {
            continue;
        };
        let ty = crate::check::element_types::type_at(checker, annotation);
        if let Some(symbol) = checker.get_property_of_type_exported(ty, "length") {
            view.length_declarations
                .extend(symbol.declarations().iter().copied());
        }
        // Why only `toString`: `toLocaleString` formats its numbers in the host locale,
        // which a `join` does not reproduce, and no registration answers it for a typed
        // array either.
        if let Some(symbol) = super::called_body::to_string_of(checker, ty) {
            view.text_declarations
                .extend(symbol.declarations().iter().copied());
        }
    }
    view
}

fn propagate_invalidations(broken: &mut [bool], consumers: &[Vec<usize>]) {
    let mut pending: Vec<_> = (0..broken.len()).filter(|i| broken[*i]).collect();
    while let Some(provider) = pending.pop() {
        for &consumer in &consumers[provider] {
            if !broken[consumer] {
                broken[consumer] = true;
                pending.push(consumer);
            }
        }
    }
}
