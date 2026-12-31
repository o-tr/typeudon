//! The iterators that are held and stepped by `next()`, which the lowering walks as an array and a
//! position. An iterator of an array reads the array live, so only its own references matter. The
//! rest of this is about a `Set` or `Map`.
//!
//! `const it = s.values(); it.next().done` walks the set live in Node: an element added after the
//! iterator was made is visited, one deleted before it is reached is not. The target has no cursor,
//! so the walk is a snapshot of the keys, which is the same walk only while the set cannot change.
//! That is established from the references to the set, not from what is stored in it: the set is a
//! `const` that holds a `new Set(...)` of the default library's `Set`, it is not exported, and every
//! reference to it is a `has` call, a `size` read, a `keys`, `values` or `entries` call, the iterable of a
//! `for...of` or a spread. Nothing then names a way to add to it, delete from it, clear it or hand
//! it to code that could, so no operation changes it after `new Set(...)` has returned. A `Map` is
//! classified the same way, with `get` an additional read. The snapshot authority also accepts
//! completed setup mutations proved before the actual iterator construction.
//! A chain of exact local `const` or `let` copies is one family: all references of every member
//! must satisfy the same classification. An alias is a plain lexical copy initialized from an
//! member that `initialized_before` proves initialized there, with the same checked type, and is
//! itself initialized wherever it is read; a copy from a mutable collection to
//! its checked read-only view is the same family only through the authenticated library targets and
//! equal type arguments. Any write or escape of it fails the classification, and a family with
//! aliases stays in one running function so no capture can change the collection without the log.
//! Mutations not proved before construction keep the family out of the snapshot path and route
//! the family's additions to the root set's live log where the live Set proof permits it. `forEach` is outside that list because its callback receives the collection
//! as an argument.
//!
//! A held iterator, and a held result that is not assigned again, may itself have a checked lexical
//! alias family, using the same proof as a Set. Its exact copies have no storage of their own.
//! The iterator must in turn be a `const` of the same function as its uses. A use is a
//! synchronous loop, a checked materializing consumer, or a `next()` call whose result is read as `done` or `value` at once, is discarded as a
//! statement, or is kept in a variable of that function (`let r = it.next();`, later `r = it.next();`
//! as a statement). Such a result variable is two locals, `done` and the element, whose every
//! reference is `r.done` or `r.value` and whose set has a number, string or boolean element (the
//! element local needs a value to start from). A `r.value` the checker narrowed to the element reads
//! the local, one narrowed to `undefined` is `undefined`, and one that may be either is the local
//! unless `done`. A result that is passed on or written to has no representation here, and the
//! iterator keeps its diagnostic. Why the facts are keyed by node: `done` and `value` of the
//! library's result type are typed by the checker as written, so the nodes of an iterator are not
//! registered as values (they have no representation) and the lowering answers them from these
//! facts instead.
use super::initialized::initialized_before;
use super::module_evaluation::module_owned_declaration;
use super::value_flow::{Sink, sink};
use super::*;
use crate::check::value_flow;
use crate::files::GlobalPosition as _;

type ReferenceInventory = (HashMap<P<tsrs_ast::Symbol>, Vec<P<Node>>>, Vec<P<Node>>);

/// How a `next()` call of a snapshot iterator is read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Read {
    /// `it.next().done`: true once the position is at the end, and moves it otherwise.
    Done,
    /// `it.next().value`: the element at the position (which moves), `undefined` at the end; the
    /// pair of the element with itself for `entries()`.
    Value,
    /// A statement `it.next();`: moves the position unless it is at the end.
    Discarded,
}

/// The checked source of a fresh iterator whose first step is observed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ImmediateSource {
    Array,
    Collection {
        value: Option<ImmediateCollectionValue>,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ImmediateCollectionValue {
    Projection(crate::hir::MapProjection),
    Pair {
        pair: crate::hir::ArrayElementKind,
        set: bool,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ImmediateRead {
    pub acquisition: SourceSpan,
    pub source: ImmediateSource,
    pub read: Read,
}

/// One checked iterator terminal read. A fresh completion has no cursor binding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReadSite {
    Held {
        declaration: SourceOffset,
        read: Read,
    },
    Immediate(ImmediateRead),
}

#[derive(Clone, Debug, Default)]
pub struct Facts {
    /// The nodes that have no value representation of their own: the declaration of an iterator,
    /// its initializer, its references and its `next` calls.
    pub skip: HashSet<P<Node>>,
    /// The iterators and the second names of them and of their held results, by declaration start.
    pub declarations: HashSet<SourceOffset>,
    /// Second names of a held iterator or a held result, each with the first name whose storage
    /// it reads; the declaration of a second name produces no storage.
    pub aliases: HashMap<SourceOffset, SourceOffset>,
    /// The iterators made by `entries()`, whose `value` is the pair `[element, element]`.
    pub pairs: HashSet<SourceOffset>,
    /// The `Map.entries()` iterators by declaration start, with the record shape of their pair
    /// when its key and value differ in type (`None` when both have one type).
    pub map_entries: HashMap<SourceOffset, Option<crate::hir::ShapeId>>,
    /// The reads of `next()` by the span of the actual terminal expression. A held source
    /// names its shared cursor; a fresh completion does not retain one.
    pub reads: HashMap<SourceSpan, ReadSite>,
    /// The `for...of` loops that walk a held iterator, by the span of the iterated expression,
    /// with the declaration of the iterator they continue.
    pub loops: HashMap<SourceSpan, SourceOffset>,
    /// The spreads, `Array.from` and `new Set` arguments that consume a held iterator, by the
    /// span of the argument expression, with the declaration of the iterator they continue.
    pub consumers: HashMap<SourceSpan, SourceOffset>,
    /// The held results (`let r = it.next()`) by the start of their declaration, with the
    /// declaration of the iterator that feeds them.
    pub results: HashMap<SourceOffset, SourceOffset>,
    /// The statements `r = it.next();` by the span of the assignment, with the result they set.
    pub result_assignments: HashMap<SourceSpan, SourceOffset>,
    /// The reads of a held result, `r.done` and `r.value`, by the span of the access.
    pub result_reads: HashMap<SourceSpan, (SourceOffset, ResultRead)>,
    /// The sets that change while an iterator over them is held, by the start of their declaration.
    /// The lowering keeps a log of their elements in insertion order and, for each element, the
    /// log position of its latest `add`.
    pub live_sets: HashSet<SourceOffset>,
    /// The iterators of such a set by the start of their declaration, with the declaration of the
    /// set.
    pub live_iterators: HashMap<SourceOffset, SourceOffset>,
    /// The `next` calls of those iterators, by the start of the property name, with the
    /// declaration of the iterator. Each is preceded by a loop that skips the entries that are no
    /// longer live.
    pub live_nexts: HashMap<SourceOffset, SourceOffset>,
    /// The statements `s.add(x);` of those sets by the span of the call, with the declaration of
    /// the set (a name at the call may be shadowed).
    pub live_adds: HashMap<SourceSpan, SourceOffset>,
}

impl Facts {
    /// Takes the facts that the registration of generic function instance `instance` found inside
    /// `body`, for the copy of the body made for it: every offset or span inside the body, as a
    /// key or as the declaration a fact names, moves to the copy's range of offsets. `skip` holds
    /// checker nodes, which only the registration of the instance itself reads.
    pub fn merge_instance(&mut self, from: &Self, instance: u32, body: (u32, u32)) {
        let at = |offset: &SourceOffset| {
            if body.0 <= offset.0 && offset.0 < body.1 {
                SourceOffset(crate::site::shift_offset(offset.0, instance))
            } else {
                *offset
            }
        };
        let inside = |offset: &SourceOffset| body.0 <= offset.0 && offset.0 < body.1;
        let span = |span: &SourceSpan| SourceSpan {
            start: at(&SourceOffset(span.start)).0,
            end: at(&SourceOffset(span.end - 1)).0 + 1,
        };
        let within = |span: &SourceSpan| body.0 <= span.start && span.end <= body.1;
        self.declarations
            .extend(from.declarations.iter().filter(|o| inside(o)).map(at));
        self.aliases.extend(
            from.aliases
                .iter()
                .filter(|(o, _)| inside(o))
                .map(|(alias, root)| (at(alias), at(root))),
        );
        self.pairs
            .extend(from.pairs.iter().filter(|o| inside(o)).map(at));
        self.map_entries.extend(
            from.map_entries
                .iter()
                .filter(|(o, _)| inside(o))
                .map(|(o, shape)| (at(o), *shape)),
        );
        self.reads.extend(
            from.reads
                .iter()
                .filter(|(s, _)| within(s))
                .map(|(s, read)| {
                    let read = match read {
                        ReadSite::Held { declaration, read } => ReadSite::Held {
                            declaration: at(declaration),
                            read: *read,
                        },
                        ReadSite::Immediate(read) => ReadSite::Immediate(ImmediateRead {
                            acquisition: span(&read.acquisition),
                            source: read.source,
                            read: read.read,
                        }),
                    };
                    (span(s), read)
                }),
        );
        self.loops.extend(
            from.loops
                .iter()
                .filter(|(s, _)| within(s))
                .map(|(s, d)| (span(s), at(d))),
        );
        self.consumers.extend(
            from.consumers
                .iter()
                .filter(|(s, _)| within(s))
                .map(|(s, d)| (span(s), at(d))),
        );
        self.results.extend(
            from.results
                .iter()
                .filter(|(o, _)| inside(o))
                .map(|(o, d)| (at(o), at(d))),
        );
        self.result_assignments.extend(
            from.result_assignments
                .iter()
                .filter(|(s, _)| within(s))
                .map(|(s, o)| (span(s), at(o))),
        );
        self.result_reads.extend(
            from.result_reads
                .iter()
                .filter(|(s, _)| within(s))
                .map(|(s, (o, read))| (span(s), (at(o), *read))),
        );
        self.live_sets
            .extend(from.live_sets.iter().filter(|o| inside(o)).map(at));
        self.live_iterators.extend(
            from.live_iterators
                .iter()
                .filter(|(o, _)| inside(o))
                .map(|(o, d)| (at(o), at(d))),
        );
        self.live_nexts.extend(
            from.live_nexts
                .iter()
                .filter(|(o, _)| inside(o))
                .map(|(o, d)| (at(o), at(d))),
        );
        self.live_adds.extend(
            from.live_adds
                .iter()
                .filter(|(s, _)| within(s))
                .map(|(s, o)| (span(s), at(o))),
        );
    }
}

/// How a held result is read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResultRead {
    /// `r.done`.
    Done,
    /// `r.value` where the checker narrowed it to the element (the walk has not ended).
    Value,
    /// `r.value` where the checker narrowed it to `undefined` (the walk has ended).
    Undefined,
    /// `r.value` that may be either: the element, or `undefined` once the walk has ended.
    Maybe,
}

/// The nodes of an iterator that have no representation, and its reads by span.
struct Uses {
    nexts: Vec<SourceOffset>,
    skipped: Vec<P<Node>>,
    reads: Vec<(SourceSpan, Read)>,
    helds: Vec<Held>,
    loops: Vec<SourceSpan>,
    consumers: Vec<SourceSpan>,
}

/// A `next()` call whose result is kept in a variable.
struct Held {
    /// The identifier that names the result: the declared name or the target of the assignment.
    name: P<Node>,
    /// The declaration, or the assignment expression.
    site: P<Node>,
    declaration: bool,
}

/// The facts of one held result, to add once its iterator is proved.
struct ResultFacts {
    aliases: IteratorAliases,
    skipped: Vec<P<Node>>,
    declaration: SourceOffset,
    assignments: Vec<SourceSpan>,
    reads: Vec<(SourceSpan, ResultRead)>,
}

/// The constant declared by `declaration`, if it is a plain `const name = initializer` of a
/// statement that is neither exported nor ambient.
fn constant(declaration: P<Node>) -> Option<(P<Node>, P<Node>)> {
    let initializer = super::held_literal::constant_initializer(declaration)?;
    let name = declaration
        .name()
        .filter(|n| n.kind() == Kind::Identifier)?;
    let statement = declaration.parent().and_then(|list| list.parent())?;
    if statement
        .modifier_flags()
        .intersects(ModifierFlags::Export | ModifierFlags::Ambient)
    {
        return None;
    }
    Some((name, initializer))
}

type BindingSymbol = P<tsrs_ast::Symbol>;

/// One authored read of the source binding by a second lexical declaration. The destination is a
/// distinct checked binding, never an inferred spelling or a store.
struct LexicalAliasCopy {
    declaration: P<Node>,
    initializer: P<Node>,
    name: P<Node>,
    symbol: BindingSymbol,
}
type LexicalAliasCopies = HashMap<BindingSymbol, Vec<LexicalAliasCopy>>;

/// The name and initializer of a plain `const` or `let` declaration of a statement that is neither
/// exported nor ambient. A `let` alias is safe only after the family classification has proved that
/// no reference writes it; a `var` can be redeclared and hoisted, so it is not a copy here.
fn lexical_declaration(declaration: P<Node>) -> Option<(P<Node>, P<Node>)> {
    let lexical = tsrs_ast::is_var_const(declaration)
        || declaration
            .parent()
            .is_some_and(|list| list.flags().intersects(tsrs_ast::NodeFlags::Let));
    constant_or_let(declaration, lexical)
}

fn lexical_alias_copies(checker: &mut Checker, candidates: &[P<Node>]) -> LexicalAliasCopies {
    let mut copies = LexicalAliasCopies::default();
    for &declaration in candidates {
        let Some((name, initializer)) = lexical_declaration(declaration) else {
            continue;
        };
        if initializer.kind() != Kind::Identifier {
            continue;
        }
        let Some(from) = checker.get_symbol_at_location_exported(initializer) else {
            continue;
        };
        let Some(symbol) = checker.get_symbol_at_location_exported(name) else {
            continue;
        };
        let [from_declaration] = from.declarations() else {
            continue;
        };
        if !matches!(symbol.declarations(), [only] if *only == declaration)
            || lexical_declaration(*from_declaration).is_none()
            || module_owned_declaration(declaration)
            || !initialized_before(*from_declaration, initializer)
        {
            continue;
        }
        copies.entry(from).or_default().push(LexicalAliasCopy {
            declaration,
            initializer,
            name,
            symbol,
        });
    }
    copies
}

/// One checked lexical alias family. The root is the first member; each copy has
/// a unique earlier initializer binding. Consumers still classify all their own uses.
struct LexicalAliasFamily {
    members: Vec<(BindingSymbol, P<Node>)>,
    copy_reads: HashSet<P<Node>>,
    declarations: Vec<P<Node>>,
}

impl LexicalAliasFamily {
    fn single(root: BindingSymbol, name: P<Node>) -> Self {
        Self {
            members: vec![(root, name)],
            copy_reads: HashSet::default(),
            declarations: Vec::new(),
        }
    }

    fn checked(
        checker: &mut Checker,
        copies: &LexicalAliasCopies,
        references: &HashMap<BindingSymbol, Vec<P<Node>>>,
        name: P<Node>,
        root: BindingSymbol,
        compatible: impl Fn(&mut Checker, P<Type>, P<Type>) -> bool,
    ) -> Option<Self> {
        let home = value_flow::running_code(name)?;
        let mut family = Self::single(root, name);
        let mut cursor = 0;
        while let Some((symbol, _)) = family.members.get(cursor).copied() {
            cursor += 1;
            if let Some(children) = copies.get(&symbol) {
                for child in children {
                    // Only query Type identity for a family rooted in a selected value.
                    let from = checker.get_type_of_symbol_exported(symbol);
                    let to = checker.get_type_of_symbol_exported(child.symbol);
                    if !compatible(checker, from, to)
                        || !references.get(&child.symbol)?.iter().all(|&read| {
                            read == child.name || initialized_before(child.declaration, read)
                        })
                    {
                        return None;
                    }
                    family.copy_reads.insert(child.initializer);
                    family.members.push((child.symbol, child.name));
                    family.declarations.push(child.declaration);
                }
            }
        }
        if family.members.len() > 1 {
            for (member, _) in &family.members {
                if references
                    .get(member)?
                    .iter()
                    .any(|reference| value_flow::running_code(*reference) != Some(home))
                {
                    return None;
                }
            }
        }
        Some(family)
    }

    /// Every authored use except the checked declarations/copies themselves.
    /// Consumers classify this exact whole-family inventory.
    fn uses(&self, references: &HashMap<BindingSymbol, Vec<P<Node>>>) -> Option<Vec<P<Node>>> {
        let mut uses = Vec::new();
        for (member, name) in &self.members {
            uses.extend(
                references
                    .get(member)?
                    .iter()
                    .copied()
                    .filter(|reference| reference != name && !self.copy_reads.contains(reference)),
            );
        }
        Some(uses)
    }
}

/// The mutable and checked read-only library targets of `Map` and `Set`.
#[derive(Clone, Copy, Default)]
pub struct CollectionTargets {
    pub map: [Option<P<Type>>; 2],
    pub set: [Option<P<Type>>; 2],
}

impl CollectionTargets {
    fn of(self, collection: maps::Collection) -> [Option<P<Type>>; 2] {
        match collection {
            maps::Collection::Map => self.map,
            maps::Collection::Set => self.set,
            maps::Collection::WeakMap => [None, None],
        }
    }
}

/// Whether a lexical copy of a collection has the same checked carrier as its source. A mutable
/// collection may be viewed through its checked read-only library interface with the same type
/// arguments; the authenticated targets decide the family, never a spelled type name.
fn same_collection_type(
    checker: &mut Checker,
    from: P<Type>,
    to: P<Type>,
    [mutable, readonly]: [Option<P<Type>>; 2],
) -> bool {
    if checker.is_type_identical_to(from, to) {
        return true;
    }
    let reference = |ty: P<Type>| {
        ty.flags() == TypeFlags::Object && ty.object_flags().intersects(ObjectFlags::Reference)
    };
    if !reference(from) || !reference(to) {
        return false;
    }
    let (Some(mutable), Some(readonly)) = (mutable, readonly) else {
        return false;
    };
    let same_family = from.target() == Some(mutable) && to.target() == Some(mutable)
        || from.target() == Some(readonly) && to.target() == Some(readonly)
        || from.target() == Some(mutable) && to.target() == Some(readonly);
    if !same_family {
        return false;
    }
    let left = crate::type_arguments(checker, from);
    let right = crate::type_arguments(checker, to);
    left.len() == right.len()
        && left
            .iter()
            .zip(right.iter())
            .all(|(left, right)| checker.is_type_identical_to(*left, *right))
}

struct FamilyProof<'a> {
    declarations: &'a maps::Declarations,
    collection: maps::Collection,
    target: [Option<P<Type>>; 2],
}

/// The members of a selected collection and every validated use of that family.
fn collection_family(
    checker: &mut Checker,
    proof: FamilyProof<'_>,
    copies: &LexicalAliasCopies,
    references: &HashMap<BindingSymbol, Vec<P<Node>>>,
    name: P<Node>,
    root: BindingSymbol,
) -> Option<(Vec<BindingSymbol>, CollectionUses)> {
    let FamilyProof {
        declarations,
        collection,
        target,
    } = proof;
    let family = LexicalAliasFamily::checked(
        checker,
        copies,
        references,
        name,
        root,
        |checker, from, to| same_collection_type(checker, from, to, target),
    )?;
    let mut uses = CollectionUses::default();
    for (member, name) in &family.members {
        let reads = references.get(member)?;
        let member_uses = collection_use(
            checker,
            declarations,
            collection,
            *name,
            Some(reads),
            &family.copy_reads,
        )?;
        uses.mutations.extend(member_uses.mutations);
        uses.adds.extend(member_uses.adds);
    }
    Some((
        family
            .members
            .into_iter()
            .map(|(symbol, _)| symbol)
            .collect(),
        uses,
    ))
}

/// The second names of held iterators and held results, whose declarations produce no storage.
#[derive(Default)]
struct IteratorAliases {
    declarations: Vec<SourceOffset>,
    skip: Vec<P<Node>>,
}

impl IteratorAliases {
    fn install(self, facts: &mut Facts, root: SourceOffset) {
        facts.declarations.extend(self.declarations.iter().copied());
        facts
            .aliases
            .extend(self.declarations.into_iter().map(|alias| (alias, root)));
        facts.skip.extend(self.skip);
    }
}

/// The uses of a held iterator or result through all its names, `None` when it has only one, and
/// the declarations of the others.
fn held_family(
    checker: &mut Checker,
    copies: &LexicalAliasCopies,
    references: &HashMap<BindingSymbol, Vec<P<Node>>>,
    name: P<Node>,
    symbol: BindingSymbol,
    source: &str,
) -> Option<(Option<Vec<P<Node>>>, IteratorAliases)> {
    if !copies.contains_key(&symbol) {
        return Some((None, IteratorAliases::default()));
    }
    let family =
        LexicalAliasFamily::checked(checker, copies, references, name, symbol, |_, from, to| {
            from == to
        })?;
    let uses = family.uses(references)?;
    let aliases = IteratorAliases {
        declarations: family
            .declarations
            .iter()
            .map(|&alias| super::views::offset(alias, source).ok().map(SourceOffset))
            .collect::<Option<_>>()?,
        skip: family
            .declarations
            .into_iter()
            .chain(family.copy_reads)
            .collect(),
    };
    Some((Some(uses), aliases))
}

#[allow(clippy::too_many_arguments)]
fn iterator_uses(
    checker: &mut Checker,
    library: &host_registry::LibraryDeclarations,
    array_constructor_symbol: Option<P<tsrs_ast::Symbol>>,
    copies: &LexicalAliasCopies,
    references: &HashMap<BindingSymbol, Vec<P<Node>>>,
    declaration: P<Node>,
    name: P<Node>,
    symbol: BindingSymbol,
    source: &str,
) -> Option<(Uses, IteratorAliases)> {
    let (joined, aliases) = held_family(checker, copies, references, name, symbol, source)?;
    let references = match &joined {
        Some(joined) => joined,
        None => references.get(&symbol)?,
    };
    let uses = reads(
        checker,
        &library.sets,
        &library.array_from_signatures,
        array_constructor_symbol,
        declaration,
        name,
        references,
        source,
    )?;
    Some((uses, aliases))
}

/// The candidate declarations alongside the shared reference inventory.
fn reference_inventory(checker: &mut Checker, nodes: &[P<Node>]) -> ReferenceInventory {
    let mut candidates = Vec::new();
    let references = super::source::reference_inventory(checker, nodes, |node| {
        if node.kind() == Kind::VariableDeclaration {
            candidates.push(node);
        }
    });
    (references, candidates)
}

/// Whole-program decisions a generic declaration cannot make from its body alone.
/// Checker nodes belong to one registration, so only their source identities cross over.
#[derive(Debug, Default)]
pub struct Carried {
    snapshots: HashSet<SourceSpan>,
    skip: HashSet<(Kind, SourceSpan)>,
    live_adds: HashMap<SourceSpan, SourceOffset>,
}

impl Carried {
    fn snapshot(&self, symbol: BindingSymbol, source: &str) -> bool {
        let [declaration] = symbol.declarations() else {
            return false;
        };
        !source::in_active_instance(*declaration, source)
            && mixed_reads::span(*declaration, source)
                .is_some_and(|span| self.snapshots.contains(&span))
    }

    /// Registration visits calls outside the body too. An argument there can be a
    /// skipped iterator read; conversely, the body can add to an enclosing live set.
    pub fn apply(&self, facts: &mut Facts, registered: &[P<Node>], source: &str) {
        if !self.skip.is_empty() {
            facts
                .skip
                .extend(registered.iter().copied().filter(|&node| {
                    !source::in_active_instance(node, source)
                        && mixed_reads::span(node, source)
                            .is_some_and(|span| self.skip.contains(&(node.kind(), span)))
                }));
        }
        facts
            .live_adds
            .extend(self.live_adds.iter().filter_map(|(&span, &set)| {
                (!crate::site::outside_instance_body(span.start, span.end)
                    && crate::site::outside_instance_body(set.0, set.0 + 1))
                .then_some((span, set))
            }));
    }
}

fn collection_families(
    checker: &mut Checker,
    sets: &maps::Declarations,
    maps: &maps::Declarations,
    candidates: &[P<Node>],
    copies: &LexicalAliasCopies,
    references: &HashMap<BindingSymbol, Vec<P<Node>>>,
    targets: CollectionTargets,
) -> CollectionFamilies {
    let mut roots: HashMap<BindingSymbol, (P<Node>, CollectionUses, maps::Collection)> =
        HashMap::default();
    let mut collection_roots: HashMap<BindingSymbol, BindingSymbol> = HashMap::default();
    for declaration in candidates {
        let Some((name, initializer)) = constant(*declaration) else {
            continue;
        };
        let collection = if sets.declared_constructor(checker, initializer).is_some() {
            maps::Collection::Set
        } else if maps.declared_constructor(checker, initializer).is_some() {
            maps::Collection::Map
        } else {
            continue;
        };
        let Some(symbol) = checker.get_symbol_at_location_exported(name) else {
            continue;
        };
        if !matches!(symbol.declarations(), [only] if only == declaration) {
            continue;
        }
        let declarations = match collection {
            maps::Collection::Set => sets,
            maps::Collection::Map => maps,
            maps::Collection::WeakMap => continue,
        };
        let Some((members, uses)) = collection_family(
            checker,
            FamilyProof {
                declarations,
                collection,
                target: targets.of(collection),
            },
            copies,
            references,
            name,
            symbol,
        ) else {
            continue;
        };
        for member in members {
            collection_roots.insert(member, symbol);
        }
        roots.insert(symbol, (*declaration, uses, collection));
    }
    (roots, collection_roots)
}

type CollectionFamilies = (
    HashMap<BindingSymbol, (P<Node>, CollectionUses, maps::Collection)>,
    HashMap<BindingSymbol, BindingSymbol>,
);

fn collection_root(
    checker: &mut Checker,
    collection_roots: &HashMap<BindingSymbol, BindingSymbol>,
    receiver: P<Node>,
) -> Option<BindingSymbol> {
    let symbol = checker.get_symbol_at_location_exported(receiver)?;
    Some(collection_roots.get(&symbol).copied().unwrap_or(symbol))
}

/// Resolves a checked `Map` iterator source through the same collection family and snapshot
/// authority as a `Set`, keeping a changed map out of the snapshot path.
#[allow(clippy::too_many_arguments)]
fn map_walk(
    checker: &mut Checker,
    roots: &HashMap<BindingSymbol, (P<Node>, CollectionUses, maps::Collection)>,
    collection_roots: &HashMap<BindingSymbol, BindingSymbol>,
    records: &records::Records,
    carried: Option<&Carried>,
    source: &str,
    iterator: P<Node>,
    map: P<Node>,
    iteration: MapIteratorKind,
    orders: &mut SnapshotOrders,
) -> Option<Walked> {
    let map_symbol = collection_root(checker, collection_roots, map)?;
    if let Some((allocation, uses, collection)) = roots.get(&map_symbol) {
        if *collection != maps::Collection::Map || !uses.snapshot_at(*allocation, iterator, orders)
        {
            return None;
        }
    } else if !carried.is_some_and(|seed| seed.snapshot(map_symbol, source)) {
        return None;
    }
    let map_ty = crate::check::element_types::type_at(checker, map);
    let kind = records.map_type(checker, map_ty)?;
    let keys = kind.array_element(crate::hir::MapProjection::Keys);
    let values = kind.array_element(crate::hir::MapProjection::Values);
    let entries_shape = match iteration {
        MapIteratorKind::Keys => {
            keys?;
            None
        }
        MapIteratorKind::Values => {
            if kind.null_value {
                return None;
            }
            values?;
            None
        }
        MapIteratorKind::Entries => {
            if kind.null_value {
                return None;
            }
            keys?;
            values?;
            let (_, initializer) = constant(iterator)?;
            let iterator_type = crate::check::element_types::type_at(checker, initializer);
            let pair_type = *crate::type_arguments(checker, iterator_type).first()?;
            if let Some(shape) = records.tuple_shape(pair_type) {
                Some(shape)
            } else if arrays::fixed_pair_element(checker, pair_type).is_some()
                && kind.key == kind.value
            {
                None
            } else {
                return None;
            }
        }
    };
    Some(Walked::Map {
        map,
        iteration,
        entries_shape,
    })
}

/// A directly consumed first step cannot retain or resume the newly acquired
/// iterator. The actual source is observed at this evaluation, not snapshotted
/// across later writes. Collection families still prove the actual allocation
/// and all uses.
fn immediate_reads(
    checker: &mut Checker,
    nodes: &[P<Node>],
    authorities: &ProveAuthorities<'_>,
    families: &CollectionFamilies,
    carried: Option<&Carried>,
    source: &str,
    facts: &mut Facts,
) {
    let library = authorities.library;
    let (roots, collection_roots) = families;
    for &acquisition in nodes {
        if acquisition.kind() != Kind::CallExpression {
            continue;
        }
        let Some(ImmediateTerminal {
            access,
            call,
            terminal,
            read,
        }) = immediate_terminal(checker, &library.sets, acquisition)
        else {
            continue;
        };
        let kind = if iterated_array(checker, &library.array_iterators, acquisition).is_some() {
            ImmediateSource::Array
        } else if let Some(iterated) =
            iterated_collection(checker, &library.sets, &library.maps, acquisition)
        {
            let (receiver, collection) = match &iterated {
                IteratedCollection::Set { receiver, .. } => (*receiver, maps::Collection::Set),
                IteratedCollection::Map { receiver, .. } => (*receiver, maps::Collection::Map),
            };
            let ty = super::element_types::type_at(checker, receiver);
            let kind = match collection {
                maps::Collection::Set => authorities.records.set_type(checker, ty),
                maps::Collection::Map => authorities.records.map_type(checker, ty),
                maps::Collection::WeakMap => None,
            };
            let Some(kind) = kind else { continue };
            let Some(symbol) = collection_root(checker, collection_roots, receiver) else {
                continue;
            };
            if !roots.get(&symbol).map_or_else(
                || carried.is_some_and(|seed| seed.snapshot(symbol, source)),
                |(_, _, actual)| *actual == collection,
            ) {
                continue;
            }
            let value = if read == Read::Value {
                let projection = match iterated {
                    IteratedCollection::Set { pairs: false, .. }
                    | IteratedCollection::Map {
                        iteration: MapIteratorKind::Keys,
                        ..
                    } => Some(crate::hir::MapProjection::Keys),
                    IteratedCollection::Map {
                        iteration: MapIteratorKind::Values,
                        ..
                    } => Some(crate::hir::MapProjection::Values),
                    _ => None,
                };
                match projection {
                    Some(projection) => {
                        if kind.array_element(projection).is_none() {
                            continue;
                        }
                        Some(ImmediateCollectionValue::Projection(projection))
                    }
                    None => {
                        let iterator = checker.get_type_at_location(acquisition);
                        let Some(&pair) = crate::type_arguments(checker, iterator).first() else {
                            continue;
                        };
                        let Some(pair) = authorities.records.pair_element(checker, pair) else {
                            continue;
                        };
                        Some(ImmediateCollectionValue::Pair {
                            pair,
                            set: collection == maps::Collection::Set,
                        })
                    }
                }
            } else {
                None
            };
            ImmediateSource::Collection { value }
        } else {
            continue;
        };
        let Some(acquired) = source_span(acquisition, source) else {
            continue;
        };
        let Some(terminal) = source_span(terminal, source) else {
            continue;
        };
        facts.reads.insert(
            terminal,
            ReadSite::Immediate(ImmediateRead {
                acquisition: acquired,
                source: kind,
                read,
            }),
        );
        facts.skip.extend([access, call]);
        // Array projection facts still register the selected physical array source.
        if matches!(kind, ImmediateSource::Collection { .. }) {
            facts.skip.insert(acquisition);
        }
    }
}

fn source_span(node: P<Node>, source: &str) -> Option<SourceSpan> {
    Some(SourceSpan {
        start: super::views::offset(node, source).ok()?,
        end: node.global_end()?,
    })
}

pub struct ProveAuthorities<'a> {
    pub library: &'a host_registry::LibraryDeclarations,
    pub records: &'a records::Records,
    pub targets: CollectionTargets,
    pub array_constructor_symbol: Option<P<tsrs_ast::Symbol>>,
}

pub fn prove(
    checker: &mut Checker,
    nodes: &[P<Node>],
    authorities: &ProveAuthorities<'_>,
    source: &str,
    carried: Option<&Carried>,
) -> (Facts, Carried) {
    let mut seed = Carried::default();
    let ProveAuthorities {
        library,
        records,
        targets,
        array_constructor_symbol,
    } = *authorities;
    let (sets, maps, arrays) = (&library.sets, &library.maps, &library.array_iterators[..]);
    let mut facts = Facts::default();
    let (references, candidates) = reference_inventory(checker, nodes);
    let copies = lexical_alias_copies(checker, &candidates);
    let families = collection_families(
        checker,
        sets,
        maps,
        &candidates,
        &copies,
        &references,
        targets,
    );
    immediate_reads(
        checker,
        nodes,
        authorities,
        &families,
        carried,
        source,
        &mut facts,
    );
    let (roots, collection_roots) = families;
    let mut snapshot_orders = SnapshotOrders::default();
    // The live sets with an iterator that was proved, and the iterators of each.
    let mut live_iterated: HashMap<P<tsrs_ast::Symbol>, Vec<LiveIterator>> = HashMap::default();
    if carried.is_none() {
        seed.snapshots
            .extend(roots.values().filter_map(|(declaration, uses, _)| {
                uses.unchanged()
                    .then(|| mixed_reads::span(*declaration, source))
                    .flatten()
            }));
    }
    for declaration in &candidates {
        let Some((name, initializer)) = constant(*declaration) else {
            continue;
        };
        let walked = if let Some(iterated) = iterated_collection(checker, sets, maps, initializer) {
            match iterated {
                IteratedCollection::Set {
                    receiver: set,
                    pairs,
                } => {
                    let Some(set_symbol) = collection_root(checker, &collection_roots, set) else {
                        continue;
                    };
                    // Only a snapshot can cross a function boundary (see live_home).
                    let changes =
                        if let Some((set_declaration, uses, collection)) = roots.get(&set_symbol) {
                            if *collection != maps::Collection::Set {
                                continue;
                            }
                            // Keep the existing mutated Set representation
                            // eligibility; order only selects snapshot vs live.
                            if !uses.unchanged()
                                && (!live_home(checker, *set_declaration, *declaration, set)
                                    || uses.adds.iter().any(|call| {
                                        super::views::offset(*call, source).is_err()
                                            || call.global_end().is_none()
                                    }))
                            {
                                continue;
                            }
                            !uses.snapshot_at(*set_declaration, *declaration, &mut snapshot_orders)
                        } else if carried.is_some_and(|seed| seed.snapshot(set_symbol, source)) {
                            false
                        } else {
                            continue;
                        };
                    Walked::Set {
                        set,
                        symbol: set_symbol,
                        changes,
                        pairs,
                    }
                }
                IteratedCollection::Map {
                    receiver: map,
                    iteration,
                } => {
                    let Some(walked) = map_walk(
                        checker,
                        &roots,
                        &collection_roots,
                        records,
                        carried,
                        source,
                        *declaration,
                        map,
                        iteration,
                        &mut snapshot_orders,
                    ) else {
                        continue;
                    };
                    walked
                }
            }
        } else if let Some((array, iteration)) = iterated_array(checker, arrays, initializer) {
            Walked::Array { array, iteration }
        } else {
            continue;
        };
        let Some(symbol) = checker.get_symbol_at_location_exported(name) else {
            continue;
        };
        if !matches!(symbol.declarations(), [only] if only == declaration) {
            continue;
        }
        let Some((uses, aliases)) = iterator_uses(
            checker,
            library,
            array_constructor_symbol,
            &copies,
            &references,
            *declaration,
            name,
            symbol,
            source,
        ) else {
            continue;
        };
        let Ok(start) = super::views::offset(*declaration, source) else {
            continue;
        };
        let plain = !uses.helds.is_empty()
            && match walked {
                Walked::Set { set, .. } => plain_element(checker, set),
                Walked::Map { map, iteration, .. } => plain_map(checker, map, iteration),
                Walked::Array { array, iteration } => match iteration {
                    ArrayIteration::Keys => true,
                    ArrayIteration::Values | ArrayIteration::Entries => {
                        plain_element(checker, array)
                    }
                },
            };
        let iterator_declarations = match walked {
            Walked::Map { .. } => maps,
            Walked::Set { .. } | Walked::Array { .. } => sets,
        };
        let mut results = Vec::new();
        let mut accepted = true;
        let mut seen = HashSet::default();
        for held in &uses.helds {
            let Some(result) = checker.get_symbol_at_location_exported(held.name) else {
                accepted = false;
                break;
            };
            if !seen.insert(result) {
                continue;
            }
            match held_result(
                checker,
                iterator_declarations,
                HeldContext {
                    home: value_flow::running_code(*declaration),
                    plain,
                    helds: &uses.helds,
                    source,
                },
                result,
                &copies,
                &references,
            ) {
                Some(facts) => results.push(facts),
                None => {
                    accepted = false;
                    break;
                }
            }
        }
        if !accepted {
            continue;
        }
        for result in results {
            facts
                .results
                .insert(result.declaration, SourceOffset(start));
            facts.skip.extend(result.skipped);
            result.aliases.install(&mut facts, result.declaration);
            for span in result.assignments {
                facts.result_assignments.insert(span, result.declaration);
            }
            for (span, read) in result.reads {
                facts.result_reads.insert(span, (result.declaration, read));
            }
        }
        facts.declarations.insert(SourceOffset(start));
        aliases.install(&mut facts, SourceOffset(start));
        facts.skip.insert(*declaration);
        // Why the call of an array stays registered: its representation is read from it.
        match walked {
            Walked::Set {
                symbol,
                changes,
                pairs,
                ..
            } => {
                if changes {
                    live_iterated.entry(symbol).or_default().push(LiveIterator {
                        declaration: SourceOffset(start),
                        nexts: uses.nexts.clone(),
                    });
                }
                if pairs {
                    facts.pairs.insert(SourceOffset(start));
                }
                facts.skip.insert(initializer);
            }
            Walked::Map {
                iteration,
                entries_shape,
                ..
            } => {
                if iteration == MapIteratorKind::Entries {
                    facts.map_entries.insert(SourceOffset(start), entries_shape);
                }
                facts.skip.insert(initializer);
            }
            Walked::Array { .. } => {}
        }
        facts.skip.extend(uses.skipped);
        for (span, read) in uses.reads {
            facts.reads.insert(
                span,
                ReadSite::Held {
                    declaration: SourceOffset(start),
                    read,
                },
            );
        }
        for span in uses.loops {
            facts.loops.insert(span, SourceOffset(start));
        }
        for span in uses.consumers {
            facts.consumers.insert(span, SourceOffset(start));
        }
    }
    for (symbol, iterators) in live_iterated {
        let Some((declaration, uses, _)) = roots.get(&symbol) else {
            continue;
        };
        let Ok(set_start) = super::views::offset(*declaration, source) else {
            continue;
        };
        let mut adds = Vec::new();
        for call in &uses.adds {
            let (Ok(start), Some(end)) = (super::views::offset(*call, source), call.global_end())
            else {
                adds.clear();
                break;
            };
            adds.push(SourceSpan { start, end });
        }
        if adds.len() != uses.adds.len() {
            continue;
        }
        facts.live_sets.insert(SourceOffset(set_start));
        facts
            .live_adds
            .extend(adds.into_iter().map(|span| (span, SourceOffset(set_start))));
        for LiveIterator { declaration, nexts } in iterators {
            facts
                .live_iterators
                .insert(declaration, SourceOffset(set_start));
            for next in nexts {
                facts.live_nexts.insert(next, declaration);
            }
        }
    }
    if carried.is_none() {
        seed.skip.extend(
            facts
                .skip
                .iter()
                .filter_map(|&node| Some((node.kind(), mixed_reads::span(node, source)?))),
        );
        seed.live_adds.clone_from(&facts.live_adds);
    }
    (facts, seed)
}

/// Where a set that changes may be declared and iterated: both in the body of one function, so
/// that the lowering holds the log of the set and the position of an iterator in the same scope,
/// and the element is a number, string or boolean that the log can store.
fn live_home(checker: &mut Checker, set: P<Node>, iterator: P<Node>, set_name: P<Node>) -> bool {
    let home = value_flow::running_code(set);
    home.is_some_and(|home| home.kind() != Kind::SourceFile)
        && value_flow::running_code(iterator) == home
        && set
            .parent()
            .and_then(|list| list.parent())
            .and_then(|statement| statement.parent())
            .is_some_and(|block| matches!(block.kind(), Kind::Block))
        && plain_element(checker, set_name)
}

/// An iterator of a set that changes, with its `next` calls.
struct LiveIterator {
    declaration: SourceOffset,
    nexts: Vec<SourceOffset>,
}

/// The checked statement order of each actual block and the final setup
/// boundary of each allocation are settled once, not per iterator/read.
#[derive(Default)]
struct SnapshotOrders {
    blocks: HashMap<P<Node>, value_flow::order::Order>,
    setups: HashMap<P<Node>, Option<SetupBoundary>>,
}

#[derive(Clone, Copy)]
struct SetupBoundary {
    block: P<Node>,
    home: P<Node>,
    last: P<Node>,
}

impl SnapshotOrders {
    fn snapshot_at(
        &mut self,
        allocation: P<Node>,
        iterator: P<Node>,
        mutations: &[P<Node>],
    ) -> bool {
        let setup = if let Some(setup) = self.setups.get(&allocation) {
            *setup
        } else {
            let setup = self.setup_before(allocation, mutations);
            self.setups.insert(allocation, setup);
            setup
        };
        setup.is_some_and(|setup| {
            value_flow::running_code(iterator) == Some(setup.home)
                && value_flow::order::declaration_statement(iterator).is_some_and(|statement| {
                    self.blocks.get(&setup.block).is_some_and(|order| {
                        order.precedes_nested(setup.last, statement) == Some(true)
                    })
                })
        })
    }

    /// Every mutation is an actual statement in a common execution and
    /// before the final setup boundary. A branch envelope is a position,
    /// not a claim that its particular mutation always executes.
    fn setup_before(
        &mut self,
        allocation: P<Node>,
        mutations: &[P<Node>],
    ) -> Option<SetupBoundary> {
        use value_flow::order::{Order, declaration_statement};
        let home = value_flow::running_code(allocation)?;
        if home.kind() == Kind::SourceFile {
            return None;
        }
        let allocation = declaration_statement(allocation)?;
        let block = allocation
            .parent()
            .filter(|block| block.kind() == Kind::Block)?;
        let order = self.blocks.entry(block).or_insert_with(|| {
            let mut order = Order::default();
            order.block(block);
            order
        });
        let mut last = allocation;
        for &mutation in mutations {
            if value_flow::running_code(mutation) != Some(home) {
                return None;
            }
            let statement = mutation
                .parent()
                .filter(|statement| statement.kind() == Kind::ExpressionStatement)?;
            let completed = order.envelope(statement)?;
            if order.precedes(allocation, completed) != Some(true) {
                return None;
            }
            if order.precedes(last, completed)? {
                last = completed;
            }
        }
        Some(SetupBoundary { block, home, last })
    }
}

/// All authenticated collection-family effects. The same census settles
/// the snapshot source for Set and Map and the existing Set live log.
#[derive(Default)]
struct CollectionUses {
    mutations: Vec<P<Node>>,
    /// The calls `s.add(x)`, each a whole statement, for the live log.
    adds: Vec<P<Node>>,
}

impl CollectionUses {
    fn unchanged(&self) -> bool {
        self.mutations.is_empty()
    }

    /// A snapshot at acquisition observes every setup write already made.
    /// A later, repeated, nonlocal or unproved mutation cannot be hidden.
    fn snapshot_at(
        &self,
        allocation: P<Node>,
        iterator: P<Node>,
        orders: &mut SnapshotOrders,
    ) -> bool {
        self.unchanged() || orders.snapshot_at(allocation, iterator, &self.mutations)
    }
}

/// How a checked `Map` iterator projects the map.
#[derive(Clone, Copy, PartialEq, Eq)]
enum MapIteratorKind {
    Keys,
    Values,
    Entries,
}

/// An iterator-producing call of a checked collection and what it projects.
enum IteratedCollection {
    Set {
        receiver: P<Node>,
        pairs: bool,
    },
    Map {
        receiver: P<Node>,
        iteration: MapIteratorKind,
    },
}

/// The collection an iterator-producing call `s.values()`, `s.keys()`, `s.entries()`,
/// `m.values()`, `m.keys()` or `m.entries()` of the default library's `Set` or `Map` is made from.
fn iterated_collection(
    checker: &mut Checker,
    sets: &maps::Declarations,
    maps: &maps::Declarations,
    call: P<Node>,
) -> Option<IteratedCollection> {
    if call.kind() != Kind::CallExpression || !call.arguments().is_empty() {
        return None;
    }
    let callee = call
        .expression()
        .filter(|callee| callee.kind() == Kind::PropertyAccessExpression)?;
    let member = callee.as_property_access_expression();
    if member.expression().kind() != Kind::Identifier
        || member.question_dot_token().is_some()
        || call.as_call_expression().question_dot_token().is_some()
    {
        return None;
    }
    let symbol = checker.get_symbol_at_location_exported(member.name())?;
    let [declaration] = symbol.declarations() else {
        return None;
    };
    let resolved = checker
        .get_resolved_signature_exported(call)
        .declaration()?;
    if resolved != *declaration {
        return None;
    }
    let receiver = member.expression();
    if sets.projection(declaration).is_some() {
        Some(IteratedCollection::Set {
            receiver,
            pairs: false,
        })
    } else if sets.is_entries(declaration) {
        Some(IteratedCollection::Set {
            receiver,
            pairs: true,
        })
    } else if let Some(projection) = maps.projection(declaration) {
        Some(IteratedCollection::Map {
            receiver,
            iteration: match projection {
                crate::hir::MapProjection::Keys => MapIteratorKind::Keys,
                crate::hir::MapProjection::Values => MapIteratorKind::Values,
            },
        })
    } else if maps.is_entries(declaration) {
        Some(IteratedCollection::Map {
            receiver,
            iteration: MapIteratorKind::Entries,
        })
    } else {
        None
    }
}

/// What an iterator walks.
#[derive(Clone, Copy)]
enum Walked {
    Set {
        set: P<Node>,
        symbol: BindingSymbol,
        changes: bool,
        pairs: bool,
    },
    Map {
        map: P<Node>,
        iteration: MapIteratorKind,
        entries_shape: Option<crate::hir::ShapeId>,
    },
    /// An array, which is read live by every step.
    Array {
        array: P<Node>,
        iteration: ArrayIteration,
    },
}

/// The array a `keys()`, `values()` or `entries()` call of the default library is made from.
fn iterated_array(
    checker: &mut Checker,
    arrays: &[(P<Node>, ArrayIteration)],
    call: P<Node>,
) -> Option<(P<Node>, ArrayIteration)> {
    if call.kind() != Kind::CallExpression
        || !call.arguments().is_empty()
        || call.as_call_expression().question_dot_token().is_some()
    {
        return None;
    }
    let callee = call
        .expression()
        .filter(|callee| callee.kind() == Kind::PropertyAccessExpression)?;
    let member = callee.as_property_access_expression();
    if member.question_dot_token().is_some() {
        return None;
    }
    let resolved = checker
        .get_resolved_signature_exported(call)
        .declaration()?;
    let &(_, iteration) = arrays.iter().find(|(method, _)| *method == resolved)?;
    let symbol = checker.get_symbol_at_location_exported(member.name())?;
    (symbol.declarations() == [resolved]).then(|| (member.expression(), iteration))
}

/// Whether every reference of the collection (declared by `name`) is one the lowering
/// expresses, and whether one of them changes it.
fn collection_use(
    checker: &mut Checker,
    declarations: &maps::Declarations,
    collection: maps::Collection,
    name: P<Node>,
    references: Option<&Vec<P<Node>>>,
    copy_reads: &HashSet<P<Node>>,
) -> Option<CollectionUses> {
    let mut found = CollectionUses::default();
    for reference in references? {
        if *reference == name || copy_reads.contains(reference) {
            continue;
        }
        match sink(*reference) {
            Sink::Member(access) => {
                if super::is_written(access) {
                    return None;
                }
                let member = access.as_property_access_expression();
                let symbol = checker.get_symbol_at_location_exported(member.name())?;
                let [declaration] = symbol.declarations() else {
                    return None;
                };
                if declarations.is_size(declaration)
                    || declarations.is_has(declaration)
                    || collection == maps::Collection::Map && declarations.is_get(declaration)
                    || declarations.projection(declaration).is_some()
                    || declarations.is_entries(declaration)
                {
                    continue;
                }
                let Sink::Callee(call) = sink(access) else {
                    return None;
                };
                if call.kind() != Kind::CallExpression
                    || member.question_dot_token().is_some()
                    || call.as_call_expression().question_dot_token().is_some()
                {
                    return None;
                }
                let statement = call
                    .parent()
                    .is_some_and(|statement| statement.kind() == Kind::ExpressionStatement);
                if declarations.is_delete(declaration) || declarations.is_clear(declaration) {
                    found.mutations.push(call);
                } else if collection == maps::Collection::Set
                    && declarations.is_add(declaration)
                    && statement
                {
                    found.mutations.push(call);
                    found.adds.push(call);
                } else if collection == maps::Collection::Map
                    && declarations.is_insert(*declaration)
                    && statement
                {
                    found.mutations.push(call);
                } else {
                    return None;
                }
            }
            Sink::Iterated(_) | Sink::Spread(_) => {}
            _ => return None,
        }
    }
    Some(found)
}

/// Authenticate the actual standard iterator method and selected signature.
fn checked_next(
    checker: &mut Checker,
    sets: &maps::Declarations,
    access: P<Node>,
) -> Option<P<Node>> {
    let Sink::Callee(call) = sink(access) else {
        return None;
    };
    if access
        .as_property_access_expression()
        .question_dot_token()
        .is_some()
        || call.kind() != Kind::CallExpression
        || !call.arguments().is_empty()
    {
        return None;
    }
    let next = super::called_body::declared_symbol(checker, access)?;
    (!next.declarations().is_empty()
        && next.declarations().iter().all(|d| sets.is_iterator_next(d))
        && checker
            .get_resolved_signature_exported(call)
            .declaration()
            .is_some_and(|d| sets.is_iterator_next(&d)))
    .then_some(call)
}

pub(super) struct ImmediateTerminal {
    access: P<Node>,
    call: P<Node>,
    pub(super) terminal: P<Node>,
    pub(super) read: Read,
}

/// The selected immediate terminal is the same whether its consumer wants
/// completion, a value, or an existing canonical first-key representation.
pub(super) fn immediate_terminal(
    checker: &mut Checker,
    sets: &maps::Declarations,
    acquisition: P<Node>,
) -> Option<ImmediateTerminal> {
    let Sink::Member(access) = sink(acquisition) else {
        return None;
    };
    let call = checked_next(checker, sets, access)?;
    let parent = call.parent()?;
    let (terminal, read) = next_result_read(checker, sets, call, parent)?;
    if read == Read::Discarded
        || call.as_call_expression().question_dot_token().is_some()
        || terminal
            .as_property_access_expression()
            .question_dot_token()
            .is_some()
    {
        return None;
    }
    Some(ImmediateTerminal {
        access,
        call,
        terminal,
        read,
    })
}

/// The checked result property, independent of whether the source cursor is kept.
fn next_result_read(
    checker: &mut Checker,
    sets: &maps::Declarations,
    call: P<Node>,
    parent: P<Node>,
) -> Option<(P<Node>, Read)> {
    if parent.kind() == Kind::ExpressionStatement {
        return Some((call, Read::Discarded));
    }
    if parent.kind() != Kind::PropertyAccessExpression
        || parent.as_property_access_expression().expression() != call
        || super::is_written(parent)
        || is_called(parent)
    {
        return None;
    }
    let property = super::called_body::declared_symbol(checker, parent)?;
    let declarations = property.declarations();
    if declarations.is_empty() {
        return None;
    }
    if declarations.iter().all(|d| sets.is_iterator_done(d)) {
        Some((parent, Read::Done))
    } else if declarations.iter().all(|d| sets.is_iterator_value(d)) {
        Some((parent, Read::Value))
    } else {
        None
    }
}

/// The `next()` reads of an iterator and the loops or consumers that take the rest of an array
/// iterator, or `None` when one of its references is anything else.
#[allow(clippy::too_many_arguments)]
fn reads(
    checker: &mut Checker,
    sets: &maps::Declarations,
    array_from_signatures: &[P<Node>],
    array_constructor_symbol: Option<P<tsrs_ast::Symbol>>,
    declaration: P<Node>,
    name: P<Node>,
    references: &[P<Node>],
    source: &str,
) -> Option<Uses> {
    let home = value_flow::running_code(declaration)?;
    // A module-level declaration has one binding per declarator in the lowering's tables.
    if home.kind() == Kind::SourceFile {
        return None;
    }
    let home = Some(home);
    let mut found = Vec::new();
    let mut skipped = Vec::new();
    let mut helds = Vec::new();
    let mut nexts = Vec::new();
    let mut loops = Vec::new();
    let mut consumers = Vec::new();
    for reference in references {
        if *reference == name {
            continue;
        }
        if value_flow::running_code(*reference) != home {
            return None;
        }
        match sink(*reference) {
            Sink::Member(access) => {
                let call = checked_next(checker, sets, access)?;
                nexts.push(SourceOffset(
                    super::views::offset(access.as_property_access_expression().name(), source)
                        .ok()?,
                ));
                // What the result is used as.
                let parent = call.parent()?;
                if let Some(held) = held_call(call, parent) {
                    skipped.extend([*reference, access, call]);
                    helds.push(held);
                    continue;
                }
                let (outer, read) = next_result_read(checker, sets, call, parent)?;
                let start = super::views::offset(outer, source).ok()?;
                let end = outer.global_end()?;
                skipped.extend([*reference, access, call]);
                found.push((SourceSpan { start, end }, read));
            }
            Sink::Iterated(loop_node)
                if loop_node.kind() == Kind::ForOfStatement
                    && loop_node
                        .as_for_in_or_of_statement()
                        .await_modifier()
                        .is_none()
                    && loop_node.as_for_in_or_of_statement().expression() == *reference =>
            {
                skipped.push(*reference);
                let start = super::views::offset(*reference, source).ok()?;
                let end = reference.global_end()?;
                loops.push(SourceSpan { start, end });
            }
            Sink::Spread(spread)
                if spread.expression() == Some(*reference)
                    && spread.parent().is_some_and(|container| {
                        container.kind() == Kind::ArrayLiteralExpression
                            || container.kind() == Kind::CallExpression
                    }) =>
            {
                skipped.push(*reference);
                let start = super::views::offset(*reference, source).ok()?;
                let end = reference.global_end()?;
                consumers.push(SourceSpan { start, end });
            }
            Sink::Argument(parent)
                if parent.arguments().len() == 1 && parent.arguments()[0] == *reference =>
            {
                let accepted = if parent.kind() == Kind::CallExpression {
                    is_array_from_call(
                        checker,
                        parent,
                        array_from_signatures,
                        array_constructor_symbol,
                    )
                } else if parent.kind() == Kind::NewExpression {
                    sets.declared_constructor(checker, parent).is_some()
                } else {
                    false
                };
                if !accepted {
                    return None;
                }
                skipped.push(*reference);
                let start = super::views::offset(*reference, source).ok()?;
                let end = reference.global_end()?;
                consumers.push(SourceSpan { start, end });
            }
            _ => return None,
        }
    }
    Some(Uses {
        nexts,
        skipped,
        reads: found,
        helds,
        loops,
        consumers,
    })
}

/// Whether `call` is the default library's `Array.from` over one argument.
pub(super) fn is_array_from_call(
    checker: &mut Checker,
    call: P<Node>,
    array_from_signatures: &[P<Node>],
    array_constructor_symbol: Option<P<tsrs_ast::Symbol>>,
) -> bool {
    let Some(array_constructor_symbol) = array_constructor_symbol else {
        return false;
    };
    let Some(callee) = call.expression() else {
        return false;
    };
    if callee.kind() != Kind::PropertyAccessExpression {
        return false;
    }
    let member = callee.as_property_access_expression();
    let receiver = member.expression();
    if receiver.kind() != Kind::Identifier
        || checker.get_symbol_at_location_exported(receiver) != Some(array_constructor_symbol)
    {
        return false;
    }
    let Some(symbol) = checker.get_symbol_at_location_exported(member.name()) else {
        return false;
    };
    if symbol.declarations().is_empty()
        || !symbol
            .declarations()
            .iter()
            .all(|d| array_from_signatures.contains(d))
    {
        return false;
    }
    checker
        .get_resolved_signature_exported(call)
        .declaration()
        .is_some_and(|d| array_from_signatures.contains(&d))
}

/// Whether the expression is called or tagged, which makes its value a function to call.
fn is_called(node: P<Node>) -> bool {
    node.parent().is_some_and(|parent| match parent.kind() {
        Kind::CallExpression => parent.expression() == Some(node),
        Kind::TaggedTemplateExpression => parent.as_tagged_template_expression().tag == node,
        _ => false,
    })
}

/// `let r = it.next()` or the statement `r = it.next();`, which keeps the result of the call.
fn held_call(call: P<Node>, parent: P<Node>) -> Option<Held> {
    match parent.kind() {
        Kind::VariableDeclaration => {
            let lexical = tsrs_ast::is_var_const(parent)
                || parent
                    .parent()
                    .is_some_and(|list| list.flags().intersects(tsrs_ast::NodeFlags::Let));
            let (name, _) = constant_or_let(parent, lexical)?;
            (parent.initializer() == Some(call)).then_some(Held {
                name,
                site: parent,
                declaration: true,
            })
        }
        Kind::BinaryExpression => {
            let binary = parent.as_binary_expression();
            let target = binary.left();
            (binary.operator_token().kind() == Kind::EqualsToken
                && binary.right() == call
                && target.kind() == Kind::Identifier
                && parent
                    .parent()
                    .is_some_and(|statement| statement.kind() == Kind::ExpressionStatement))
            .then_some(Held {
                name: target,
                site: parent,
                declaration: false,
            })
        }
        _ => None,
    }
}

/// The name and initializer of a declaration of a statement that is neither exported nor ambient.
fn constant_or_let(declaration: P<Node>, lexical: bool) -> Option<(P<Node>, P<Node>)> {
    if !lexical {
        return None;
    }
    let name = declaration
        .name()
        .filter(|n| n.kind() == Kind::Identifier)?;
    let initializer = declaration.initializer()?;
    let statement = declaration.parent().and_then(|list| list.parent())?;
    if statement
        .modifier_flags()
        .intersects(ModifierFlags::Export | ModifierFlags::Ambient)
    {
        return None;
    }
    Some((name, initializer))
}

struct HeldContext<'a> {
    home: Option<P<Node>>,
    /// Whether the element is one a result variable can start from.
    plain: bool,
    helds: &'a [Held],
    source: &'a str,
}

/// The element type of the set is one of the three primitives the lowering can start a result
/// binding for, before the walk has produced a value.
fn plain_element(checker: &mut Checker, set: P<Node>) -> bool {
    let ty = crate::check::element_types::type_at(checker, set);
    let [element] = crate::type_arguments(checker, ty) else {
        return false;
    };
    plain_type(*element)
}

/// Whether an element type is one of the three primitives a held result can start from.
fn plain_type(element: P<Type>) -> bool {
    let members = if element.flags() == TypeFlags::Union {
        element.types().to_vec()
    } else {
        vec![element]
    };
    let family = |ty: &P<Type>| {
        let flags = ty.flags();
        if flags.intersects(TypeFlags::NumberLike) && !flags.intersects(TypeFlags::BigIntLike) {
            Some(0)
        } else if flags.intersects(TypeFlags::StringLike) {
            Some(1)
        } else if flags.intersects(TypeFlags::BooleanLike) {
            Some(2)
        } else {
            None
        }
    };
    let Some(first) = members.first().and_then(family) else {
        return false;
    };
    members.iter().all(|member| {
        family(member) == Some(first) && !member.flags().intersects(TypeFlags::Intersection)
    })
}

/// Whether a checked `Map` iterator's result can start a held result binding.
fn plain_map(checker: &mut Checker, map: P<Node>, iteration: MapIteratorKind) -> bool {
    let ty = crate::check::element_types::type_at(checker, map);
    let arguments = crate::type_arguments(checker, ty).to_vec();
    let [key, value] = arguments.as_slice() else {
        return false;
    };
    match iteration {
        MapIteratorKind::Keys => plain_type(*key),
        MapIteratorKind::Values => plain_type(*value),
        MapIteratorKind::Entries => plain_type(*key) && plain_type(*value),
    }
}

/// A result variable all of whose references the lowering can express, fed only by `iterator`.
fn held_result(
    checker: &mut Checker,
    sets: &maps::Declarations,
    context: HeldContext<'_>,
    result: P<tsrs_ast::Symbol>,
    copies: &LexicalAliasCopies,
    references: &HashMap<BindingSymbol, Vec<P<Node>>>,
) -> Option<ResultFacts> {
    let [declaration] = result.declarations() else {
        return None;
    };
    let declared = context
        .helds
        .iter()
        .find(|held| held.declaration && held.site == *declaration)?;
    if value_flow::running_code(*declaration) != context.home || !context.plain {
        return None;
    }
    let (joined, aliases) = held_family(
        checker,
        copies,
        references,
        declared.name,
        result,
        context.source,
    )?;
    let references = match &joined {
        Some(joined) => joined,
        None => references.get(&result)?,
    };
    let mut skipped = vec![*declaration, declared.name];
    let mut assignments = Vec::new();
    let mut reads = Vec::new();
    for reference in references {
        if *reference == declared.name {
            continue;
        }
        if value_flow::running_code(*reference) != context.home {
            return None;
        }
        let parent = reference.parent()?;
        if parent.kind() == Kind::BinaryExpression {
            // `r = it.next();` where the call is a held call of this iterator. A second name would
            // keep the result that `r` held before.
            if joined.is_some() {
                return None;
            }
            let assignment = context
                .helds
                .iter()
                .find(|held| !held.declaration && held.site == parent && held.name == *reference)?;
            skipped.extend([*reference, assignment.site]);
            let start = super::views::offset(parent, context.source).ok()?;
            let end = parent.global_end()?;
            assignments.push(SourceSpan { start, end });
            continue;
        }
        if parent.kind() != Kind::PropertyAccessExpression
            || parent.as_property_access_expression().expression() != *reference
            || parent
                .as_property_access_expression()
                .question_dot_token()
                .is_some()
            || super::is_written(parent)
            || is_called(parent)
        {
            return None;
        }
        let property = super::called_body::declared_symbol(checker, parent)?;
        let declarations = property.declarations();
        if declarations.is_empty() {
            return None;
        }
        let read = if declarations.iter().all(|d| sets.is_iterator_done(d)) {
            ResultRead::Done
        } else if declarations.iter().all(|d| sets.is_iterator_value(d)) {
            let ty = crate::check::element_types::type_at(checker, parent);
            if nullability::is_undefined(ty) {
                ResultRead::Undefined
            } else if ty.flags().intersects(TypeFlags::Any | TypeFlags::Unknown) {
                return None;
            } else if nullability::may_be_undefined(ty) {
                ResultRead::Maybe
            } else {
                ResultRead::Value
            }
        } else {
            return None;
        };
        skipped.push(*reference);
        let start = super::views::offset(parent, context.source).ok()?;
        let end = parent.global_end()?;
        reads.push((SourceSpan { start, end }, read));
    }
    Some(ResultFacts {
        aliases,
        skipped,
        declaration: SourceOffset(super::views::offset(*declaration, context.source).ok()?),
        assignments,
        reads,
    })
}
