//! The types a value is held as where it goes, for the checks that compare them with its own:
//! a function held under another signature, and a Promise held under another value type. One
//! list of the ways, so that a way one check follows is not one the other misses.

pub mod bigint;

use super::*;
use crate::check::function_tags::same_signature;
use crate::check::member_writes::{MemberWrite, member_write};
use crate::check::method_values::shorthand_context;
use crate::check::registration::SymbolAt as _;
use crate::check::value_flow::{
    Origin, Sink, conditional_arms, enclosing_function, is_generator, origin, sink,
};
use crate::wrappers::{self, is_outer_expression};

/// A value of type `value` is held as a `holder`.
pub struct Held {
    /// Whether the value is a function written here.
    pub(super) written: bool,
    pub value: P<Type>,
    pub holder: P<Type>,
    /// Whether `holder` is the type inferred for several values where another type says what the
    /// value is held as. A function takes that one's signature; a Promise is read through either.
    pub(super) beside: bool,
    /// Whether `holder` is a type inferred for the value and what it is joined with, and not one
    /// the place already states.
    pub(super) joined: bool,
    pub(super) layout: LayoutHolder,
}

/// Whether a holder actually receives the source object, rather than a copy of its fields.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum LayoutHolder {
    Destination,
    Copied,
    /// The inferred type of a choice that must exist before the fields can be copied.
    Intermediate,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CopyPath {
    Outside,
    Direct,
    Inside,
}

#[derive(Clone, Copy)]
pub struct ContextHolder {
    ty: P<Type>,
    beside: bool,
    layout: LayoutHolder,
}

/// The answers of `contexts`, kept for the pass that asks: what an operand of a choice is held
/// as is built from what the choice is, so a chain of n would otherwise ask about every link
/// above each link again.
#[derive(Default)]
pub struct Holders {
    contexts: HashMap<P<Node>, std::rc::Rc<[ContextHolder]>>,
    paths: HashMap<P<Node>, CopyPath>,
}

impl Holders {
    fn copy_path(&mut self, node: P<Node>) -> CopyPath {
        let parent = match sink(node) {
            Sink::ObjectSpread(_) => return CopyPath::Direct,
            Sink::Through(parent) => parent,
            _ => return CopyPath::Outside,
        };
        if let Some(&path) = self.paths.get(&node) {
            return path;
        }
        let path = match self.copy_path(parent) {
            CopyPath::Direct
                if is_outer_expression(parent, wrappers::TYPED)
                    || conditional_arms(parent).is_some() =>
            {
                CopyPath::Direct
            }
            CopyPath::Direct | CopyPath::Inside => CopyPath::Inside,
            CopyPath::Outside => CopyPath::Outside,
        };
        self.paths.insert(node, path);
        path
    }
}

/// Which members of a union a value held as it can be.
pub enum UnionArms {
    /// The members that take the value by themselves; never empty.
    Alone(Vec<P<Type>>),
    /// Only the union as a whole takes it, as `{ k: "a" | "b" }` held as
    /// `{ k: "a" } | { k: "b" }`: it can be any of them.
    Whole,
    /// Neither a member nor the union takes it.
    Nowhere,
}

/// The one answer to which of `members`, the members of `union` a consumer asks about, a value of
/// type `value` can be. A consumer splits a union `value` itself first. What it does with several
/// members is its own; `Whole` is never "none of them".
pub fn union_arms(
    checker: &mut Checker,
    value: P<Type>,
    union: P<Type>,
    members: &[P<Type>],
) -> UnionArms {
    let alone: Vec<_> = members
        .iter()
        .copied()
        .filter(|&member| checker.is_type_assignable_to_exported(value, member))
        .collect();
    if !alone.is_empty() {
        UnionArms::Alone(alone)
    } else if checker.is_type_assignable_to_exported(value, union) {
        UnionArms::Whole
    } else {
        UnionArms::Nowhere
    }
}

/// Whether a declaration in `declared`, the project's nodes, declares `ty`.
pub(super) fn declares(declared: &HashSet<P<Node>>, ty: P<Type>) -> bool {
    ty.symbol().is_some_and(|symbol| {
        symbol
            .declarations()
            .iter()
            .any(|declaration| declared.contains(declaration))
    })
}

/// The type arguments of a value's type and of its holder's, each as a value and the type it is
/// held as, where a position means the same in both: one declaration, or two of the library's.
/// `None` elsewhere, where only the members say what is held as what. Every element of a tuple
/// goes to the first argument of a holder that is no tuple.
pub(super) fn held_arguments(
    checker: &mut Checker,
    value: P<Type>,
    holder: P<Type>,
    declared: &HashSet<P<Node>>,
) -> Option<Vec<(P<Type>, P<Type>)>> {
    let reference = |ty: P<Type>| ty.object_flags().intersects(ObjectFlags::Reference);
    if !reference(value)
        || !reference(holder)
        || value.target() != holder.target()
            && (declares(declared, value) || declares(declared, holder))
    {
        return None;
    }
    let held = crate::type_arguments(checker, value).to_vec();
    let taken = crate::type_arguments(checker, holder).to_vec();
    Some(match taken.first() {
        Some(&first)
            if tsrs_checker::is_tuple_type_exported(value)
                && !tsrs_checker::is_tuple_type_exported(holder) =>
        {
            held.into_iter().map(|item| (item, first)).collect()
        }
        _ => held.into_iter().zip(taken).collect(),
    })
}

/// The members of an object held as another, as the types each is held as: a property as the
/// holder's of its name, and whatever an index signature of the holder reads as that signature's.
pub(super) fn held_members(
    checker: &mut Checker,
    value: P<Type>,
    holder: P<Type>,
) -> Vec<(P<Type>, P<Type>)> {
    let mut parts = Vec::new();
    for member in checker.get_properties_of_type_exported(holder).to_vec() {
        let Some(own) = checker.get_property_of_type_exported(value, member.name()) else {
            continue;
        };
        if own != member {
            let own = crate::check::element_types::symbol_type(checker, own);
            let member = crate::check::element_types::symbol_type(checker, member);
            parts.push((own, member));
        }
    }
    for index in checker.get_index_infos_of_type_exported(holder) {
        for own in checker.get_index_infos_of_type_exported(value) {
            parts.push((own.value_type(), index.value_type()));
        }
        for own in checker.get_properties_of_type_exported(value).to_vec() {
            let own = crate::check::element_types::symbol_type(checker, own);
            parts.push((own, index.value_type()));
        }
    }
    parts
}

/// The parts of the calls of a function value held as another type, each as a value and the type
/// it is held as.
#[derive(Default)]
pub(super) struct HeldCalls {
    /// The holder's parameter as the value's own.
    pub(super) passed: Vec<(P<Type>, P<Type>)>,
    /// The value's result as the holder's.
    pub(super) returned: Vec<(P<Type>, P<Type>)>,
}

/// What calls pass and get back when a function of type `value` is held as a `holder`, for every
/// pair of their signatures.
pub(super) fn held_calls(checker: &mut Checker, value: P<Type>, holder: P<Type>) -> HeldCalls {
    let mut parts = HeldCalls::default();
    let kind = SignatureKind::Call;
    let given = checker
        .get_signatures_of_type_exported(value, kind)
        .to_vec();
    let taken = checker
        .get_signatures_of_type_exported(holder, kind)
        .to_vec();
    for &given in &given {
        for &taken in &taken {
            let returned = checker.get_return_type_of_signature_exported(given);
            let expected = checker.get_return_type_of_signature_exported(taken);
            parts.returned.push((returned, expected));
            for at in 0..crate::check::signature_positions::shared(checker, given, taken) {
                let own = checker.get_type_at_position_exported(given, at);
                let passed = checker.get_type_at_position_exported(taken, at);
                parts.passed.push((passed, own));
            }
        }
    }
    parts
}

/// Whether what `held_expression` hands on from `node` is the value of `node` itself, and not the
/// elements of it.
pub fn hands_own_value(node: P<Node>) -> bool {
    !matches!(sink(node), Sink::Spread(_))
}

/// What the expression `node` hands its value, or what a spread of it hands on, to.
pub fn held_expression(checker: &mut Checker, known: &mut Holders, node: P<Node>) -> Vec<Held> {
    if let Sink::Spread(spread) = sink(node) {
        let joined = spread
            .parent()
            .is_some_and(|parent| parent.kind() == Kind::ArrayLiteralExpression);
        let mut held = held_spread(checker, known, node, spread);
        held.iter_mut().for_each(|held| held.joined = joined);
        return held;
    }
    let holders = context_holders(checker, known, node);
    if holders.is_empty() {
        return Vec::new();
    }
    let written = crate::check::value_methods::is_function_expression(checker, node);
    let value = checker.type_at(node);
    let stated = checker.get_contextual_type_exported(node, ContextFlags::None);
    // What a function's written signatures answer is stated, not joined from several values.
    let signed = match sink(node) {
        Sink::Returned(Some(function)) => written_signatures(checker, function),
        Sink::Yielded { expression, .. } => enclosing_function(expression)
            .is_some_and(|function| written_signatures(checker, function)),
        _ => false,
    };
    holders
        .into_iter()
        .map(|context| Held {
            written,
            value,
            holder: context.ty,
            beside: context.beside,
            joined: !signed && stated != Some(context.ty),
            layout: context.layout,
        })
        .collect()
}

/// What `node` hands to a holder that no expression of its own reaches: `{ name }`, the names of
/// a destructuring declaration that is annotated or has defaults, and the values of `Object.assign`.
pub fn held_parts(checker: &mut Checker, known: &mut Holders, node: P<Node>) -> Vec<Held> {
    let mut held = Vec::new();
    match node.kind() {
        Kind::ShorthandPropertyAssignment => held_shorthand(checker, known, node, &mut held),
        // An annotation types each name by itself, and a default joins its own type to the one of
        // the value read, which TypeScript may then drop from the union.
        Kind::VariableDeclaration
            if node.name().is_some_and(|pattern| {
                node.type_node().is_some() && node.initializer().is_some() || has_default(pattern)
            }) =>
        {
            if let Some(pattern) = node.name() {
                let from = match node.initializer() {
                    Some(value) => checker.type_at(value),
                    None => checker.type_at(pattern),
                };
                held_elements(checker, pattern, from, &mut held);
            }
        }
        _ => {
            if let Some(MemberWrite::Assign { target, properties }) = member_write(checker, node) {
                let target = checker.type_at(target);
                for (name, value) in properties {
                    let Some(member) = checker.get_property_of_type_exported(target, &name) else {
                        continue;
                    };
                    let holder = crate::check::element_types::symbol_type(checker, member);
                    let written =
                        crate::check::value_methods::is_function_expression(checker, value);
                    let value = checker.type_at(value);
                    held.push(Held {
                        written,
                        value,
                        holder,
                        beside: false,
                        joined: false,
                        layout: LayoutHolder::Destination,
                    });
                }
            }
        }
    }
    if !held.is_empty() && known.copy_path(node) != CopyPath::Outside {
        for part in &mut held {
            part.layout = LayoutHolder::Copied;
        }
    }
    held
}

/// The type that holds the function written at `node`, which says which signature it is made as.
pub struct FunctionHolder {
    pub ty: P<Type>,
    /// Whether `ty` only checks the function: a `satisfies` type where no place the value goes to
    /// expects a function. TypeScript then keeps the function's own type for the value.
    pub(super) checks_only: bool,
}

/// The one answer to which type holds a written function (`read_holder`: a declared one that is read). Every consumer asks it, since two that
/// disagree make an object of one signature and call it through another. It is the type the place
/// the value goes to expects, past what passes the value on: `satisfies` is type only, so its
/// contextual type, which TypeScript types the function by, does not say where the value goes.
pub fn function_holder(checker: &mut Checker, node: P<Node>) -> Option<FunctionHolder> {
    let (place, satisfied) = passed_on(node);
    if place != node
        && let Some(expected) = checker.get_contextual_type_exported(place, ContextFlags::None)
        && takes_call(checker, expected)
    {
        return Some(FunctionHolder {
            ty: expected,
            checks_only: false,
        });
    }
    checker
        .get_contextual_type_exported(node, ContextFlags::None)
        .map(|ty| FunctionHolder {
            ty,
            checks_only: satisfied,
        })
}

/// The type expected where a declared function is read: what `function_holder` answers. A
/// `satisfies` that only checks the read holds it only where it names the function's own
/// signature, as an annotation would; elsewhere the value keeps its own.
pub(super) fn read_holder(checker: &mut Checker, node: P<Node>) -> Option<P<Type>> {
    let holder = function_holder(checker, node)?;
    if !holder.checks_only {
        return Some(holder.ty);
    }
    let own = checker.type_at(node);
    same_signature(checker, own, holder.ty).then_some(holder.ty)
}

/// Whether the function value at `node` is expected, somewhere under a `satisfies`, as a signature
/// other than its own. The type TypeScript expects there may come from the `satisfies`, which it
/// records nowhere the value goes, so no later step would know which signature made it.
pub(super) fn typed_by_an_enclosing_check(checker: &mut Checker, node: P<Node>) -> bool {
    let place = passed_on(node).0;
    // Why any ancestor: a `satisfies` types only what is under it. Why not the forms that hand its
    // type down: one left out of such a list is accepted.
    let mut ancestors = std::iter::successors(place.parent(), |node| node.parent());
    if !ancestors.any(|node| node.kind() == Kind::SatisfiesExpression) {
        return false;
    }
    let context = match shorthand_context(checker, place) {
        Some(property) => property,
        None => checker.get_contextual_type_exported(place, ContextFlags::None),
    };
    let Some(context) = context else {
        return false;
    };
    let own = checker.type_at(node);
    takes_call(checker, context) && !same_signature(checker, own, context)
}

/// The outermost node that passes the value of `node` on without asserting its type, and whether
/// a `satisfies` is among the steps to it.
fn passed_on(node: P<Node>) -> (P<Node>, bool) {
    let mut place = node;
    let mut satisfied = false;
    while let Sink::Through(parent) = sink(place)
        && !matches!(
            parent.kind(),
            Kind::AsExpression | Kind::TypeAssertionExpression
        )
    {
        satisfied |= parent.kind() == Kind::SatisfiesExpression;
        place = parent;
    }
    (place, satisfied)
}

/// Whether `ty`, or a member of it, is called.
pub(super) fn takes_call(checker: &mut Checker, ty: P<Type>) -> bool {
    let parts = if ty.flags().intersects(TypeFlags::Union) {
        ty.types().to_vec()
    } else {
        vec![ty]
    };
    parts.into_iter().any(|part| {
        !checker
            .get_signatures_of_type_exported(part, SignatureKind::Call)
            .is_empty()
    })
}

/// The types the value of `node` is stored or passed as, where it is not read only: the
/// contextual type, and where TypeScript infers one type for several values, that one.
pub(super) fn contexts(
    checker: &mut Checker,
    known: &mut Holders,
    node: P<Node>,
) -> Vec<(P<Type>, bool)> {
    context_holders(checker, known, node)
        .into_iter()
        .map(|holder| (holder.ty, holder.beside))
        .collect()
}

fn context_holders(
    checker: &mut Checker,
    known: &mut Holders,
    node: P<Node>,
) -> Vec<ContextHolder> {
    if let Some(holders) = known.contexts.get(&node) {
        return holders.to_vec();
    }
    let holders = holders_of(checker, known, node);
    known.contexts.insert(node, holders.as_slice().into());
    holders
}

fn holders_of(checker: &mut Checker, known: &mut Holders, node: P<Node>) -> Vec<ContextHolder> {
    let destination = sink(node);
    // Why not ask for the contextual type of an operand: TypeScript types the right one of
    // `||` by the left one, which it is not stored as. The whole expression owns its holders.
    // A nested choice's contextual type can walk this same chain again; do not ask for an
    // answer we would discard. Assertions still use their operand's own contextual type.
    if let Sink::Through(parent) = &destination
        && !matches!(
            parent.kind(),
            Kind::AsExpression | Kind::TypeAssertionExpression
        )
    {
        let parent = *parent;
        let mut holders = context_holders(checker, known, parent);
        let choice = matches!(origin(parent), Origin::Either(..));
        if holders.is_empty() || choice {
            let inferred = checker.type_at(parent);
            let beside = holders.iter().any(|holder| stated_type(checker, holder.ty));
            let layout = match known.copy_path(parent) {
                CopyPath::Outside => LayoutHolder::Destination,
                CopyPath::Direct if choice && conditional_arms(parent).is_some() => {
                    LayoutHolder::Copied
                }
                CopyPath::Direct | CopyPath::Inside if choice => LayoutHolder::Intermediate,
                CopyPath::Direct | CopyPath::Inside => LayoutHolder::Copied,
            };
            // Preserve the old contextual answer ordering and adjacent deduplication.
            // If the same type also holds the choice itself, its representation matters.
            if let Some(last) = holders.last_mut()
                && last.ty == inferred
                && last.beside == beside
            {
                if layout == LayoutHolder::Intermediate {
                    last.layout = layout;
                }
            } else {
                holders.push(ContextHolder {
                    ty: inferred,
                    beside,
                    layout,
                });
            }
        }
        return holders;
    }
    let contextual = checker.get_contextual_type_exported(node, ContextFlags::None);
    let mut holders: Vec<_> = contextual.into_iter().map(|ty| (ty, false)).collect();
    match destination {
        // An assertion types its operand itself, and is held on as what it asserts.
        Sink::Through(parent) => {
            holders.push((checker.type_at(parent), false));
        }
        Sink::ArrayElement(parent) => {
            let literal = checker.type_at(parent);
            if holders.is_empty() {
                let arrays = contexts(checker, known, parent);
                let array = arrays.first().map_or(literal, |&(array, _)| array);
                holders.extend(element_of(checker, array).map(|ty| (ty, false)));
            }
            let beside = stated(checker, &holders);
            holders.extend(element_of(checker, literal).map(|ty| (ty, beside)));
        }
        Sink::Returned(Some(function)) => {
            if holders.is_empty()
                && function.body() != Some(node)
                && let Some(function) = crate::check::value_flow::enclosing_function(node)
            {
                let signature = checker.get_signature_from_declaration_exported(function);
                let result = checker.get_return_type_of_signature_exported(signature);
                holders.push((result, false));
            }
            if function.body() != Some(node) {
                let beside = stated(checker, &holders);
                let inferred = inferred_results(checker, function, false);
                holders.extend(inferred.into_iter().map(|ty| (ty, beside)));
            }
        }
        Sink::Yielded { expression, .. } => {
            if let Some(function) = enclosing_function(expression) {
                let beside = stated(checker, &holders);
                let inferred = inferred_results(checker, function, true);
                holders.extend(inferred.into_iter().map(|ty| (ty, beside)));
            }
        }
        Sink::Unused
        | Sink::Compared
        | Sink::Thrown
        | Sink::Assigned { .. }
        | Sink::Initializes(_)
        | Sink::Member(_)
        | Sink::Element(_)
        | Sink::Callee(_)
        | Sink::Tag(_)
        | Sink::Argument(_)
        | Sink::Returned(None)
        | Sink::Property { .. }
        | Sink::Spread(_)
        | Sink::ObjectSpread(_)
        | Sink::Iterated(_)
        | Sink::Awaited(_)
        | Sink::Declares(_)
        | Sink::Default(_)
        | Sink::Unknown(_) => {}
    }
    holders.dedup();
    let layout = match known.copy_path(node) {
        CopyPath::Outside => LayoutHolder::Destination,
        CopyPath::Direct | CopyPath::Inside => LayoutHolder::Copied,
    };
    holders
        .into_iter()
        .map(|(ty, beside)| ContextHolder { ty, beside, layout })
        .collect()
}

/// Whether one of `holders` is a type the source writes. An `any` says nothing about what the
/// value is held as, and neither does what a binding pattern implies (`[h]` gives its source
/// `[any]`). Why not `SkipBindingPatterns`: what a pattern with a default implies still tells
/// what reads the value, as `{ h = 0 }` reads a number.
fn stated(checker: &mut Checker, holders: &[(P<Type>, bool)]) -> bool {
    holders
        .iter()
        .any(|&(holder, _)| stated_type(checker, holder))
}

fn stated_type(checker: &mut Checker, holder: P<Type>) -> bool {
    !holder.flags().intersects(TypeFlags::Any)
        && !checker.pattern_for_type.contains_key(&holder)
        && !of_any(checker, holder)
}

/// Whether `ty` is a container of `any` alone, as the `Iterable<any>` a lone rest element
/// implies, which the checker records no pattern for.
fn of_any(checker: &mut Checker, ty: P<Type>) -> bool {
    let arguments = crate::type_arguments(checker, ty).to_vec();
    arguments
        .first()
        .is_some_and(|first| first.flags().intersects(TypeFlags::Any))
}

/// What a `return`, or a `yield` where `yielded`, is typed as in `function` beside its written
/// type: the result itself, or what the promise or the generator it answers holds. One for each
/// signature, since each overload holds the value as its own result, which a written type of the
/// implementation does not say. Nothing where the written type is all that callers see.
pub(super) fn inferred_results(
    checker: &mut Checker,
    function: P<Node>,
    yielded: bool,
) -> Vec<P<Type>> {
    // A getter's type is what it returns, not a signature.
    if function.kind() == Kind::GetAccessor {
        return match function.type_node() {
            Some(_) => Vec::new(),
            None => vec![checker.get_type_at_location(function)],
        };
    }
    if function.type_node().is_some() && !overloaded(checker, function) {
        return Vec::new();
    }
    let signatures = call_signatures(checker, function);
    let wrapped = yielded || is_wrapped(function);
    let mut results = Vec::new();
    for signature in signatures {
        let result = checker.get_return_type_of_signature_exported(signature);
        if !wrapped {
            results.push(result);
            continue;
        }
        let held = crate::type_arguments(checker, result).to_vec();
        results.extend(
            held.get(usize::from(!yielded && is_generator(function)))
                .copied(),
        );
        // Another result, whose arguments need not name what it holds, may hold it as
        // anything, beside what they do name.
        if held_generators::handed_out(checker, result).is_none()
            && !is_library(checker, result, &["Promise"])
        {
            results.push(checker.get_any_type());
        }
    }
    results
}

fn is_library(checker: &mut Checker, ty: P<Type>, names: &[&str]) -> bool {
    names.iter().any(|name| {
        let global = checker.get_global_symbol_exported(name, tsrs_ast::SymbolFlags::Type, None);
        global.is_some() && ty.symbol() == global
    })
}

fn call_signatures(checker: &mut Checker, function: P<Node>) -> Vec<P<tsrs_checker::Signature>> {
    let ty = checker.get_type_at_location(function);
    checker
        .get_signatures_of_type_exported(ty, SignatureKind::Call)
        .to_vec()
}

fn overloaded(checker: &mut Checker, function: P<Node>) -> bool {
    function.kind() != Kind::GetAccessor
        && call_signatures(checker, function)
            .iter()
            .any(|signature| signature.declaration() != Some(function))
}

/// Whether the source writes what callers of `function` are answered.
fn written_signatures(checker: &mut Checker, function: P<Node>) -> bool {
    function.type_node().is_some() || overloaded(checker, function)
}

/// What the first signature of `function` answers or holds, where no written type says so. Why
/// not the first of `inferred_results`: `shared_writes` asks what one unwritten result is, and
/// reads an `any` as holding nothing wider.
pub(super) fn inferred_result(
    checker: &mut Checker,
    function: P<Node>,
    yielded: bool,
) -> Option<P<Type>> {
    if function.type_node().is_some() {
        return None;
    }
    if function.kind() == Kind::GetAccessor {
        return Some(checker.get_type_at_location(function));
    }
    let wrapped = yielded || is_wrapped(function);
    call_signatures(checker, function)
        .into_iter()
        .find_map(|signature| {
            let result = checker.get_return_type_of_signature_exported(signature);
            if !wrapped {
                return Some(result);
            }
            let held = crate::type_arguments(checker, result).to_vec();
            held.get(usize::from(!yielded && is_generator(function)))
                .copied()
        })
}

fn is_wrapped(function: P<Node>) -> bool {
    is_generator(function)
        || tsrs_ast::has_syntactic_modifier(function, tsrs_ast::ModifierFlags::Async)
}

/// What the generator `function` is written to yield, where its result type is one the default
/// library declares, such as `Generator<V>`. `None` for another, whose arguments can name
/// anything.
pub(super) fn written_yield(
    checker: &mut Checker,
    function: P<Node>,
    declared: &HashSet<P<Node>>,
) -> Option<P<Type>> {
    let ty = checker.get_type_at_location(function.type_node()?);
    let library = ty.symbol().is_some_and(|symbol| {
        symbol
            .declarations()
            .iter()
            .all(|declaration| !declared.contains(declaration))
    });
    if !library {
        return None;
    }
    crate::type_arguments(checker, ty).first().copied()
}

/// `[...values]` and `f(...values)` hand what `values` holds to the element or parameter types.
fn held_spread(
    checker: &mut Checker,
    known: &mut Holders,
    node: P<Node>,
    spread: P<Node>,
) -> Vec<Held> {
    let Some(parent) = spread.parent() else {
        return Vec::new();
    };
    let source = checker.type_at(node);
    let source = checker.get_non_nullable_type(source);
    let parts = if source.flags().intersects(TypeFlags::Union) {
        source.types().to_vec()
    } else {
        vec![source]
    };
    let mut held = Vec::new();
    for part in parts {
        let mut values = crate::type_arguments(checker, part).to_vec();
        let positional = tsrs_checker::is_tuple_type_exported(part);
        // A `Map` or `ReadonlyMap` spreads pairs of its key and its value, and a generator what it
        // yields.
        let pairs = maps::is_map(checker, part);
        if !positional && !pairs {
            values.truncate(1);
        }
        let pair = |held: &mut Vec<Held>, holders: &[P<Type>], at: usize, value: P<Type>| {
            // A tuple puts each value at its own position.
            let holders = match holders.get(at) {
                Some(holder) if positional => std::slice::from_ref(holder),
                _ => holders,
            };
            held.extend(holders.iter().map(|&holder| Held {
                written: false,
                value,
                holder,
                beside: false,
                joined: false,
                layout: LayoutHolder::Destination,
            }));
        };
        if parent.kind() == Kind::ArrayLiteralExpression {
            let mut arrays = contexts(checker, known, parent);
            let beside = stated(checker, &arrays);
            arrays.push((checker.type_at(parent), beside));
            for (array, beside) in arrays {
                let from = held.len();
                let array = checker.get_non_nullable_type(array);
                let taken = crate::type_arguments(checker, array).to_vec();
                if pairs {
                    for &taken in &taken {
                        let sides = crate::type_arguments(checker, taken).to_vec();
                        for (&holder, &value) in sides.iter().zip(&values) {
                            held.push(Held {
                                written: false,
                                value,
                                holder,
                                beside,
                                joined: false,
                                layout: LayoutHolder::Destination,
                            });
                        }
                    }
                    continue;
                }
                for (at, &value) in values.iter().enumerate() {
                    pair(&mut held, &taken, at, value);
                }
                held[from..]
                    .iter_mut()
                    .for_each(|held| held.beside = beside);
            }
        } else if !pairs && let Some(first) = parent.arguments().iter().position(|a| *a == spread) {
            let signature = checker.get_resolved_signature_exported(parent);
            // An earlier spread may move this one to another position.
            let moved = parent.arguments()[..first]
                .iter()
                .any(|argument| argument.kind() == Kind::SpreadElement);
            let end = crate::check::signature_positions::count(checker, signature)
                .saturating_sub(1)
                .max(first);
            for (at, &value) in values.iter().enumerate() {
                let at = first + if positional { at } else { 0 };
                // How many places an array fills is not in its type.
                let last = if positional && !moved {
                    at
                } else {
                    end.max(at)
                };
                let positions = if moved { 0..=last } else { at..=last };
                for at in positions {
                    let taken = checker.get_type_at_position_exported(signature, at);
                    pair(&mut held, &[taken], 0, value);
                }
            }
        }
    }
    held
}

/// What a binding element hands its name.
pub(super) struct Binding {
    /// What its pattern reads for it.
    pub(super) reads: Vec<P<Type>>,
    pub(super) default: Option<P<Type>>,
    pub(super) holder: P<Type>,
    /// Whether every part the pattern may read is in `reads`.
    pub(super) told: bool,
}

pub(super) fn held_binding(checker: &mut Checker, element: P<Node>) -> Option<Binding> {
    let (Some(name), Some(pattern)) = (element.name(), element.parent()) else {
        return None;
    };
    let mut binding = Binding {
        reads: Vec::new(),
        default: element
            .initializer()
            .map(|default| checker.type_at(default)),
        holder: checker.type_at(name),
        told: true,
    };
    // A rest element is a new array or object of the parts.
    if element.as_binding_element().dot_dot_dot_token().is_some() {
        return Some(binding);
    }
    let index = pattern
        .as_binding_pattern()
        .elements()
        .nodes()
        .iter()
        .position(|&other| other == element)?;
    let source = checker.get_type_at_location(pattern);
    let source = checker.get_non_nullable_type(source);
    let parts = if source.flags().intersects(TypeFlags::Union) {
        source.types().to_vec()
    } else {
        vec![source]
    };
    for part in parts {
        match part_read(checker, pattern, part, element, index) {
            Some(read) => binding.reads.push(checker.get_non_nullable_type(read)),
            None => binding.told = false,
        }
    }
    Some(binding)
}

/// The type `element`, at `index` of `pattern`, reads from a value of type `from`.
fn part_read(
    checker: &mut Checker,
    pattern: P<Node>,
    from: P<Type>,
    element: P<Node>,
    index: usize,
) -> Option<P<Type>> {
    if pattern.kind() == Kind::ArrayBindingPattern {
        let arguments = crate::type_arguments(checker, from).to_vec();
        return if checker.is_array_type_exported(from) {
            arguments.first().copied()
        } else {
            arguments.get(index).copied()
        };
    }
    element
        .as_binding_element()
        .property_name()
        .or(element.name())
        .filter(|key| matches!(key.kind(), Kind::Identifier | Kind::StringLiteral))
        .and_then(|key| checker.get_property_of_type_exported(from, key.text()))
        .map(|property| checker.get_type_of_symbol_exported(property))
}

fn held_shorthand(checker: &mut Checker, known: &mut Holders, node: P<Node>, held: &mut Vec<Held>) {
    let (Some(object), Some(name)) = (node.parent(), node.name()) else {
        return;
    };
    let Some(value) = checker.get_shorthand_assignment_value_symbol(Some(node)) else {
        return;
    };
    let value = checker.get_type_of_symbol_exported(value);
    for (context, beside) in contexts(checker, known, object) {
        let Some(member) = checker.get_property_of_type_exported(context, name.text()) else {
            continue;
        };
        let holder = checker.get_type_of_symbol_exported(member);
        held.push(Held {
            written: false,
            value,
            holder,
            beside,
            joined: false,
            layout: LayoutHolder::Destination,
        });
    }
}

fn has_default(pattern: P<Node>) -> bool {
    if !matches!(
        pattern.kind(),
        Kind::ArrayBindingPattern | Kind::ObjectBindingPattern
    ) {
        return false;
    }
    pattern
        .as_binding_pattern()
        .elements()
        .nodes()
        .iter()
        .any(|&node| {
            let element = node.as_binding_element();
            element.initializer().is_some() || element.name().is_some_and(has_default)
        })
}

fn held_elements(checker: &mut Checker, pattern: P<Node>, from: P<Type>, held: &mut Vec<Held>) {
    let array = pattern.kind() == Kind::ArrayBindingPattern;
    if !array && pattern.kind() != Kind::ObjectBindingPattern {
        return;
    }
    let parts = if from.flags().intersects(TypeFlags::Union) {
        from.types().to_vec()
    } else {
        vec![from]
    };
    for from in parts {
        if nullability::is_nullish(from) {
            continue;
        }
        for (index, &node) in pattern
            .as_binding_pattern()
            .elements()
            .nodes()
            .iter()
            .enumerate()
        {
            let element = node.as_binding_element();
            let (Some(name), None) = (element.name(), element.dot_dot_dot_token()) else {
                continue;
            };
            let source = part_read(checker, pattern, from, node, index);
            let Some(source) = source else {
                continue;
            };
            // A default takes the place of the value read. Why not leave this to its own
            // contextual type: a `for...of` declaration gives it none.
            if let Some(default) = element.initializer() {
                let written = crate::check::value_methods::is_function_expression(checker, default);
                let value = checker.type_at(default);
                held.push(Held {
                    written,
                    value,
                    holder: source,
                    beside: false,
                    joined: false,
                    layout: LayoutHolder::Destination,
                });
            }
            if name.kind() == Kind::Identifier {
                let holder = checker.type_at(name);
                held.push(Held {
                    written: false,
                    value: source,
                    holder,
                    beside: false,
                    joined: false,
                    layout: LayoutHolder::Destination,
                });
            } else {
                held_elements(checker, name, source, held);
            }
        }
    }
}

fn element_of(checker: &mut Checker, ty: P<Type>) -> Option<P<Type>> {
    match crate::type_arguments(checker, ty).to_vec()[..] {
        [element] => Some(element),
        _ => None,
    }
}
