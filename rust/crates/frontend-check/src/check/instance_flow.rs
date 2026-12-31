//! Which classes' instances a property access can reach: the one answer for every check that
//! asks whether `x.name` may run or read a member of a class.
//!
//! The answer is the set of types an instance is ever held as. A value changes its type only where
//! it is handed on, and [`held_as`](super::held_as) lists those places, so the set is closed over
//! what each of them does with the value and with what it holds. A receiver reaches the class
//! where it is comparable with one of those types in either direction: narrowing and a downcast
//! only move along that relation. An instance handed to `any` or `unknown` is comparable with every
//! receiver, so whatever cannot be followed answers "reaches".

use super::held_as::{Holders, held_expression, held_parts};
use super::held_generators;
use super::inheritance::takes_members_of;
use super::*;
use std::rc::Rc;

/// Why a limit: `interface L<T> { next?: L<T[]> }` names a new type at every step.
const DEPTH: u32 = 6;

/// The holders found for a class, by whether they are of its static side.
type Held = HashMap<(P<Node>, bool), Rc<Vec<P<Type>>>>;

#[derive(Default)]
pub(super) struct InstanceFlow {
    classes: Vec<P<Node>>,
    /// The types a value of each type is held as beside its own.
    pairs: HashMap<P<Type>, Vec<P<Type>>>,
    /// Whether something was too deep to follow.
    lost: bool,
    /// The keys of `pairs` by their symbol, and those that are type parameters.
    named: HashMap<P<tsrs_ast::Symbol>, Vec<P<Type>>>,
    generic: Vec<P<Type>>,
    held: Held,
}

struct Collect<'a> {
    checker: &'a mut Checker,
    declared: HashSet<P<Node>>,
    seen: HashSet<(P<Type>, P<Type>)>,
    flow: InstanceFlow,
    holders: Holders,
}

impl InstanceFlow {
    pub(super) fn new(checker: &mut Checker, nodes: &[P<Node>]) -> Self {
        Self::within(checker, nodes, nodes, |_| {})
    }

    /// The flows that `nodes` write, in a project of the nodes `project`. `first` is given each
    /// node that shows a type held as another for the first time.
    pub(super) fn within(
        checker: &mut Checker,
        nodes: &[P<Node>],
        project: &[P<Node>],
        mut first: impl FnMut(P<Node>),
    ) -> Self {
        let mut collect = Collect {
            checker,
            declared: project.iter().copied().collect(),
            seen: HashSet::default(),
            flow: InstanceFlow::default(),
            holders: Holders::default(),
        };
        for &node in nodes {
            let known = collect.seen.len();
            collect.node(node);
            if collect.seen.len() > known {
                first(node);
            }
        }
        collect.flow
    }

    /// The types that a value of one of `origins` is held as, itself included, as far as they could be
    /// followed: a class answers through the view of a type only where this lists the type. What
    /// it leaves out has to be refused where the value is given to that view.
    pub(super) fn holders_of(&self, checker: &mut Checker, origins: Vec<P<Type>>) -> Vec<P<Type>> {
        self.closure(checker, origins, true)
    }

    /// Whether a value of type `receiver` may be an instance of `class` or of a class below it;
    /// with `is_static`, the class itself or one below it.
    pub(super) fn may_hold(
        &mut self,
        checker: &mut Checker,
        receiver: P<Type>,
        class: P<Node>,
        is_static: bool,
    ) -> bool {
        // Why a generic class is taken as held: a declaration need not fit the structural type
        // that an instance of it does.
        if !class.type_parameters().is_empty() {
            return true;
        }
        let held = self.held_as(checker, class, is_static);
        parts(checker, receiver).into_iter().any(|part| {
            is_open(checker, part)
                || held.iter().any(|&ty| {
                    checker.is_type_assignable_to_exported(ty, part)
                        || checker.is_type_assignable_to_exported(part, ty)
                })
        })
    }

    /// Whether one value may be typed to hold an instance of either class: one extends the other,
    /// an instance of one is held as a type the other reaches, or one of the `receivers` an access
    /// reads through reaches both.
    pub(super) fn may_share(
        &mut self,
        checker: &mut Checker,
        one: P<Node>,
        other: P<Node>,
        receivers: &[P<Type>],
    ) -> bool {
        if takes_members_of(checker, one, other) || takes_members_of(checker, other, one) {
            return true;
        }
        let held = self.held_as(checker, one, false);
        held.iter()
            .any(|&ty| self.may_hold(checker, ty, other, false))
            || receivers.iter().any(|&receiver| {
                self.may_hold(checker, receiver, one, false)
                    && self.may_hold(checker, receiver, other, false)
            })
    }

    /// Whether a call through `callee`, which the checker resolves to the member `method` of a class
    /// named `name`, runs that method: no class below it that the receiver may hold has another
    /// member of the name. Why only below: a value that merely has the shape of a class is refused
    /// where it is given to it.
    pub(super) fn runs(
        &mut self,
        checker: &mut Checker,
        callee: P<Node>,
        method: P<Node>,
        name: &str,
    ) -> bool {
        let (Some(owner), Some(receiver)) = (method.parent(), callee.expression()) else {
            return false;
        };
        let receiver = tsrs_ast::skip_parentheses(receiver);
        // `super.name` and `Class.name` are of that class, whatever extends it.
        if receiver.kind() == Kind::SuperKeyword
            || receiver.kind() == Kind::Identifier
                && checker
                    .get_symbol_at_location_exported(receiver)
                    .is_some_and(|symbol| {
                        symbol
                            .declarations()
                            .iter()
                            .any(|&declaration| tsrs_ast::is_class_like(declaration))
                    })
        {
            return true;
        }
        let is_static = method.modifier_flags().contains(ModifierFlags::Static);
        let receiver = element_types::type_at(checker, receiver);
        self.classes.clone().into_iter().all(|class| {
            if class == owner || !takes_members_of(checker, class, owner) {
                return true;
            }
            let Some(symbol) = class.symbol() else {
                return true;
            };
            let ty = side(checker, symbol, is_static);
            checker
                .get_property_of_type_exported(ty, name)
                .is_none_or(|member| member.declarations().contains(&method))
                || !self.may_hold(checker, receiver, class, is_static)
        })
    }

    /// The types an instance of `class`, or of a class below it, is held as.
    fn held_as(
        &mut self,
        checker: &mut Checker,
        class: P<Node>,
        is_static: bool,
    ) -> Rc<Vec<P<Type>>> {
        if let Some(held) = self.held.get(&(class, is_static)) {
            return held.clone();
        }
        let mut origins = Vec::new();
        for &below in &self.classes {
            if below == class || takes_members_of(checker, below, class) {
                origins.extend(
                    below
                        .symbol()
                        .map(|symbol| side(checker, symbol, is_static)),
                );
            }
        }
        let mut held = self.closure(checker, origins, false);
        // What was too deep to follow may hold anything.
        if self.lost {
            held.push(checker.get_unknown_type());
        }
        let held = Rc::new(held);
        self.held.insert((class, is_static), held.clone());
        held
    }

    /// Records that `concrete`, a construction of `class`, is held as what its `implements` clauses
    /// name. The clauses of a generic class are read on its declared type; `instantiated` is what
    /// they are for this construction where they name type parameters.
    pub(super) fn construct(
        &mut self,
        checker: &mut Checker,
        class: P<Node>,
        concrete: P<Type>,
        instantiated: &[P<Type>],
    ) {
        for named in named_in_implements(checker, class) {
            if crate::type_arguments(checker, named).is_empty() {
                self.add(concrete, named);
            }
        }
        for &named in instantiated {
            self.add(concrete, named);
        }
    }

    /// Records that a value of `value` is held as a `holder` that the checked source does not show.
    pub(super) fn add(&mut self, value: P<Type>, holder: P<Type>) {
        let holders = self.pairs.entry(value).or_default();
        if holders.is_empty()
            && let Some(symbol) = value.symbol()
        {
            self.named.entry(symbol).or_default().push(value);
        }
        holders.push(holder);
    }

    /// `origins` and every type that a value of one of them is handed on to. With
    /// `same_instance`, what another instantiation of a declaration is held as does not count.
    fn closure(
        &self,
        checker: &mut Checker,
        origins: Vec<P<Type>>,
        same_instance: bool,
    ) -> Vec<P<Type>> {
        let mut held = origins;
        let mut known: HashSet<P<Type>> = held.iter().copied().collect();
        let mut pending: Vec<P<Type>> = held.clone();
        let mut followed: HashSet<P<Type>> = HashSet::default();
        let mut generic = self.generic.clone();
        loop {
            // `this` in a class and a `T` of a generic stand for every type under their
            // constraint, a type found to hold the instance included.
            generic.retain(|&value| {
                let under = checker.get_base_constraint_of_type_exported(value);
                // Why not by assignability for a constraint with type arguments, `this` in a
                // generic class among them: in the checker of one instance the parameters of the
                // class read as that instance's arguments, and every instantiation would fit.
                let admitted = under.is_none_or(|constraint| {
                    let instantiated =
                        same_instance && !crate::type_arguments(checker, constraint).is_empty();
                    held.iter().any(|&ty| {
                        if instantiated {
                            super::views::same_interface_instance(checker, ty, constraint)
                        } else {
                            checker.is_type_assignable_to_exported(ty, constraint)
                        }
                    })
                });
                if admitted {
                    pending.push(value);
                }
                !admitted
            });
            if pending.is_empty() {
                break;
            }
            while let Some(ty) = pending.pop() {
                // Another instantiation or a narrowing of one declaration is the same holder.
                let alike: Vec<_> = ty
                    .symbol()
                    .and_then(|symbol| self.named.get(&symbol))
                    .into_iter()
                    .flatten()
                    .copied()
                    // Why not one already followed: it adds nothing, and telling two types of one
                    // declaration apart writes out both, once for each of the many types that
                    // the checker makes for the elements of one array literal.
                    .filter(|alike| !followed.contains(alike))
                    .filter(|&alike| {
                        alike.flags() == ty.flags()
                            && (!same_instance
                                || super::views::same_interface_instance(checker, alike, ty))
                    })
                    .collect();
                for value in std::iter::once(ty).chain(alike) {
                    if !followed.insert(value) {
                        continue;
                    }
                    for &holder in self.pairs.get(&value).into_iter().flatten() {
                        if known.insert(holder) {
                            held.push(holder);
                            pending.push(holder);
                        }
                    }
                }
            }
        }
        held
    }
}

/// The types that the `implements` clauses of `class` name.
fn named_in_implements(checker: &mut Checker, class: P<Node>) -> Vec<P<Type>> {
    super::inheritance::clause_entries(class)
        .into_iter()
        .filter(|(token, _)| *token == Kind::ImplementsKeyword)
        .map(|(_, clause)| element_types::type_at(checker, clause))
        .collect()
}

/// The type of an instance of the class, or of the class itself.
fn side(checker: &mut Checker, class: P<tsrs_ast::Symbol>, is_static: bool) -> P<Type> {
    if is_static {
        checker.get_type_of_symbol_exported(class)
    } else {
        checker.get_declared_type_of_symbol_exported(class)
    }
}

/// Records which generator methods each property access of `file` can reach, adding to what an
/// earlier registration of the source found.
pub(super) fn record_generator_reach(
    checker: &mut Checker,
    file: P<Node>,
    source: &str,
    reach: &mut HashMap<InstancePosition, HashSet<InstancePosition>>,
) {
    let mut nodes = Vec::new();
    collect_nodes(file, &mut nodes);
    let start = |node: P<Node>| {
        let at = node.global_pos()?;
        Some(InstancePosition::authored(tsrs_scanner::skip_trivia(
            source, at,
        )))
    };
    let mut methods: HashMap<String, Vec<(P<Node>, InstancePosition)>> = HashMap::default();
    for &node in &nodes {
        if node.kind() == Kind::MethodDeclaration
            && node.as_method_declaration().asterisk_token().is_some()
            && let Some(name) = node.name()
            && let Some(text) = held_generators::method_name(node)
            && let Some(at) = start(name)
        {
            methods
                .entry(text.to_string())
                .or_default()
                .push((node, at));
        }
    }
    if methods.is_empty() {
        return;
    }
    let mut flow = InstanceFlow::new(checker, &nodes);
    for &node in &nodes {
        let (receiver, key) = match node.kind() {
            Kind::PropertyAccessExpression => {
                let access = node.as_property_access_expression();
                (access.expression(), access.name())
            }
            Kind::ElementAccessExpression => {
                let access = node.as_element_access_expression();
                let key = access.argument_expression();
                if key.kind() != Kind::StringLiteral {
                    continue;
                }
                (access.expression(), key)
            }
            _ => continue,
        };
        let Some(candidates) = methods.get(key.text()) else {
            continue;
        };
        let Some(at) = start(key) else {
            continue;
        };
        let receiver = element_types::type_at(checker, receiver);
        let reached = reach.entry(at).or_default();
        for &(method, name) in candidates {
            let is_static = method.modifier_flags().contains(ModifierFlags::Static);
            // A method of an object literal is of no class: any access may reach it.
            if method
                .parent()
                .filter(|&class| tsrs_ast::is_class_like(class))
                .is_none_or(|class| flow.may_hold(checker, receiver, class, is_static))
            {
                reached.insert(name);
            }
        }
    }
}

/// The members of a union or intersection, without `null` and `undefined`, a type parameter read
/// as its constraint.
fn parts(checker: &mut Checker, ty: P<Type>) -> Vec<P<Type>> {
    let ty = checker.get_non_nullable_type(ty);
    if ty.is_union() || ty.is_intersection() {
        return ty
            .types()
            .to_vec()
            .into_iter()
            .flat_map(|member| parts(checker, member))
            .collect();
    }
    if ty.flags().intersects(TypeFlags::TypeParameter)
        && let Some(constraint) = checker.get_base_constraint_of_type_exported(ty)
        && constraint != ty
    {
        return parts(checker, constraint);
    }
    vec![ty]
}

/// Whether a value of type `ty` may be anything at all.
fn is_open(checker: &mut Checker, ty: P<Type>) -> bool {
    ty.flags().intersects(
        TypeFlags::Any | TypeFlags::Unknown | TypeFlags::NonPrimitive | TypeFlags::TypeParameter,
    ) || ty.flags().intersects(TypeFlags::Object)
        && checker.get_properties_of_type_exported(ty).is_empty()
        && checker.get_index_infos_of_type_exported(ty).is_empty()
        && checker
            .get_signatures_of_type_exported(ty, tsrs_checker::SignatureKind::Call)
            .is_empty()
}

impl Collect<'_> {
    fn node(&mut self, node: P<Node>) {
        match node.kind() {
            Kind::ClassDeclaration | Kind::ClassExpression => self.class(node),
            // A `catch` binds what is thrown as `unknown`.
            Kind::ThrowStatement => {
                if let Some(thrown) = node.expression() {
                    let value = element_types::type_at(self.checker, thrown);
                    let unknown = self.checker.get_unknown_type();
                    self.held(value, unknown, 0);
                }
            }
            _ => {}
        }
        let mut held = held_parts(self.checker, &mut self.holders, node);
        if tsrs_ast::is_expression_node(node) && !tsrs_ast::is_part_of_type_node(node) {
            held.extend(held_expression(self.checker, &mut self.holders, node));
        }
        for held in held {
            self.held(held.value, held.holder, 0);
        }
    }

    /// The code of a base class runs on an instance as the base, and a class is called through
    /// what it implements, with no value written that hands it on.
    fn class(&mut self, class: P<Node>) {
        self.flow.classes.push(class);
        let Some(symbol) = class.symbol() else {
            return;
        };
        let instance = self.checker.get_declared_type_of_symbol_exported(symbol);
        let mut bases = super::inheritance::base_types(self.checker, instance).to_vec();
        bases.extend(named_in_implements(self.checker, class));
        for base in bases {
            self.held(instance, base, 0);
        }
        // `this` in a static method of a base is the base's own type.
        let below = self.checker.get_type_of_symbol_exported(symbol);
        for parent in super::inheritance::declarations_in_heritage(
            self.checker,
            class,
            Some(Kind::ExtendsKeyword),
        ) {
            if let Some(symbol) = parent.symbol() {
                let base = self.checker.get_type_of_symbol_exported(symbol);
                self.held(below, base, 0);
            }
        }
    }

    /// Records that a value of `value` is held as a `holder`, and so what it holds.
    fn held(&mut self, value: P<Type>, holder: P<Type>, depth: u32) {
        if value == holder || value.flags().intersects(TypeFlags::Primitive) {
            return;
        }
        if value.is_union() {
            for member in value.types().to_vec() {
                self.held(member, holder, depth);
            }
            return;
        }
        // A value of a member of the holder is held as itself.
        if holder.is_union() && holder.types().contains(&value) {
            return;
        }
        if holder.is_union() || holder.is_intersection() {
            for member in holder.types().to_vec() {
                self.held(value, member, depth);
            }
            return;
        }
        if holder.flags().intersects(TypeFlags::Primitive) || !self.seen.insert((value, holder)) {
            return;
        }
        let holders = self.flow.pairs.entry(value).or_default();
        if holders.is_empty() {
            if value.flags().intersects(TypeFlags::TypeParameter) {
                self.flow.generic.push(value);
            } else if let Some(symbol) = value.symbol() {
                self.flow.named.entry(symbol).or_default().push(value);
            }
        }
        holders.push(holder);
        if !value.flags().intersects(TypeFlags::Object)
            || !holder.flags().intersects(TypeFlags::Object)
        {
            return;
        }
        if depth == DEPTH {
            self.flow.lost = true;
            return;
        }
        let depth = depth + 1;
        if let Some(arguments) =
            crate::check::held_as::held_arguments(self.checker, value, holder, &self.declared)
        {
            for (value, holder) in arguments {
                self.held(value, holder, depth);
            }
            // Why the arguments alone for a library container: its methods say no more.
            if !crate::check::held_as::declares(&self.declared, holder) {
                return;
            }
        }
        let mut parts = crate::check::held_as::held_members(self.checker, value, holder);
        let calls = crate::check::held_as::held_calls(self.checker, value, holder);
        parts.extend(calls.returned);
        // Why both ways for a parameter: the value's function may store into what it is passed.
        parts.extend(
            calls
                .passed
                .into_iter()
                .flat_map(|(passed, own)| [(passed, own), (own, passed)]),
        );
        for (value, holder) in parts {
            self.held(value, holder, depth);
        }
    }
}
