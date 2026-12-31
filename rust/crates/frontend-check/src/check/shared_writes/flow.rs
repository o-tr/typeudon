//! Follows one value through the program to every place that can write it.
//!
//! A followed value is an expression or a binding together with the type the value really has
//! ([`Value::narrow`]). Where the value is inside something else (an element of an array literal,
//! the result of a function), [`Value::path`] says how to get from what is held to the value.

use super::generics::Narrowed;
use super::widening::{self, Walk, is_listed};
use super::*;
use crate::check::called_body::CalledBodies;
use crate::check::registration::SymbolAt;
use crate::check::this_binding::{self, This};
use crate::check::value_flow::{Origin, Sink, enclosing_function, origin, sink, unwrapped};
use tsrs_ast::Symbol;

mod assign;
mod calls;
mod direct;
mod generic_entry;
pub mod index;
mod instances;
pub mod library;
pub mod made;
mod missed;
pub use missed::{Unchecked, hides_a_missed_read};
mod places;
mod raised;
mod resized;
mod restoration;
pub mod whole;

use index::Index;
use library::{CollectionCall, Method, StoredAs};

/// Why a limit: a function that wraps its own result in an array names a longer path at every
/// call.
const PATH_LIMIT: usize = 12;
const HELD_DEPTH: usize = 6;
/// Why a limit: `interface L<T> { next?: L<T[]> }` names a new type at every step, and types that
/// name each other have more paths than types.
const HELD_LIMIT: usize = 1000;
/// The same for the pairs of types compared, which nest one call each.
const REACH_LIMIT: usize = 200;

#[derive(Clone, PartialEq, Eq, Hash)]
pub enum Step {
    Member(String),
    Element,
    Result,
    /// A value of a `Map`. Why apart from [`Step::Element`]: iterating a `Map` hands out pairs.
    MapValue,
}

#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Value {
    /// The type of the value at the end of `path`.
    narrow: P<Type>,
    path: Vec<Step>,
    /// The type parameter whose instantiation gave `narrow`, where the value is followed out of
    /// that generic: another instantiation of it holds other values ([`Flow::other_instance`]).
    parameter: Option<P<Type>>,
    /// Leading element steps still to trace back to the container receiving a store.
    /// Forward readers use the full path, with no outstanding store.
    depth: usize,
}

impl Value {
    fn of(narrow: P<Type>) -> Self {
        Self {
            narrow,
            path: Vec::new(),
            parameter: None,
            depth: 0,
        }
    }

    /// The same value, no longer tied to one instantiation of a generic.
    fn of_any_instance(&self) -> Self {
        Self {
            parameter: None,
            ..self.clone()
        }
    }

    /// The same value, held one `step` further in.
    fn within(&self, step: Step) -> Self {
        let mut path = vec![step];
        path.extend(self.path.iter().cloned());
        Self {
            narrow: self.narrow,
            path,
            parameter: self.parameter,
            depth: self.depth,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Holder {
    Expression(P<Node>),
    Binding(P<Symbol>),
}

/// What [`Flow::paths_to`] finds from one holder.
#[derive(Default)]
struct Paths {
    /// Each way to a value of the parameter.
    found: Vec<Vec<Step>>,
    /// How many types were read.
    met: usize,
    /// Each of the holder's types in which a type holds itself further in. Held as another type,
    /// that has more ways to a value than `found` names.
    recursive: Vec<P<Type>>,
}

/// A source supplies a container. A use can put more elements into it.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Store {
    Source(P<Node>),
    Use(P<Node>),
}

pub(super) struct Flow<'a> {
    pub(super) checker: &'a mut Checker,
    declared: &'a Declared,
    host: Option<&'a crate::check::host_registry::HostRegistry>,
    nodes: &'a [P<Node>],
    calls: CalledBodies,
    index: Option<Index>,
    seen: HashSet<(Holder, Value)>,
    pending: Vec<(Holder, Value)>,
    store_seen: HashSet<(Store, Value)>,
    stores: std::collections::VecDeque<(Store, Value)>,
    /// The parameters whose callers' containers already hold a value.
    stored: HashSet<(P<Symbol>, Value)>,
    /// The variables whose container's elements already hold a value.
    stored_variables: HashSet<(P<Symbol>, Value)>,
    /// The members whose sources already hold a value.
    stored_members: HashSet<(String, Value)>,
    /// The functions whose results' containers already hold a value.
    answered: HashSet<(P<Node>, Value)>,
    /// The functions whose callers' uses of a returned container are already followed. Why apart
    /// from `answered`: that one also follows what each result is.
    handed_back: HashSet<(P<Node>, Value)>,
    /// The type parameters whose holders are followed because a followed value became one.
    entered: HashSet<(P<Type>, P<Type>)>,
    /// The argument types whose receivers are already followed, so that each reads the program once.
    received: HashSet<P<Type>>,
    /// Whether a value of a type holds, at any depth, a value of a type parameter.
    reached: HashMap<(P<Type>, P<Type>), bool>,
    /// The same of any type parameter, whether or not a value holds it.
    mentioned: HashMap<P<Type>, bool>,
    /// Whether a value of the first type can come to be held as the second.
    reachable: HashMap<(P<Type>, P<Type>), bool>,
    /// The types that objects are made as, once asked ([`Flow::one_object`]).
    objects: Option<Option<Rc<Vec<P<Type>>>>>,
    /// Those of them whose values can be held as the type.
    held_objects: HashMap<P<Type>, Rc<Vec<P<Type>>>>,
    /// The types that a test or an assertion takes an object for, and those of what they hold, once
    /// asked.
    assumed: Option<HashSet<P<Type>>>,
    /// Whether a value of any of these can come to be held as the type.
    assumed_views: HashMap<P<Type>, bool>,
    /// The statements that delete an accessor nothing reads again (`dead_accessor_delete`).
    pub(super) dead_deletes: HashSet<P<Node>>,
    /// The types whose values are followed already as raised anywhere ([`Flow::follow_given`]).
    raised: HashSet<P<Type>>,
    /// Unknown callback entrances, after the actual direct copied reason receipts.
    unknown_reason_handlers: Option<Vec<P<Node>>>,
    /// What the program gives its type parameters, read when the first call asks.
    replacements: Option<Rc<generics::Replacements>>,
    /// What the text says with `noUncheckedIndexedAccess`, built when a store first asks.
    unchecked: Option<Box<missed::Unchecked>>,
    /// Set where the walk proves who holds an object and records their writes ([`whole`]) rather
    /// than judges them by the types they are written through.
    whole: Option<whole::Writes>,
    /// Only an actual retained receiver walk can carry its allocation across
    /// a direct delegation. Iterator objects never hold the completed record.
    completions: Option<HashMap<P<Node>, P<Node>>>,
    /// A presence-only allocation walk records member removals but does not judge whether a
    /// stored value can escape through a member.
    presence_only: bool,
    observations: HashSet<P<Node>>,
    /// What that proof asks which containers a store goes into.
    spelled: Option<Box<crate::check::value_flow::HeldObjects>>,
    /// A destination certificate must not depend on another such certificate.
    spelled_destinations_only: bool,
    /// Where values come from, built when a write first asks which array one was read from.
    sources: Option<Box<crate::check::value_flow::Sources>>,
}

/// A use the flow cannot follow, or a write that breaks the value: why the program is refused.
pub(super) type Refusal = String;

impl<'a> Flow<'a> {
    pub(super) fn new(
        checker: &'a mut Checker,
        nodes: &'a [P<Node>],
        declared: &'a Declared,
        host: Option<&'a crate::check::host_registry::HostRegistry>,
    ) -> Self {
        Self {
            checker,
            declared,
            host,
            nodes,
            calls: CalledBodies::for_invocation_proof(),
            index: None,
            seen: HashSet::default(),
            pending: Vec::new(),
            store_seen: HashSet::default(),
            stores: Default::default(),
            stored: HashSet::default(),
            stored_members: HashSet::default(),
            stored_variables: HashSet::default(),
            answered: HashSet::default(),
            handed_back: HashSet::default(),
            entered: HashSet::default(),
            received: HashSet::default(),
            reached: HashMap::default(),
            reachable: HashMap::default(),
            objects: None,
            held_objects: HashMap::default(),
            assumed: None,
            assumed_views: HashMap::default(),
            mentioned: HashMap::default(),
            dead_deletes: HashSet::default(),
            raised: HashSet::default(),
            unknown_reason_handlers: None,
            replacements: None,
            unchecked: None,
            whole: None,
            completions: None,
            presence_only: false,
            observations: HashSet::default(),
            spelled: None,
            spelled_destinations_only: false,
            sources: None,
        }
    }

    /// Follows the value of `node`, whose type is `narrow`.
    pub(super) fn follow(&mut self, node: P<Node>, narrow: P<Type>) -> Result<()> {
        // The site hands the value to a wider type, so its first use is followed as it stands:
        // an inferred join gives the value itself no contextual type that says so.
        // Why the elements alone: nothing but the holder it is handed to has a copy.
        let value = match self
            .element_type(narrow)
            .ok()
            .flatten()
            .filter(|_| node.kind() == Kind::CallExpression && self.answers_copy(node))
        {
            Some(element) => Value::of(element).within(Step::Element),
            None => Value::of(narrow),
        };
        if let Err(reason) = self.used(unwrapped(node), &value) {
            return Err(refusal(node, &reason));
        }
        self.drain(node)
    }

    /// A call can pass a `given` to a parameter that takes more, through the type that `site` is
    /// handed to: follows each parameter of the program that can receive one. Why every one, not
    /// only the body that the signature names: an override, a function held as this one or a
    /// bound function takes the argument in another body, or at another position.
    pub(super) fn follow_received(&mut self, site: P<Node>, given: P<Type>) -> Result<()> {
        let receivers = self
            .receivers(given)
            .map_err(|reason| refusal(site, &reason))?;
        for parameter in receivers {
            if let Err(reason) = self.declaration(parameter, &Value::of(given)) {
                return Err(refusal(site, &reason));
            }
            self.drain(site)?;
        }
        Ok(())
    }

    /// What `written` answers is held from now on as `place`, the followed value's own type for
    /// it: what a call through `place` passes is followed in the parameters that
    /// take more. Why here: the type `written` is handed to is the wider one, so no upcast says it.
    pub(super) fn called_as(&mut self, written: P<Node>, place: P<Type>) -> Result<(), Refusal> {
        let held = element_types::type_at(self.checker, written);
        let Ok(passed) = widening::calls_wider(self.checker, held, place, self.declared) else {
            return Err(unfollowed(written));
        };
        for given in passed {
            for parameter in self.receivers(given)? {
                self.declaration(parameter, &Value::of(given))?;
            }
        }
        Ok(())
    }

    /// Each parameter of the program that can receive a `given`. None where that was asked before.
    fn receivers(&mut self, given: P<Type>) -> Result<Vec<P<Node>>, Refusal> {
        let mut receivers = Vec::new();
        if !self.received.insert(given) {
            return Ok(receivers);
        }
        let nodes = self.nodes;
        for &node in nodes {
            if node.kind() != Kind::Parameter
                || !node.parent().is_some_and(|owner| owner.body().is_some())
            {
                continue;
            }
            let taken = self.checker.get_type_at_location(node);
            let rest = node
                .as_parameter_declaration()
                .dot_dot_dot_token()
                .is_some();
            if rest && widening::is_listed(self.checker, taken) {
                let elements = crate::type_arguments(self.checker, taken).to_vec();
                if !elements.iter().any(|&taken| self.differs(given, taken)) {
                    continue;
                }
                return Err(
                    "a rest parameter that can receive the argument is not followed".to_string(),
                );
            }
            if self.may_reach(given, taken) {
                receivers.push(node);
            }
        }
        Ok(receivers)
    }

    /// A default of a pattern joins its type to that of the part read, which the name is then held
    /// as, with no upcast written: follows the name as each of the two it can hold more than.
    pub(super) fn follow_defaulted(&mut self, element: P<Node>) -> Result<()> {
        let Some(binding) = crate::check::held_as::held_binding(self.checker, element)
            .filter(|binding| binding.default.is_some())
        else {
            return Ok(());
        };
        let Some(name) = element.name() else {
            return Ok(());
        };
        for held in binding.reads.iter().copied().chain(binding.default) {
            if Walk::new(self.checker, self.declared).widens(held, binding.holder, true) {
                if let Err(reason) = self.bound(name, &Value::of(held)) {
                    return Err(refusal(element, &reason));
                }
                self.drain(element)?;
            }
        }
        Ok(())
    }

    /// The code of a base class writes `this` under the base's types, with no upcast written.
    pub(super) fn follow_inherited_this(&mut self, class: P<Node>) -> Result<()> {
        let Some(instance) = self.instance_of(class) else {
            return Ok(());
        };
        let own = class
            .name()
            .and_then(|name| self.checker.symbol_at(name))
            .map(|symbol| self.checker.get_type_of_symbol_exported(symbol));
        let mut above = crate::check::inheritance::with_bases(self.checker, instance);
        above.pop();
        for base in above.into_iter().rev() {
            let Some(symbol) = base.symbol() else {
                continue;
            };
            let statics = self.checker.get_type_of_symbol_exported(symbol);
            // Why here too: the base's code calls its own method, which no upcast says is this one.
            let failure = |cause| match cause {
                widening::CallFailure::Setter => refusal(
                    class,
                    "a member of its base is assigned a value that the setter overriding it can \
                     write what that type excludes; declare both the same",
                ),
                widening::CallFailure::Unfollowed => refusal(class, widening::UNFOLLOWED),
            };
            let mut passed = widening::calls_wider(self.checker, instance, base, self.declared)
                .map_err(failure)?;
            if let Some(own) = own {
                passed.extend(
                    widening::calls_wider(self.checker, own, statics, self.declared)
                        .map_err(failure)?,
                );
            }
            for given in passed {
                self.follow_received(class, given)?;
            }
            // Why a walk for each: one answers `false` for a pair of types it has met before.
            let instance_wider = Walk::new(self.checker, self.declared)
                .widens_properties(instance, base)
                .then_some(instance);
            let own_wider = own.filter(|&own| {
                Walk::new(self.checker, self.declared).widens_properties(own, statics)
            });
            for node in self.this_in(symbol) {
                let held = match this_binding::this_at(node) {
                    This::Instance { .. } => instance_wider,
                    // Why not a static initializer: it runs on the declaring class alone.
                    This::Class { .. } if !this_binding::in_static_initializer(node) => own_wider,
                    This::Class { .. } | This::Neither => None,
                };
                if let Some(held) = held {
                    self.push(Holder::Expression(node), Value::of(held));
                }
            }
        }
        self.drain(class)
    }

    /// Every `this` in the declarations of the project's class `symbol`.
    fn this_in(&self, symbol: P<Symbol>) -> Vec<P<Node>> {
        let classes: Vec<_> = symbol
            .declarations()
            .iter()
            .copied()
            .filter(|class| class.kind() == Kind::ClassDeclaration && self.declared.contains(class))
            .collect();
        self.nodes
            .iter()
            .copied()
            .filter(|&node| {
                node.kind() == Kind::ThisKeyword
                    && classes.iter().any(|&class| is_inside(node, class))
            })
            .collect()
    }

    /// Follows an instance of the generic class `generic`, where `parameter` is given `narrow`,
    /// through the code of its bases, which holds it as `this` under their types.
    fn follow_given_to_bases(
        &mut self,
        generic: P<Node>,
        parameter: P<Type>,
        narrow: P<Type>,
    ) -> Result<()> {
        if generic.kind() != Kind::ClassDeclaration {
            return Ok(());
        }
        let Some(own) = self.instance_of(generic) else {
            return Ok(());
        };
        let given = self.given(own, parameter, narrow);
        let mut above = crate::check::inheritance::with_bases(self.checker, own);
        above.pop();
        for base in above {
            let Some(symbol) = base.symbol() else {
                continue;
            };
            let base = self.given(base, parameter, narrow);
            if !Walk::new(self.checker, self.declared).widens_properties(given, base) {
                continue;
            }
            for node in self.this_in(symbol) {
                if matches!(this_binding::this_at(node), This::Instance { .. }) {
                    self.push(Holder::Expression(node), Value::of(given));
                }
            }
        }
        Ok(())
    }

    /// `ty` where `parameter` is given `narrow`.
    fn given(&mut self, ty: P<Type>, parameter: P<Type>, narrow: P<Type>) -> P<Type> {
        let class = generic_of(parameter)
            .filter(|generic| generic.kind() == Kind::ClassDeclaration)
            .and_then(|class| self.instance_of(class));
        let this = class.and_then(|class| class.as_interface_type().this_type());
        // Why the type of `this` first: it does not name the parameter, but its class does.
        let ty = match class.zip(this) {
            Some((class, this)) => self.replaced(ty, this, class),
            None => ty,
        };
        self.replaced(ty, parameter, narrow)
    }

    fn replaced(&mut self, ty: P<Type>, parameter: P<Type>, by: P<Type>) -> P<Type> {
        let mapper = tsrs_checker::mapper::new_simple_type_mapper(parameter, by);
        self.checker.instantiate_type(ty, Some(mapper))
    }

    pub(super) fn instance_of(&mut self, class: P<Node>) -> Option<P<Type>> {
        let symbol = self.checker.symbol_at(class.name()?)?;
        Some(self.checker.get_declared_type_of_symbol_exported(symbol))
    }

    /// Follows, as `narrow`, every value that the generic declaring `parameter` holds as it: one of
    /// that type, or a collection of them.
    pub(super) fn follow_type_parameter(&mut self, narrowed: &Narrowed) -> Result<()> {
        let parameter = narrowed.parameter;
        let Some(generic) = generic_of(parameter) else {
            return Ok(());
        };
        self.follow_held(
            generic,
            parameter,
            narrowed.argument,
            Some(parameter),
            narrowed.tested_only,
        )
    }

    /// Whether a test gave a reference of type `written` a type that can write more. Why not by
    /// the two types alone: a test that only removes `null` or `undefined` names nothing, and a
    /// primitive is copied.
    fn a_test_typed(&mut self, narrowed: P<Type>, written: P<Type>) -> bool {
        let parts = |ty: P<Type>, kind: TypeFlags| {
            if ty.flags().intersects(kind) {
                ty.types().to_vec()
            } else {
                vec![ty]
            }
        };
        let own = parts(written, TypeFlags::Union);
        parts(narrowed, TypeFlags::Union).into_iter().any(|arm| {
            let made_of = parts(arm, TypeFlags::Intersection);
            !widening::is_copied(arm)
                && made_of.into_iter().any(|part| {
                    !own.contains(&part)
                        && !Walk::new(self.checker, self.declared).writes_nothing(part)
                })
        })
    }

    /// Whether `node` is handed to a type that names no type parameter, as `unknown`, so that a test
    /// there is of another reference.
    fn leaves_generic(&mut self, node: P<Node>) -> bool {
        widening::handed_to(self.checker, node)
            .into_iter()
            .any(|view| !widening::is_copied(view) && !self.mentions_parameter(view))
    }

    /// Follows, as `narrow`, every expression of `generic` that holds a `parameter`, and what the
    /// code of its bases holds of it. `instance` is that parameter where the holders of other
    /// instantiations are left out.
    fn follow_held(
        &mut self,
        generic: P<Node>,
        parameter: P<Type>,
        narrow: P<Type>,
        instance: Option<P<Type>>,
        tested_only: bool,
    ) -> Result<()> {
        let mut nodes = Vec::new();
        collect_nodes(generic, &mut nodes);
        for node in nodes {
            // Why `Held` alone: any other expression takes its value from one visited here, or
            // makes it itself.
            if !matches!(origin(node), Origin::Held)
                || !tsrs_ast::is_expression_node(node)
                    && !node
                        .parent()
                        .is_some_and(|parent| parent.kind() == Kind::SpreadAssignment)
            {
                continue;
            }
            // Why the declared type too: narrowing a `V` by a test names another type.
            let narrowed = self.checker.get_type_at_location(node);
            let written = self
                .checker
                .symbol_at(node)
                .map(|symbol| element_types::symbol_type(self.checker, symbol));
            // Why apart: the symbol of `this` is the class's, whose type is not the one it is
            // written with. A test makes an intersection of it.
            let untested_this = narrowed.flags().intersects(TypeFlags::TypeParameter)
                && narrowed.as_type_parameter().is_this_type();
            if tested_only
                && (untested_this || !self.a_test_typed(narrowed, written.unwrap_or(parameter)))
                && !self.leaves_generic(node)
            {
                continue;
            }
            let written = written.filter(|_| node.kind() != Kind::ThisKeyword);
            let held: Vec<_> = [Some(narrowed), written].into_iter().flatten().collect();
            self.follow_paths(node, &held, parameter, narrow, instance)?;
        }
        self.follow_given_to_bases(generic, parameter, narrow)?;
        // Why not while draining: the caller's loop follows what this one pushed.
        if instance.is_some() {
            self.drain(generic)?;
        }
        Ok(())
    }

    /// Follows, as `narrow`, each value of `parameter` that `node`, of the types `held`, holds.
    fn follow_paths(
        &mut self,
        node: P<Node>,
        held: &[P<Type>],
        parameter: P<Type>,
        narrow: P<Type>,
        instance: Option<P<Type>>,
    ) -> Result<()> {
        let mut paths = Paths::default();
        for &held in held {
            if let Err(reason) = self.paths_to(held, parameter, &mut Vec::new(), &mut paths) {
                return Err(refusal(node, &reason));
            }
        }
        for held in paths.recursive {
            let as_another = widening::handed_to(self.checker, node)
                .into_iter()
                .any(|view| !self.checker.is_type_assignable_to_exported(view, held));
            if !as_another {
                continue;
            }
            let given = Value::of(self.given(held, parameter, narrow));
            if let Err(reason) = self.used(node, &given) {
                return Err(refusal(node, &reason));
            }
        }
        for path in paths.found {
            let value = Value {
                narrow,
                path,
                parameter: instance,
                depth: 0,
            };
            if self.is_copy(&value) {
                continue;
            }
            if let Err(reason) = self.used(node, &value) {
                return Err(refusal(node, &reason));
            }
        }
        // Why not while draining: the caller's loop follows what this one pushed.
        if instance.is_some() {
            self.drain(node)?;
        }
        Ok(())
    }

    /// Adds to `paths` each way from a value of `held` to a value of `parameter` it holds. A map's
    /// keys are elements like its values. A refusal where one is too deep, or there are too many,
    /// to name.
    fn paths_to(
        &mut self,
        held: P<Type>,
        parameter: P<Type>,
        above: &mut Vec<(P<Type>, Step)>,
        paths: &mut Paths,
    ) -> Result<(), Refusal> {
        let held = self.checker.get_non_nullable_type(held);
        if names(held, parameter) {
            let path: Vec<_> = above.iter().map(|(_, step)| step.clone()).collect();
            if !paths.found.contains(&path) {
                paths.found.push(path);
            }
            return Ok(());
        }
        // Why before the next step: `this` and the class it stands for are one type to have met.
        let held = if held.flags().intersects(TypeFlags::TypeParameter) {
            self.resolved(held)
        } else {
            held
        };
        if !self.reaches(held, parameter)? {
            return Ok(());
        }
        // Why stop at a type met above: what it holds is read by steps already named, as long as
        // it is held as that type.
        if above.iter().any(|(ty, _)| *ty == held) {
            let holder = above.first().map(|(ty, _)| *ty);
            paths
                .recursive
                .extend(holder.filter(|holder| !paths.recursive.contains(holder)));
            return Ok(());
        }
        if above.len() == HELD_DEPTH || paths.met == HELD_LIMIT {
            return Err("it is held too deep in a generic type to follow".to_string());
        }
        paths.met += 1;
        for (step, part) in self.parts_of(held)? {
            above.push((held, step));
            let named = self.paths_to(part, parameter, above, paths);
            above.pop();
            named?;
        }
        Ok(())
    }

    /// Whether a value of `parameter` is anywhere in a value of `ty`. Why apart from
    /// [`Self::paths_to`]: each type is read once, so no depth hides one. `true` past the limit.
    fn reaches(&mut self, ty: P<Type>, parameter: P<Type>) -> Result<bool, Refusal> {
        if let Some(&reaches) = self.reached.get(&(ty, parameter)) {
            return Ok(reaches);
        }
        let reaches = self.search(ty, |held| names(held, parameter), false)?;
        self.reached.insert((ty, parameter), reaches);
        Ok(reaches)
    }

    /// Whether `goal` answers for `ty` or for anything a value of it holds, each type read once,
    /// so no depth hides one; `true` past the limit. `arguments` also reads what a type is given
    /// and what its function takes, which no value of it need hold.
    fn search(
        &mut self,
        ty: P<Type>,
        goal: impl Fn(P<Type>) -> bool,
        arguments: bool,
    ) -> Result<bool, Refusal> {
        let mut open = vec![ty];
        let mut seen = HashSet::default();
        while let Some(held) = open.pop() {
            let held = self.checker.get_non_nullable_type(held);
            if goal(held) || seen.len() == HELD_LIMIT {
                return Ok(true);
            }
            if !seen.insert(held) {
                continue;
            }
            open.extend(self.parts_of(held)?.into_iter().map(|(_, part)| part));
            if !arguments {
                continue;
            }
            if widening::is_reference(held) {
                open.extend(crate::type_arguments(self.checker, held).to_vec());
            }
            if let Some(signature) = self.signature(held) {
                for at in 0..signature.parameters().len() {
                    open.push(self.checker.get_type_at_position_exported(signature, at));
                }
            }
        }
        Ok(false)
    }

    /// What a value of `ty` holds, each under the step that reads it: the elements and keys of a
    /// collection, the arguments of another generic of the library, the result of a function and
    /// the members the project declares.
    fn parts_of(&mut self, ty: P<Type>) -> Result<Vec<(Step, P<Type>)>, Refusal> {
        if ty
            .flags()
            .intersects(TypeFlags::Union | TypeFlags::Intersection)
        {
            let types = ty.types().to_vec();
            let mut parts = Vec::new();
            for ty in types {
                parts.extend(self.parts_of(ty)?);
            }
            return Ok(parts);
        }
        // A parameter holds what its constraint does: that of `this` is the class.
        if ty.flags().intersects(TypeFlags::TypeParameter) {
            return match self.checker.get_base_constraint_of_type_exported(ty) {
                Some(constraint) => self.parts_of(constraint),
                None => Ok(Vec::new()),
            };
        }
        if !ty.flags().intersects(TypeFlags::Object) {
            return Ok(Vec::new());
        }
        if self.is_collection(ty) {
            let held = [self.element_type(ty)?, self.key_type(ty)?];
            return Ok(held
                .into_iter()
                .flatten()
                .map(|part| (Step::Element, part))
                .collect());
        }
        let mut parts = Vec::new();
        if let Some(signature) = self.signature(ty) {
            let result = self
                .checker
                .get_return_type_of_signature_exported(signature);
            parts.push((Step::Result, result));
        }
        let library = ty.symbol().is_some_and(|symbol| {
            !symbol.declarations().is_empty()
                && symbol
                    .declarations()
                    .iter()
                    .all(|declaration| !self.declared.contains(declaration))
        });
        if library && widening::is_reference(ty) {
            let arguments = crate::type_arguments(self.checker, ty).to_vec();
            parts.extend(arguments.into_iter().map(|part| (Step::Element, part)));
            return Ok(parts);
        }
        for property in self.checker.get_properties_of_type_exported(ty).to_vec() {
            if property
                .declarations()
                .iter()
                .all(|declaration| self.declared.contains(declaration))
            {
                let part = element_types::symbol_type(self.checker, property);
                parts.push((Step::Member(property.name().to_string()), part));
            }
        }
        let indexes = self.checker.get_index_infos_of_type_exported(ty).to_vec();
        parts.extend(
            indexes
                .into_iter()
                .map(|info| (Step::Element, info.value_type())),
        );
        Ok(parts)
    }

    /// Whether no holder of `value` can write it: a primitive held by itself is a copy. A type
    /// parameter that is given less than its constraint follows one.
    fn is_copy(&self, value: &Value) -> bool {
        self.whole.is_none() && value.path.is_empty() && widening::is_primitive(value.narrow)
    }

    fn push(&mut self, holder: Holder, mut value: Value) {
        value.depth = 0;
        if self.is_copy(&value) {
            return;
        }
        if self.seen.insert((holder, value.clone())) {
            self.pending.push((holder, value));
        }
    }

    fn drain(&mut self, origin: P<Node>) -> Result<()> {
        self.drain_until(origin, None)
    }

    fn drain_until(&mut self, origin: P<Node>, end: Option<P<Node>>) -> Result<()> {
        while let Some((holder, value)) = self.pending.pop() {
            if let Holder::Expression(node) = holder
                && end == Some(node)
                && value.path.is_empty()
            {
                continue;
            }
            if let Holder::Expression(node) = holder
                && node.kind() == Kind::ObjectLiteralExpression
                && !value.path.is_empty()
            {
                self.held_by_this(node, &value);
            }
            let followed = if value.path.len() > PATH_LIMIT {
                Err("it is nested too deeply to follow".to_string())
            } else {
                match holder {
                    Holder::Expression(node) if self.whole.is_some() => {
                        self.whole_expression(node, &value)
                    }
                    Holder::Expression(node) => self.expression(node, &value),
                    Holder::Binding(symbol) if self.whole.is_some() => {
                        self.whole_binding(symbol, &value)
                    }
                    Holder::Binding(symbol) => {
                        self.binding(symbol, &value);
                        Ok(())
                    }
                }
            };
            if let Err(reason) = followed {
                return Err(refusal(origin, &reason));
            }
        }
        Ok(())
    }

    /// `this` of each method and accessor of the object that `literal` makes holds what the
    /// object does. Why by its type's properties: a spread copies another literal's methods.
    fn held_by_this(&mut self, literal: P<Node>, value: &Value) {
        let made = self.checker.get_type_at_location(literal);
        let bodies: Vec<_> = self
            .checker
            .get_properties_of_type_exported(made)
            .to_vec()
            .into_iter()
            .flat_map(|property| property.declarations().to_vec())
            .filter(|&body| {
                body.body().is_some()
                    && body
                        .parent()
                        .is_some_and(|owner| owner.kind() == Kind::ObjectLiteralExpression)
            })
            .collect();
        for body in bodies {
            let mut nodes = Vec::new();
            collect_nodes(body, &mut nodes);
            for node in nodes {
                if node.kind() == Kind::ThisKeyword && this_binding::container(node) == body {
                    self.push(Holder::Expression(node), value.clone());
                }
            }
        }
    }

    /// Whether a holder of type `view` can write what `narrow` excludes.
    fn differs(&mut self, narrow: P<Type>, view: P<Type>) -> bool {
        Walk::strict(self.checker, self.declared).widens(narrow, view, true)
    }

    /// Whether neither the type of `node` nor the type it is handed to can write the value.
    fn harmless(&mut self, node: P<Node>, value: &Value) -> bool {
        let held = element_types::type_at(self.checker, node);
        // Why the annotation too: a binding that holds a generator is retyped to what it holds
        // (`held_iterators::types`), which says nothing of the view it was written as. The name of
        // a `catch` is `unknown` without one, and a test can retype it to an `any[]`.
        let written = self
            .checker
            .symbol_at(node)
            .and_then(|symbol| symbol.value_declaration())
            .and_then(|declaration| match declaration.type_node() {
                Some(written) => Some(self.checker.get_type_at_location(written)),
                None => declaration
                    .parent()
                    .filter(|parent| parent.kind() == Kind::CatchClause)
                    .map(|_| self.checker.get_unknown_type()),
            });
        self.keeps(held, value)
            && written.is_none_or(|written| self.keeps(written, value))
            && widening::handed_to(self.checker, node)
                .into_iter()
                .all(|context| self.keeps(context, value))
    }

    /// Whether a holder of type `view` cannot write what the value's type excludes: it takes no
    /// more than the value's type does. Why not asked whether `view` can hold the value: it does,
    /// also where neither type is assignable to the other, as `K[]` held as `string[]` is held as
    /// `{ push(v: string): number }`.
    fn keeps(&mut self, view: P<Type>, value: &Value) -> bool {
        let view = self.checker.get_non_nullable_type(view);
        self.keeps_along(view, value.narrow, &value.path)
    }

    fn keeps_along(&mut self, view: P<Type>, narrow: P<Type>, path: &[Step]) -> bool {
        let Some((step, rest)) = path.split_first() else {
            let narrow = self.protected(narrow);
            // A copy of an array after a guard can hold its shared elements as
            // `(B & any[])[number]`. This cannot exclude a write through another guard.
            if is_listed(self.checker, narrow) && widening::is_generic(view) {
                return false;
            }
            // Why each object of a union too: a view of `any` asks for an array, which `K[] | boolean`
            // is not, though it can hold one.
            let mut parts = vec![narrow];
            if narrow.flags().intersects(TypeFlags::Union) {
                let objects = narrow.types().iter().copied();
                parts.extend(objects.filter(|part| part.flags().intersects(TypeFlags::Object)));
            }
            return parts
                .into_iter()
                .all(|part| !self.may_reach(part, view) || !self.differs(part, view));
        };
        // A `Map` holds its keys as well as its values.
        let key = if *step == Step::Element {
            self.key_type(view)
        } else {
            Ok(None)
        };
        let Ok(key) = key else {
            return false;
        };
        // Why not by what a generator or an `Iterable` hands out: a project type can name the
        // members it hands that out through. A collection's own iterator cannot be one.
        let by_declaration = *step == Step::Element
            && self.collection_iterator_element(view).is_none()
            && self.library_iterated(view).is_some();
        let part = if by_declaration {
            Ok(None)
        } else {
            self.part(&Value::of(view), step)
        };
        let Ok(part) = part else {
            return false;
        };
        let Some(part) = part else {
            // Why not by the declaration alone for an element: a project type can name the
            // members that a generator hands out what it yields through, `next` among them.
            return self.has_no_part(view)
                && !(*step == Step::Element && self.has_member_of(view, "Generator"));
        };
        [Some(part.narrow), key].into_iter().flatten().all(|end| {
            let end = self.checker.get_non_nullable_type(end);
            self.keeps_along(end, narrow, rest)
        })
    }

    /// Whether a value of `narrow` can come to be held as `view`, through any types in between and
    /// any test that mistakes it. Why asked at all: the flow finds what holds a value by name, which
    /// can be another's.
    pub(super) fn may_reach(&mut self, narrow: P<Type>, view: P<Type>) -> bool {
        if let Some(&known) = self.reachable.get(&(narrow, view)) {
            return known;
        }
        let reaches =
            self.reaches_through(narrow, view, &mut HashSet::default()) || self.is_assumed(view);
        self.reachable.insert((narrow, view), reaches);
        reaches
    }

    /// Whether `view` can hold what a test or an assertion takes a value for, or a part of it. Why
    /// whatever the value is: one that is mistaken gives each part of the object a type that says
    /// nothing of the part.
    fn is_assumed(&mut self, view: P<Type>) -> bool {
        if let Some(&known) = self.assumed_views.get(&view) {
            return known;
        }
        let assumed = match self.assumed.take() {
            Some(assumed) => assumed,
            None => {
                let mut pending: Vec<_> = (self.declared.tests.iter())
                    .flat_map(mistaken::Tested::leaves)
                    .chain(self.declared.assumed.iter().copied())
                    .collect();
                let mut assumed = HashSet::default();
                while let Some(ty) = pending.pop() {
                    let ty = self.checker.get_non_nullable_type(ty);
                    if widening::is_copied(ty) || !assumed.insert(ty) {
                        continue;
                    }
                    // Why `any` where the parts cannot be read, or name new types without end: it
                    // holds anything.
                    match self.parts_of(ty) {
                        Ok(parts) if assumed.len() < HELD_LIMIT => {
                            pending.extend(parts.into_iter().map(|(_, part)| part));
                        }
                        Ok(_) | Err(_) => {
                            assumed.insert(self.checker.get_any_type());
                            break;
                        }
                    }
                }
                assumed
            }
        };
        let holds = assumed
            .iter()
            .any(|&ty| self.reaches_through(ty, view, &mut HashSet::default()));
        self.assumed = Some(assumed);
        self.assumed_views.insert(view, holds);
        holds
    }

    fn reaches_through(
        &mut self,
        narrow: P<Type>,
        view: P<Type>,
        met: &mut HashSet<(P<Type>, P<Type>)>,
    ) -> bool {
        if narrow == view || !met.insert((narrow, view)) || met.len() > REACH_LIMIT {
            return true;
        }
        let arms = |ty: P<Type>| {
            if ty.flags().intersects(TypeFlags::Union) {
                ty.types().to_vec()
            } else {
                vec![ty]
            }
        };
        arms(narrow).into_iter().any(|from| {
            arms(view)
                .into_iter()
                .any(|to| self.fits_in_steps(from, to, met))
        })
    }

    /// [`Self::may_reach`] for two types that are no unions, by assignment alone. Why only what no
    /// step can change says no: `{ a: K; m: number }` is held as `{ m: number }`, and that as
    /// `{ m: number; a?: "z" }`, but what a type requires every type before it had, a list stays
    /// one, and a primitive stays of its kind. Why one part of an intersection is enough: a test
    /// adds what it found.
    fn fits_in_steps(
        &mut self,
        from: P<Type>,
        to: P<Type>,
        met: &mut HashSet<(P<Type>, P<Type>)>,
    ) -> bool {
        let mut open = |ty: P<Type>| {
            // Why `never`: every type takes it, as each list takes a `never[]`.
            ty.flags()
                .intersects(TypeFlags::AnyOrUnknown | TypeFlags::Never)
                || widening::is_generic(ty) && self.mentions_parameter(ty)
        };
        if open(from) || open(to) {
            return true;
        }
        // Why an object for a primitive too: `{}` holds one, and as `{}` it is held as any object
        // that requires nothing it lacks. The list that it is an element of can then be written.
        if (widening::is_copied(from) || widening::is_copied(to))
            && self.checker.is_type_assignable_to_exported(from, to)
        {
            return true;
        }
        if widening::is_copied(to) {
            return self.checker.is_type_assignable_to_exported(to, from);
        }
        if to.flags().intersects(TypeFlags::Intersection) {
            let parts = to.types().to_vec();
            return parts
                .into_iter()
                .any(|part| self.fits_in_steps(from, part, met));
        }
        let library = |flow: &Self, ty: P<Type>| {
            widening::is_reference(ty) && widening::is_library_type(flow.declared, ty)
        };
        if is_listed(self.checker, from) && is_listed(self.checker, to)
            || from.symbol() == to.symbol() && library(self, from) && library(self, to)
        {
            let from = crate::type_arguments(self.checker, from).to_vec();
            let to = crate::type_arguments(self.checker, to).to_vec();
            return if from.len() == to.len() {
                let mut pairs = from.into_iter().zip(to);
                pairs.all(|(from, to)| self.reaches_through(from, to, met))
            } else {
                // Why an empty tuple too: it has no element to compare, and any list can hold it.
                from.is_empty()
                    || to.is_empty()
                    || from
                        .iter()
                        .any(|&from| to.iter().any(|&to| self.reaches_through(from, to, met)))
            };
        }
        if self.signature(from).is_some() && self.signature(to).is_some() {
            return true;
        }
        for property in self.checker.get_properties_of_type_exported(to).to_vec() {
            if property.flags().intersects(tsrs_ast::SymbolFlags::Optional) {
                continue;
            }
            let Some(own) = self
                .checker
                .get_property_of_type_exported(from, property.name())
            else {
                return false;
            };
            let own = element_types::symbol_type(self.checker, own);
            let taken = element_types::symbol_type(self.checker, property);
            if !self.reaches_through(own, taken, met) {
                return false;
            }
        }
        true
    }

    /// Whether `ty` is built over a type parameter: `V`, `V[]`, `Map<K, V>`, `{ items: V[] }`.
    /// `true` where that cannot be read.
    pub(super) fn mentions_parameter(&mut self, ty: P<Type>) -> bool {
        if let Some(&mentions) = self.mentioned.get(&ty) {
            return mentions;
        }
        let mentions = self.search(ty, is_parameter, true).unwrap_or(true);
        self.mentioned.insert(ty, mentions);
        mentions
    }

    /// Whether `ty` is a primitive, or a type the project declares, which has only what it says.
    fn has_no_part(&mut self, ty: P<Type>) -> bool {
        if ty.flags().intersects(TypeFlags::Union) {
            return ty
                .types()
                .to_vec()
                .into_iter()
                .all(|ty| self.has_no_part(ty));
        }
        let primitive = TypeFlags::StringLike
            | TypeFlags::NumberLike
            | TypeFlags::BooleanLike
            | TypeFlags::Never;
        // Why not a type parameter, which the project declares too: it stands for any type.
        if ty.flags().intersects(TypeFlags::TypeParameter) {
            return false;
        }
        ty.flags().intersects(primitive)
            // Why not an iterable: a loop over it hands out what its declaration need not name.
            || !self.has_member_of(ty, "Iterable") && ty.symbol().is_some_and(|symbol| {
                !symbol.declarations().is_empty()
                    && symbol
                        .declarations()
                        .iter()
                        .all(|declaration| self.declared.contains(declaration))
            })
    }

    /// Whether `ty`, or a member of a union, has a member that the default library's `name` has.
    fn has_member_of(&mut self, ty: P<Type>, name: &str) -> bool {
        let Some(library) =
            self.checker
                .get_global_symbol_exported(name, tsrs_ast::SymbolFlags::Type, None)
        else {
            return false;
        };
        let library = self.checker.get_declared_type_of_symbol_exported(library);
        let arms = if ty.flags().intersects(TypeFlags::Union) {
            ty.types().to_vec()
        } else {
            vec![ty]
        };
        self.checker
            .get_properties_of_type_exported(library)
            .to_vec()
            .into_iter()
            .any(|member| {
                arms.iter().any(|&arm| {
                    self.checker
                        .get_property_of_type_exported(arm, member.name())
                        .is_some()
                })
            })
    }

    fn expression(&mut self, node: P<Node>, value: &Value) -> Result<(), Refusal> {
        let view = self.checker.get_type_at_location(node);
        let value = &self.held_in(view, value);
        // Why apart: `return (x)` or `a ?? b` typed by a parameter only passes on what it holds.
        let passes_on = matches!(
            origin(node),
            Origin::Wraps(_) | Origin::Stored | Origin::Either(..)
        ) && {
            let held = element_types::type_at(self.checker, node);
            self.mentions_parameter(held)
        };
        // Why not where the parent's value is this one: an inferred join types the parent wider,
        // with nothing here to say so.
        // The same where a new literal is part of another, or of a result: the join is of those.
        let held_further = match sink(node) {
            // A `catch` names no type to ask, as a test there gives the value any.
            Sink::Through(_) | Sink::Thrown => true,
            Sink::ArrayElement(_)
            | Sink::Property { .. }
            | Sink::Spread(_)
            | Sink::ObjectSpread(_)
            | Sink::Returned(_)
            | Sink::Yielded { .. } => matches!(origin(node), Origin::Literal),
            Sink::Unused
            | Sink::Compared
            | Sink::Assigned { .. }
            | Sink::Initializes(_)
            | Sink::Member(_)
            | Sink::Element(_)
            | Sink::Callee(_)
            | Sink::Tag(_)
            | Sink::Argument(_)
            | Sink::Iterated(_)
            | Sink::Awaited(_)
            | Sink::Declares(_)
            | Sink::Default(_)
            | Sink::Unknown(_) => false,
        };
        if !passes_on
            && self.harmless(node, value)
            && !self.enters_generic(node, value)?
            && !held_further
        {
            return Ok(());
        }
        self.used(node, value)
    }

    /// `operand`, which a `throw` throws, goes to each `catch` and each rejection handler that can
    /// receive it, and to all of the program where that is not proven.
    fn thrown(&mut self, operand: P<Node>, value: &Value) -> Result<(), Refusal> {
        let Some(catchers) = self.catchers(operand) else {
            return self.raised_anywhere(value);
        };
        for name in catchers.caught {
            self.bound(name, value)?;
        }
        for handler in catchers.handlers {
            self.callback(Some(&handler), &[(0, value)])?;
        }
        Ok(())
    }

    /// Follows `value` to where what is around `node`, which holds it, puts it.
    fn used(&mut self, node: P<Node>, value: &Value) -> Result<(), Refusal> {
        match sink(node) {
            Sink::Unused | Sink::Compared => {}
            Sink::Thrown => return self.thrown(node, value),
            Sink::Through(parent) => self.through(parent, value),
            Sink::Assigned { binary, target } => {
                let target = tsrs_ast::skip_parentheses(target);
                self.through(binary, value);
                return self.assigned(target, value);
            }
            Sink::Initializes(declaration) => return self.declaration(declaration, value),
            Sink::Member(access) => {
                let name = access.as_property_access_expression().name().text();
                return self.member(access, name, value);
            }
            Sink::Element(access) => return self.element(access, value),
            Sink::Callee(call) => return self.invoked(call, value),
            Sink::Argument(call) => return self.argument(call, node, value),
            Sink::Returned(function) => return self.returned(function, value),
            Sink::ArrayElement(literal) => {
                self.push(Holder::Expression(literal), value.within(Step::Element))
            }
            Sink::Property { literal, name } => {
                let Some(member) = member_name(name) else {
                    return Err(unfollowed(node.parent().unwrap_or(literal)));
                };
                self.push(
                    Holder::Expression(literal),
                    value.within(Step::Member(member)),
                );
            }
            Sink::Spread(spread) => return self.spread_element(spread, value),
            Sink::ObjectSpread(spread) => self.spread_object(spread, value),
            Sink::Iterated(statement) => return self.for_of(statement, value),
            Sink::Awaited(parent) => return self.awaited(parent, node, value),
            Sink::Yielded {
                expression,
                delegated,
            } => return self.yielded(expression, delegated, value),
            Sink::Tag(parent)
            | Sink::Declares(parent)
            | Sink::Default(parent)
            | Sink::Unknown(parent) => {
                return Err(unfollowed(parent));
            }
        }
        Ok(())
    }

    fn through(&mut self, parent: P<Node>, value: &Value) {
        self.push(Holder::Expression(parent), value.clone());
    }
}

/// The error for the value that `origin` hands to a wider type.
pub(super) fn refusal(origin: P<Node>, reason: &str) -> anyhow::Error {
    let written = if origin.kind() == Kind::ClassDeclaration {
        origin
            .name()
            .map_or_else(String::new, |name| name.text().to_string())
    } else {
        tsrs_scanner::get_text_of_node(origin).to_string()
    };
    crate::files::at_node(
        typeudon_hir::Unsupported::reject(format!(
            "`{written}` is given to a wider type through which its own type can be broken: {reason}; give both the same type, or pass a copy that shares nothing with it"
        )),
        origin,
    )
}

/// Why `node`, a call or a write, is refused where it reaches a tuple.
fn breaks_tuple(node: P<Node>) -> Refusal {
    format!(
        "`{}` can give a tuple a length that its type excludes, or a position a value that it excludes",
        tsrs_scanner::get_text_of_node(node)
    )
}

pub(super) fn unfollowed(node: P<Node>) -> Refusal {
    format!(
        "what `{}` does with it cannot be followed",
        tsrs_scanner::get_text_of_node(node)
    )
}

/// The name a member is followed by; `None` for a computed one.
pub(in crate::check) fn member_name(name: P<Node>) -> Option<String> {
    matches!(
        name.kind(),
        Kind::Identifier | Kind::PrivateIdentifier | Kind::StringLiteral | Kind::NumericLiteral
    )
    .then(|| name.text().to_string())
}

fn is_inside(node: P<Node>, ancestor: P<Node>) -> bool {
    std::iter::successors(node.parent(), |node| node.parent()).any(|node| node == ancestor)
}

/// The generic declaration whose type parameter `parameter` is.
fn generic_of(parameter: P<Type>) -> Option<P<Node>> {
    parameter.symbol()?.declarations().first()?.parent()
}

fn is_container(checker: &mut Checker, ty: P<Type>) -> bool {
    is_listed(checker, ty)
}

/// Whether `ty` is `parameter`, alone or with what a test added to it.
fn names(ty: P<Type>, parameter: P<Type>) -> bool {
    ty == parameter
        || ty
            .flags()
            .intersects(TypeFlags::Union | TypeFlags::Intersection)
            && ty.types().iter().any(|part| names(*part, parameter))
}

/// Whether `ty` is a type parameter, alone or with what a test added to it.
fn is_parameter(ty: P<Type>) -> bool {
    ty.flags().intersects(TypeFlags::TypeParameter)
        || ty
            .flags()
            .intersects(TypeFlags::Union | TypeFlags::Intersection)
            && ty.types().iter().any(|&part| is_parameter(part))
}

/// The expressions that `function` answers.
fn results_of(function: P<Node>) -> Vec<P<Node>> {
    let Some(body) = function.body() else {
        return Vec::new();
    };
    if body.kind() != Kind::Block {
        return vec![body];
    }
    let mut nodes = Vec::new();
    collect_nodes(body, &mut nodes);
    nodes
        .into_iter()
        .filter(|node| {
            node.kind() == Kind::ReturnStatement && enclosing_function(*node) == Some(function)
        })
        .filter_map(|node| node.expression())
        .collect()
}
