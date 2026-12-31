//! A generic body holds a value of its type parameter as the constraint, so what it writes there
//! is judged against each type the parameter is given.
//!
//! Why here and not at each call: the value can reach the body wrapped in a literal or an array,
//! sit in a generic class's field, or be built from a literal that has no other holder.

use super::widening::{self, Walk, is_listed};
use super::*;
use crate::check::registration::SymbolAt;
use tsrs_checker::{ObjectFlags, TypeFlags};

/// Why a limit: a type that names itself in a longer type has no last member. Past it the
/// program is refused, because what a parameter is given there goes unread.
const UNIFY_DEPTH: u32 = 32;

/// The type parameters of the project's generics with each type they are given that is narrower
/// than their constraint.
pub(super) struct Instances<'a> {
    checker: &'a mut Checker,
    declared: Declared,
    given: HashSet<(P<Type>, P<Type>)>,
    /// The pairs of object types already read.
    unified: HashSet<(P<Type>, P<Type>)>,
    given_in_order: Vec<(P<Type>, P<Type>)>,
    /// In source order, so the refusal is the same from one compile to the next.
    narrowed: Vec<Narrowed>,
    /// The first type given whose setter an assignment through the constraint can hand too narrow
    /// a value.
    called: Option<(P<Type>, P<Type>)>,
    /// What a call through a constraint can pass to a method of the type given.
    passed: Vec<P<Type>>,
    /// A type whose arguments were not all read ([`UNIFY_DEPTH`]).
    unread: Option<P<Type>>,
}

/// A parameter whose values are followed, held as a type it is given.
pub(super) struct Narrowed {
    pub(super) parameter: P<Type>,
    pub(super) argument: P<Type>,
    /// Whether the generic can write what its constraint does not name only where a test has
    /// given the value a type.
    pub(super) tested_only: bool,
}

/// What the program gives the type parameters of its generics.
#[derive(Default)]
pub struct Record {
    /// Each parameter with each type it is given.
    pub(super) given: HashSet<(P<Type>, P<Type>)>,
    /// Those given less than they admit: a place typed by one holds less than its constraint does.
    pub(super) narrowed: HashSet<P<Type>>,
}

/// What stands for each type parameter in the instances the program makes.
#[derive(Default)]
pub(super) struct Replacements {
    /// Each parameter with its arguments, a parameter that may not be null as the parameter.
    pub(super) by: Vec<(P<Type>, Vec<P<Type>>)>,
    /// The parameters with no last instance: replacing one leads to a parameter that comes back
    /// inside a larger type, as the `T` of a generic that gives itself a `T[]`.
    pub(super) endless: HashSet<P<Type>>,
}

impl Record {
    pub(super) fn replacements(&self, checker: &mut Checker) -> Replacements {
        let mut by: HashMap<P<Type>, Vec<P<Type>>> = HashMap::default();
        for &(parameter, argument) in &self.given {
            let argument = bare_parameter(checker, argument).unwrap_or(argument);
            let arguments = by.entry(parameter).or_default();
            // Why not itself: it adds no instance.
            if argument != parameter && !arguments.contains(&argument) {
                arguments.push(argument);
            }
        }
        // Each parameter that an argument names, and whether the argument is more than it.
        let mut leads: HashMap<P<Type>, Vec<(P<Type>, bool)>> = HashMap::default();
        let string = checker.get_string_type();
        for (&parameter, arguments) in &by {
            for &argument in arguments {
                for &named in by.keys() {
                    let mapper = tsrs_checker::mapper::new_simple_type_mapper(named, string);
                    if checker.instantiate_type(argument, Some(mapper)) != argument {
                        let larger = argument != named;
                        leads.entry(parameter).or_default().push((named, larger));
                    }
                }
            }
        }
        let reached = |from: P<Type>| {
            let mut met = HashSet::default();
            let mut open = vec![from];
            while let Some(parameter) = open.pop() {
                if met.insert(parameter) {
                    let next = leads.get(&parameter).into_iter().flatten();
                    open.extend(next.map(|&(named, _)| named));
                }
            }
            met
        };
        let growing: Vec<_> = leads
            .iter()
            .filter(|&(parameter, leads)| {
                leads
                    .iter()
                    .any(|&(named, larger)| larger && reached(named).contains(parameter))
            })
            .map(|(&parameter, _)| parameter)
            .collect();
        let endless = by
            .keys()
            .copied()
            .filter(|&parameter| {
                let reached = reached(parameter);
                growing.iter().any(|growing| reached.contains(growing))
            })
            .collect();
        let mut by: Vec<_> = by.into_iter().collect();
        by.sort_by_key(|(parameter, _)| parameter.id());
        Replacements { by, endless }
    }
}

/// The type parameter that `ty` is but for null, as `T & {}` and `T & ({} | undefined)` are `T`.
fn bare_parameter(checker: &mut Checker, ty: P<Type>) -> Option<P<Type>> {
    if ty.flags().intersects(TypeFlags::TypeParameter) {
        return Some(ty);
    }
    if !ty
        .flags()
        .intersects(TypeFlags::Union | TypeFlags::Intersection)
    {
        return None;
    }
    let mut found = None;
    for part in ty.types().to_vec() {
        if part
            .flags()
            .intersects(TypeFlags::Undefined | TypeFlags::Null)
            || part.flags().intersects(TypeFlags::Object)
                && checker.is_empty_anonymous_object_type(part)
        {
            continue;
        }
        let parameter = bare_parameter(checker, part)?;
        if found.is_some_and(|found| found != parameter) {
            return None;
        }
        found = Some(parameter);
    }
    found
}

/// What reading the record leaves to be refused or followed.
pub(super) struct Found {
    /// Those whose type is narrower than the parameter's constraint.
    pub(super) narrowed: Vec<Narrowed>,
    /// A type given and the constraint it is assigned through, where no follow reaches the value.
    pub(super) called: Option<(P<Type>, P<Type>)>,
    /// What [`widening::calls_wider`] leaves to be followed.
    pub(super) passed: Vec<P<Type>>,
    /// A type nested too deeply to read what it gives the parameters.
    pub(super) unread: Option<P<Type>>,
}

impl<'a> Instances<'a> {
    pub(super) fn of(
        checker: &'a mut Checker,
        nodes: &[P<Node>],
        declared: Declared,
    ) -> (Declared, Found) {
        let mut instances = Self {
            checker,
            declared,
            given: HashSet::default(),
            unified: HashSet::default(),
            given_in_order: Vec::new(),
            narrowed: Vec::new(),
            called: None,
            passed: Vec::new(),
            unread: None,
        };
        for &node in nodes {
            match node.kind() {
                Kind::CallExpression => instances.call(node),
                Kind::NewExpression => {
                    instances.call(node);
                    let made = instances.checker.get_type_at_location(node);
                    instances.class(made);
                }
                Kind::ClassDeclaration => {
                    let Some(name) = node.name() else {
                        continue;
                    };
                    let Some(symbol) = instances.checker.symbol_at(name) else {
                        continue;
                    };
                    let class = instances
                        .checker
                        .get_declared_type_of_symbol_exported(symbol);
                    for &base in crate::check::inheritance::base_types(instances.checker, class) {
                        instances.class(base);
                    }
                }
                _ => {}
            }
        }
        let given = instances.reached();
        instances.narrow(given.clone());
        instances.calls_through_constraints(&given);
        let found = Found {
            narrowed: instances.narrowed,
            called: instances.called,
            passed: instances.passed,
            unread: instances.unread,
        };
        (instances.declared, found)
    }

    fn call(&mut self, call: P<Node>) {
        let signature = self.checker.get_resolved_signature_exported(call);
        let Some(declaration) = signature
            .declaration()
            .filter(|declaration| self.declared.contains(declaration))
        else {
            return;
        };
        for (at, &parameter) in super::taken_parameters(declaration).iter().enumerate() {
            if parameter.type_node().is_none() {
                continue;
            }
            let mut written = self.checker.get_type_at_location(parameter);
            // A rest parameter takes each argument as its element.
            if parameter
                .as_parameter_declaration()
                .dot_dot_dot_token()
                .is_some()
            {
                // `...a: A` takes the whole rest array as its type argument.
                if !self.checker.is_array_type(written) {
                    if let Some(&taken) = signature.parameters().get(at) {
                        let taken = crate::check::element_types::symbol_type(self.checker, taken);
                        self.unify(written, taken, 0);
                    }
                    continue;
                }
                let Some(&element) = crate::type_arguments(self.checker, written).first() else {
                    continue;
                };
                written = element;
            }
            let taken = self.checker.get_type_at_position_exported(signature, at);
            self.unify(written, taken, 0);
        }
        self.type_arguments_of(signature, declaration);
        // Why the implementation too: the call resolves its signature through an overload
        // declaration, while the body writes the implementation's own type parameters. The
        // checker gives each position of the resolved signature to the implementation's
        // parameter in that position, so both identities receive the same type arguments.
        if let Some(body) = implementation(declaration)
            && body != declaration
            && self.declared.contains(&body)
            && let Ok(arguments) = generic_arguments(self.checker, call, body)
        {
            for (&parameter, (argument, _)) in body.type_parameters().iter().zip(arguments) {
                let parameter = self.checker.get_type_at_location(parameter);
                self.unify(parameter, argument, 0);
            }
        }
    }

    /// What the call of `signature` gives each type parameter, which no parameter need show: one
    /// written, defaulted or taken from where the result goes.
    fn type_arguments_of(&mut self, signature: P<tsrs_checker::Signature>, declaration: P<Node>) {
        let Some((generic, mapper)) = signature.target().zip(signature.mapper()) else {
            return;
        };
        let written = declaration.type_parameters();
        for (at, &parameter) in generic.type_parameters().iter().enumerate() {
            let argument = self.checker.instantiate_type(parameter, Some(mapper));
            // Why the declared one: a member of an instance has copies of its own parameters.
            let parameter = written
                .get(at)
                .map_or(parameter, |&node| self.checker.get_type_at_location(node));
            self.unify(parameter, argument, 0);
        }
    }

    /// The type arguments of an instance of a generic class of the project.
    fn class(&mut self, instance: P<Type>) {
        if !instance.flags().intersects(TypeFlags::Object)
            || !instance.object_flags().intersects(ObjectFlags::Reference)
        {
            return;
        }
        let Some(declaration) = instance.symbol().and_then(|symbol| {
            symbol.declarations().iter().copied().find(|declaration| {
                declaration.kind() == Kind::ClassDeclaration && self.declared.contains(declaration)
            })
        }) else {
            return;
        };
        let arguments = crate::type_arguments(self.checker, instance).to_vec();
        for (parameter, argument) in declaration.type_parameters().iter().zip(arguments) {
            let parameter = self.checker.get_type_at_location(*parameter);
            self.unify(parameter, argument, 0);
        }
    }

    /// Notes what `taken` puts where `written` names a type parameter.
    fn unify(&mut self, written: P<Type>, taken: P<Type>, depth: u32) {
        let taken = self.checker.get_non_nullable_type(taken);
        // Why before the next step: a `V` that may be null loses its null as `V & {}`.
        let written = if written.flags().intersects(TypeFlags::TypeParameter) {
            written
        } else {
            self.checker.get_non_nullable_type(written)
        };
        if written == taken {
            return;
        }
        if written.flags().intersects(TypeFlags::TypeParameter) {
            self.note(written, taken);
            return;
        }
        if written.flags().intersects(TypeFlags::Intersection) {
            for part in written.types().to_vec() {
                if part.flags().intersects(TypeFlags::TypeParameter) {
                    self.unify(part, taken, depth);
                }
            }
            return;
        }
        if written.flags().intersects(TypeFlags::Union) {
            if depth == UNIFY_DEPTH {
                self.unread.get_or_insert(written);
                return;
            }
            for part in written.types().to_vec() {
                self.unify(part, taken, depth + 1);
            }
            return;
        }
        // Why once: a type that names itself in many members is otherwise read at every path.
        if !written.flags().intersects(TypeFlags::Object)
            || !taken.flags().intersects(TypeFlags::Object)
            || !self.unified.insert((written, taken))
        {
            return;
        }
        if depth == UNIFY_DEPTH {
            self.unread.get_or_insert(written);
            return;
        }
        // A parameter given only by a callback shows in what that takes and answers.
        if let Some(signature) = called_signature(self.checker, written)
            && let Some(given) = called_signature(self.checker, taken)
        {
            for at in 0..crate::check::signature_positions::shared(self.checker, signature, given) {
                let written = self.checker.get_type_at_position_exported(signature, at);
                let taken = self.checker.get_type_at_position_exported(given, at);
                self.unify(written, taken, depth + 1);
            }
            let written = self
                .checker
                .get_return_type_of_signature_exported(signature);
            let taken = self.checker.get_return_type_of_signature_exported(given);
            self.unify(written, taken, depth + 1);
        }
        // Why not by position for two generics of the project: one can order its parameters
        // otherwise, so their members are paired.
        let pairs: Vec<_> = if written.object_flags().intersects(ObjectFlags::Reference)
            && taken.object_flags().intersects(ObjectFlags::Reference)
            && !self.are_two_declarations(written, taken)
        {
            let written = crate::type_arguments(self.checker, written).to_vec();
            let taken = crate::type_arguments(self.checker, taken).to_vec();
            written.into_iter().zip(taken).collect()
        } else if is_listed(self.checker, written) {
            return;
        } else {
            let properties = self
                .checker
                .get_properties_of_type_exported(written)
                .to_vec();
            properties
                .into_iter()
                .filter_map(|property| {
                    let held = self
                        .checker
                        .get_property_of_type_exported(taken, property.name())?;
                    Some((
                        element_types::symbol_type(self.checker, property),
                        element_types::symbol_type(self.checker, held),
                    ))
                })
                .collect()
        };
        for (written, taken) in pairs {
            self.unify(written, taken, depth + 1);
        }
    }

    /// Whether `one` and `other` are of two types that the project declares.
    fn are_two_declarations(&self, one: P<Type>, other: P<Type>) -> bool {
        let declared = |ty: P<Type>| {
            ty.symbol().filter(|symbol| {
                symbol
                    .declarations()
                    .iter()
                    .any(|declaration| self.declared.contains(declaration))
            })
        };
        declared(one)
            .zip(declared(other))
            .is_some_and(|(one, other)| one != other)
    }

    fn note(&mut self, parameter: P<Type>, argument: P<Type>) {
        if !self.given.insert((parameter, argument)) {
            return;
        }
        self.given_in_order.push((parameter, argument));
    }

    /// What a call through each constraint can hand the type given for it. Why after
    /// [`Self::narrow`]: it asks what places of a type parameter hold.
    fn calls_through_constraints(&mut self, given: &[(P<Type>, P<Type>)]) {
        for &(parameter, argument) in given {
            let Some(constraint) = self.checker.get_base_constraint_of_type_exported(parameter)
            else {
                continue;
            };
            match widening::calls_wider(self.checker, argument, constraint, &self.declared) {
                Ok(passed) => self.passed.extend(passed),
                Err(_) => {
                    self.called.get_or_insert((argument, constraint));
                }
            }
        }
    }

    /// Which parameters are given less than their constraint admits. Why until none is added: one
    /// that is given another parameter is narrowed where that other one is.
    fn narrow(&mut self, mut open: Vec<(P<Type>, P<Type>)>) {
        self.declared.record = Some(Record {
            given: std::mem::take(&mut self.given),
            narrowed: HashSet::default(),
        });
        loop {
            let before = open.len();
            open.retain(|&(parameter, argument)| {
                let Some(constraint) = self.checker.get_base_constraint_of_type_exported(parameter)
                else {
                    return true;
                };
                // Why a place too and not the value alone: a primitive is copied, and an `S[]` of
                // a literal type can still be written what that type excludes.
                if !Walk::new(self.checker, &self.declared).held_as(argument, constraint) {
                    return true;
                }
                if let Some(record) = &mut self.declared.record {
                    record.narrowed.insert(parameter);
                }
                let tested_only =
                    Walk::new(self.checker, &self.declared).writes_nothing(constraint);
                self.narrowed.push(Narrowed {
                    parameter,
                    argument,
                    tested_only,
                });
                false
            });
            if open.len() == before {
                break;
            }
        }
        for (parameter, argument) in open {
            self.tested(parameter, argument);
        }
    }

    /// Each parameter with each type it is given and each that reaches it through another
    /// generic. Why before any is judged: a forwarded type is then judged as one given directly,
    /// whatever the constraints on the way say of it.
    fn reached(&mut self) -> Vec<(P<Type>, P<Type>)> {
        let given = std::mem::take(&mut self.given_in_order);
        let mut met = HashSet::default();
        let mut pairs = Vec::new();
        for &(parameter, argument) in &given {
            // Why the argument too: what a parameter is given need not all be known.
            for argument in std::iter::once(argument).chain(self.reaching(argument, &given)) {
                if argument != parameter && met.insert((parameter, argument)) {
                    pairs.push((parameter, argument));
                }
            }
        }
        pairs
    }

    /// Follows, where a test types its values, a parameter whose constraint names nothing of what
    /// a write could break: there is none, or it leaves members of `argument` out.
    fn tested(&mut self, parameter: P<Type>, argument: P<Type>) {
        let constraint = self.checker.get_base_constraint_of_type_exported(parameter);
        let mut walk = Walk::new(self.checker, &self.declared);
        let breakable = match constraint {
            Some(constraint) => walk.omits_breakable(argument, constraint),
            None => walk.breakable(argument),
        };
        if breakable {
            self.narrowed.push(Narrowed {
                parameter,
                argument,
                tested_only: true,
            });
        }
    }

    /// The types that reach a place given `argument`: itself, or where it is another parameter,
    /// what that one is given. Array layers around a parameter are retained.
    fn reaching(&mut self, argument: P<Type>, given: &[(P<Type>, P<Type>)]) -> Vec<P<Type>> {
        let mut pending = vec![argument];
        let mut met = HashSet::default();
        let mut reaching = Vec::new();
        while let Some(ty) = pending.pop() {
            if !met.insert(ty) {
                continue;
            }
            let mut element = ty;
            let mut depth = 0;
            while self.checker.is_array_type(element) {
                if depth == UNIFY_DEPTH {
                    self.unread.get_or_insert(ty);
                    break;
                }
                depth += 1;
                let [inner] = crate::type_arguments(self.checker, element) else {
                    self.unread.get_or_insert(ty);
                    break;
                };
                element = *inner;
            }
            // A forwarded parameter can be read as `S & {}` even inside an array.
            let parts = if element.flags().intersects(TypeFlags::Intersection) {
                element.types().to_vec()
            } else {
                vec![element]
            };
            let parameters: Vec<_> = parts
                .into_iter()
                .filter(|part| part.flags().intersects(TypeFlags::TypeParameter))
                .collect();
            if parameters.is_empty() || depth > 0 {
                // An additional concrete projection cannot replace a symbolic origin.
                reaching.push(ty);
            }
            // Independent arguments are not evidence for a joint instantiation.
            if depth > 0 && parameters.len() > 1 {
                self.unread.get_or_insert(ty);
                continue;
            }
            for parameter in parameters {
                for &(source, target) in given {
                    if source == parameter {
                        pending.push(if depth == 0 {
                            target
                        } else {
                            let mapper =
                                tsrs_checker::mapper::new_simple_type_mapper(source, target);
                            self.checker.instantiate_type(ty, Some(mapper))
                        });
                    }
                }
            }
        }
        reaching
    }
}
