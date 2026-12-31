//! Where a followed value leaves a generic, the holders that belong to another instantiation.
//!
//! A value followed from a type parameter's instantiation is in the calls and instances made with
//! that argument. One made with an argument that is not of the value's type holds values of its
//! own; what is passed into it is an upcast, followed by itself. The same holds for a member of a
//! class that no holder of the written object can be read as.
//!
//! That holds only while the value is held as the parameter, or as a type no wider than its own.
//! Held as the constraint it has no upcast left, so [`Flow::held_in`] ends the tie there and every
//! instantiation it is then put into is followed.

use super::*;
use crate::check::registration::SymbolAt;
use crate::check::source::is_in_generic;
use tsrs_ast::ModifierFlags;

/// The type parameter declared by `generic` that `ty` names.
fn parameter_of(generic: P<Node>, ty: P<Type>) -> Option<P<Type>> {
    if ty.flags().intersects(TypeFlags::TypeParameter)
        && ty
            .symbol()
            .and_then(|symbol| symbol.declarations().first().copied())
            .and_then(|declaration| declaration.parent())
            == Some(generic)
    {
        return Some(ty);
    }
    if ty
        .flags()
        .intersects(TypeFlags::Union | TypeFlags::Intersection)
    {
        return ty
            .types()
            .iter()
            .find_map(|&part| parameter_of(generic, part));
    }
    None
}

impl Flow<'_> {
    /// `value` as a place of type `view` holds it: of no instantiation where the place can hold
    /// more than the value's type at the end of its path.
    pub(super) fn held_in(&mut self, view: P<Type>, value: &Value) -> Value {
        if value.parameter.is_none() || self.is_held_as_its_own(view, value) {
            return value.clone();
        }
        value.of_any_instance()
    }

    fn is_held_as_its_own(&mut self, view: P<Type>, value: &Value) -> bool {
        let mut end = view;
        for step in &value.path {
            let Ok(Some(part)) = self.part(&Value::of(end), step) else {
                return false;
            };
            end = part.narrow;
        }
        let end = self.checker.get_non_nullable_type(end);
        let arms = if end.flags().intersects(TypeFlags::Union) {
            end.types().to_vec()
        } else {
            vec![end]
        };
        arms.into_iter().all(|arm| {
            // Why any parameter: a value reaches another generic's as an argument, which ends the
            // tie where that one is given more, and an upcast from one parameter to another is
            // followed by itself. Why not `any`: it is assignable to what it can hold more than.
            is_parameter(arm)
                || !arm.flags().intersects(TypeFlags::Any)
                    && self
                        .checker
                        .is_type_assignable_to_exported(arm, value.narrow)
        })
    }

    /// Whether `actual`, what an instantiation makes of the declared `written`, puts another type
    /// than the value's where the value is.
    fn other_instance(
        &mut self,
        written: P<Type>,
        actual: P<Type>,
        path: &[Step],
        value: &Value,
        parameter: P<Type>,
    ) -> bool {
        let mut ends = [written, actual];
        for step in path {
            for end in &mut ends {
                let Ok(Some(part)) = self.part(&Value::of(*end), step) else {
                    return false;
                };
                *end = part.narrow;
            }
        }
        let [written, actual] = ends.map(|end| self.checker.get_non_nullable_type(end));
        // Why the declared end: a member or result written without the parameter is the same in
        // every instantiation.
        if !names(written, parameter) {
            return false;
        }
        // A call inside another generic sees that generic's parameter, not the one whose
        // instantiation is followed. Only the same parameter continues a symbolic value.
        if self.mentions_parameter(actual) {
            return self.mentions_parameter(value.narrow)
                && !self.checker.is_type_identical_to(actual, value.narrow)
                && !names(actual, value.narrow);
        }
        !self
            .checker
            .is_type_assignable_to_exported(actual, value.narrow)
    }

    /// Whether `generic` declares the parameter the value is followed from.
    fn declares(&mut self, generic: P<Node>, value: &Value) -> bool {
        value
            .parameter
            .and_then(|parameter| parameter.symbol())
            .is_some_and(|symbol| {
                symbol
                    .declarations()
                    .first()
                    .and_then(|declaration| declaration.parent())
                    == Some(generic)
            })
    }

    /// The parameter of `generic` that gives the followed value its type: either the generic
    /// whose instantiation the follow started in, or the outer parameter that the value's type
    /// still names when one parameter is given another.
    fn declared_by(&mut self, generic: P<Node>, value: &Value) -> Option<P<Type>> {
        if let Some(parameter) = value.parameter
            && parameter_of(generic, parameter).is_some()
        {
            return Some(parameter);
        }
        parameter_of(generic, value.narrow)
            .or_else(|| parameter_of(generic, self.checker.get_non_nullable_type(value.narrow)))
    }

    /// Whether `call` of `function` is one that holds other values than the followed one at its
    /// argument `at`.
    pub(super) fn other_call(
        &mut self,
        function: P<Node>,
        call: P<Node>,
        at: usize,
        value: &Value,
    ) -> bool {
        let signature = self.checker.get_resolved_signature_exported(call);
        if is_in_generic(call) || signature.declaration().and_then(implementation) != Some(function)
        {
            return false;
        }
        let Some(&taken) = taken_parameters(function).get(at) else {
            return false;
        };
        let written = self.checker.get_type_at_location(taken);
        let Some(parameter) = self.instantiation_parameter(function, value, written) else {
            return false;
        };
        let actual = self.checker.get_type_at_position_exported(signature, at);
        self.other_instance(written, actual, &value.path, value, parameter)
    }

    /// The parameter of `generic` that an instantiation gives `value`, or the parameter its
    /// declared type names when one parameter is given another.
    fn instantiation_parameter(
        &mut self,
        generic: P<Node>,
        value: &Value,
        declared: P<Type>,
    ) -> Option<P<Type>> {
        self.declared_by(generic, value).or_else(|| {
            self.mentions_parameter(value.narrow)
                .then(|| parameter_of(generic, declared))
                .flatten()
        })
    }

    /// Whether what `call` answers is not the followed value, which its callee's result holds.
    pub(super) fn other_answer(&mut self, call: P<Node>, value: &Value) -> bool {
        let Some((Step::Result, rest)) = value.path.split_first() else {
            return false;
        };
        let signature = self.checker.get_resolved_signature_exported(call);
        let Some(function) = signature.declaration().and_then(implementation) else {
            return false;
        };
        let ty = self.checker.get_type_at_location(function);
        let Some(declared) = self.signature(ty) else {
            return false;
        };
        let written = self.checker.get_return_type_of_signature_exported(declared);
        let Some(parameter) = self.instantiation_parameter(function, value, written) else {
            return false;
        };
        let actual = self.checker.get_type_at_location(call);
        // Inside a generic, a call naming that generic's other parameter is another
        // instantiation; a concrete call still receives the followed value.
        if is_in_generic(call)
            && (!self.mentions_parameter(actual)
                || self.checker.is_type_identical_to(actual, value.narrow))
        {
            return false;
        }
        self.other_instance(written, actual, rest, value, parameter)
    }

    /// The type of what has the member `declaration` of a class: an instance, or for a static member
    /// the class itself.
    pub(super) fn owner_of(&mut self, declaration: P<Node>) -> Option<P<Type>> {
        let class = declaration
            .parent()
            .filter(|class| class.kind() == Kind::ClassDeclaration)?;
        if declaration
            .modifier_flags()
            .intersects(ModifierFlags::Static)
        {
            let symbol = self.checker.symbol_at(class.name()?)?;
            return Some(self.checker.get_type_of_symbol_exported(symbol));
        }
        self.instance_of(class)
    }

    /// The type of the object whose member `access` reads.
    pub(super) fn receiver_of(&mut self, access: P<Node>) -> Option<P<Type>> {
        let receiver = access.expression()?;
        let held = self.checker.get_type_at_location(receiver);
        let held = self.checker.get_non_nullable_type(held);
        // `this` is typed by a parameter whose constraint is the class.
        if held.flags().intersects(TypeFlags::TypeParameter) {
            return self.checker.get_base_constraint_of_type_exported(held);
        }
        Some(held)
    }

    /// Whether `access` cannot read the value stored in the member `name` of an `owner`: no object
    /// is held as both the owner and its receiver, or that is another instantiation of the generic
    /// class.
    pub(super) fn reads_elsewhere(
        &mut self,
        owner: Option<P<Type>>,
        access: P<Node>,
        name: &str,
        value: &Value,
    ) -> bool {
        let Some(receiver) = self.receiver_of(access) else {
            return false;
        };
        if let Some(owner) = owner
            && !self.one_object(owner, receiver)
        {
            return true;
        }
        let Some(class) = self.class_of(receiver) else {
            return false;
        };
        if is_in_generic(access) || !self.declares(class, value) {
            return false;
        }
        let Some(declared) = self.instance_of(class) else {
            return false;
        };
        // A static member is one for every instantiation.
        if receiver.symbol() != declared.symbol()
            || !receiver.object_flags().intersects(ObjectFlags::Reference)
        {
            return false;
        }
        let Some(written) = self.member_type(declared, name) else {
            return false;
        };
        let actual = self.checker.get_type_at_location(access);
        let Some(parameter) = value.parameter else {
            return false;
        };
        self.other_instance(written, actual, &value.path, value, parameter)
    }

    /// Whether one object of the program can be held both as `one` and as `other`. Why not by the
    /// two types alone: what is made as a third type can have what each asks for and the other lacks.
    pub(super) fn one_object(&mut self, one: P<Type>, other: P<Type>) -> bool {
        if one == other {
            return true;
        }
        let Some(held) = self.objects_held_as(one) else {
            return true;
        };
        held.iter().any(|&made| self.may_reach(made, other))
    }

    /// The types in [`Self::objects`] whose values can be held as `ty`. `None` where those are not
    /// all known.
    pub(in crate::check::shared_writes) fn objects_held_as(
        &mut self,
        ty: P<Type>,
    ) -> Option<Rc<Vec<P<Type>>>> {
        if let Some(known) = self.held_objects.get(&ty) {
            return Some(known.clone());
        }
        let objects = self.objects()?;
        let held = Rc::new(
            objects
                .iter()
                .copied()
                .filter(|&made| self.may_reach(made, ty))
                .collect::<Vec<_>>(),
        );
        self.held_objects.insert(ty, held.clone());
        Some(held)
    }

    /// Types that name each object of the program as it is made: those of its classes, of its
    /// expressions and of what the library makes for it. `None` where one cannot be told. Why
    /// every expression, though most only hold an object: the few more types rule out less.
    fn objects(&mut self) -> Option<Rc<Vec<P<Type>>>> {
        if self.objects.is_none() {
            let objects = self.find_objects().map(Rc::new);
            self.objects = Some(objects);
        }
        self.objects.clone().flatten()
    }

    fn find_objects(&mut self) -> Option<Vec<P<Type>>> {
        let nodes = self.nodes;
        let mut open = Vec::new();
        let mut made = Vec::new();
        for &node in nodes {
            if tsrs_ast::is_class_expression(node) {
                // Why: a `new` of it under another class's type gives an instance no name here has.
                return None;
            }
            if tsrs_ast::is_class_declaration(node) {
                open.extend(self.instance_of(node));
            }
            if !tsrs_ast::is_expression_node(node) {
                continue;
            }
            let ty = element_types::type_at(self.checker, node);
            open.push(ty);
            if !tsrs_ast::is_call_or_new_expression(node) {
                continue;
            }
            let signature = self.checker.get_resolved_signature_exported(node);
            if signature
                .declaration()
                .is_some_and(|declaration| self.declared.contains(&declaration))
            {
                continue;
            }
            // What the library answers, with what is in it, and what it gives a function.
            made.push(ty);
            for at in 0..signature.parameters().len() {
                let taken = self.checker.get_type_at_position_exported(signature, at);
                let taken = self.checker.get_non_nullable_type(taken);
                if let Some(taken) = self.signature(taken) {
                    for at in 0..taken.parameters().len() {
                        made.push(self.checker.get_type_at_position_exported(taken, at));
                    }
                }
            }
        }
        let mut within = HashSet::default();
        while let Some(ty) = made.pop() {
            if widening::is_copied(ty) || !within.insert(ty) {
                continue;
            }
            if within.len() > HELD_LIMIT {
                return None;
            }
            open.push(ty);
            made.extend(self.parts_of(ty).ok()?.into_iter().map(|(_, part)| part));
        }
        let mut objects = Vec::new();
        let mut seen = HashSet::default();
        while let Some(ty) = open.pop() {
            if !seen.insert(ty) {
                continue;
            }
            if ty.flags().intersects(TypeFlags::Union) {
                open.extend(ty.types().to_vec());
            } else if widening::is_copied(ty) {
                continue;
            } else if widening::is_unresolved(ty) {
                // Generic code hands what it makes as `T & { e: number }` on as its constraint.
                // Why nothing for a mapped type alone: what the library answers as one of a
                // parameter, as `Object.freeze` does, is the object that it was given. One with
                // members beside it is an object of its own, which can be held as anything.
                open.extend(self.checker.get_base_constraint_of_type_exported(ty));
            } else if ty
                .flags()
                .intersects(TypeFlags::Object | TypeFlags::Intersection)
                && !(widening::is_mapped(ty) && self.mentions_parameter(ty))
            {
                objects.push(ty);
            }
        }
        Some(objects)
    }

    /// The project class that `ty` is an instance or the static side of.
    pub(super) fn class_of(&mut self, ty: P<Type>) -> Option<P<Node>> {
        ty.symbol()?
            .declarations()
            .iter()
            .copied()
            .find(|declaration| {
                declaration.kind() == Kind::ClassDeclaration
                    && declaration
                        .name()
                        .and_then(|name| self.checker.symbol_at(name))
                        .is_some()
            })
    }
}
