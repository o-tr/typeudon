//! A write whose value TypeScript does not compare with every place it can reach, so that no value
//! is handed to a wider type for the rest of [`super`] to follow: `u.v = x` where `u` is a union of
//! records or `o[k] = x` where `k` is a type parameter, where any one place takes it, and `x += y`,
//! `x++` or `x = x + y`, which store what the operator computes. The write has to suit every place.

use super::*;
use crate::check::value_flow::{Written, accessed_names, written_by};
use tsrs_checker::{LiteralValue, TypeFlags};

impl Flow<'_> {
    pub(in super::super) fn direct(&mut self, access: P<Node>) -> Result<()> {
        if !matches!(
            access.kind(),
            Kind::Identifier | Kind::PropertyAccessExpression | Kind::ElementAccessExpression
        ) {
            return Ok(());
        }
        let receiver = match access.kind() {
            Kind::Identifier => None,
            _ => access.expression(),
        };
        if let Some(receiver) = receiver {
            self.resized(access, receiver)?;
        }
        let Some(written) = written_by(access) else {
            return Ok(());
        };
        // What the write stores, `None` where no expression spells it.
        let (written, computed) = match written {
            Written::Unspelled(_) => (None, None),
            Written::Value(written) => match stored_by(written, access) {
                Stored::Spelled(written) => (Some(written), None),
                Stored::Computed(write) => (None, Some(write)),
            },
        };
        let Some(receiver) = receiver else {
            // A variable. TypeScript compares every other value with its declared type, but for
            // `v = x + y` with the primitive type that this widens to, as it does for `+=`.
            // Why no list of the operators here: it would repeat the one TypeScript has.
            let place = self
                .checker
                .symbol_at(access)
                .map(|symbol| element_types::symbol_type(self.checker, symbol));
            let write = match (computed, written, place) {
                (Some(write), ..) => write,
                (None, Some(written), Some(place)) if self.stores_beyond(written, place) => {
                    written.parent().unwrap_or(written)
                }
                (None, ..) => return Ok(()),
            };
            return self.takes_computed(write, place.into_iter().collect());
        };
        let held = element_types::type_at(self.checker, receiver);
        let held = self.stripped(held);
        let key = (access.kind() == Kind::ElementAccessExpression)
            .then(|| access.as_element_access_expression().argument_expression());
        let parameter = key.and_then(|key| {
            let ty = self.checker.get_type_at_location(key);
            let ty = self.stripped(ty);
            ty.flags()
                .intersects(TypeFlags::TypeParameter)
                .then_some(ty)
        });
        if computed.is_none() && parameter.is_none() && self.arms(held).len() < 2 {
            return Ok(());
        }
        let places = match key {
            None => {
                let name = access.as_property_access_expression().name();
                if name.kind() == Kind::PrivateIdentifier {
                    // No property of a type is found by the text of a `#name`.
                    crate::check::called_body::declared_symbol(self.checker, access)
                        .map(|symbol| element_types::symbol_type(self.checker, symbol))
                        .into_iter()
                        .collect()
                } else {
                    self.member_places(held, name.text())
                }
            }
            Some(_) => self
                .keyed_places(held, access)
                .map_err(|reason| refusal(access, &reason))?,
        };
        if let Some(write) = computed {
            let mut places = places;
            places.extend(self.setter_places(held, access, key));
            return self.takes_computed(write, places);
        }
        if let Some(written) = written
            && self.moves_within(written)
        {
            return Ok(());
        }
        // `o[k] = v` with a `v: O[K]` is judged by the keys and objects the parameters are given.
        if let Some(parameter) = parameter
            && let Some(written) = written
            && let Some((object, index)) = self.indexed(written)
        {
            let by_calls = key.is_some_and(|key| {
                !held.flags().intersects(TypeFlags::TypeParameter)
                    && self.passed_together(held, key, written, &mut HashSet::default())
            });
            if by_calls || self.moves_between_keys(held, parameter, object, index) {
                return Ok(());
            }
            // Why even with no place: nothing else says what an unconstrained `T` holds.
            return Err(self.several_places(access, places.first().copied()));
        }
        for place in places {
            let suits = match written {
                Some(written) => self.suits(written, place),
                None => self.takes_unspelled(access, place),
            };
            if !suits {
                return Err(self.several_places(access, Some(place)));
            }
        }
        Ok(())
    }

    /// Whether `written` is typed as a whole `number`, `string` or `bigint`, which `place` does
    /// not take.
    fn stores_beyond(&mut self, written: P<Node>, place: P<Type>) -> bool {
        let stored = self.checker.get_type_at_location(written);
        stored
            .flags()
            .intersects(TypeFlags::Number | TypeFlags::String | TypeFlags::BigInt)
            && !self.checker.is_type_assignable_to_exported(stored, place)
    }

    /// What the setters of the properties that `access` can write take, which can be narrower
    /// than the getter's type that the places are read as.
    fn setter_places(
        &mut self,
        held: P<Type>,
        access: P<Node>,
        key: Option<P<Node>>,
    ) -> Vec<P<Type>> {
        let properties: Vec<_> = match key {
            None => {
                let name = access.as_property_access_expression().name();
                if name.kind() == Kind::PrivateIdentifier {
                    crate::check::called_body::possible_symbol(self.checker, access)
                        .into_iter()
                        .collect()
                } else {
                    self.properties_named(held, &[name.text().to_string()])
                }
            }
            Some(_) => {
                let accessed = accessed_names(self.checker, access);
                match accessed.known_names() {
                    Some(names) => self.properties_named(held, names),
                    None => {
                        let names = self.property_names(held);
                        self.properties_named(held, &names)
                    }
                }
            }
        };
        let parameters: Vec<_> = properties
            .into_iter()
            .flat_map(|property| property.declarations().to_vec())
            .filter(|declaration| declaration.kind() == Kind::SetAccessor)
            .filter_map(|setter| setter.parameters().last().copied())
            .collect();
        parameters
            .into_iter()
            .map(|parameter| self.checker.get_type_at_location(parameter))
            .collect()
    }

    fn properties_named(&mut self, held: P<Type>, names: &[String]) -> Vec<P<tsrs_ast::Symbol>> {
        let mut found = Vec::new();
        for arm in self.arms(held) {
            for name in names {
                found.extend(self.checker.get_property_of_type_exported(arm, name));
            }
        }
        found
    }

    /// Refuses a computed value unless each of `places` takes every value that the operator can
    /// give, as for any value that no expression spells. None found answers nothing, so refuses.
    fn takes_computed(&mut self, write: P<Node>, places: Vec<P<Type>>) -> Result<()> {
        let refused = if places.is_empty() {
            None
        } else {
            match places.into_iter().find(|&place| {
                let place = self.checker.get_non_nullable_type(place);
                !takes_computed_value(place)
            }) {
                Some(place) => Some(place),
                None => return Ok(()),
            }
        };
        let takes = self.takes_text(refused);
        Err(typeudon_hir::Unsupported::reject(format!(
            "`{}` can write what its type excludes{takes}; keep a computed value in a type that takes all of it (`number`, `string`)",
            tsrs_scanner::get_text_of_node(write),
        )))
    }

    /// `ty` without `null`. Why not for a type parameter: what is left of a `T` is `T & {}`.
    fn stripped(&mut self, ty: P<Type>) -> P<Type> {
        if ty.flags().intersects(TypeFlags::TypeParameter) {
            ty
        } else {
            self.checker.get_non_nullable_type(ty)
        }
    }

    fn several_places(&mut self, access: P<Node>, place: Option<P<Type>>) -> anyhow::Error {
        let takes = self.takes_text(place);
        typeudon_hir::Unsupported::reject(format!(
            "`{}` can write one of several places what it excludes{takes}; narrow the receiver or the key first",
            tsrs_scanner::get_text_of_node(access.parent().unwrap_or(access)),
        ))
    }

    fn takes_text(&mut self, place: Option<P<Type>>) -> String {
        place.map_or_else(String::new, |place| {
            format!(
                ": that place takes `{}`",
                self.checker.type_to_string_exported(place)
            )
        })
    }

    /// The object and key types of `written`, where its type is an `O[K]`.
    fn indexed(&mut self, written: P<Node>) -> Option<(P<Type>, P<Type>)> {
        let stored = self.checker.get_type_at_location(written);
        if !stored.flags().intersects(TypeFlags::IndexedAccess) {
            return None;
        }
        let access = stored.as_indexed_access_type();
        access.object_type().zip(access.index_type())
    }

    fn keyed_places(&mut self, held: P<Type>, access: P<Node>) -> Result<Vec<P<Type>>, Refusal> {
        let accessed = accessed_names(self.checker, access);
        if self
            .arms(held)
            .into_iter()
            .any(|arm| self.is_collection(arm))
        {
            return self.element_places(held, &accessed);
        }
        let names = match accessed.known_names() {
            Some(names) => names.to_vec(),
            None => self.property_names(held),
        };
        if names.is_empty() {
            return self.element_places(held, &accessed);
        }
        Ok(names
            .iter()
            .flat_map(|name| self.member_places(held, name))
            .collect())
    }

    /// Whether a value that no expression spells, stored by `access`, is one `place` takes: of
    /// any value of the primitive, and of no `undefined` that the type written through admits.
    pub(super) fn takes_unspelled(&mut self, access: P<Node>, place: P<Type>) -> bool {
        let written = element_types::type_at(self.checker, access);
        if widening::adds_absent(self.checker, place, written) {
            return false;
        }
        let place = self.checker.get_non_nullable_type(place);
        let written = self.checker.get_non_nullable_type(written);
        if !self.checker.is_type_assignable_to_exported(written, place) {
            return false;
        }
        widening::takes_all_it_stores(place)
    }

    /// Whether `written` is one `place` takes.
    fn suits(&mut self, written: P<Node>, place: P<Type>) -> bool {
        if written.kind() == Kind::DeleteExpression {
            return widening::takes_removal(place);
        }
        if self.may_be_missed(written, place, false) {
            return false;
        }
        let stored = self.checker.get_type_at_location(written);
        let open = TypeFlags::TypeParameter | TypeFlags::IndexedAccess;
        if stored == place {
            return true;
        }
        if place.flags().intersects(open) {
            return self.checker.is_type_assignable_to_exported(stored, place);
        }
        let stored = if stored.flags().intersects(open) {
            self.checker
                .get_base_constraint_of_type_exported(stored)
                .unwrap_or(stored)
        } else {
            stored
        };
        self.checker.is_type_assignable_to_exported(stored, place)
            // A new literal takes its type from the place it is written for.
            || matches!(
                unwrapped(written).kind(),
                Kind::ObjectLiteralExpression | Kind::ArrayLiteralExpression
            ) && !Walk::new(self.checker, self.declared).receives_argument(place, written)
    }

    /// Whether each value that an `object[index]` can be is one that `held[key]` takes, for
    /// every type the program gives the parameters among them: as in `set(o, "a", value)`, where
    /// the key names properties of one type.
    fn moves_between_keys(
        &mut self,
        held: P<Type>,
        key: P<Type>,
        object: P<Type>,
        index: P<Type>,
    ) -> bool {
        let generic = held.flags().intersects(TypeFlags::TypeParameter);
        // A generic object is judged at each type it is given, and moves within itself alone.
        let held_types = if generic {
            if object != held {
                return false;
            }
            self.given_types(held, &mut HashSet::default())
        } else {
            Some(vec![held])
        };
        let targets = self.given_types(key, &mut HashSet::default());
        let sources = if index == key {
            None
        } else {
            let sources = self.given_types(index, &mut HashSet::default());
            if sources.is_none() {
                return false;
            }
            sources
        };
        let (Some(held_types), Some(targets)) = (held_types, targets) else {
            return false;
        };
        held_types.into_iter().all(|held| {
            let object = if generic { held } else { object };
            targets.iter().all(|&target| {
                // One parameter is given one type for both keys.
                let sources = sources.clone().unwrap_or_else(|| vec![target]);
                sources.into_iter().all(|source| {
                    let into = self.named_places(held, target);
                    let from = self.named_places(object, source);
                    from.iter().all(|&from| {
                        into.iter()
                            .all(|&into| self.checker.is_type_assignable_to_exported(from, into))
                    })
                })
            })
        })
    }

    /// Whether the member `name` of `receiver` is the library's, as `set` of a `Map` is.
    pub(super) fn is_of_a_library(&mut self, receiver: P<Node>, name: &str) -> bool {
        let held = self.checker.get_type_at_location(receiver);
        let held = self.checker.get_non_nullable_type(held);
        self.checker
            .get_property_of_type_exported(held, name)
            .is_some_and(|property| {
                !property.declarations().is_empty()
                    && property
                        .declarations()
                        .iter()
                        .all(|declaration| !self.declared.contains(declaration))
            })
    }

    /// The properties of `held` that a key of type `key` can name.
    fn named_places(&mut self, held: P<Type>, key: P<Type>) -> Vec<P<Type>> {
        let names = literal_names(key).unwrap_or_else(|| self.property_names(held));
        names
            .iter()
            .flat_map(|name| self.member_places(held, name))
            .collect()
    }

    /// The types `ty` stands for: itself, or those the program gives a type parameter. `None`
    /// where the parameter can be given one at no call.
    fn given_types(&mut self, ty: P<Type>, seen: &mut HashSet<P<Type>>) -> Option<Vec<P<Type>>> {
        if !ty.flags().intersects(TypeFlags::TypeParameter) {
            return Some(vec![ty]);
        }
        if !seen.insert(ty) {
            return Some(Vec::new());
        }
        if !self.called_only(ty) {
            return None;
        }
        let given: Vec<_> = self
            .declared
            .record
            .as_ref()?
            .given
            .iter()
            .filter(|(parameter, _)| *parameter == ty)
            .map(|&(_, argument)| argument)
            .collect();
        let mut types = Vec::new();
        for argument in given {
            types.extend(self.given_types(argument, seen)?);
        }
        Some(types)
    }

    /// Whether `key` and `value` are parameters that every call gives together: a value `held`
    /// takes under each name the key can have, as `put("a", 1)` and `put(k, other[k])`.
    fn passed_together(
        &mut self,
        held: P<Type>,
        key: P<Node>,
        value: P<Node>,
        seen: &mut HashSet<(P<Node>, P<Node>)>,
    ) -> bool {
        let (Some(key), Some(value)) = (self.parameter_of(key), self.parameter_of(value)) else {
            return false;
        };
        if !seen.insert((key, value)) {
            return true;
        }
        let Some(function) = key.parent().filter(|&f| value.parent() == Some(f)) else {
            return false;
        };
        let at = |parameter| {
            taken_parameters(function)
                .iter()
                .position(|&p| p == parameter)
        };
        let (Some(key_at), Some(value_at), Some(calls)) =
            (at(key), at(value), self.calls_of(function))
        else {
            return false;
        };
        calls.into_iter().all(|call| {
            let arguments = call.arguments();
            if arguments
                .iter()
                .any(|argument| argument.kind() == Kind::SpreadElement)
            {
                return false;
            }
            let (Some(&key), Some(&value)) = (arguments.get(key_at), arguments.get(value_at))
            else {
                return false;
            };
            // Why first: a pass of both parameters on is judged at the calls that give them.
            if self.parameter_of(key).is_some()
                && self.parameter_of(value).is_some()
                && self.passed_together(held, key, value, seen)
            {
                return true;
            }
            let ty = self.checker.get_type_at_location(key);
            let ty = self.resolved(ty);
            let names = literal_names(ty).unwrap_or_else(|| self.property_names(held));
            names.iter().all(|name| {
                let into = self.member_places(held, name);
                match self.read_at(value, key) {
                    Some(object) => {
                        let from = self.member_places(object, name);
                        from.iter().all(|&from| {
                            into.iter().all(|&into| {
                                self.checker.is_type_assignable_to_exported(from, into)
                            })
                        })
                    }
                    None => into.iter().all(|&into| self.suits(value, into)),
                }
            })
        })
    }

    /// The parameter that `node` names, where nothing assigns it.
    fn parameter_of(&mut self, node: P<Node>) -> Option<P<Node>> {
        let symbol = self.unassigned(node)?;
        symbol
            .value_declaration()
            .filter(|declaration| declaration.kind() == Kind::Parameter)
    }

    /// The binding that `node` names, where nothing assigns it.
    pub(super) fn unassigned(&mut self, node: P<Node>) -> Option<P<tsrs_ast::Symbol>> {
        if node.kind() != Kind::Identifier {
            return None;
        }
        let symbol = self.checker.symbol_at(node)?;
        let uses = self.index().uses.get(&symbol).cloned().unwrap_or_default();
        uses.into_iter()
            .all(|use_| written_by(use_).is_none())
            .then_some(symbol)
    }

    /// The type of `object` where `value` is `object[key]` with that very key.
    fn read_at(&mut self, value: P<Node>, key: P<Node>) -> Option<P<Type>> {
        if value.kind() != Kind::ElementAccessExpression {
            return None;
        }
        let access = value.as_element_access_expression();
        let symbol = self.unassigned(key)?;
        if self.checker.symbol_at(access.argument_expression()) != Some(symbol) {
            return None;
        }
        Some(self.checker.get_type_at_location(access.expression()))
    }

    /// The calls of `function`, where it is nothing but called.
    pub(super) fn calls_of(&mut self, function: P<Node>) -> Option<Vec<P<Node>>> {
        let function = implementation(function).unwrap_or(function);
        // Why not in a namespace: the uses of a binding leave out `X.name`. Why not where
        // `arguments` is spelled: `arguments.callee` is the function.
        if within_namespace(function) || self.index().with_arguments.contains(&function) {
            return None;
        }
        let name = match function.kind() {
            Kind::FunctionDeclaration | Kind::MethodDeclaration => function.name(),
            Kind::ArrowFunction | Kind::FunctionExpression => function
                .parent()
                .filter(|parent| parent.kind() == Kind::VariableDeclaration)
                .and_then(|declaration| declaration.name()),
            _ => None,
        };
        let name = name?;
        let uses = if function.kind() == Kind::MethodDeclaration {
            // Why not the strings, as for other methods: an event passes no argument.
            // Why `?`: a computed name that spells none can be reached by any access.
            let name = member_name(name)?;
            // A plain instance generic method is instantiated only by reaching its class
            // family. The generic template's reach check asks the same object-origin proof.
            // Keep other method kinds on their existing conservative path.
            let classes = function
                .parent()
                .filter(|class| {
                    class.kind() == Kind::ClassDeclaration
                        && class.type_parameters().is_empty()
                        && !function.modifier_flags().contains(ModifierFlags::Static)
                })
                .map(|class| {
                    crate::check::inheritance::with_descendants(self.checker, self.nodes, class)
                });
            let reaches_class = |flow: &mut Self, receiver| {
                classes.as_ref().is_none_or(|classes| {
                    flow.calls
                        .may_hold_instance(flow.checker, flow.nodes, receiver, classes)
                })
            };
            let (patterns, computed) = {
                let index = self.index();
                (
                    index.patterns.get(&name).cloned().unwrap_or_default(),
                    index.computed.clone(),
                )
            };
            if patterns
                .into_iter()
                .any(|pattern| reaches_class(self, crate::check::binding_receiver(pattern)))
            {
                return None;
            }
            // Why: `s[key]` can hand the method out as a value.
            for access in computed {
                let receiver = access.as_element_access_expression().expression();
                let held = self.checker.get_type_at_location(receiver);
                let held = self.checker.get_non_nullable_type(held);
                if !self.is_collection(held)
                    && self
                        .checker
                        .get_property_of_type_exported(held, &name)
                        .is_some()
                    && reaches_class(self, Some(receiver))
                    && self.may_be_method_of(function, receiver)
                {
                    return None;
                }
            }
            let index = self.index();
            let accesses = index.members.get(&name).cloned().unwrap_or_default();
            accesses
                .into_iter()
                .filter(|access| {
                    access.expression().is_none_or(|receiver| {
                        !self.is_of_a_library(receiver, &name)
                            && reaches_class(self, Some(receiver))
                            && self.may_be_method_of(function, receiver)
                    })
                })
                .collect()
        } else {
            let symbol = self.checker.symbol_at(name)?;
            self.index().uses.get(&symbol).cloned().unwrap_or_default()
        };
        uses.into_iter()
            .filter(|&use_| use_ != name)
            .map(|use_| {
                value_flow::called_by(use_).filter(|call| {
                    self.checker
                        .get_resolved_signature_exported(*call)
                        .declaration()
                        .and_then(implementation)
                        == Some(function)
                })
            })
            .collect()
    }

    /// Whether the record of what type parameters are given reads every instantiation of `node`:
    /// it is no generic, or nothing but calls, or `new`, of its name instantiate it.
    pub(in super::super) fn instantiations_read(&mut self, node: P<Node>) -> bool {
        match node.kind() {
            Kind::ClassDeclaration | Kind::ClassExpression => {
                node.type_parameters().is_empty() || self.news(node).is_some()
            }
            Kind::FunctionDeclaration
            | Kind::MethodDeclaration
            | Kind::FunctionExpression
            | Kind::ArrowFunction
                if node.body().is_some() =>
            {
                // Why the signature's: a function typed by a generic one takes its parameters.
                self.checker
                    .get_signature_from_declaration_exported(node)
                    .type_parameters()
                    .is_empty()
                    || !node.type_parameters().is_empty() && self.calls_of(node).is_some()
            }
            _ => true,
        }
    }

    /// Whether every instantiation of `parameter` is at a call, where the record has it.
    fn called_only(&mut self, parameter: P<Type>) -> bool {
        generic_of(parameter).is_some_and(|function| self.calls_of(function).is_some())
    }
}

fn within_namespace(mut node: P<Node>) -> bool {
    while let Some(parent) = node.parent() {
        if parent.kind() == Kind::ModuleDeclaration {
            return true;
        }
        node = parent;
    }
    false
}

/// What a write stores.
enum Stored {
    /// The value of this expression.
    Spelled(P<Node>),
    /// What an operator computes from the place: `+=`, `<<=`, `++` and the like.
    /// The whole write is given.
    Computed(P<Node>),
}

/// What the write of `access` stores, where `written` is the value or the whole write. `??=`,
/// `||=` and `&&=` store their right side as `=` does, and `delete` is judged as itself.
fn stored_by(written: P<Node>, access: P<Node>) -> Stored {
    if written.kind() == Kind::DeleteExpression {
        return Stored::Spelled(written);
    }
    let mut holder = access.parent();
    while let Some(node) = holder
        && node != written
    {
        holder = node.parent();
    }
    if holder.is_none() {
        return Stored::Spelled(written);
    }
    if written.kind() == Kind::BinaryExpression {
        let binary = written.as_binary_expression();
        if matches!(
            binary.operator_token().kind(),
            Kind::BarBarEqualsToken
                | Kind::AmpersandAmpersandEqualsToken
                | Kind::QuestionQuestionEqualsToken
        ) {
            return Stored::Spelled(binary.right());
        }
    }
    Stored::Computed(written)
}

/// Whether `ty` takes whatever an operator computes: [`widening::takes_all_it_stores`], or a
/// brand on such a type (`number & { __brand }`), which the .NET types are and which adds no
/// value that the place excludes.
fn takes_computed_value(ty: P<Type>) -> bool {
    if ty.flags().intersects(TypeFlags::Union) {
        ty.types()
            .iter()
            .all(|&member| takes_computed_value(member))
    } else if ty.flags().intersects(TypeFlags::Intersection) {
        ty.types()
            .iter()
            .any(|&member| takes_computed_value(member))
    } else {
        widening::takes_all_it_stores(ty)
    }
}

/// The property names that a key of type `ty` spells.
fn literal_names(ty: P<Type>) -> Option<Vec<String>> {
    if ty.flags().intersects(TypeFlags::Union) {
        let mut names = Vec::new();
        for &part in ty.types() {
            names.extend(literal_names(part)?);
        }
        return Some(names);
    }
    if !ty
        .flags()
        .intersects(TypeFlags::StringLiteral | TypeFlags::NumberLiteral)
    {
        return None;
    }
    match ty.as_literal_type().value() {
        Some(LiteralValue::String(name)) => Some(vec![name.to_string()]),
        Some(LiteralValue::Number(number)) => {
            Some(vec![typeudon_hir::constant::number_text(number.0)])
        }
        _ => None,
    }
}
