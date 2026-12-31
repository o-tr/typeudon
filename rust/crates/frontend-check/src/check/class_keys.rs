//! The members of the instances of a project class, in the order its layout creates them: shared
//! by `JSON.stringify`, key listings and object spread.

use super::value_flow::{HeldObjects, Object};
use super::*;

/// One member of a class of an instance's chain.
#[derive(Clone, Copy)]
pub enum Member {
    /// A constructor parameter that is also a property.
    ParameterProperty(P<Node>),
    /// A field the class declares, which the instance owns.
    Field(P<Node>),
    /// A method or an accessor of the prototype.
    Method(P<Node>),
    /// A member of the class itself, which no instance has.
    Static(P<Node>),
}

/// The written property name shared by key listings and instance storage.
pub(super) fn member_name(name: P<Node>) -> Option<&'static str> {
    (name.kind() == Kind::Identifier
        || name.kind() == Kind::StringLiteral
        || name.kind() == Kind::NumericLiteral)
        .then(|| name.text())
}

/// The members of the instances of the classes of `chain`, the base first, with the own properties
/// in the order they are defined: of each class the parameter properties, then the declared fields,
/// because a class defines its fields when its `super(...)` returns, before its own body runs. A
/// private name and an `abstract` field define no property. `None` when a member's name is not
/// written out or a class has no single constructor body.
pub fn members(chain: &[P<Node>]) -> Option<Vec<Member>> {
    let mut members = Vec::new();
    for class in chain {
        let mut parameters = Vec::new();
        let mut rest = Vec::new();
        let mut constructor = false;
        for member in class
            .as_class_declaration()
            .members()
            .nodes()
            .iter()
            .copied()
        {
            match member.kind() {
                Kind::Constructor => {
                    if std::mem::replace(&mut constructor, true) || member.body().is_none() {
                        return None;
                    }
                    parameters.extend(member.parameters().iter().copied().filter(|parameter| {
                        tsrs_ast::is_parameter_property_declaration(*parameter, member)
                    }));
                    continue;
                }
                Kind::SemicolonClassElement => continue,
                _ => {}
            }
            let name = member.name()?;
            if name.kind() == Kind::PrivateIdentifier {
                continue;
            }
            member_name(name)?;
            let modifiers = member.modifier_flags();
            let is = |kind: Kind| {
                matches!(
                    kind,
                    Kind::MethodDeclaration | Kind::GetAccessor | Kind::SetAccessor
                )
            };
            if (member.kind() == Kind::PropertyDeclaration || is(member.kind()))
                && modifiers.contains(ModifierFlags::Static)
            {
                rest.push(Member::Static(member));
            } else if is(super::method_fields::member_kind(member)) {
                rest.push(Member::Method(member));
            } else if member.kind() != Kind::PropertyDeclaration {
                return None;
            } else if !modifiers.contains(ModifierFlags::Abstract) {
                rest.push(Member::Field(member));
            }
        }
        members.extend(parameters.into_iter().map(Member::ParameterProperty));
        members.extend(rest);
    }
    Some(members)
}

/// What the instances of one class answer about their keys.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClassKeys {
    /// The own properties, in the order `Object.keys` lists them.
    pub own: Vec<String>,
    /// Own properties the type admits as absent, in the order of `own`.
    pub optional_own: std::collections::HashSet<String>,
    /// The names `in` also finds on the prototypes of the project.
    pub prototype: Vec<String>,
}

/// What an `Object.keys`, `for...in` or `in` of an object is asked of.
#[derive(Clone, Debug)]
pub struct KeyListing {
    /// The layout of the object's declared type.
    pub shape: ShapeId,
    /// The class instances the object can be, or `None` where its layout is that of a record.
    pub class: Option<ListedClass>,
}

/// The keys every instance an object can be shares.
#[derive(Clone, Debug)]
pub struct ListedClass {
    pub keys: ClassKeys,
    /// The layouts that must hold the fields their classes declare for `keys` to be theirs.
    pub shapes: Vec<ShapeId>,
}

/// Storage read by an object spread. Class fields are declaration identities in own-key
/// order, not positions in a structurally compatible record.
#[derive(Clone, Debug)]
pub enum SpreadSource {
    Record(ShapeId),
    Instance {
        shape: ShapeId,
        class: ListedClass,
        fields: Vec<u32>,
    },
}

/// The keys of the instances of each class of the program, and the objects that say which classes
/// a value of an extended one can be.
#[derive(Default)]
pub struct KeyListings {
    held: HeldObjects,
    /// By class declaration. A class is left out when its chain does not say its keys: a base
    /// outside the project, a decorator, a `declare` or `accessor` member, or a method the
    /// program assigns to.
    pub classes: HashMap<P<Node>, Class>,
}

pub struct Class {
    pub listed: ListedClass,
    /// Own fields with a single initialized declaration. Listing a key does not require
    /// a readable slot, but projecting its value does.
    pub initialized: HashMap<String, P<Node>>,
    /// Whether the type of the class also admits an instance of a class below it.
    pub extended: bool,
}

impl KeyListings {
    /// What a question about the keys of `expression` is asked of, when its declared type is one
    /// present record or class. `nodes` are those of the whole program.
    pub fn of(
        &mut self,
        checker: &mut Checker,
        records: &records::Records,
        udon_int: Option<P<Type>>,
        nodes: &[P<Node>],
        expression: P<Node>,
    ) -> Option<KeyListing> {
        let ty = declared_types::declared_value(checker, expression)?;
        if checker.get_non_nullable_type(ty) != ty {
            return None;
        }
        let shape = records
            .shape(checker, ty, udon_int)
            .or_else(|| records.class_shape(ty))?;
        let class = if records.class_shape(ty).is_some() {
            self.declared(ty, shape)
                .or_else(|| self.held_class(checker, nodes, shape, expression))
        } else {
            None
        };
        Some(KeyListing { shape, class })
    }

    /// Unlike a listing, copying or deleting a field needs the same storage for
    /// every held object. Even an unextended class type can be satisfied structurally.
    pub(super) fn exact_class(
        &mut self,
        checker: &mut Checker,
        project: &project_types::ProjectTypes,
        input: &source::SourceInventory<'_>,
        expression: P<Node>,
    ) -> Option<(P<Node>, ShapeId, ListedClass)> {
        let ty = declared_types::declared_value(checker, expression)?;
        let shape = project.records.class_shape(ty)?;
        let class = self.held_class(checker, &input.source_nodes, shape, expression)?;
        if class.shapes != [shape] || project.records.view_types.contains_key(&ty) {
            return None;
        }
        Some((ty.symbol()?.value_declaration()?, shape, class))
    }

    pub fn spread(
        &mut self,
        checker: &mut Checker,
        project: &project_types::ProjectTypes,
        input: &source::SourceInventory<'_>,
        expression: P<Node>,
    ) -> Option<SpreadSource> {
        let (owner, shape, class) = self.exact_class(checker, project, input, expression)?;
        let initialized = &self.classes.get(&owner)?.initialized;
        let fields = class
            .keys
            .own
            .iter()
            .map(|key| {
                registration::source_field(project, input, owner, shape, *initialized.get(key)?)
            })
            .collect::<Option<_>>()?;
        Some(SpreadSource::Instance {
            shape,
            class,
            fields,
        })
    }

    /// The keys of the class type `ty`, laid out as `shape`, where the type alone says which
    /// class a value is: nothing extends it.
    pub(super) fn declared(&self, ty: P<Type>, shape: ShapeId) -> Option<ListedClass> {
        let declaration = ty.symbol()?.value_declaration()?;
        let class = self
            .classes
            .get(&declaration)
            .filter(|class| !class.extended)?;
        Some(ListedClass {
            keys: class.listed.keys.clone(),
            shapes: vec![shape],
        })
    }

    /// The keys of the instances `expression` can hold, where it holds nothing else and they all
    /// share them.
    fn held_class(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        shape: ShapeId,
        expression: P<Node>,
    ) -> Option<ListedClass> {
        let mut found: Option<ListedClass> = None;
        for object in self.held.of(checker, nodes, expression)? {
            let Object::Instance(class) = object else {
                return None;
            };
            let class = &self.classes.get(&class)?.listed;
            match &mut found {
                None => found = Some(class.clone()),
                Some(found) if found.keys == class.keys => {
                    found.shapes.extend_from_slice(&class.shapes);
                }
                Some(_) => return None,
            }
        }
        let mut found = found?;
        found.shapes.push(shape);
        found.shapes.sort_by_key(|shape| shape.0);
        found.shapes.dedup();
        Some(found)
    }
}

pub fn keys_of(
    hierarchy: &[(P<Node>, P<Node>)],
    class: P<Node>,
    initialized: &mut HashMap<String, P<Node>>,
) -> Option<ClassKeys> {
    let mut chain = super::inheritance::above_in(hierarchy, class);
    chain.reverse();
    let base = chain.first()?;
    if super::inheritance::clause_entries(*base)
        .iter()
        .any(|(token, _)| *token == Kind::ExtendsKeyword)
        || chain.iter().any(|class| {
            !(class.modifier_flags() & !(ModifierFlags::Export | ModifierFlags::Abstract))
                .is_empty()
        })
    {
        return None;
    }
    let plain = ModifierFlags::Public
        | ModifierFlags::Private
        | ModifierFlags::Protected
        | ModifierFlags::Readonly
        | ModifierFlags::Override;
    let mut own: Vec<String> = Vec::new();
    let mut optional_own = std::collections::HashSet::new();
    let mut prototype = Vec::new();
    for member in members(&chain)? {
        match member {
            Member::Static(_) => {}
            // A method the program assigns to becomes an own property at the time of the store.
            Member::Method(member) if super::method_fields::is_slot(member) => return None,
            // A field that holds a method is an own property; only a method or an accessor
            // with a body is on the prototype.
            Member::Method(member) if member.kind() != Kind::PropertyDeclaration => {
                if member.body().is_some() {
                    prototype.push(member.name()?.text().to_owned());
                }
            }
            Member::Method(member) | Member::ParameterProperty(member) | Member::Field(member) => {
                let name = member.name()?.text().to_owned();
                if !(member.modifier_flags() & !plain).is_empty() {
                    return None;
                }
                // A field a class declares again keeps the place of its first definition.
                if own.contains(&name) {
                    // Multiple declarations can share storage. A key alone does not
                    // identify which declaration supplies that slot.
                    initialized.remove(&name);
                } else {
                    if member.kind() == Kind::PropertyDeclaration && member.initializer().is_some()
                    {
                        initialized.insert(name.clone(), member);
                    }
                    if member.question_token().is_some() {
                        optional_own.insert(name.clone());
                    }
                    own.push(name);
                }
            }
        }
    }
    crate::integer_keys::order_keys(&mut own, |name| name.as_str());
    // Two classes that declare the same methods answer the same, whichever class declares each.
    prototype.sort();
    prototype.dedup();
    Some(ClassKeys {
        own,
        optional_own,
        prototype,
    })
}
