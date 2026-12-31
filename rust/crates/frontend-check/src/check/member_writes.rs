//! The one list of the ways the source puts a value where a member of an existing object is, and
//! the one answer to how such a write reaches the member: `CheckedSource::write_reach` for a write
//! the source spells as `receiver.name`, `assigned_property` for a property of `Object.assign`.
//! `CheckedSource::plain_member` names the member that a `WriteReach::Place` access, or a read
//! that no view serves, stands for.
use super::host_registry::HostRegistry;
use super::project_types::ProjectTypes;
use super::records::FieldRole;
use super::source::SourceInventory;
use super::*;
use crate::check::shared_writes::flow::library::CollectionCall;
use crate::check::value_flow::{self, Accessed, accessed_names};
use crate::hir::{BuiltinMember, FieldId, FunctionId, MapType, StringMember, ViewId, ViewMemberId};
use oxc_ast::ast::StaticMemberExpression;

/// A closed actual receiver set for an authored view write. The receiver
/// still crosses the view ABI; no declaration or storage is invented.
#[derive(Clone, Debug)]
pub struct SelectedViewWrite {
    pub view: ViewId,
    pub member: ViewMemberId,
    pub receiver: crate::site::Site<crate::site::Expr>,
    pub shapes: Vec<ShapeId>,
}
impl SelectedViewWrite {
    pub fn authorizes(
        &self,
        view: ViewId,
        member: ViewMemberId,
        site: &StaticMemberExpression<'_>,
        facts: &crate::hir::View,
    ) -> bool {
        self.view == view
            && self.member == member
            && self.receiver == crate::site::Site::of_oxc_expr(&site.object)
            && !self.shapes.is_empty()
            && self.shapes.iter().all(|shape| {
                facts
                    .implementations
                    .get(shape)
                    .and_then(|targets| targets.get(&member))
                    .is_some_and(crate::hir::ViewTarget::writable)
            })
    }
}

/// How a write of `receiver.name` reaches the member.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WriteReach {
    /// Through the view of an interface, a base class or a union.
    View { view: ViewId, member: ViewMemberId },
    /// To the field of whichever layout of a union the receiver holds.
    Arms(Vec<(ShapeId, u32)>),
    /// Through a class's setter, after its getter where the write reads the value.
    Setter {
        getter: Option<FunctionId>,
        setter: FunctionId,
    },
    /// To the member `plain_member` names: the lowering refuses an access that names none.
    Place,
}

/// The member that `receiver.name` names by itself, without a view, a union or an accessor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PlainMember {
    MapSize(MapType),
    ArrayLength,
    StringLength,
    Builtin(BuiltinMember),
    Native(NativeMember),
    /// A field of one record or class layout.
    Field(ObjectFieldTarget),
    /// A field that a destructuring of `this` names: of the layout in a helper class, of the
    /// behaviour otherwise.
    ThisField(ObjectFieldTarget),
    /// The member of a helper that stands for a field of the behaviour that built it.
    OwnerField(FieldId),
    /// A field found by its declaration: of the layout in a helper class, of the behaviour
    /// otherwise.
    DeclaredField(FieldId),
}

/// What `Object.assign` does with one property, and the type of the value it takes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AssignedProperty {
    /// Stores it in this field of the target's layout.
    Field(u32, ValueType),
    /// Passes it to this setter.
    Setter(FunctionId, ValueType),
}

impl CheckedSource {
    pub fn write_reach(&self, member: &StaticMemberExpression<'_>) -> WriteReach {
        let property = SourceOffset(member.property.span.start);
        if let Some(&(view, id)) = self.view_facts.view_fields.get(&property) {
            return WriteReach::View { view, member: id };
        }
        if let Some(arms) = self.view_facts.shared_writes.get(&property) {
            return WriteReach::Arms(arms.clone());
        }
        let site = crate::site::Site::of_oxc(member);
        match self.project_calls.setter_writes.get(&site) {
            Some(&setter) => WriteReach::Setter {
                getter: self.project_calls.getter_reads.get(&site).copied(),
                setter,
            },
            None => WriteReach::Place,
        }
    }

    pub fn plain_member(
        &self,
        member: &StaticMemberExpression<'_>,
        parameter_fields: &HashMap<SourceOffset, ObjectFieldTarget>,
    ) -> Option<PlainMember> {
        let site = crate::site::Site::of_oxc(member);
        let name = crate::site::Site::of_oxc_name(&member.property);
        let property = SourceOffset(member.property.span.start);
        if let Some(&kind) = self.host_calls.map_sizes.get(&site) {
            return Some(PlainMember::MapSize(kind));
        }
        if self.arrays.array_lengths.contains(&site) {
            return Some(PlainMember::ArrayLength);
        }
        if self.host_calls.string_members.get(&site) == Some(&StringMember::Length) {
            return Some(PlainMember::StringLength);
        }
        if let Some(&builtin) = self.host_calls.builtin_members.get(&site) {
            return Some(PlainMember::Builtin(builtin));
        }
        if let Some(&native) = self.host_calls.native_members.get(&site) {
            return Some(PlainMember::Native(native));
        }
        if self
            .nominal_behaviours
            .current_held(crate::site::Site::of_oxc_expr(&member.object))
            && let Some(&field) = self
                .references
                .field_references
                .get(&crate::site::Site::of_oxc_span(member.span))
        {
            return Some(PlainMember::OwnerField(field));
        }
        // The second map is of the assignments made from constructor parameter properties.
        let field = self
            .object_facts
            .object_field_references
            .get(&name.position())
            .or_else(|| parameter_fields.get(&property))
            .or_else(|| {
                self.locals
                    .destructuring_fields
                    .get(&name)
                    .map(|(target, _)| target)
            });
        if let Some(&target) = field {
            return Some(PlainMember::Field(target));
        }
        if let Some(&target) = self.locals.this_destructuring_fields.get(&name) {
            return Some(PlainMember::ThisField(target));
        }
        if let Some(&field) = self.erased.behaviour_owner_fields.get(&property) {
            return Some(PlainMember::OwnerField(field));
        }
        self.references
            .field_references
            .get(&crate::site::Site::of_oxc_span(member.span))
            .map(|&field| PlainMember::DeclaredField(field))
    }
}

/// How `Object.assign` writes the property `name` of a target of the type `target`, with the
/// target's layout. `None` where nothing is proven: a target read through a view (an interface, a
/// union, a base class that a subclass is used as), or a property that is neither a required,
/// writable data property nor a setter that the target's own class declares.
pub fn assigned_property(
    checker: &mut Checker,
    project: &ProjectTypes,
    input: &SourceInventory,
    host: &HostRegistry,
    target: P<Type>,
    name: &str,
) -> Option<(ShapeId, AssignedProperty)> {
    let records = &project.records;
    // A value of a type that a view serves is one of several layouts.
    if records.view_types.contains_key(&target) {
        return None;
    }
    if let Some(shape) = records.shape(checker, target, host.core.udon_int) {
        let field = records.field(shape, name)?;
        return (field.mutable && !field.optional && field.role == FieldRole::Declared)
            .then_some((shape, AssignedProperty::Field(field.identity, field.ty)));
    }
    // A class type that no view serves as itself: the layout of its instances is its own, inherited fields
    // included, as for a written `target.name`.
    let &(class, _, shape) = project
        .source_shapes
        .iter()
        .find(|(_, expected, _)| *expected == target)?;
    let symbol = checker.get_property_of_type_exported(target, name)?;
    let declarations = symbol.declarations();
    if declarations
        .iter()
        .all(|declaration| matches!(declaration.kind(), Kind::GetAccessor | Kind::SetAccessor))
    {
        let setter = assigned_setter(checker, project, input, host, class, shape, symbol)?;
        return Some((shape, setter));
    }
    let [declaration] = declarations[..] else {
        return None;
    };
    if symbol.flags().intersects(SymbolFlags::Optional)
        || declaration.kind() == Kind::MethodDeclaration
        || declaration
            .modifier_flags()
            .contains(ModifierFlags::Readonly)
    {
        return None;
    }
    let identity = super::registration::source_field(project, input, class, shape, declaration)?;
    let declared = super::element_types::symbol_type(checker, symbol);
    let ty = run_time_type(checker, project, host, declared)?;
    Some((shape, AssignedProperty::Field(identity, ty)))
}

fn run_time_type(
    checker: &mut Checker,
    project: &ProjectTypes,
    host: &HostRegistry,
    declared: P<Type>,
) -> Option<ValueType> {
    super::types::stored_type(
        checker,
        declared,
        super::types::Position::Local,
        host.core.udon_int,
        host.core.array_targets,
        &project.source_shapes,
        &project.records,
    )
    .ok()
}

/// Why only a setter that `class` itself declares: the call then runs on the receiver's own
/// layout, with no inherited copy to choose. Why no behaviour: its `this` is no value to hand to
/// the function that makes the writes.
fn assigned_setter(
    checker: &mut Checker,
    project: &ProjectTypes,
    input: &SourceInventory,
    host: &HostRegistry,
    class: P<Node>,
    shape: ShapeId,
    property: P<Symbol>,
) -> Option<AssignedProperty> {
    let setter = property
        .declarations()
        .iter()
        .copied()
        .find(|declaration| declaration.kind() == Kind::SetAccessor)?;
    let behaviour = super::method_values::behaviour_base(&host.host.trusted)
        .is_some_and(|base| super::inheritance::is_or_extends(checker, class, base));
    if behaviour
        || setter.parent() != Some(class)
        || setter.body().is_none()
        || setter.modifier_flags().contains(ModifierFlags::Static)
    {
        return None;
    }
    let [parameter] = setter.parameters()[..] else {
        return None;
    };
    let symbol = checker.get_symbol_at_location_exported(parameter.name()?)?;
    let declared = super::element_types::symbol_type(checker, symbol);
    // Why the same type: TypeScript does not check a source of `Object.assign`, and the check
    // made for it in `shared_writes` compares with the type the property reads as.
    if super::element_types::symbol_type(checker, property) != declared {
        return None;
    }
    let ty = run_time_type(checker, project, host, declared)?;
    let name = tsrs_scanner::skip_trivia(input.text, setter.name()?.global_pos()?);
    Some(AssignedProperty::Setter(
        FunctionId(super::shape_member(shape, name)),
        ty,
    ))
}

/// The members the source writes, on whatever object, by name.
#[derive(Default)]
pub struct WrittenNames {
    /// With the types the receivers of the writes give the member: a write stores no more.
    names: HashMap<String, HashSet<P<Type>>>,
    /// The types the receivers of writes to elements give an element.
    elements: HashSet<P<Type>>,
    /// The source writes members that it does not name.
    unnamed: bool,
}

impl WrittenNames {
    pub(super) fn record(&mut self, checker: &mut Checker, node: P<Node>) {
        match member_write(checker, node) {
            Some(MemberWrite::Name(name)) => self.name(checker, node.expression(), name),
            Some(MemberWrite::Keyed(accessed)) => {
                // Why nothing by name for an element: a number names an array index.
                match accessed {
                    Accessed::Element(_) => {}
                    Accessed::Members(names) => {
                        for name in names {
                            self.name(checker, node.expression(), name);
                        }
                    }
                    Accessed::Any => self.unnamed = true,
                }
                self.element(checker, node.expression());
            }
            Some(MemberWrite::Assign { target, properties }) => {
                for (name, _) in properties {
                    self.name(checker, Some(target), name);
                }
            }
            Some(MemberWrite::Unnamed) => self.unnamed = true,
            None => {
                if let Some(call) = CollectionCall::of(checker, node)
                    && call.method.stores_any()
                {
                    self.element(checker, Some(call.receiver));
                }
            }
        }
    }

    fn name(&mut self, checker: &mut Checker, receiver: Option<P<Node>>, name: String) {
        let property = written_in(checker, receiver)
            .and_then(|held| checker.get_property_of_type_exported(held, &name));
        let place = match property {
            Some(property) => super::element_types::symbol_type(checker, property),
            None => checker.get_unknown_type(),
        };
        self.names.entry(name).or_default().insert(place);
    }

    fn element(&mut self, checker: &mut Checker, receiver: Option<P<Node>>) {
        let elements = written_in(checker, receiver)
            .filter(|&held| {
                held.flags().intersects(TypeFlags::Object)
                    && held
                        .object_flags()
                        .intersects(tsrs_checker::ObjectFlags::Reference)
            })
            .map(|held| crate::type_arguments(checker, held).to_vec())
            .filter(|elements| !elements.is_empty());
        self.elements
            .extend(elements.unwrap_or_else(|| vec![checker.get_unknown_type()]));
    }

    /// Whether the source writes members whose names it does not spell.
    pub(super) fn writes_unnamed(&self) -> bool {
        self.unnamed
    }

    /// Whether the source can put another value where a member of this name is.
    pub(super) fn may_write(&self, name: &str) -> bool {
        self.unnamed || self.names.contains_key(name)
    }

    /// The types a member of this name is written as; `None` where a write names no member.
    pub(super) fn places(&self, name: &str) -> Option<impl Iterator<Item = P<Type>>> {
        (!self.unnamed).then(|| self.names.get(name).into_iter().flatten().copied())
    }

    /// The types an element is written as.
    pub(super) fn elements(&self) -> impl Iterator<Item = P<Type>> {
        self.elements.iter().copied()
    }

    /// Replaces each type that a place is written as.
    pub(super) fn retype(&mut self, mut seen_as: impl FnMut(P<Type>) -> P<Type>) {
        for places in self
            .names
            .values_mut()
            .chain(std::iter::once(&mut self.elements))
        {
            *places = places.iter().map(|&place| seen_as(place)).collect();
        }
    }
}

/// The type `receiver` is written through. Why the constraint of a type parameter, `this` included:
/// what stands for it takes no more.
fn written_in(checker: &mut Checker, receiver: Option<P<Node>>) -> Option<P<Type>> {
    let held = super::element_types::type_at(checker, receiver?);
    let held = checker.get_non_nullable_type(held);
    if held.flags().intersects(TypeFlags::TypeParameter) {
        checker.get_base_constraint_of_type_exported(held)
    } else {
        Some(held)
    }
}

/// The types through which `nodes` can write the member `name`, or `None` where a write names
/// neither its members nor what it writes them in.
pub fn receivers_of(checker: &mut Checker, nodes: &[P<Node>], name: &str) -> Option<Vec<P<Type>>> {
    let mut receivers = Vec::new();
    for &node in nodes {
        let (writes, receiver) = match member_write(checker, node) {
            Some(MemberWrite::Name(written)) => (written == name, node.expression()),
            Some(MemberWrite::Keyed(Accessed::Members(names))) => (
                names.iter().any(|written| written == name),
                node.expression(),
            ),
            Some(MemberWrite::Keyed(Accessed::Any)) => (true, node.expression()),
            Some(MemberWrite::Assign { target, properties }) => (
                properties.iter().any(|(written, _)| written == name),
                Some(target),
            ),
            Some(MemberWrite::Unnamed) => return None,
            // A number names no member.
            Some(MemberWrite::Keyed(Accessed::Element(_))) | None => continue,
        };
        if writes {
            receivers.push(written_in(checker, receiver)?);
        }
    }
    Some(receivers)
}

pub enum MemberWrite {
    /// A write to this member: an assignment of any form to `o.name`.
    Name(String),
    /// A write to `o[key]`.
    Keyed(Accessed),
    /// `Object.assign(target, { name: value }, ...)`: each name and the node whose value it takes.
    Assign {
        target: P<Node>,
        properties: Vec<(String, P<Node>)>,
    },
    /// A library writer whose members the source does not name.
    Unnamed,
}

/// The write `node` makes itself. A spread or an object literal makes a new object, so neither is
/// one.
pub fn member_write(checker: &mut Checker, node: P<Node>) -> Option<MemberWrite> {
    match node.kind() {
        Kind::PropertyAccessExpression if value_flow::accessed(node).1 => node
            .name()
            .map(|name| MemberWrite::Name(name.text().to_owned())),
        Kind::ElementAccessExpression if value_flow::accessed(node).1 => {
            Some(MemberWrite::Keyed(accessed_names(checker, node)))
        }
        Kind::CallExpression => library_write(checker, node),
        _ => None,
    }
}

/// Whether `declaration` is the default library's `Object.assign`, as seen from the file `input`.
pub fn declares_assign(declaration: P<Node>, input: P<Node>) -> bool {
    let Some(file) = tsrs_ast::get_source_file_of_node(declaration) else {
        return false;
    };
    if file.as_node() == input {
        return false;
    }
    let mut assign = Vec::new();
    library_declarations::collect_constructor_member(
        file.as_node(),
        "ObjectConstructor",
        "assign",
        &mut assign,
    );
    assign.contains(&declaration)
}

fn library_write(checker: &mut Checker, call: P<Node>) -> Option<MemberWrite> {
    let file = tsrs_ast::get_source_file_of_node(call)?.as_node();
    let assigns = checker
        .get_resolved_signature_exported(call)
        .declaration()
        .is_some_and(|declaration| declares_assign(declaration, file));
    if assigns {
        return Some(assigned(call).unwrap_or(MemberWrite::Unnamed));
    }
    let callee = tsrs_ast::skip_parentheses(call.expression()?);
    (callee.kind() == Kind::PropertyAccessExpression && variants::is_object_assign(checker, callee))
        .then_some(MemberWrite::Unnamed)
}

/// The writes of an `Object.assign` whose sources are all literals with plain names, in the order
/// the sources are written.
fn assigned(call: P<Node>) -> Option<MemberWrite> {
    let (target, sources) = call.arguments().split_first()?;
    let mut properties = Vec::new();
    for &source in sources {
        let source = tsrs_ast::skip_parentheses(source);
        if source.kind() != Kind::ObjectLiteralExpression {
            return None;
        }
        properties.extend(plain_properties(source)?);
    }
    Some(MemberWrite::Assign {
        target: *target,
        properties,
    })
}

/// The name and value of each property of an object literal, in the order written, where every one
/// is a value or a method under a plain name: no spread, computed name or accessor.
pub(super) fn plain_properties(literal: P<Node>) -> Option<Vec<(String, P<Node>)>> {
    let mut properties = Vec::new();
    for &property in literal.properties().iter() {
        let value = match property.kind() {
            Kind::PropertyAssignment => property.as_property_assignment().initializer(),
            Kind::ShorthandPropertyAssignment => property.name()?,
            Kind::MethodDeclaration => property,
            _ => return None,
        };
        let name = property.name()?;
        if !matches!(
            name.kind(),
            Kind::Identifier | Kind::StringLiteral | Kind::NumericLiteral
        ) {
            return None;
        }
        properties.push((name.text().to_owned(), value));
    }
    Some(properties)
}
