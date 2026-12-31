//! Planning of the forwarding objects and `this` sites for behaviour interface views on the
//! checked program. A behaviour stands for an interface it satisfies, declared or not, wherever
//! its `this` is used as a value of that interface. The normalization layer writes the classes and records their facts.
use super::*;
use crate::files::GlobalPosition as _;
use crate::shared_parse;
use crate::wrappers;
use oxc_ast::ast::*;
use oxc_ast_visit::{Visit, walk};
use oxc_syntax::scope::ScopeFlags;
use std::collections::{BTreeMap, HashMap, HashSet};
use tsrs_ast::{Kind, ModifierFlags, Node, SymbolFlags};
use tsrs_checker::{Checker, ContextFlags, Type, TypeFlags};
use tsrs_core::P;

/// A forwarding plan for one behaviour.
#[derive(Clone, Default)]
pub struct BehaviourViewPlan {
    pub class_name: String,
    /// Where the behaviour's class name starts.
    pub identity: u32,
    /// The `this` places that become the forwarding object, whether each runs once, and the
    /// view identity of the interface its target expects.
    pub sites: Vec<(u32, bool, u32)>,
    pub interfaces: Vec<InterfacePlan>,
    /// The members the forwarding class forwards, by name, with the start of the behaviour
    /// method's name and whether it returns nothing.
    pub members: BTreeMap<String, (u32, bool)>,
    /// The data properties the forwarding class reads and writes through to the behaviour.
    pub fields: BTreeMap<String, ForwardedField>,
    /// The names of everything the behaviour has, which `in` answers for it.
    pub properties: std::collections::BTreeSet<String>,
}

#[derive(Clone)]
pub struct ForwardedField {
    /// The start of the name of the behaviour's field.
    pub field: u32,
    pub readonly: bool,
}

#[derive(Clone)]
pub struct InterfacePlan {
    pub name: String,
    /// The view identity, the offset of the interface name.
    pub view: u32,
    /// Each member's view identity by name, the offset of the member declaration's name.
    pub members: BTreeMap<String, u32>,
    /// The view identities of the optional members the behaviour does not have.
    pub absent: Vec<u32>,
}

/// A `this` of a behaviour that is not the object of a member access, so it may be a value.
struct Site {
    /// Where the `this` starts.
    at: u32,
    /// Whether the `this` runs once for the behaviour: in a field initializer outside any
    /// function.
    once: bool,
}

struct Behaviour {
    name: String,
    /// Where its name starts.
    identity: u32,
    sites: Vec<Site>,
}

/// Finds the `this` of the behaviour used as a value inside one member, outside the functions and
/// classes that have a `this` of their own.
struct Finder {
    sites: Vec<Site>,
    /// The arrow functions the walk is inside.
    functions: usize,
    /// Whether the walk is in a field initializer.
    field: bool,
}

impl Finder {
    /// Whether `object` is the `this` a member is read from, which needs no value. A `this`
    /// asserted to another type is one: its member is read through that type.
    fn receiver(object: &Expression<'_>) -> bool {
        match object {
            Expression::ThisExpression(_) => true,
            Expression::ParenthesizedExpression(inner) => Self::receiver(&inner.expression),
            Expression::TSNonNullExpression(inner) => Self::receiver(&inner.expression),
            _ => false,
        }
    }
}

impl<'a> Visit<'a> for Finder {
    fn visit_function(&mut self, _: &Function<'a>, _: ScopeFlags) {}
    fn visit_class(&mut self, _: &Class<'a>) {}
    fn visit_arrow_function_expression(&mut self, arrow: &ArrowFunctionExpression<'a>) {
        self.functions += 1;
        walk::walk_arrow_function_expression(self, arrow);
        self.functions -= 1;
    }
    fn visit_static_member_expression(&mut self, member: &StaticMemberExpression<'a>) {
        if !Self::receiver(&member.object) {
            walk::walk_static_member_expression(self, member);
        }
    }
    fn visit_private_field_expression(&mut self, member: &PrivateFieldExpression<'a>) {
        if !Self::receiver(&member.object) {
            walk::walk_private_field_expression(self, member);
        }
    }
    fn visit_computed_member_expression(&mut self, member: &ComputedMemberExpression<'a>) {
        if Self::receiver(&member.object) {
            self.visit_expression(&member.expression);
        } else {
            walk::walk_computed_member_expression(self, member);
        }
    }
    fn visit_this_expression(&mut self, this: &ThisExpression) {
        self.sites.push(Site {
            at: this.span.start,
            once: self.field && self.functions == 0,
        });
    }
}

/// The places of the instance members of `class` where its `this` may be a value.
fn this_values(class: &Class<'_>) -> Vec<Site> {
    let mut finder = Finder {
        sites: Vec::new(),
        functions: 0,
        field: false,
    };
    for member in &class.body.body {
        match member {
            ClassElement::PropertyDefinition(property)
                if !property.r#static
                    && property.r#type == PropertyDefinitionType::PropertyDefinition =>
            {
                if let Some(value) = &property.value {
                    finder.field = true;
                    finder.visit_expression(value);
                    finder.field = false;
                }
            }
            ClassElement::MethodDefinition(method) if !method.r#static => {
                if let Some(body) = &method.value.body {
                    finder.visit_function_body(body);
                }
            }
            _ => {}
        }
    }
    finder.sites
}

/// Whether the class uses its `this` as a value, so that a forwarding object may hold it.
pub fn passes_this(class: &Class<'_>) -> bool {
    !this_values(class).is_empty()
}

fn offset(node: P<Node>, source: &str) -> Option<u32> {
    Some(tsrs_scanner::skip_trivia(source, node.global_pos()?))
}

fn walk_nodes(node: P<Node>, nodes: &mut Vec<P<Node>>) {
    nodes.push(node);
    node.for_each_child(&mut |child| {
        walk_nodes(child, nodes);
        false
    });
}

/// What the checker allows to be rewritten for one behaviour.
fn plan(
    checker: &mut Checker,
    program: &tsrs_compiler::Program,
    file_node: P<Node>,
    source: &str,
    behaviours: &[Behaviour],
    handle_names: &HashSet<&str>,
) -> Result<Vec<BehaviourViewPlan>> {
    let mut nodes = Vec::new();
    walk_nodes(file_node, &mut nodes);
    let mut this_nodes: HashMap<u32, P<Node>> = HashMap::new();
    let mut classes: HashMap<u32, P<Node>> = HashMap::new();
    for &node in &nodes {
        match node.kind() {
            Kind::ThisKeyword => {
                if let Some(at) = offset(node, source) {
                    this_nodes.insert(at, node);
                }
            }
            Kind::ClassDeclaration => {
                if let Some(at) = node.name().and_then(|name| offset(name, source)) {
                    classes.insert(at, node);
                }
            }
            _ => {}
        }
    }
    let mut plans = Vec::new();
    for behaviour in behaviours {
        let mut plan = BehaviourViewPlan {
            class_name: behaviour.name.clone(),
            identity: behaviour.identity,
            ..BehaviourViewPlan::default()
        };
        let Some(&class) = classes.get(&behaviour.identity) else {
            plans.push(plan);
            continue;
        };
        let Some(instance) = class
            .symbol()
            .map(|symbol| checker.get_declared_type_of_symbol_exported(symbol))
        else {
            plans.push(plan);
            continue;
        };
        plan.properties = checker
            .get_properties_of_type_exported(instance)
            .iter()
            .map(|property| property.name().to_owned())
            .collect();
        let mut forwardable: HashMap<P<Type>, bool> = HashMap::new();
        for site in &behaviour.sites {
            let Some(&this) = this_nodes.get(&site.at) else {
                continue;
            };
            if !target_is_project_object(checker, program, this, class, file_node) {
                continue;
            }
            let Some(interface) = checker
                .get_contextual_type_exported(this, ContextFlags::None)
                .and_then(single_interface)
            else {
                continue;
            };
            let accepted = match forwardable.get(&interface) {
                Some(&known) => known,
                None => {
                    let members = forwarded_members(
                        checker,
                        interface,
                        instance,
                        class,
                        file_node,
                        source,
                        handle_names,
                    );
                    let known = members.is_some();
                    if let Some(ForwardedMembers {
                        members,
                        fields,
                        member_ids,
                        absent,
                    }) = members
                    {
                        let interface_name = interface
                            .symbol()
                            .map(|symbol| symbol.name().to_owned())
                            .unwrap_or_default();
                        let view = interface
                            .symbol()
                            .and_then(|symbol| symbol.declarations().first().copied())
                            .and_then(|declaration| declaration.name())
                            .and_then(|name| offset(name, source))
                            .unwrap_or(0);
                        plan.interfaces.push(InterfacePlan {
                            name: interface_name,
                            view,
                            members: member_ids,
                            absent,
                        });
                        plan.members.extend(members);
                        for (name, field) in fields {
                            // One accessor serves every interface that has the property, so it
                            // writes if any of them may.
                            let readonly = field.readonly
                                && plan.fields.get(&name).is_none_or(|known| known.readonly);
                            plan.fields
                                .insert(name, ForwardedField { readonly, ..field });
                        }
                    }
                    forwardable.insert(interface, known);
                    known
                }
            };
            if accepted {
                let view = interface
                    .symbol()
                    .and_then(|symbol| symbol.declarations().first().copied())
                    .and_then(|declaration| declaration.name())
                    .and_then(|name| offset(name, source))
                    .unwrap_or(0);
                plan.sites.push((site.at, site.once, view));
            }
        }
        plans.push(plan);
    }
    Ok(plans)
}

/// The outermost expression whose value is the value of `node` wherever it is taken.
fn value_position(node: P<Node>) -> P<Node> {
    let mut current = node;
    while let Some(parent) = current.parent() {
        let passes = match parent.kind() {
            Kind::ParenthesizedExpression
            | Kind::AsExpression
            | Kind::SatisfiesExpression
            | Kind::NonNullExpression => true,
            Kind::ConditionalExpression => {
                parent.as_conditional_expression().condition() != current
            }
            Kind::BinaryExpression => {
                let binary = parent.as_binary_expression();
                match binary.operator_token().kind() {
                    Kind::QuestionQuestionToken | Kind::BarBarToken => true,
                    Kind::AmpersandAmpersandToken | Kind::CommaToken => binary.right() == current,
                    _ => false,
                }
            }
            _ => false,
        };
        if !passes {
            break;
        }
        current = parent;
    }
    current
}

/// Whether the target `this` is given to is a value of a plain object, an array or a collection of
/// the program or the behaviour's own storage, never a member of another behaviour (which carries
/// the behaviour's own handle, see `frontend/calls/behaviour.rs`).
fn target_is_project_object(
    checker: &mut Checker,
    program: &tsrs_compiler::Program,
    this: P<Node>,
    behaviour: P<Node>,
    file: P<Node>,
) -> bool {
    let value = value_position(this);
    let Some(parent) = value.parent() else {
        return false;
    };
    match parent.kind() {
        Kind::CallExpression | Kind::NewExpression => {
            let Some(declaration) = checker
                .get_resolved_signature_exported(parent)
                .declaration()
            else {
                return false;
            };
            // A method of an array, a `Map` or a `Set` keeps the value in the program.
            if crate::check::library_identity::is_default_library_declaration(program, declaration)
            {
                return true;
            }
            match declaration.kind() {
                Kind::FunctionDeclaration => declaration.parent() == Some(file),
                Kind::MethodDeclaration | Kind::Constructor => {
                    declaration.parent().is_some_and(|class| {
                        class == behaviour
                            || plain_class(checker, class, file)
                            || inherited_by(checker, behaviour, class, file)
                    })
                }
                _ => false,
            }
        }
        Kind::ArrayLiteralExpression | Kind::PropertyAssignment | Kind::ReturnStatement => true,
        Kind::ArrowFunction => true,
        Kind::BinaryExpression => {
            let binary = parent.as_binary_expression();
            if binary.operator_token().kind() != Kind::EqualsToken || binary.right() != value {
                return false;
            }
            let left = binary.left();
            let symbol = match left.kind() {
                Kind::PropertyAccessExpression => {
                    super::called_body::local_value_symbol(checker, left)
                }
                Kind::ElementAccessExpression => return true,
                Kind::Identifier => checker.get_symbol_at_location_exported(left),
                _ => None,
            };
            let Some(symbol) = symbol else {
                return false;
            };
            let declarations = symbol.declarations();
            !declarations.is_empty()
                && declarations
                    .iter()
                    .all(|declaration| match declaration.kind() {
                        Kind::PropertyDeclaration => declaration.parent().is_some_and(|class| {
                            class == behaviour || plain_class(checker, class, file)
                        }),
                        Kind::Parameter => declaration
                            .parent()
                            .filter(|constructor| constructor.kind() == Kind::Constructor)
                            .and_then(|constructor| constructor.parent())
                            .is_some_and(|class| plain_class(checker, class, file)),
                        Kind::VariableDeclaration => local(*declaration, file),
                        _ => false,
                    })
        }
        Kind::VariableDeclaration => local(parent, file),
        Kind::PropertyDeclaration => true,
        // A member read through an asserted type: the `Finder` records no other `this` here.
        Kind::PropertyAccessExpression | Kind::ElementAccessExpression => {
            parent.expression() == Some(value)
        }
        _ => false,
    }
}

/// Whether a variable is declared inside a function and not at the top of the module.
fn local(declaration: P<Node>, file: P<Node>) -> bool {
    let mut node = declaration.parent();
    while let Some(current) = node {
        if current == file {
            return false;
        }
        if matches!(
            current.kind(),
            Kind::MethodDeclaration
                | Kind::Constructor
                | Kind::FunctionDeclaration
                | Kind::FunctionExpression
                | Kind::ArrowFunction
                | Kind::GetAccessor
                | Kind::SetAccessor
        ) {
            return true;
        }
        node = current.parent();
    }
    false
}

/// Whether a class is an undecorated class of the program whose bases are such classes too: no
/// behaviour, and no class of the host.
fn plain_class(checker: &mut Checker, class: P<Node>, file: P<Node>) -> bool {
    let local = |class: P<Node>| {
        class.kind() == Kind::ClassDeclaration
            && class.parent() == Some(file)
            && class.decorators().is_empty()
    };
    let Some(symbol) = class.symbol() else {
        return false;
    };
    let declared = checker.get_declared_type_of_symbol_exported(symbol);
    let mut above = super::inheritance::with_bases(checker, declared);
    above.pop();
    local(class)
        && above.iter().all(|base| {
            matches!(base.symbol().map(|symbol| symbol.declarations()), Some([declaration]) if local(*declaration))
        })
}

/// The one interface a type names besides `null` and `undefined`.
fn single_interface(ty: P<Type>) -> Option<P<Type>> {
    let mut found = None;
    let members: &[P<Type>] = if ty.flags() == TypeFlags::Union {
        ty.types()
    } else {
        std::slice::from_ref(&ty)
    };
    for member in members {
        if nullability::is_nullish(*member) {
            continue;
        }
        if found.is_some() || member.flags() != TypeFlags::Object {
            return None;
        }
        found = Some(*member);
    }
    let found = found?;
    found
        .symbol()
        .is_some_and(|symbol| symbol.flags().contains(SymbolFlags::Interface))
        .then_some(found)
}

/// Whether an interface is one the program declares at the top of its module, with no type
/// parameters, no handle of a behaviour, and bases that are such interfaces too.
fn plain_interface(
    checker: &mut Checker,
    interface: P<Type>,
    file: P<Node>,
    handle_names: &HashSet<&str>,
    seen: &mut HashSet<P<Type>>,
) -> bool {
    if !seen.insert(interface) {
        return true;
    }
    let Some(symbol) = interface.symbol() else {
        return false;
    };
    let declarations = symbol.declarations();
    if declarations.is_empty()
        || handle_names.contains(symbol.name())
        || !declarations.iter().all(|declaration| {
            declaration.kind() == Kind::InterfaceDeclaration
                && declaration.parent() == Some(file)
                && declaration.type_parameters().is_empty()
        })
        || checker.type_has_call_or_construct_signatures_exported(interface)
        || !checker
            .get_index_infos_of_type_exported(interface)
            .is_empty()
    {
        return false;
    }
    let bases = super::inheritance::base_types(checker, interface);
    bases.iter().all(|&base| {
        base.symbol()
            .is_some_and(|symbol| symbol.flags().contains(SymbolFlags::Interface))
            && plain_interface(checker, base, file, handle_names, seen)
    })
}

#[derive(Default)]
struct ForwardedMembers {
    members: BTreeMap<String, (u32, bool)>,
    fields: BTreeMap<String, ForwardedField>,
    member_ids: BTreeMap<String, u32>,
    absent: Vec<u32>,
}

/// The members of `interface`, each a plain method or a data property the behaviour declares in
/// the program; `None` when one is not.
fn forwarded_members(
    checker: &mut Checker,
    interface: P<Type>,
    instance: P<Type>,
    behaviour: P<Node>,
    file: P<Node>,
    source: &str,
    handle_names: &HashSet<&str>,
) -> Option<ForwardedMembers> {
    if !plain_interface(checker, interface, file, handle_names, &mut HashSet::new()) {
        return None;
    }
    let mut forwarded = ForwardedMembers::default();
    for property in checker.get_properties_of_type_exported(interface).to_vec() {
        let interface_member = property
            .declarations()
            .first()
            .and_then(|declaration| declaration.name())
            .and_then(|name| offset(name, source))?;
        // The forwarding object lacks an optional member the behaviour does not have.
        if property.flags().contains(SymbolFlags::Optional)
            && checker
                .get_property_of_type_exported(instance, property.name())
                .is_none()
        {
            forwarded.absent.push(interface_member);
            continue;
        }
        // A required function-typed property that the behaviour implements with a method is
        // forwarded as a method: the views call it on the object, as they call a method.
        let function_of_method = function_property(checker, property)
            && checker
                .get_property_of_type_exported(instance, property.name())
                .is_some_and(|found| found.flags().contains(SymbolFlags::Method));
        if property.flags().contains(SymbolFlags::Property) && !function_of_method {
            let field = forwarded_field(checker, property, instance, behaviour, file, source)?;
            let name = property.name().to_owned();
            forwarded.member_ids.insert(name.clone(), interface_member);
            forwarded.fields.insert(name, field);
            continue;
        }
        if !function_of_method
            && (!property.flags().contains(SymbolFlags::Method)
                || !property
                    .declarations()
                    .iter()
                    .all(|declaration| declaration.kind() == Kind::MethodSignature))
        {
            return None;
        }
        let name = property.name().to_owned();
        let implementation = checker.get_property_of_type_exported(instance, &name)?;
        let [method] = implementation.declarations() else {
            return None;
        };
        let class = method.parent()?;
        let modifiers = method.modifier_flags();
        if method.kind() != Kind::MethodDeclaration
            || method.body().is_none()
            || !method.type_parameters().is_empty()
            || modifiers.intersects(
                ModifierFlags::Static
                    | ModifierFlags::Private
                    | ModifierFlags::Protected
                    | ModifierFlags::Async
                    | ModifierFlags::Abstract,
            )
            || method.as_method_declaration().asterisk_token().is_some()
            || method
                .name()
                .is_none_or(|name| name.kind() != Kind::Identifier)
            || !(class == behaviour || inherited_by(checker, behaviour, class, file))
            || !method.parameters().iter().all(|parameter| {
                parameter
                    .name()
                    .is_some_and(|name| name.kind() == Kind::Identifier)
                    && parameter.initializer().is_none()
                    && parameter
                        .as_parameter_declaration()
                        .dot_dot_dot_token()
                        .is_none()
                    && parameter.type_node().is_some()
                    && parameter.name().is_some_and(|name| name.text() != "this")
            })
        {
            return None;
        }
        let signature = checker.get_signature_from_declaration_exported(*method);
        let returns = checker.get_return_type_of_signature_exported(signature);
        let at = offset(method.name()?, source)?;
        forwarded.member_ids.insert(name.clone(), interface_member);
        forwarded
            .members
            .insert(name, (at, returns.flags() == TypeFlags::Void));
    }
    Some(forwarded)
}

/// Whether a property is a required one whose type is one function signature alone (`f: () => T`).
fn function_property(checker: &mut Checker, property: P<tsrs_ast::Symbol>) -> bool {
    if property.flags().contains(SymbolFlags::Optional) {
        return false;
    }
    let [declaration] = property.declarations() else {
        return false;
    };
    if declaration.kind() != Kind::PropertySignature {
        return false;
    }
    let ty = checker.get_type_of_symbol_exported(property);
    checker.type_has_call_or_construct_signatures_exported(ty)
}

/// The behaviour's field for a data property of an interface: a public field of exactly the
/// interface's type, writable when the property is.
fn forwarded_field(
    checker: &mut Checker,
    property: P<tsrs_ast::Symbol>,
    instance: P<Type>,
    behaviour: P<Node>,
    file: P<Node>,
    source: &str,
) -> Option<ForwardedField> {
    let [signature] = property.declarations() else {
        return None;
    };
    if signature.kind() != Kind::PropertySignature {
        return None;
    }
    let implementation = checker.get_property_of_type_exported(instance, property.name())?;
    let [field] = implementation.declarations() else {
        return None;
    };
    let class = field.parent()?;
    let modifiers = field.modifier_flags();
    let readonly = signature.modifier_flags().contains(ModifierFlags::Readonly);
    if field.kind() != Kind::PropertyDeclaration
        || implementation.flags().contains(SymbolFlags::Optional)
            && !property.flags().contains(SymbolFlags::Optional)
        || modifiers
            .intersects(ModifierFlags::Static | ModifierFlags::Private | ModifierFlags::Protected)
        || !readonly && modifiers.contains(ModifierFlags::Readonly)
        || field
            .name()
            .is_none_or(|name| name.kind() != Kind::Identifier)
        || !(class == behaviour || inherited_by(checker, behaviour, class, file))
    {
        return None;
    }
    // Why identity: a write through the view must be a value the field may hold, and a function
    // value has a representation of its own.
    let wanted = crate::check::element_types::symbol_type(checker, property);
    if crate::check::element_types::symbol_type(checker, implementation) != wanted
        || !checker
            .get_signatures_of_type(wanted, tsrs_checker::SignatureKind::Call)
            .is_empty()
    {
        return None;
    }
    Some(ForwardedField {
        field: offset(field.name()?, source)?,
        readonly,
    })
}

/// Whether `base` is a class of the program that `class` extends.
fn inherited_by(checker: &mut Checker, class: P<Node>, base: P<Node>, file: P<Node>) -> bool {
    base.parent() == Some(file) && super::inheritance::takes_members_of(checker, class, base)
}

/// The behaviours of the program that use their `this` where it may be a value.
fn behaviours(
    checker: &mut Checker,
    nodes: &[P<Node>],
    source: &str,
    written: &crate::check::HashMap<SourceOffset, super::host_registry::WrittenBehaviour>,
) -> Vec<Behaviour> {
    if !crate::spelled_names::may_spell(source, "UdonBehaviour") || !source.contains("this") {
        return Vec::new();
    }
    let written = shared_parse::with(source, |syntax| {
        let syntax = syntax?;
        let classes: Vec<&Class<'_>> = syntax
            .program
            .body
            .iter()
            .filter_map(crate::top_level::declared_class)
            .collect();
        let behaviours: Vec<Behaviour> = classes
            .iter()
            .filter(|class| {
                class.type_parameters.is_none()
                    && class
                        .id
                        .as_ref()
                        .is_some_and(|id| written.contains_key(&SourceOffset(id.span.start)))
            })
            .filter_map(|class| {
                let id = class.id.as_ref()?;
                let sites = this_values(class);
                (!sites.is_empty()).then(|| Behaviour {
                    name: id.name.to_string(),
                    identity: id.span.start,
                    sites,
                })
            })
            .collect();
        Some(behaviours)
    })
    .unwrap_or_default();
    untested(checker, nodes, source, written)
}

/// Those of `behaviours` that no `instanceof` of the program tests for, by their own name or that
/// of a class they extend.
fn untested(
    checker: &mut Checker,
    nodes: &[P<Node>],
    source: &str,
    mut behaviours: Vec<Behaviour>,
) -> Vec<Behaviour> {
    if behaviours.is_empty() {
        return behaviours;
    }
    let mut tested = HashSet::new();
    for node in nodes {
        if node.kind() == Kind::BinaryExpression
            && node.as_binary_expression().operator_token().kind() == Kind::InstanceOfKeyword
            && let Some(symbol) =
                checker.get_symbol_at_location_exported(wrappers::skip_outer_expressions(
                    node.as_binary_expression().right(),
                    wrappers::ANY,
                ))
        {
            tested.extend(checker.skip_alias(symbol).declarations().iter().copied());
        }
    }
    behaviours.retain(|behaviour| {
        nodes
            .iter()
            .find(|node| {
                node.kind() == Kind::ClassDeclaration
                    && node.name().and_then(|name| offset(name, source)) == Some(behaviour.identity)
            })
            .is_none_or(|&class| {
                !super::inheritance::chain(checker, class)
                    .iter()
                    .any(|class| tested.contains(class))
            })
    });
    behaviours
}

/// The interfaces a behaviour's `this` is expected as, and those they extend but no object
/// literal is written as. A view of one is kept although no class of the program implements it:
/// the forwarding class written after the check does.
pub(super) fn this_targets(
    checker: &mut Checker,
    nodes: &[P<Node>],
    source: &str,
    written: &crate::check::HashMap<SourceOffset, super::host_registry::WrittenBehaviour>,
) -> HashSet<P<Type>> {
    let sites: HashSet<u32> = behaviours(checker, nodes, source, written)
        .iter()
        .flat_map(|behaviour| behaviour.sites.iter().map(|site| site.at))
        .collect();
    if sites.is_empty() {
        return HashSet::new();
    }
    let pending: Vec<P<Type>> = nodes
        .iter()
        .filter(|node| node.kind() == Kind::ThisKeyword)
        .filter(|node| offset(**node, source).is_some_and(|at| sites.contains(&at)))
        .filter_map(|&this| {
            checker
                .get_contextual_type_exported(this, ContextFlags::None)
                .and_then(single_interface)
        })
        .collect();
    // A member is read through the interface that declares it, so the forwarding class stands
    // for what a target extends as well.
    let mut targets = HashSet::new();
    let mut bases = HashSet::new();
    for target in pending {
        let mut above = super::inheritance::with_bases(checker, target);
        above.pop();
        targets.insert(target);
        targets.extend(above.iter().copied());
        bases.extend(above);
    }
    // Why not a base that object literals are written as: a view has no record layout, which
    // the literals need. Its members then cannot be read from a forwarding object.
    let written: HashSet<P<Type>> = nodes
        .iter()
        .filter(|node| node.kind() == Kind::ObjectLiteralExpression)
        .filter_map(|&literal| {
            checker
                .get_contextual_type_exported(literal, ContextFlags::None)
                .and_then(single_interface)
        })
        .collect();
    targets.retain(|target| !bases.contains(target) || !written.contains(target));
    targets
}

/// Plans the forwarding views for the behaviours of `source` that pass `this` where an interface
/// value is expected.
pub(super) fn collect(
    checker: &mut Checker,
    program: &tsrs_compiler::Program,
    file: P<Node>,
    source: &str,
    handle_names: &HashSet<&str>,
    written: &crate::check::HashMap<SourceOffset, super::host_registry::WrittenBehaviour>,
) -> Result<Vec<BehaviourViewPlan>> {
    let mut nodes = Vec::new();
    collect_nodes(file, &mut nodes);
    let behaviours = behaviours(checker, &nodes, source, written);
    if behaviours.is_empty() {
        return Ok(Vec::new());
    }
    plan(checker, program, file, source, &behaviours, handle_names)
}
