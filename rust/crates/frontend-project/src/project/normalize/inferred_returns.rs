//! The types a type-only class leaves to inference.
//!
//! The projection of a type-only class works on the syntax tree and has no checker, yet the class
//! or interface it leaves needs the type of each member and parameter written. The checked type of
//! one that writes none is written here (`LinkedTypes`); one that has no spelling keeps the
//! refusal.
use super::super::load::File;
use super::SymbolAt;
use super::written_type::LinkedTypes;
use crate::check::SourceOffset;
use tsrs_ast::{Kind, ModifierFlags, Node, Symbol};
use tsrs_checker::{Checker, Type, TypeFlags};
use tsrs_core::P;
use typeudon_frontend_registration::files::GlobalPosition as _;
use typeudon_hir::{HashMap, HashSet};

type Inventory = (File, P<tsrs_ast::SourceFile>, Vec<P<Node>>);

/// The checked member types by file and the declarations they name.
#[derive(Default)]
pub(super) struct Collected {
    pub computed_keys: HashMap<std::path::PathBuf, super::erased_classes::ComputedKeys>,
    /// Original implementation result slots, independently of projected type spellings.
    pub authored_methods: HashMap<
        std::path::PathBuf,
        HashMap<SourceOffset, typeudon_frontend_registration::check::AuthoredMethod>,
    >,
    pub member_types: HashMap<std::path::PathBuf, MemberTypes>,
    pub reached: HashSet<P<Symbol>>,
    /// Where a member is whose written type hides that an element read may miss.
    pub hidden: Option<Option<crate::Location>>,
    /// Each declaration that the written type of an instance member names.
    pub spelled_by_members: Vec<SpelledName>,
}

/// The checked type of each field, method result and method parameter that writes none, by where
/// its name starts.
pub(super) type MemberTypes = HashMap<SourceOffset, MemberType>;

pub(super) struct SpelledName {
    pub class: P<Symbol>,
    pub member: P<Node>,
    pub named: P<Symbol>,
    /// Whether the type asks nothing of the declaration but its name.
    pub name_only: bool,
}

#[derive(Clone)]
pub(super) struct MemberType {
    pub text: String,
    /// Whether it holds the type of one value, which TypeScript widens only where it is the
    /// fresh type an initializer gives.
    pub literal: bool,
}

fn holds_literal(ty: P<Type>) -> bool {
    let members = if ty.flags().intersects(TypeFlags::Union) {
        ty.types()
    } else {
        std::slice::from_ref(&ty)
    };
    members.iter().any(|member| {
        member
            .flags()
            .intersects(TypeFlags::Literal | TypeFlags::BooleanLiteral)
    })
}

/// The type of what `name` declares, where `declaration` is its only declaration.
fn declared_type(checker: &mut Checker, name: P<Node>, declaration: P<Node>) -> Option<P<Type>> {
    let symbol = checker.symbol_at(name)?;
    (symbol.declarations() == [declaration]).then(|| checker.get_type_of_symbol_exported(symbol))
}

/// Whether a class element is one whose type the linker may write.
fn gives_a_type(member: P<Node>) -> bool {
    matches!(
        member.kind(),
        Kind::MethodDeclaration | Kind::PropertyDeclaration
    )
}

/// Each name `member` declares whose type the source leaves to inference, with that type: the
/// member's own, which is its result where it is a method, and those of its parameters.
fn untyped_names(
    checker: &mut Checker,
    member: P<Node>,
    returned: Option<P<Type>>,
) -> Vec<(P<Node>, P<Type>)> {
    let Some(name) = member.name() else {
        return Vec::new();
    };
    let declared = declared_type(checker, name, member);
    let unwritten = member.type_node().is_none();
    if member.kind() == Kind::PropertyDeclaration {
        return declared
            .filter(|_| unwritten)
            .map(|ty| (name, ty))
            .into_iter()
            .collect();
    }
    let mut names: Vec<_> = returned
        .filter(|_| unwritten)
        .map(|ty| (name, ty))
        .into_iter()
        .collect();
    // The parameters of an overload's implementation are not visible to its callers, and a type
    // written for one would make that signature another overload.
    if declared.is_none() {
        return names;
    }
    for &parameter in member.parameters() {
        if parameter.type_node().is_none()
            && let Some(name) = parameter
                .name()
                .filter(|name| name.kind() == Kind::Identifier)
            && let Some(ty) = declared_type(checker, name, parameter)
        {
            names.push((name, ty));
        }
    }
    names
}

/// The method that a call of another behaviour selects, where a type it gives or takes leaves out
/// that an element read may miss: `told` reads `strict`, the same text as `source`, with
/// `noUncheckedIndexedAccess`.
///
/// Why refused rather than written as `told` sees it: `LinkedTypes` writes the types of the program
/// being linked, and the caller takes that type for the author's word. Why a written type is asked
/// too: `ReturnType<typeof f>` says what `f` leaves to inference. Why not a field: no array is read
/// from one of another behaviour.
///
/// `in_project` says whether a file is the author's. Why every interface of the project: a behaviour
/// may be held as one, and its methods hide a read only through a `typeof`.
///
/// A union of behaviours, a generic holder and a function-typed member are not seen through: later
/// stages refuse a call through them, and whoever admits one has to ask here.
pub(super) fn hidden_missed_read(
    (checker, source): (&mut Checker, P<Node>),
    (told, strict): (&mut Checker, P<Node>),
    host_base: Option<P<Node>>,
    in_project: impl Fn(P<Node>) -> bool,
) -> Option<P<Node>> {
    let (mut calls, mut twins) = (Vec::new(), Vec::new());
    crate::check::collect_nodes(source, &mut calls);
    crate::check::collect_nodes(strict, &mut twins);
    let mut asked = HashSet::default();
    calls.into_iter().zip(twins).find_map(|(call, twin)| {
        if !tsrs_ast::is_call_expression(call) {
            return None;
        }
        let callee = call.as_call_expression().expression();
        if !tsrs_ast::is_access_expression(callee)
            || callee.expression()?.kind() == Kind::ThisKeyword
            || callee.expression()?.kind() == Kind::SuperKeyword
        {
            return None;
        }
        let method = checker
            .get_resolved_signature_exported(call)
            .declaration()?;
        let holder = method.parent()?;
        let peer = super::interface_handles::behaviour_class(checker, holder, host_base)
            || holder.kind() == Kind::InterfaceDeclaration && in_project(holder);
        if !peer || !asked.insert(method) {
            return None;
        }
        let twin = told.get_resolved_signature_exported(twin).declaration()?;
        let plain = signature_types(checker, method);
        let given = signature_types(told, twin);
        plain
            .into_iter()
            .zip(given)
            .any(|(plain, given)| {
                crate::check::shared_writes::flow::hides_a_missed_read(checker, told, plain, given)
            })
            .then_some(callee)
    })
}

/// The names in the classes of `source` whose inferred type leaves out that an element read may
/// miss. `told` reads `strict`, as above. `collect` has the program refused where it writes such a
/// type: every later stage would take it for the author's word, the length of a tuple included.
pub(super) fn hidden_in_members(
    (checker, source): (&mut Checker, P<Node>),
    (told, strict): (&mut Checker, P<Node>),
) -> Vec<P<Node>> {
    let (mut members, mut twins) = (Vec::new(), Vec::new());
    crate::check::collect_nodes(source, &mut members);
    crate::check::collect_nodes(strict, &mut twins);
    let names = |checker: &mut Checker, member: P<Node>| {
        let returned =
            (member.kind() == Kind::MethodDeclaration).then(|| signature_types(checker, member)[0]);
        untyped_names(checker, member, returned)
    };
    let mut hidden = Vec::new();
    for (member, twin) in members.into_iter().zip(twins) {
        if !gives_a_type(member)
            || member
                .parent()
                .is_none_or(|class| class.kind() != Kind::ClassDeclaration)
        {
            continue;
        }
        let plain = names(checker, member);
        let given = names(told, twin);
        for ((name, plain), (_, given)) in plain.into_iter().zip(given) {
            if crate::check::shared_writes::flow::hides_a_missed_read(checker, told, plain, given) {
                hidden.push(name);
            }
        }
    }
    hidden
}

/// What a method gives, then what it takes.
fn signature_types(checker: &mut Checker, method: P<Node>) -> Vec<P<Type>> {
    let signature = checker.get_signature_from_declaration_exported(method);
    let returned = checker.get_return_type_of_signature_exported(signature);
    let parameters = signature.parameters().to_vec();
    std::iter::once(returned)
        .chain(
            parameters
                .into_iter()
                .map(|parameter| checker.get_type_of_symbol_exported(parameter)),
        )
        .collect()
}

/// The original checked declaration, by the same authored name position as inferred types.
/// No printed type or projected member participates in counting ABI result slots.
fn collect_method(
    checker: &mut Checker,
    file: &File,
    method: P<Node>,
    collected: &mut Collected,
    invocations: &typeudon_frontend_registration::check::InvocationInventory,
) -> Option<P<Type>> {
    let (offset, returned, result) = typeudon_frontend_registration::check::authored_method_result(
        checker,
        &file.source,
        method,
    )?;
    collected
        .authored_methods
        .entry(file.path.clone())
        .or_default()
        .insert(
            offset,
            typeudon_frontend_registration::check::AuthoredMethod {
                direct_sites: Vec::new(),
                result_slot: result,
                invocation: invocations.method(checker, method, returned),
            },
        );
    Some(returned)
}

/// The same actual checked member key selects both its projection and its checked name offset.
/// The original expression position identifies the Oxc key; the complete range owns the edit.
fn computed_key(
    checker: &mut Checker,
    file: &File,
    member: P<Node>,
) -> Option<(SourceOffset, (oxc_span::Span, String))> {
    if !tsrs_ast::is_class_element(member)
        || member
            .parent()
            .is_none_or(|class| class.kind() != Kind::ClassDeclaration)
    {
        return None;
    }
    let name = member
        .name()
        .filter(|name| name.kind() == Kind::ComputedPropertyName)?;
    let expression = name.as_computed_property_name().expression();
    let key = typeudon_frontend_registration::check::constant_property_key(checker, expression)?;
    let at = |node: P<Node>| {
        node.global_pos()
            .map(|start| tsrs_scanner::skip_trivia(&file.source, start))
    };
    Some((
        SourceOffset(at(expression)?),
        (oxc_span::Span::new(at(name)?, name.global_end()?), key),
    ))
}

/// What the projection of the type-only classes needs from the checker.
pub(super) fn collect(
    checker: &mut Checker,
    inventories: &[Inventory],
    runtime: &HashSet<std::path::PathBuf>,
    types: &LinkedTypes<'_>,
    kept_classes: &HashSet<(std::path::PathBuf, String)>,
    invocations: &typeudon_frontend_registration::check::InvocationInventory,
    hidden: &super::HiddenMembers,
) -> Collected {
    let mut collected = Collected::default();
    for (file, _, inventory) in inventories {
        let runtime = runtime.contains(&file.path);
        for &node in inventory {
            let remote = !runtime
                && node
                    .parent()
                    .is_some_and(|class| invocations.contains(class));
            if !runtime
                && !remote
                && let Some((site, key)) = computed_key(checker, file, node)
            {
                collected
                    .computed_keys
                    .entry(file.path.clone())
                    .or_default()
                    .insert(site, key);
            }
            let Some(class) = node
                .parent()
                .filter(|class| class.kind() == Kind::ClassDeclaration)
            else {
                continue;
            };
            let returned = if node.kind() == Kind::MethodDeclaration {
                collect_method(checker, file, node, &mut collected, invocations)
            } else {
                None
            };
            if runtime || remote || !gives_a_type(node) {
                continue;
            }
            let class_name = class.name();
            let kept = class_name.is_some_and(|name| {
                kept_classes.contains(&(file.path.clone(), name.text().to_owned()))
            });
            // The projection drops a static member, and a class that becomes an interface loses
            // what only it can read.
            if node.modifier_flags().contains(ModifierFlags::Static)
                || (!kept && super::outside_surface(node))
            {
                continue;
            }
            let class = class_name.and_then(|name| checker.symbol_at(name));
            for (name, ty) in untyped_names(checker, node, returned) {
                let Some(start) = name.global_pos() else {
                    continue;
                };
                let Some(written) = types.write(checker, ty, node) else {
                    continue;
                };
                let site = SourceOffset(tsrs_scanner::skip_trivia(&file.source, start));
                if let Some(location) = hidden.get(&(file.path.clone(), site)) {
                    collected.hidden.get_or_insert_with(|| location.clone());
                }
                collected
                    .member_types
                    .entry(file.path.clone())
                    .or_default()
                    .insert(
                        site,
                        MemberType {
                            text: written.text,
                            literal: holds_literal(ty),
                        },
                    );
                if let Some(class) = class {
                    let named = written.reaches.iter().map(|reach| SpelledName {
                        class,
                        member: node,
                        named: reach.symbol,
                        name_only: reach.name_only,
                    });
                    collected.spelled_by_members.extend(named);
                }
                collected
                    .reached
                    .extend(written.reaches.iter().map(|reach| reach.symbol));
            }
        }
    }
    collected
}
