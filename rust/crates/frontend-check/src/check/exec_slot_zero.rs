//! Slot 0 of a successful checked value `exec` result is the full match, including `""`.
//!
//! Why a fact on the read and not a slot on the array type: TypeScript would keep `0: string`
//! after an alias wrote another value into the same array, and a stored tuple or intersection
//! of that shape has no array representation. The checker's non-null narrowing of the result
//! is reused; only a literal (or already-proven constant) `0` of that same result is present.
use super::value_flow::{ObjectUse, Sink, object_use, sink, unwrapped};
use super::*;
use crate::files::GlobalPosition as _;
use crate::wrappers;

/// Codes the checker reports when it types an index as `string | undefined` and a use needs a
/// string. Why these and not every error at the access: an unrelated failure at the same offset
/// must still refuse.
const ABSENT_SLOT_CODES: [i32; 4] = [2322, 2345, 2532, 18048];

/// What the registration of the whole text proves for its instances.
#[derive(Clone, Debug, Default)]
pub struct Carried {
    /// The declarations that hold a checked `exec` result nothing else can change.
    holders: HashSet<SourceSpan>,
    /// The library `exec` calls outside generic declarations, by which `holders` were proved.
    execs: HashSet<SourceSpan>,
}

/// The reads of slot 0 among `nodes` whose array one of `holders` names.
fn slot_zero_accesses(
    checker: &mut Checker,
    nodes: &[P<Node>],
    source: &str,
    holders: &HashSet<SourceSpan>,
    match_arrays: Option<&records::Records>,
) -> Vec<P<Node>> {
    if holders.is_empty() {
        return Vec::new();
    }
    let mut found = Vec::new();
    for &node in nodes {
        if node.kind() != Kind::ElementAccessExpression || node.question_dot_token().is_some() {
            continue;
        }
        if super::is_written(node) {
            continue;
        }
        let access = node.as_element_access_expression();
        let receiver = wrappers::skip_outer_expressions(access.expression(), wrappers::TYPED);
        if receiver.kind() != Kind::Identifier {
            continue;
        }
        let Some(binding) = local_binding(checker, receiver) else {
            continue;
        };
        if !span_of(binding, source).is_some_and(|binding| holders.contains(&binding)) {
            continue;
        }
        let ty = crate::check::element_types::type_at(checker, receiver);
        if nullability::may_be_absent(ty) {
            continue;
        }
        let string_array = is_optional_string_array(checker, ty)
            || match_arrays.is_some_and(|match_arrays| match_arrays.is_regexp_match_array(ty));
        if !string_array {
            continue;
        }
        if !is_zero_key(checker, access.argument_expression()) {
            continue;
        }
        found.push(node);
    }
    found
}

/// Drops the absent-slot diagnostics that sit on a proven slot-0 read of a successful value
/// `exec`. Every other message is kept, including the same codes on an unguarded or optional
/// capture.
pub fn keep_messages(
    program: &InputProgram,
    ctx: &Context,
    source: &str,
    verdict: &Verdict,
    generated: &GeneratedNames,
    carried: Option<&Carried>,
) -> Vec<String> {
    if verdict.messages.is_empty() {
        return Vec::new();
    }
    if !verdict
        .codes
        .iter()
        .any(|code| ABSENT_SLOT_CODES.contains(code))
    {
        return verdict.messages.clone();
    }
    let Some(file) = program.get_source_file(&crate::check::input_path()) else {
        return verdict.messages.clone();
    };
    let mut checker = program.get_type_checker_for_file(ctx, file);
    let mut nodes = Vec::new();
    collect_nodes(file.as_node(), &mut nodes);
    let found;
    let holders = match carried {
        Some(carried) => &carried.holders,
        None => {
            let class = generated.regexp_value_class.as_deref();
            found = self::holders(&mut checker, &nodes, source, class, &|_| false);
            &found
        }
    };
    let accesses = slot_zero_accesses(&mut checker, &nodes, source, holders, None);
    if accesses.is_empty() {
        return verdict.messages.clone();
    }
    verdict
        .messages
        .iter()
        .zip(verdict.codes.iter())
        .zip(verdict.offsets.iter())
        .filter_map(|((message, code), offset)| {
            if ABSENT_SLOT_CODES.contains(code) && covers_use(*offset, &accesses, source) {
                None
            } else {
                Some(message.clone())
            }
        })
        .collect()
}

/// Records the slot-0 reads among `nodes`, and answers what the registration of the whole text
/// hands to its instances.
///
/// Why an instance takes the holders instead of walking `source_nodes`: whether an array can
/// change is a matter of every use of the binding and of the ones it is copied to, most of them
/// outside the instance's body. Only where its body has a library `exec` call that the whole text
/// left out, it proves the holders again.
pub(super) fn collect(
    checker: &mut Checker,
    nodes: &[P<Node>],
    source_nodes: &[P<Node>],
    source: &str,
    checked: &mut CheckedSource,
    records: &records::Records,
) -> Option<Carried> {
    let instance = crate::site::active_instance_number().is_some();
    let seed = checked.object_facts.record_seed.as_ref();
    let carried = seed.and_then(|seed| seed.slot_zero.as_ref());
    let class = checked.generated.regexp_value_class.as_deref();
    let typed = checked.generated.regexp_prefix.is_some();
    let registered = |node| {
        typed
            && crate::site::Site::of_tsrs_call(source, node)
                .is_some_and(|site| checked.regexp_library_execs.contains(&site))
    };
    let found;
    let holders = match carried {
        Some(carried) if instance => {
            let disputed = typed
                && nodes.iter().any(|&node| {
                    node.kind() == Kind::CallExpression
                        && span_of(node, source)
                            .is_some_and(|at| carried.execs.contains(&at) != registered(node))
                });
            if disputed {
                found = self::holders(checker, source_nodes, source, class, &|node| {
                    if super::source::in_active_instance(node, source) {
                        registered(node)
                    } else {
                        span_of(node, source).is_some_and(|at| carried.execs.contains(&at))
                    }
                });
                &found
            } else {
                &carried.holders
            }
        }
        _ => {
            found = self::holders(checker, source_nodes, source, class, &registered);
            &found
        }
    };
    let reads: Vec<_> = slot_zero_accesses(checker, nodes, source, holders, Some(records))
        .into_iter()
        .filter_map(|access| span_of(access, source))
        .collect();
    // Why not the calls of generic declarations too: their methods are those of the type
    // constraint here, and an instance may resolve them to project code.
    let handed_on = (!instance).then(|| Carried {
        holders: holders.clone(),
        execs: source_nodes
            .iter()
            .filter(|&&node| node.kind() == Kind::CallExpression && registered(node))
            .filter_map(|&node| span_of(node, source))
            .collect(),
    });
    let string = ValueType::plain(ScalarKind::String);
    for span in &reads {
        checked.operand_types.entry(*span).or_insert(string);
    }
    checked.exec_slot_zero_reads.extend(reads);
    handed_on
}

fn covers_use(offset: u32, accesses: &[P<Node>], source: &str) -> bool {
    offset != u32::MAX
        && accesses.iter().any(|&access| {
            use_spans(access, source).any(|span| offset >= span.start && offset < span.end)
        })
}

fn holders(
    checker: &mut Checker,
    nodes: &[P<Node>],
    source: &str,
    generated_class: Option<&str>,
    is_library_exec: &dyn Fn(P<Node>) -> bool,
) -> HashSet<SourceSpan> {
    let class = generated_class.and_then(|name| generated_helper_class(checker, nodes, Some(name)));
    let calls_library = nodes
        .iter()
        .any(|&node| node.kind() == Kind::CallExpression && is_library_exec(node));
    if class.is_none() && !calls_library {
        return HashSet::default();
    }
    let uses = super::source::LocalBindingUses::new(nodes);
    let uses = uses.by_declaration(checker);
    let mut roots = HashSet::default();
    let mut unproved = HashSet::default();
    // A bare exported name is the export's symbol, not the local array. Resolve its
    // value declaration even when this is the alias's only use.
    let exported: HashSet<_> = nodes
        .iter()
        .copied()
        .filter(|node| {
            node.kind() == Kind::ExportSpecifier
                && !tsrs_ast::is_type_only_import_or_export_declaration(*node)
                && node
                    .parent()
                    .and_then(|clause| clause.parent())
                    .is_some_and(|export| export.module_specifier().is_none())
        })
        .filter_map(|node| {
            checker
                .get_export_specifier_local_target_symbol(node)?
                .value_declaration()
        })
        .filter(|binding| binding.kind() == Kind::VariableDeclaration)
        .collect();
    let mut changed_or_escaped = exported.clone();
    let mut copies = HashMap::<P<Node>, Vec<P<Node>>>::default();
    let mut connected = HashMap::<P<Node>, Vec<P<Node>>>::default();

    let referenced = uses
        .iter()
        .map(|(&binding, references)| (binding, references.as_slice()));
    let exported_only = exported
        .iter()
        .filter(|binding| !uses.contains_key(*binding))
        .map(|&binding| (binding, &[][..]));
    for (binding, references) in referenced.chain(exported_only) {
        if !is_local_binding(binding) {
            changed_or_escaped.insert(binding);
            continue;
        }
        let initializer = binding.initializer();
        if initializer.is_none() {
            unproved.insert(binding);
        }
        let mut values = initializer.into_iter().collect::<Vec<_>>();
        for &reference in references {
            if let Some(value) = super::value_flow::write_of(reference)
                .filter(|write| observed(write.node))
                .and_then(|write| write.value)
            {
                values.push(value);
            } else if !observed(reference) && !local_copy_use(checker, reference) {
                changed_or_escaped.insert(binding);
            }
        }
        for value in values {
            let value =
                tsrs_ast::skip_outer_expressions(value, tsrs_ast::OuterExpressionKinds::All);
            let helper = class.is_some_and(|class| is_helper_exec_call(checker, value, class));
            let typed = value.kind() == Kind::CallExpression && is_library_exec(value);
            if helper || typed {
                roots.insert(binding);
            } else if let Some(from) = local_binding(checker, value) {
                copies.entry(from).or_default().push(binding);
                connected.entry(from).or_default().push(binding);
                connected.entry(binding).or_default().push(from);
            } else {
                unproved.insert(binding);
            }
        }
    }
    if roots.is_empty() {
        return HashSet::default();
    }
    // Why both directions for effects but only forward for origins: a copy can write its
    // source's allocation, but knowing the copy had one good value does not prove its source.
    follow(&mut roots, &copies);
    unproved.extend(copies.keys().filter(|from| !roots.contains(*from)).copied());
    follow(&mut unproved, &copies);
    follow(&mut changed_or_escaped, &connected);
    roots.retain(|binding| !unproved.contains(binding) && !changed_or_escaped.contains(binding));
    roots
        .into_iter()
        .filter_map(|binding| span_of(binding, source))
        .collect()
}

fn follow(reached: &mut HashSet<P<Node>>, edges: &HashMap<P<Node>, Vec<P<Node>>>) {
    let mut pending: Vec<_> = reached.iter().copied().collect();
    while let Some(binding) = pending.pop() {
        if let Some(next) = edges.get(&binding) {
            for &target in next {
                if reached.insert(target) {
                    pending.push(target);
                }
            }
        }
    }
}

fn is_local_binding(binding: P<Node>) -> bool {
    binding.kind() == Kind::VariableDeclaration
        && binding
            .name()
            .is_some_and(|name| name.kind() == Kind::Identifier)
        && (tsrs_ast::is_var_const(binding) || tsrs_ast::is_var_let(binding))
        && !binding
            .parent()
            .and_then(|list| list.parent())
            .is_some_and(|scope| scope.modifier_flags().contains(ModifierFlags::Export))
}

fn local_binding(checker: &mut Checker, name: P<Node>) -> Option<P<Node>> {
    if name.kind() != Kind::Identifier {
        return None;
    }
    let symbol = registration::use_symbol(checker, name)?;
    let [declaration] = symbol.declarations() else {
        return None;
    };
    is_local_binding(*declaration).then_some(*declaration)
}

fn generated_helper_class(
    checker: &mut Checker,
    nodes: &[P<Node>],
    generated_class: Option<&str>,
) -> Option<P<tsrs_ast::Symbol>> {
    let name = generated_class?;
    if let Some(symbol) = nodes.iter().find_map(|&node| {
        if node.kind() != Kind::ClassDeclaration {
            return None;
        }
        let id = node.name()?;
        (id.text() == name)
            .then_some(node)
            .and_then(|node| {
                node.symbol()
                    .or_else(|| checker.get_symbol_at_location_exported(id))
            })
            .map(|symbol| checker.get_merged_symbol_exported(symbol))
    }) {
        return Some(symbol);
    }
    let location = *nodes.first()?;
    let symbol = checker.resolve_name_exported(name, location, SymbolFlags::Value, false)?;
    Some(checker.get_merged_symbol_exported(symbol))
}

fn is_helper_exec_call(checker: &mut Checker, node: P<Node>, class: P<tsrs_ast::Symbol>) -> bool {
    if node.kind() != Kind::CallExpression {
        return false;
    }
    let Some(declaration) = checker.get_resolved_signature_exported(node).declaration() else {
        return false;
    };
    is_helper_exec_declaration(checker, declaration, class)
}

fn is_helper_exec_declaration(
    checker: &mut Checker,
    declaration: P<Node>,
    class: P<tsrs_ast::Symbol>,
) -> bool {
    if declaration.kind() != Kind::MethodDeclaration {
        return false;
    }
    let Some(owner) = declaration.parent() else {
        return false;
    };
    if owner.kind() != Kind::ClassDeclaration {
        return false;
    }
    let Some(owner) = owner.symbol().or_else(|| {
        owner
            .name()
            .and_then(|id| checker.get_symbol_at_location_exported(id))
    }) else {
        return false;
    };
    if checker.get_merged_symbol_exported(owner) != class {
        return false;
    }
    let signature = checker.get_signature_from_declaration_exported(declaration);
    let returned = checker.get_return_type_of_signature_exported(signature);
    is_null_or_optional_string_array(checker, returned)
}

fn is_null_or_optional_string_array(checker: &mut Checker, ty: P<Type>) -> bool {
    if ty.flags() != TypeFlags::Union {
        return false;
    }
    let mut saw_null = false;
    let mut saw_array = false;
    for member in ty.types() {
        if nullability::is_null(*member) {
            saw_null = true;
        } else if is_optional_string_array(checker, *member) {
            saw_array = true;
        } else {
            return false;
        }
    }
    saw_null && saw_array
}

fn is_optional_string_array(checker: &mut Checker, ty: P<Type>) -> bool {
    if !checker.is_array_type_exported(ty) {
        return false;
    }
    let [element] = crate::type_arguments(checker, ty) else {
        return false;
    };
    is_string_or_undefined(*element)
}

fn is_string_or_undefined(ty: P<Type>) -> bool {
    if ty.flags() != TypeFlags::Union {
        return false;
    }
    let mut string = false;
    let mut undefined = false;
    for member in ty.types() {
        let flags = member.flags();
        if flags.intersects(TypeFlags::String | TypeFlags::StringLiteral) {
            string = true;
        } else if nullability::is_undefined(*member) {
            undefined = true;
        } else {
            return false;
        }
    }
    string && undefined
}

fn is_zero_key(checker: &mut Checker, node: P<Node>) -> bool {
    match plain_literal(crate::check::element_types::type_at(
        checker,
        wrappers::skip_outer_expressions(node, wrappers::TYPED),
    )) {
        Some(LiteralValue::Number(value)) => value.0 == 0.0,
        Some(LiteralValue::String(text)) => text == "0",
        _ => false,
    }
}

// Why the outer expressions alone: the copy is followed from the name under them, so a value that
// goes through `,` or `&&` would be a copy that nothing links to its source.
fn local_copy_use(checker: &mut Checker, node: P<Node>) -> bool {
    let named = |value: P<Node>| {
        tsrs_ast::skip_outer_expressions(value, tsrs_ast::OuterExpressionKinds::All)
    };
    match sink(unwrapped(node)) {
        Sink::Initializes(declaration) => {
            is_local_binding(declaration) && declaration.initializer().map(named) == Some(node)
        }
        Sink::Assigned { binary, target } => {
            let binary_parts = binary.as_binary_expression();
            binary_parts.operator_token().kind() == Kind::EqualsToken
                && named(binary_parts.right()) == node
                && observed(binary)
                && local_binding(checker, named(target)).is_some()
        }
        _ => false,
    }
}

// A use that leaves no other reference to this allocation and does not write or call on it.
fn observed(node: P<Node>) -> bool {
    matches!(object_use(node), ObjectUse::Dropped | ObjectUse::Reads(_))
}

fn use_spans(access: P<Node>, source: &str) -> impl Iterator<Item = SourceSpan> {
    let mut current = Some(access);
    std::iter::from_fn(move || {
        let node = current?;
        let span = span_of(node, source);
        let Some(parent) = node.parent() else {
            current = None;
            return span;
        };
        let continues = match parent.kind() {
            Kind::ParenthesizedExpression => true,
            Kind::PropertyAccessExpression => {
                parent.as_property_access_expression().expression() == node
            }
            Kind::ElementAccessExpression => {
                parent.as_element_access_expression().expression() == node
            }
            Kind::CallExpression => parent.expression() == Some(node),
            _ => false,
        };
        current = continues.then_some(parent);
        span
    })
}

fn span_of(node: P<Node>, source: &str) -> Option<SourceSpan> {
    let start = node.global_pos()?;
    let end = node.global_end()?;
    Some(SourceSpan {
        start: tsrs_scanner::skip_trivia(source, start),
        end,
    })
}
