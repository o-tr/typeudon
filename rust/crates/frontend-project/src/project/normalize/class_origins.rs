use super::*;
use typeudon_frontend_registration::{check::inheritance, shared::OriginalClassDeclaration};

/// The original declaration table and the checked class lineage already available
/// to linking. Keep these together; neither linked spelling nor public prefix by
/// itself denotes a declaration.
pub(super) struct NominalOrigins<'a> {
    pub homes: &'a HashMap<P<Symbol>, (PathBuf, String)>,
    pub nodes: &'a HashMap<P<Symbol>, P<Node>>,
    pub names: &'a HashMap<P<Symbol>, String>,
}
pub(super) struct NominalLineage<'a> {
    pub rooted: &'a HashSet<P<Symbol>>,
    pub projected: &'a HashSet<P<Symbol>>,
    pub ancestors: &'a [(String, Vec<String>)],
}

/// Original class declarations, before the projection or chain flattening changes them.
pub(super) fn original_classes(
    checker: &mut tsrs_checker::Checker,
    entry: &Path,
    graph: &load::Graph,
    origins: NominalOrigins<'_>,
    lineage: NominalLineage<'_>,
) -> Vec<OriginalClassDeclaration> {
    let NominalOrigins {
        homes,
        nodes,
        names,
    } = origins;
    let NominalLineage {
        rooted,
        projected,
        ancestors,
    } = lineage;
    let prefix_of = |symbol: P<Symbol>| -> Option<TypeIdPrefix> {
        let (path, name) = homes.get(&symbol)?;
        let node = nodes.get(&symbol)?;
        if tsrs_ast::get_source_file_of_node(*node).is_none_or(|file| file.is_declaration_file()) {
            return None;
        }
        // This is additional evidence only. An invalid/missing identity must
        // not introduce a new refusal for a runtime class which was never used
        // as a public handle. Existing public-prefix producers still diagnose
        // an invalid identity wherever that prefix is required.
        super::super::identity(path)
            .ok()
            .flatten()
            .map(|identity| TypeIdPrefix {
                kind: TypeIdKind::Class,
                identity,
                name: name.clone(),
                bases: vec![],
            })
    };
    let mut declarations = Vec::new();
    for &symbol in nodes.keys() {
        let (Some(prefix), Some((path, _)), Some(&node), Some(name)) = (
            prefix_of(symbol),
            homes.get(&symbol),
            nodes.get(&symbol),
            names.get(&symbol),
        ) else {
            continue;
        };
        if symbol.declarations() != [node] {
            continue;
        }
        let Some(start) = node.name().and_then(|name| name.global_pos()) else {
            continue;
        };
        let file = &graph.files[path];
        let declaration_start = file.written_offset(tsrs_scanner::skip_trivia(&file.source, start));
        let mut published_as = Vec::new();
        if rooted.contains(&symbol) && path == entry {
            published_as.push(prefix.clone());
            if let Some((_, prefixes)) = ancestors.iter().find(|(linked, _)| linked == name) {
                for base in inheritance::chain(checker, node).into_iter().skip(1) {
                    let Some(base_symbol) = base.name().and_then(|n| checker.symbol_at(n)) else {
                        continue;
                    };
                    if !rooted.contains(&base_symbol) {
                        continue;
                    }
                    if let Some(base_prefix) = prefix_of(base_symbol)
                        && prefixes.contains(&base_prefix.text())
                    {
                        published_as.push(base_prefix);
                    }
                }
            }
        }
        declarations.push(OriginalClassDeclaration {
            linked_name: name.clone(),
            prefix,
            declaration_start,
            published_as,
            projected: projected.contains(&symbol),
        });
    }
    // Two different checked declarations may have the same package/module identity
    // (for example separate installed copies). The public prefix cannot distinguish
    // them; neither declaration nor ancestry through that prefix is evidence here.
    let mut occurrences = HashMap::default();
    for declaration in &declarations {
        *occurrences
            .entry(declaration.prefix.qualified_identity())
            .or_insert(0usize) += 1;
    }
    declarations.retain_mut(|declaration| {
        if occurrences[&declaration.prefix.qualified_identity()] != 1 {
            return false;
        }
        declaration
            .published_as
            .retain(|prefix| occurrences.get(&prefix.qualified_identity()) == Some(&1));
        true
    });
    declarations.sort_by(|a, b| a.linked_name.cmp(&b.linked_name));
    declarations
}

/// A written runtime class can also be named by a handle value. Reuse the
/// original nominal table, never introduce a second declaration.
pub(super) fn retained_handles(
    typed: &HashSet<P<Symbol>>,
    names: &HashMap<P<Symbol>, String>,
    homes: &HashMap<P<Symbol>, (PathBuf, String)>,
    nominal: &[OriginalClassDeclaration],
) -> Result<Vec<(String, TypeIdPrefix)>> {
    let mut handles = Vec::new();
    let mut missing = Vec::new();
    for symbol in typed {
        let receipt = names.get(symbol).and_then(|name| {
            nominal
                .iter()
                .find(|entry| !entry.projected && &entry.linked_name == name)
        });
        if let Some(receipt) = receipt {
            handles.push((receipt.linked_name.clone(), receipt.prefix.clone()));
        } else if let Some(home) = homes.get(symbol) {
            missing.push(home);
        } else {
            typeudon_hir::bail_unsupported!(
                "a behaviour-chain handle has no original class declaration home"
            );
        }
    }
    if let Some((path, written)) = missing.into_iter().min() {
        typeudon_hir::bail_unsupported!(
            "{}: the behaviour class {written} is both a base of another behaviour and named as a type without one authenticated declaration identity",
            path.display()
        );
    }
    handles.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(handles)
}

/// Transfer only surviving authored sites. A position collapsed into a replacement
/// (for example a projected-away body) cannot identify a linked call.
pub(super) fn record_selections(
    checker: &mut tsrs_checker::Checker,
    inventory: &typeudon_frontend_registration::check::InvocationInventory,
    link: &FileLink<'_>,
    files: &Inventories,
    output: &mut LinkedProject,
) {
    let tables = link.class_tables;
    let classes: HashMap<_, _> = tables
        .class_nodes
        .iter()
        .filter_map(|(symbol, node)| {
            let name = tables.names.get(symbol)?;
            let (index, class) = output
                .behaviour_classes
                .iter()
                .enumerate()
                .find(|(_, c)| &c.name == name)?;
            let file = &link.graph.files[&tables.class_homes.get(symbol)?.0];
            let start = tsrs_scanner::skip_trivia(&file.source, node.name()?.global_pos()?);
            (symbol.declarations() == [*node]
                && class.site.declaration_start == file.written_offset(start))
            .then(|| {
                (
                    *node,
                    (
                        index,
                        (name.clone(), class.site.clone(), class.origin.clone()),
                        file,
                    ),
                )
            })
        })
        .collect();
    for (file, _, nodes) in files.iter().filter(|(file, _, _)| file.runtime) {
        let Some(origin) = output
            .origins
            .iter()
            .find(|origin| origin.path == file.path)
        else {
            continue;
        };
        let linked = |offset| {
            let Some(joined) = &output.joined else {
                return Some(offset);
            };
            let written = joined.written_offset(origin.linked_start) + file.written_offset(offset);
            let pos = joined.compiled_offset(written);
            (pos <= origin.linked_end && joined.written_offset(pos) == written).then_some(pos)
        };
        for &call in nodes {
            let Some((held, method, end, overloaded)) = inventory.selection(checker, call) else {
                continue;
            };
            let Some(&(index, _, _)) = classes.get(&held) else {
                continue;
            };
            let Some((_, (owner, _, _), home)) =
                method.parent().and_then(|node| classes.get(&node))
            else {
                continue;
            };
            let Some(key) = method.name().filter(|n| n.kind() == Kind::Identifier) else {
                continue;
            };
            let (Some(start), Some(end), Some(close)) = (
                key.global_pos(),
                linked(end),
                call.global_end().and_then(linked),
            ) else {
                continue;
            };
            let lineage = inheritance::chain(checker, held)
                .into_iter()
                .take_while(|node| tables.class_nodes.values().any(|c| c == node))
                .map(|node| classes.get(&node).map(|(_, site, _)| site.clone()))
                .collect::<Option<Vec<_>>>();
            let Some(mut lineage) = lineage else { continue };
            lineage.reverse();
            output.behaviour_classes[index].selections.insert(
                (end, close),
                typeudon_frontend_registration::shared::BehaviourSelection {
                    lineage,
                    owner: owner.clone(),
                    checked_start: tsrs_scanner::skip_trivia(&home.source, start),
                    key_start: home.written_offset(tsrs_scanner::skip_trivia(&home.source, start)),
                    name: key.text().to_owned(),
                    overloaded,
                },
            );
        }
    }
}

/// Keep checkout paths out of the linked text. Its offsets also identify
/// local layouts. Both paths have already been canonicalized by the loader.
fn module_specifier(entry: &Path, target: &Path) -> Result<String> {
    let directory = entry.parent().context("entry has no directory")?;
    for (levels, ancestor) in directory.ancestors().enumerate() {
        if let Ok(rest) = target.strip_prefix(ancestor) {
            let prefix = if levels == 0 {
                "./".to_owned()
            } else {
                "../".repeat(levels)
            };
            return Ok(format!("{prefix}{}", vfs_path(rest)));
        }
    }
    // Separate Windows volumes have no common ancestor.
    Ok(vfs_path(target))
}

/// The import names the export that resolved to the checked class. Unexported
/// bases stay reachable through the real heritage of an exported descendant.
pub(super) fn remote_modules(
    (entry, graph): (&Path, &load::Graph),
    program: &tsrs_compiler::Program,
    checker: &mut tsrs_checker::Checker,
    origins: NominalOrigins<'_>,
    (lineage, retained): (&HashSet<P<Symbol>>, &HashSet<P<Symbol>>),
    handle_implements: &HashMap<PathBuf, HashMap<SourceOffset, Vec<String>>>,
    imports: &mut HashMap<(PathBuf, String), String>,
) -> Result<Option<Arc<typeudon_frontend_registration::shared::RemoteModules>>> {
    let NominalOrigins {
        homes: class_homes,
        nodes: class_nodes,
        names,
    } = origins;
    let mut remote_classes = Vec::new();
    let mut type_imports = std::collections::BTreeSet::new();
    let mut ordered: Vec<_> = lineage.iter().copied().collect();
    ordered.sort_by_key(|symbol| (&class_homes[symbol].0, class_nodes[symbol].global_pos()));
    for symbol in ordered {
        let (path, written) = &class_homes[&symbol];
        let node = class_nodes[&symbol];
        let file = &graph.files[path];
        let Some(pos) = node.name().and_then(|n| n.global_pos()) else {
            continue;
        };
        let offset = tsrs_scanner::skip_trivia(&file.source, pos);
        // A remote subclass may reference a runtime behaviour only
        // through an authenticated retained base, never the active entry.
        if let Some(base) = extended_class(checker, node)
            && class_homes
                .get(&base)
                .is_some_and(|(path, _)| graph.runtime.contains(path))
            && !retained.contains(&base)
        {
            return Err(typeudon_hir::Unsupported::reject(
                erased_classes::UNSUPPORTED_BASE.to_owned(),
            ))
            .with_context(|| path.display().to_string());
        }
        validate_remote_types(checker, node, written)
            .with_context(|| path.display().to_string())?;
        let interfaces = handle_implements
            .get(path)
            .and_then(|map| map.get(&SourceOffset(offset)))
            .cloned()
            .unwrap_or_default();
        let linked = &names[&symbol];
        let module = vfs_path(path);
        let exported = program
            .get_source_file(&module)
            .and_then(|f| f.as_node().symbol())
            .and_then(|m| {
                checker
                    .get_exports_of_module_exported(m)
                    .into_iter()
                    .find(|&e| canonical(checker, e) == symbol)
            });
        if let Some(export) = exported {
            let relative = module_specifier(entry, path)?;
            let specifier = serde_json::to_string(&relative)?;
            type_imports.insert(relative);
            imports.insert(
                (path.clone(), written.clone()),
                format!(
                    "import type {{ {} as {linked} }} from {specifier};",
                    export.name()
                ),
            );
        }
        remote_classes.push((module, offset, linked.clone(), interfaces));
    }
    remote_classes.sort();

    if remote_classes.is_empty() {
        return Ok(None);
    }
    let mut storage = Vec::new();
    for (symbol, name) in names {
        if lineage.contains(symbol)
            || class_homes
                .get(symbol)
                .is_some_and(|(path, _)| path == entry)
        {
            continue;
        }
        let [declaration] = symbol.declarations() else {
            continue;
        };
        if !tsrs_ast::is_class_or_interface_like(*declaration) {
            continue;
        }
        let Some(file) = tsrs_ast::get_source_file_of_node(*declaration) else {
            continue;
        };
        let Some(start) = declaration.name().and_then(|key| key.global_pos()) else {
            continue;
        };
        storage.push((
            file.file_name().to_owned(),
            tsrs_scanner::skip_trivia(file.text(), start),
            name.clone(),
        ));
    }
    storage.sort();
    Ok(Some(Arc::new(
        typeudon_frontend_registration::shared::RemoteModules {
            type_imports,
            entry: vfs_path(entry),
            storage,
            files: graph
                .files
                .values()
                .filter(|file| file.path != entry)
                .map(|f| (vfs_path(&f.path), f.source.clone()))
                .collect(),
            classes: remote_classes,
            paths: module_paths(graph),
            base: vfs_path(&graph.base),
        },
    )))
}

/// An inferred polymorphic receiver has no independent storage contract. A
/// field inferred as never likewise has no value that the Inspector can store.
fn validate_remote_types(
    checker: &mut tsrs_checker::Checker,
    class: P<Node>,
    written: &str,
) -> Result<()> {
    use tsrs_ast::ModifierFlags;
    use tsrs_checker::TypeFlags;
    for &member in class.as_class_declaration().members().nodes() {
        if member.type_node().is_some()
            || member.modifier_flags().intersects(
                ModifierFlags::Private | ModifierFlags::Protected | ModifierFlags::Static,
            )
        {
            continue;
        }
        let Some(key) = member.name().filter(|key| key.kind() == Kind::Identifier) else {
            continue;
        };
        if member.kind() == Kind::MethodDeclaration {
            let signature = checker.get_signature_from_declaration_exported(member);
            let result = checker.get_return_type_of_signature_exported(signature);
            typeudon_hir::ensure_supported!(
                !result.flags().intersects(TypeFlags::TypeParameter)
                    || !result.as_type_parameter().is_this_type(),
                "type-only class methods require explicit return types and ordinary keys"
            );
        } else if member.kind() == Kind::PropertyDeclaration
            && let Some(symbol) = checker.get_symbol_at_location_exported(key)
            && checker
                .get_type_of_symbol_exported(symbol)
                .flags()
                .intersects(TypeFlags::Never)
        {
            typeudon_hir::bail_unsupported!(
                "type-only class `{}`: property `{}` {}",
                written,
                key.text(),
                erased_classes::UNWRITTEN
            );
        }
    }
    Ok(())
}
