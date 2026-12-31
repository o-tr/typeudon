//! Class hierarchy admission: the base each top-level class extends, read from the checker's
//! symbols, and whether the class table can carry that hierarchy.
//!
//! Why symbols and not the spelling of the heritage clause: the checker resolves the name in the
//! clause (through an alias or an import) to the class it stands for, where the text only has the
//! name as written. The facts are read from the source as written, with each `extends` kept.
use super::constructions::Constructions;
use super::this_binding::{self, This};
use super::value_flow::{Sink, sink};
use super::*;
use crate::files::GlobalPosition as _;
use crate::syntax_effects::is_constant_node;
use crate::wrappers;
use std::collections::HashSet;

type BaseTypeReference = (P<Node>, Option<P<Node>>, bool);

/// The hierarchies the class table admits.
#[derive(Default)]
pub(super) struct Hierarchy {
    /// The (subclass, base) pairs.
    pub pairs: Vec<(P<Node>, P<Node>)>,
    /// The bases some annotation names as a type: a value of such a type holds an instance of a
    /// class below it, and calls its methods through a view of the base.
    pub viewed: Vec<P<Node>>,
    /// Declaring class and field name position for constants that must follow ancestor accesses.
    pub ordered_initializers: Vec<(P<Node>, u32)>,
}

/// The hierarchies the registration of the whole text admitted, by the offsets of their classes.
#[derive(Clone, Debug, Default)]
pub struct AdmittedHierarchy {
    pairs: Vec<(u32, u32)>,
    viewed: Vec<u32>,
    ordered_initializers: Vec<(u32, u32)>,
}

impl AdmittedHierarchy {
    pub(super) fn of(hierarchy: &Hierarchy) -> Self {
        let offset = |class: &P<Node>| class.global_pos();
        Self {
            pairs: hierarchy
                .pairs
                .iter()
                .filter_map(|(class, base)| Some((offset(class)?, offset(base)?)))
                .collect(),
            viewed: hierarchy.viewed.iter().filter_map(offset).collect(),
            ordered_initializers: hierarchy
                .ordered_initializers
                .iter()
                .filter_map(|(class, field)| Some((offset(class)?, *field)))
                .collect(),
        }
    }

    /// A (subclass, base) pair of names that these hierarchies hold and `admitted` does not.
    fn dropped_by(&self, admitted: &Hierarchy, nodes: &[P<Node>]) -> Option<(P<Node>, P<Node>)> {
        let kept = Self::of(admitted);
        let classes = top_level_classes(nodes);
        let declared = |offset: u32| {
            classes
                .iter()
                .copied()
                .find(|class| class.global_pos() == Some(offset))
        };
        self.pairs
            .iter()
            .filter(|pair| !kept.pairs.contains(pair))
            .find_map(|&(class, base)| declared(class).zip(declared(base)))
    }

    /// The same hierarchies over the nodes of an instance, or none when the body of the instance
    /// may decide otherwise. Only that body is lowered with the argument for its type parameter,
    /// so a use of a base that the whole text did not judge can only be there.
    // Why not judge the rest again: with the parameter bound to a base, the checker of the
    // instance gives a call elsewhere with another argument (`f<string>()`) the base as well.
    // Why not for a body inside a class of a hierarchy, or one that holds an `instanceof`: those
    // decide by more than the uses of a base, so the whole admission runs again.
    pub(super) fn for_instance(
        &self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        host: &super::host_registry::HostRegistry,
    ) -> Option<Hierarchy> {
        if self.pairs.is_empty() {
            return Some(Hierarchy::default());
        }
        let classes: HashMap<u32, P<Node>> = top_level_classes(nodes)
            .into_iter()
            .filter_map(|class| Some((class.global_pos()?, class)))
            .collect();
        let pairs = self
            .pairs
            .iter()
            // A class that an instance's text leaves out is one its body cannot reach.
            .filter(|(class, base)| classes.contains_key(class) && classes.contains_key(base))
            .map(|(class, base)| Some((*classes.get(class)?, *classes.get(base)?)))
            .collect::<Option<Vec<_>>>()?;
        let viewed = self
            .viewed
            .iter()
            .filter(|base| classes.contains_key(base))
            .map(|base| classes.get(base).copied())
            .collect::<Option<Vec<_>>>()?;
        let body: Vec<P<Node>> = nodes
            .iter()
            .copied()
            .filter(|node| {
                let span = node.global_pos().zip(node.global_end());
                span.is_some_and(|(start, end)| crate::site::overlaps_instance_body(start, end))
            })
            .collect();
        let ordered_initializers = self
            .ordered_initializers
            .iter()
            .filter_map(|(class, field)| Some((*classes.get(class)?, *field)))
            .collect();
        let extending = extending_pairs(checker, &classes.into_values().collect::<Vec<_>>());
        let decides_more = body.iter().any(|node| {
            node.kind() == Kind::InstanceOfKeyword
                || extending
                    .iter()
                    .any(|(class, base)| class == node || base == node)
        });
        if decides_more {
            return None;
        }
        let mut bases: Vec<P<Node>> = Vec::new();
        for (_, base) in &pairs {
            if !bases.contains(base) {
                bases.push(*base);
            }
        }
        let calls_only = calls_only_bases(checker, nodes, &body, &bases, host, &extending, true);
        (calls_only.len() == bases.len()).then_some(Hierarchy {
            pairs,
            viewed,
            ordered_initializers,
        })
    }
}

/// The hierarchies of one registration: the class table admission of the whole text, or, for an
/// instance, what that admission holds as far as the body of the instance leaves it.
pub(super) fn admit(
    checker: &mut Checker,
    checked: &CheckedSource,
    instance: bool,
    input: &source::SourceInventory,
    host: &super::host_registry::HostRegistry,
) -> anyhow::Result<Hierarchy> {
    let nodes = &input.source_nodes;
    let primary = checked
        .object_facts
        .record_seed
        .as_ref()
        .filter(|_| instance)
        .map(|seed| &seed.hierarchy);
    if let Some(admitted) = primary.and_then(|primary| primary.for_instance(checker, nodes, host)) {
        return Ok(admitted);
    }
    let hierarchy = class_table_admission(checker, nodes, host, &input.installed_private_fields)?;
    // Why not lower the instance without a pair the whole text holds: the rest of the program
    // builds and reads these classes by the layout that pair gave them.
    if let Some((class, base)) = primary.and_then(|primary| primary.dropped_by(&hierarchy, nodes)) {
        return Err(unsupported_hierarchy(class, base));
    }
    Ok(hierarchy)
}

fn top_level_classes(nodes: &[P<Node>]) -> Vec<P<Node>> {
    nodes
        .iter()
        .copied()
        .filter(|node| {
            node.kind() == Kind::ClassDeclaration
                && node
                    .parent()
                    .is_some_and(|parent| parent.kind() == Kind::SourceFile)
        })
        .collect()
}

/// The (subclass, base) pairs of `classes`.
fn extending_pairs(checker: &mut Checker, classes: &[P<Node>]) -> Vec<(P<Node>, P<Node>)> {
    classes
        .iter()
        .filter_map(|class| Some((*class, inheritance::base_class(checker, *class)?)))
        .filter(|(_, base)| classes.contains(base))
        .collect()
}

/// The source's nodes in position order, so that a question about one declaration reads the
/// nodes of that declaration alone. Why not a scan of the list: admission asks about each class.
struct ByPosition(Vec<P<Node>>);

impl ByPosition {
    fn new(nodes: &[P<Node>]) -> Self {
        let mut sorted = nodes.to_vec();
        sorted.sort_by_key(|node| node.global_pos());
        Self(sorted)
    }

    /// The nodes that start at or after `start` and end at or before `end`.
    fn between(&self, start: Option<u32>, end: Option<u32>) -> impl Iterator<Item = &P<Node>> + '_ {
        let first = self.0.partition_point(|node| node.global_pos() < start);
        self.0[first..]
            .iter()
            .take_while(move |node| node.global_pos() <= end)
            .filter(move |node| node.global_end() <= end)
    }

    fn within(&self, outer: P<Node>) -> impl Iterator<Item = &P<Node>> + '_ {
        self.between(outer.global_pos(), outer.global_end())
    }
}

/// The (subclass, base) pairs and viewed bases of the hierarchies the class table admits. A
/// hierarchy is admitted when the layout and the constructors can keep the order ECMAScript
/// runs each class of it in, and its bases are named nowhere but in the `extends` clauses of its subclasses and in
/// type annotations of values that only call the base's methods. Any other hierarchy is refused
/// by the caller with a diagnostic instead of being lowered.
///
/// Why the checker's symbols and not the spelling of the references: a name can be shadowed or
/// imported under another, and the symbol is what a reference stands for.
pub(super) fn class_table_admission(
    checker: &mut Checker,
    nodes: &[P<Node>],
    host: &super::host_registry::HostRegistry,
    installed: &super::HashSet<P<Node>>,
) -> anyhow::Result<Hierarchy> {
    let classes = top_level_classes(nodes);
    let extending = extending_pairs(checker, &classes);
    if extending.is_empty() {
        return Ok(Hierarchy::default());
    }
    let index = ByPosition::new(nodes);
    // The classes the layout and the constructor statements can give the order ECMAScript runs.
    // Why no decorated class: it is a behaviour, whose chain the behaviour table carries.
    // Why no computed instance name: the layout holds one slot per name, which the checks below
    // compare by the name written.
    let laid_out: Vec<P<Node>> = classes
        .iter()
        .copied()
        .filter(|class| {
            // Nor an ambient one: nothing is written out for it, so it stays a foreign base.
            !class
                .modifier_flags()
                .intersects(ModifierFlags::Decorator | ModifierFlags::Ambient)
                && !has_computed_instance_member(*class)
                && !runs_a_default_before_the_fields(*class, &extending)
                && this_stays_in_its_member(checker, *class, &index)
                && !initializers_name_constructor_locals(*class, &index)
        })
        .collect();
    let mut receivers = PrivateReceivers {
        installed,
        methods: Default::default(),
        nodes,
        laid_out: &laid_out,
        held: value_flow::HeldObjects::default(),
    };
    // Why each base's answer is kept: every class that extends it asks again.
    let mut fitting_bases: HashMap<P<Node>, bool> = HashMap::default();
    let mut stores = Vec::new();
    let mut unstarted = Vec::new();
    let mut kept: Vec<(P<Node>, P<Node>)> = extending
        .iter()
        .copied()
        .filter(|(class, base)| {
            let ancestors = inheritance::above_in(&extending, *base);
            if !ancestors
                .iter()
                .chain([class])
                .all(|class| laid_out.contains(class))
            {
                return false;
            }
            let base_fits = *fitting_bases.entry(*base).or_insert_with(|| {
                private_names_fit(checker, *base, &[], &index, &mut receivers)
                    && constructors_fit(
                        checker,
                        *base,
                        &ancestors[1..],
                        &inheritance::below_in(&extending, *base),
                        &index,
                        &mut unstarted,
                    )
            });
            base_fits
                && private_names_fit(checker, *class, &ancestors, &index, &mut receivers)
                && redeclared_fields_fit(
                    checker,
                    *class,
                    &ancestors,
                    &extending,
                    &index,
                    &mut stores,
                )
                && constructors_fit(
                    checker,
                    *class,
                    &ancestors,
                    &inheritance::below_in(&extending, *class),
                    &index,
                    &mut unstarted,
                )
        })
        .collect();
    // A test `value instanceof Class` names the class as a value, which the class table admits
    // only when the value is typed as a base of the hierarchy: the view of the base answers the
    // test by the class that was built.
    let candidates: Vec<P<Node>> = kept.iter().map(|(_, base)| *base).collect();
    let gate = Gate::new(checker, nodes, &candidates, host, &extending);
    let (tested, served_bases) = classes_named_by_instanceof(checker, nodes, &gate);
    kept.retain(|(class, base)| !tested.contains(class) && !tested.contains(base));
    // Every reference to a candidate base, by the class it names: the `extends` clause of the
    // class that holds it, or none for any other use.
    // Why once each: every subclass pairs with its base, and a view is derived per base listed.
    // Why the last listing: a member several views inherit belongs to the view derived last.
    let mut listed: HashSet<P<Node>> = HashSet::new();
    let mut bases: Vec<P<Node>> = kept
        .iter()
        .rev()
        .map(|(_, base)| *base)
        .filter(|base| listed.insert(*base))
        .collect();
    bases.reverse();
    let calls_only = calls_only_bases(checker, nodes, nodes, &bases, host, &extending, false);
    let references = base_references(checker, nodes, &bases, &calls_only, &gate);
    loop {
        let before = kept.len();
        // A class that extends an admitted base and is extended in turn is admitted only if every
        // class that extends it is admitted too: the class table carries a whole chain, so one
        // left in place would be stranded under a refused base.
        let stranded: Vec<P<Node>> = kept
            .iter()
            .map(|(class, _)| *class)
            .filter(|class| {
                extending
                    .iter()
                    .any(|(sub, base)| base == class && !kept.contains(&(*sub, *base)))
            })
            .collect();
        kept.retain(|(class, _)| !stranded.contains(class));
        // The root of a hierarchy is a class that extends nothing, and every class between it and
        // the leaf is admitted too: a base whose own base is refused would no longer be the plain
        // class that was judged here.
        let rootless: Vec<P<Node>> = kept
            .iter()
            .map(|(_, base)| *base)
            .filter(|base| {
                extending
                    .iter()
                    .any(|(sub, above)| sub == base && !kept.contains(&(*sub, *above)))
            })
            .collect();
        kept.retain(|(_, base)| !rootless.contains(base));
        let impure: Vec<P<Node>> = bases
            .iter()
            .copied()
            .filter(|base| {
                references
                    .iter()
                    .any(|(declaration, heritage, annotation)| {
                        declaration == base
                            && !annotation
                            && !heritage.is_some_and(|class| kept.contains(&(class, *base)))
                    })
            })
            .collect();
        kept.retain(|(_, base)| !impure.contains(base));
        if kept.len() == before {
            let viewed: Vec<P<Node>> = bases
                .iter()
                .copied()
                .filter(|base| {
                    kept.iter().any(|(_, kept_base)| kept_base == base)
                        && references
                            .iter()
                            .any(|(declaration, _, annotation)| declaration == base && *annotation)
                })
                .collect();
            // Why a base a test is served for must be viewed: a value of its type that no
            // annotation names is a plain object, which only a view answers a test for.
            let unviewed: Vec<P<Node>> = served_bases
                .iter()
                .copied()
                .filter(|base| !viewed.contains(base))
                .collect();
            if kept.iter().any(|(_, base)| unviewed.contains(base)) {
                kept.retain(|(_, base)| !unviewed.contains(base));
                continue;
            }
            // Why a viewed base needs an instance: a call through the view of a class that
            // nothing at or below it builds has no shape to dispatch to, so the class table
            // refuses it here instead of leaving a view no value implements.
            let unserved: Vec<P<Node>> = viewed
                .iter()
                .copied()
                .filter(|base| !gate.builds(*base))
                .collect();
            if !unserved.is_empty() {
                kept.retain(|(_, base)| !unserved.contains(base));
                continue;
            }
            let declined: Vec<(P<Node>, P<Node>)> = extending
                .iter()
                .copied()
                .filter(|pair| !kept.contains(pair) && admission_refuses(*pair, &extending))
                .collect();
            let described = |(class, base): (P<Node>, P<Node>)| {
                !has_computed_instance_member(class)
                    && !has_computed_instance_member(base)
                    && !inheritance::above_in(&extending, base)
                        .into_iter()
                        .any(has_computed_instance_member)
            };
            if let Some((class, _)) = declined.iter().copied().find(|pair| {
                described(*pair)
                    && parameter_property_names_base_field(
                        pair.0,
                        &inheritance::above_in(&extending, pair.1),
                    )
            }) {
                return Err(crate::files::at_node(
                    typeudon_hir::Unsupported::reject(
                        "a parameter property of a subclass constructor that declares a field of its base again is unsupported",
                    ),
                    class,
                ));
            }
            if let Some((class, _)) = declined.iter().copied().find(|pair| {
                described(*pair)
                    && !redeclared_fields_fit(
                        checker,
                        pair.0,
                        &inheritance::above_in(&extending, pair.1),
                        &extending,
                        &index,
                        &mut Vec::new(),
                    )
            }) {
                return Err(crate::files::at_node(
                    typeudon_hir::Unsupported::reject(
                        "a subclass declares a field of its base again only where the class table keeps the hierarchy: compatible type and mutability, with initialization order preserved",
                    ),
                    class,
                ));
            }
            if let Some((class, base)) = declined.first().copied() {
                return Err(unsupported_hierarchy(class, base));
            }
            // Why refused: such a value is held as the view of the base, and a result declared
            // `this` has the layout of the class.
            for node in nodes.iter().copied() {
                if returns_a_held_this(checker, node, &viewed) {
                    return Err(crate::files::at_node(
                        typeudon_hir::Unsupported::reject(
                            "a method declared `this` in a class that is extended returns a value other than `this` or a call of `this`, such as a local that holds `this`: write `return this`",
                        ),
                        node,
                    ));
                }
            }
            if let Some((_, field)) = unstarted
                .into_iter()
                .find(|(owner, _)| kept.iter().any(|(sub, base)| sub == owner || base == owner))
            {
                return Err(crate::files::at_node(
                    typeudon_hir::Unsupported::reject(
                        "construction can observe an inherited field before its first concrete definition",
                    ),
                    field,
                ));
            }
            return Ok(Hierarchy {
                ordered_initializers: stores
                    .into_iter()
                    .filter(|(class, _)| kept.iter().any(|(sub, _)| sub == class))
                    .collect(),
                pairs: kept,
                viewed,
            });
        }
    }
}

fn unsupported_hierarchy(class: P<Node>, base: P<Node>) -> anyhow::Error {
    let name = |declaration: P<Node>| {
        declaration
            .name()
            .map_or_else(|| "<anonymous>".to_owned(), |name| name.text().to_string())
    };
    crate::files::at_node(
        typeudon_hir::Unsupported::reject(format!(
            "a class hierarchy is unsupported: `{}` extends `{}` in a shape the class table does not carry",
            name(class),
            name(base)
        )),
        class,
    )
}

/// Whether a parameter property of `class`'s constructor names a field or parameter property of
/// an ancestor.
fn parameter_property_names_base_field(class: P<Node>, ancestors: &[P<Node>]) -> bool {
    let Some(constructor) = constructor_of(class) else {
        return false;
    };
    records::parameter_fields(constructor).any(|parameter| {
        parameter.name().is_some_and(|name| {
            ancestors.iter().any(|ancestor| {
                let (fields, _) = member_names(*ancestor);
                fields.iter().any(|field| field == name.text())
            })
        })
    })
}

/// Whether an unadmitted `(class, base)` pair is refused here. Why not every one: a chain that
/// reaches an `extends` that names no single class of the program is left to the checks that read
/// it (the behaviour table carries a behaviour chain), and an ambient class is the host's.
fn admission_refuses((_, base): (P<Node>, P<Node>), extending: &[(P<Node>, P<Node>)]) -> bool {
    let extends = |class: P<Node>| inheritance::extends_clause(class).is_some();
    let mut anchor = Some(base);
    let mut steps = 0;
    while let Some(class) = anchor {
        if class.modifier_flags().contains(ModifierFlags::Ambient) {
            return false;
        }
        anchor = if extends(class) {
            match extending.iter().find(|(sub, _)| *sub == class) {
                Some((_, base)) => Some(*base),
                None => return false,
            }
        } else {
            None
        };
        steps += 1;
        if steps > extending.len() {
            return false;
        }
    }
    true
}

/// The reference of each use: the `extends` clause of the class that holds it, or `Annotation`
/// for a type annotation of a base whose values only call methods, or none for any other use.
fn base_references(
    checker: &mut Checker,
    nodes: &[P<Node>],
    bases: &[P<Node>],
    calls_only: &[P<Node>],
    gate: &Gate<'_>,
) -> Vec<BaseTypeReference> {
    let mut references: Vec<BaseTypeReference> = Vec::new();
    if !bases.is_empty() {
        let (mut aliases, named_aliases) =
            record_alias_type_references(checker, nodes, bases, calls_only, gate, &mut references);
        for node in nodes
            .iter()
            .copied()
            .filter(|node| node.kind() == Kind::Identifier)
        {
            let Some(original) = checker.get_symbol_at_location_exported(node) else {
                continue;
            };
            let symbol = super::element_types::canonical_symbol(checker, original);
            if symbol.flags().intersects(SymbolFlags::TypeAlias) {
                // A definition or import/export name binds the type; a checked reference
                // site names it. Any other occurrence has not proved that it keeps the view.
                if named_aliases.contains(&node)
                    || original
                        .declarations()
                        .iter()
                        .any(|declaration| declaration.name() == Some(node))
                    || node
                        .parent()
                        .is_some_and(tsrs_ast::is_import_or_export_specifier)
                {
                    continue;
                }
                for base in declared_alias_bases(checker, gate, &mut aliases, symbol) {
                    if bases.contains(&base) {
                        references.push((base, None, false));
                    }
                }
                continue;
            }
            let Some(declaration) = &inheritance::declared_class(symbol) else {
                continue;
            };
            if !bases.contains(declaration) {
                continue;
            }
            let parent = node.parent();
            let heritage = gate
                .extending
                .iter()
                .map(|(class, _)| *class)
                .find(|&class| inheritance::extends_expression(class) == Some(node));
            if parent == Some(*declaration) || reaches_a_static_member(checker, node) {
                continue;
            }
            // Why `typeof Class` is no impure use: it names the type of the class value and
            // makes no value of it, so nothing is read from the class's layout.
            if parent.is_some_and(|parent| parent.kind() == Kind::TypeQuery) {
                continue;
            }
            // Why `new` is no impure use: the base's own shape is an implementer of its view
            // (`Class::built`), and a value it builds is an instance like any below it.
            if parent.is_some_and(|parent| {
                parent.kind() == Kind::NewExpression && parent.expression() == Some(node)
            }) {
                continue;
            }
            // Why a served test is no impure use either: the view of the base answers it by the
            // class that was built (a test the gate did not serve took its class out of `kept`).
            // Why a base tested this way is a viewed one when its values only call methods: the
            // value the test narrows to the class is a value of that class's view.
            if parent.is_some_and(|parent| {
                parent.kind() == Kind::BinaryExpression
                    && parent.as_binary_expression().operator_token().kind()
                        == Kind::InstanceOfKeyword
                    && parent.as_binary_expression().right() == node
            }) {
                let test =
                    parent.filter(|test| class_instanceof::leaf_answer(checker, *test).is_none());
                // Why an interface operand needs no annotation of the base: its view lists the
                // classes that implement it, whatever type the value was made as.
                if let Some(test) = test {
                    let operand = test.as_binary_expression().left();
                    let operand = declared_types::declared_value(checker, operand);
                    references.push((
                        *declaration,
                        None,
                        calls_only.contains(declaration)
                            || operand
                                .is_some_and(|operand| gate.is_program_interface(checker, operand)),
                    ));
                }
                continue;
            }
            if let Some(reference) = parent.filter(|parent| parent.kind() == Kind::TypeReference) {
                record_type_reference(
                    checker,
                    gate,
                    calls_only,
                    reference,
                    *declaration,
                    &mut references,
                );
            } else {
                references.push((*declaration, heritage, false));
            }
        }
        // A value of the polymorphic `this` of a base that is stored or passed on is a value of
        // the base that no annotation writes: a class below is what it is at run time.
        for node in nodes.iter().copied() {
            if let Some(declaration) = held_this(checker, node, gate.stringify, &gate.extending)
                && bases.contains(&declaration)
                && gate.builds(declaration)
            {
                references.push((declaration, None, calls_only.contains(&declaration)));
            }
        }
    }
    references
}

/// The class whose polymorphic `this` the value of `node` is, where the value goes somewhere the
/// copy of the member for a class below cannot follow it: out of the layout of the class and the
/// locals of the member.
fn held_this(
    checker: &mut Checker,
    node: P<Node>,
    stringify: &[P<Node>],
    extending: &[(P<Node>, P<Node>)],
) -> Option<P<Node>> {
    let ty = super::types::this_in_layout(checker, node, true)?;
    let captured = super::types::this_local(checker, node).is_some_and(|(_, declaration)| {
        super::value_flow::enclosing_function(node)
            != super::value_flow::enclosing_function(declaration)
    });
    let class = checker.get_constraint_of_type_parameter_exported(ty)?;
    let declaration = inheritance::declared_class(class.symbol()?)?;
    // Why not the argument of `JSON.stringify`: the text of each class is written in the member,
    // and only a `toJSON` hands the instance to code of the program.
    let printed = matches!(sink(node), Sink::Argument(call)
        if call.kind() == Kind::CallExpression
            && super::method_fields::serializes(checker, stringify, call, node))
        && !std::iter::once(declaration)
            .chain(inheritance::below_in(extending, declaration))
            .any(|class| {
                class.symbol().is_some_and(|symbol| {
                    let instance = checker.get_declared_type_of_symbol_exported(symbol);
                    super::called_body::to_json_of(checker, instance).is_some()
                })
            });
    (captured || !printed && super::types::leaves_layout(checker, node, true))
        .then_some(declaration)
}

/// Whether `node` is what a method declared `this` of one of `bases` returns, while it is not held
/// in the layout of the class.
fn returns_a_held_this(checker: &mut Checker, node: P<Node>, bases: &[P<Node>]) -> bool {
    let Sink::Returned(Some(function)) = sink(node) else {
        return false;
    };
    let member = super::method_fields::declaring_member(function);
    member.parent().is_some_and(|class| bases.contains(&class))
        && super::method_fields::result_type(member)
            .is_some_and(|result| result.kind() == Kind::ThisType)
        && super::types::this_in_layout(checker, node, false).is_none()
}

/// The classes a test `value instanceof Class` names as a value, which keeps the hierarchy out of
/// the class table, except where the gate serves the test by the view of the base the value is
/// typed as.
fn classes_named_by_instanceof(
    checker: &mut Checker,
    nodes: &[P<Node>],
    gate: &Gate<'_>,
) -> (Vec<P<Node>>, Vec<P<Node>>) {
    let mut tested = Vec::new();
    let mut served_bases = Vec::new();
    for node in nodes
        .iter()
        .copied()
        .filter(|node| node.kind() == Kind::BinaryExpression)
    {
        let binary = node.as_binary_expression();
        if binary.operator_token().kind() != Kind::InstanceOfKeyword {
            continue;
        }
        let operand = binary.right();
        let Some(mut symbol) = checker.get_symbol_at_location_exported(operand) else {
            continue;
        };
        if symbol.flags().contains(SymbolFlags::Alias) {
            symbol = checker.get_aliased_symbol(symbol);
        }
        let left = declared_types::declared_value(checker, binary.left());
        // Why a value of a class nothing extends needs no view: it holds an instance of exactly
        // that class, so the test is answered from the `extends` chains.
        if class_instanceof::leaf_answer(checker, node).is_some() {
            continue;
        }
        if let Some(left) = left
            && (gate.is_one_base(checker, left)
                || gate.is_base_in_union(checker, left)
                || gate.is_program_interface(checker, left))
            && matches!(symbol.declarations(), [class] if gate.names_a_served_class(*class))
        {
            served_bases.extend(gate.held(checker, left, 0));
            continue;
        }
        if let Some(declaration) = inheritance::declared_class(symbol) {
            tested.push(declaration);
        }
    }
    (tested, served_bases)
}

type AliasBases = HashMap<P<tsrs_ast::Symbol>, Vec<P<Node>>>;

/// The base held by a non-generic alias cannot disappear through a use that was not accounted for.
/// A generic alias that names the base in its own body is still declined by its declaration.
fn declared_alias_bases(
    checker: &mut Checker,
    gate: &Gate<'_>,
    aliases: &mut AliasBases,
    symbol: P<tsrs_ast::Symbol>,
) -> Vec<P<Node>> {
    aliases
        .entry(symbol)
        .or_insert_with(|| {
            if symbol.declarations().iter().any(|declaration| {
                declaration.kind() == Kind::TypeAliasDeclaration
                    && declaration.type_parameters().is_empty()
            }) {
                let ty = checker.get_declared_type_of_symbol_exported(symbol);
                gate.held(checker, ty, 0)
            } else {
                Vec::new()
            }
        })
        .clone()
}

/// Names can refer to aliases of a base in annotations, heritage and import types. Record the
/// same checked view use for all named type sites and retain their names for the remaining
/// identifier inventory. A missing answer never makes a known base use disappear.
fn record_alias_type_references(
    checker: &mut Checker,
    nodes: &[P<Node>],
    bases: &[P<Node>],
    calls_only: &[P<Node>],
    gate: &Gate<'_>,
    references: &mut Vec<BaseTypeReference>,
) -> (AliasBases, HashSet<P<Node>>) {
    let mut aliases = AliasBases::default();
    let mut named = HashSet::new();
    for &reference in nodes {
        let Some(name) = super::expanding_types::reference_name(reference) else {
            continue;
        };
        let Some(symbol) = super::expanding_types::referenced(checker, reference) else {
            let ty = checker.get_type_at_location(reference);
            for base in gate.held(checker, ty, 0) {
                if bases.contains(&base) {
                    references.push((base, None, false));
                }
            }
            continue;
        };
        if !symbol.flags().intersects(SymbolFlags::TypeAlias) {
            continue;
        }
        let ty = checker.get_type_at_location(reference);
        let held = gate.held(checker, ty, 0);
        let declared = declared_alias_bases(checker, gate, &mut aliases, symbol);
        let named_bases: HashSet<_> = declared.iter().chain(&held).copied().collect();
        if !named_bases.is_empty() {
            named.insert(name);
        }
        for base in named_bases {
            if bases.contains(&base) {
                // In particular, a heritage use whose checker could not resolve the alias
                // to the declared base must not be admitted on the declaration alone.
                if held.contains(&base) {
                    record_type_reference(checker, gate, calls_only, reference, base, references);
                } else {
                    references.push((base, None, false));
                }
            }
        }
    }
    (aliases, named)
}

/// The class-name use, as opposed to the uses of values that `calls_only_bases` judges.
enum TypeReferenceUse {
    Annotation,
    TypeOnly,
    Unsupported,
}

fn record_type_reference(
    checker: &mut Checker,
    gate: &Gate<'_>,
    calls_only: &[P<Node>],
    reference: P<Node>,
    base: P<Node>,
    references: &mut Vec<BaseTypeReference>,
) {
    match type_reference_use(checker, gate, reference, base) {
        TypeReferenceUse::Annotation => {
            references.push((base, None, calls_only.contains(&base)));
        }
        TypeReferenceUse::TypeOnly => {}
        TypeReferenceUse::Unsupported => references.push((base, None, false)),
    }
}

/// The type carrying the base is the checked type, regardless of the written wrappers.
/// Every surrounding type must still carry the base; an indexed or mapped type may lose it.
/// The owner must be a declaration whose values are judged by the view gate, or an erased
/// definition of a type that is checked at its uses.
fn type_reference_use(
    checker: &mut Checker,
    gate: &Gate<'_>,
    reference: P<Node>,
    base: P<Node>,
) -> TypeReferenceUse {
    use TypeReferenceUse::*;
    // An interface extending a base takes the members of its view without reading a value.
    if reference
        .parent()
        .filter(|clause| clause.kind() == Kind::HeritageClause)
        .and_then(|clause| clause.parent())
        .is_some_and(|owner| {
            owner.kind() == Kind::InterfaceDeclaration && gate.own.contains(&owner)
        })
    {
        return TypeOnly;
    }
    let mut current = reference;
    loop {
        let ty = checker.get_type_at_location(current);
        if !gate.held(checker, ty, 0).contains(&base) {
            return Unsupported;
        }
        let Some(parent) = current.parent() else {
            return Unsupported;
        };
        match parent.kind() {
            Kind::Parameter
            | Kind::VariableDeclaration
            | Kind::PropertyDeclaration
            | Kind::PropertySignature
            | Kind::MethodDeclaration
            | Kind::FunctionDeclaration
            | Kind::ArrowFunction
            | Kind::FunctionExpression
            | Kind::GetAccessor => return Annotation,
            // An erased alias can name a base only when a class at or below it is built.
            // Its own checked uses decide whether that base needs a view: an interface
            // heritage reference alone does not.
            Kind::TypeAliasDeclaration if parent.type_parameters().is_empty() => {
                return if gate.builds(base) {
                    TypeOnly
                } else {
                    Unsupported
                };
            }
            Kind::FunctionType => {
                return if super::method_fields::is_declared_result(current) {
                    Annotation
                } else {
                    Unsupported
                };
            }
            // A type predicate or a cast may require a different carrier for the narrowed value.
            Kind::TypePredicate => return Unsupported,
            Kind::TypeParameter => {
                return if parent
                    .parent()
                    .is_some_and(|owner| owner.kind() == Kind::FunctionDeclaration)
                {
                    Annotation
                } else {
                    Unsupported
                };
            }
            Kind::CallExpression | Kind::NewExpression if current.kind() == Kind::TypeReference => {
                return Annotation;
            }
            _ => {
                if !tsrs_ast::is_type_node(parent) {
                    return Unsupported;
                }
                current = parent;
            }
        }
    }
}

/// The bases among `bases` of which every value is used only where a view of the base serves it
/// (`Gate::serves_a_view`). A container that holds such values (`A[]`, `Map<K, A>`) is checked
/// as the value is, and a value reached through `this` has the layout of the class being lowered
/// and is no such value.
fn calls_only_bases(
    checker: &mut Checker,
    nodes: &[P<Node>],
    judged: &[P<Node>],
    bases: &[P<Node>],
    host: &super::host_registry::HostRegistry,
    extending: &[(P<Node>, P<Node>)],
    instance: bool,
) -> Vec<P<Node>> {
    // No use can make a base eligible if no base is a candidate.
    if bases.is_empty() {
        return Vec::new();
    }
    let gate = Gate::new(checker, nodes, bases, host, extending);
    let mut spoiled: Vec<P<Node>> = Vec::new();
    let mut empty = None;
    for node in judged {
        match node.kind() {
            Kind::ObjectBindingPattern | Kind::ArrayBindingPattern => {
                // Why not a pattern of a declaration whose initializer is served: the pattern
                // carries the type of the value it reads, and the initializer is judged below
                // as the use that reads plain fields through the view.
                if is_served_destructuring(checker, &gate, *node) {
                    continue;
                }
                let ty = crate::check::element_types::type_at(checker, *node);
                spoiled.extend(gate.held(checker, ty, 0));
                continue;
            }
            // Why a type predicate: a value it narrows to a subclass reads that class's fields.
            Kind::TypePredicate => {
                if let Some(function) = node.parent() {
                    for parameter in function.parameters() {
                        let ty = crate::check::element_types::type_at(checker, *parameter);
                        spoiled.extend(gate.held(checker, ty, 0));
                    }
                }
                continue;
            }
            Kind::Identifier
            | Kind::PropertyAccessExpression
            | Kind::ElementAccessExpression
            | Kind::CallExpression
            | Kind::NewExpression
            | Kind::NonNullExpression
            | Kind::ParenthesizedExpression
            | Kind::ConditionalExpression
            | Kind::ArrayLiteralExpression
            | Kind::BinaryExpression => {}
            _ => continue,
        }
        if node.kind() == Kind::Identifier && is_a_name(*node) {
            continue;
        }
        let ty = crate::check::element_types::type_at(checker, *node);
        let held = gate.held(checker, ty, 0);
        if held.is_empty()
            || (instance
                && empty
                    .get_or_insert_with(|| {
                        super::allocations::opaque_empty_collections(checker, nodes, judged, host)
                    })
                    .contains(&wrappers::skip_outer_expressions(*node, wrappers::TYPED)))
        {
            continue;
        }
        if !gate.serves_a_view(checker, *node) {
            spoiled.extend(held);
        }
    }
    bases
        .iter()
        .copied()
        .filter(|base| !spoiled.contains(base))
        .collect()
}

/// Whether `ty` is a type parameter that a function declares (not the polymorphic `this`).
fn is_function_type_parameter(ty: P<Type>) -> bool {
    ty.flags().intersects(TypeFlags::TypeParameter)
        && ty.symbol().is_some_and(|symbol| {
            symbol.declarations().iter().all(|declaration| {
                declaration.kind() == Kind::TypeParameter
                    && declaration
                        .parent()
                        .is_some_and(|owner| owner.kind() == Kind::FunctionDeclaration)
            })
        })
}

/// Whether `ty` names a type parameter of a function itself, as an arm of a union or a type
/// argument.
fn mentions_function_type_parameter(checker: &mut Checker, ty: P<Type>, depth: u32) -> bool {
    if is_function_type_parameter(ty) {
        return true;
    }
    if depth >= 3 {
        return false;
    }
    let arms: Vec<P<Type>> = if ty.flags() == TypeFlags::Union {
        ty.types().to_vec()
    } else if ty.flags() == TypeFlags::Object
        && ty.object_flags().intersects(ObjectFlags::Reference)
    {
        crate::type_arguments(checker, ty).to_vec()
    } else {
        return false;
    };
    arms.into_iter()
        .any(|arm| mentions_function_type_parameter(checker, arm, depth + 1))
}

/// The constraint of `ty` when it is a type parameter, else `ty`: a value typed by `T extends A`
/// is used as a value of `A`, which the body of a generic function does with it.
fn bound_of(checker: &mut Checker, ty: P<Type>) -> P<Type> {
    if is_function_type_parameter(ty) {
        checker
            .get_base_constraint_of_type_exported(ty)
            .unwrap_or(ty)
    } else {
        ty
    }
}

/// Whether `pattern` is the object pattern of a variable declaration whose initializer is a use
/// that a view serves (`reads_plain_fields`, decided by `serves_a_view`).
fn is_served_destructuring(checker: &mut Checker, gate: &Gate<'_>, pattern: P<Node>) -> bool {
    pattern.kind() == Kind::ObjectBindingPattern
        && pattern.parent().is_some_and(|declaration| {
            declaration.kind() == Kind::VariableDeclaration
                && declaration.name() == Some(pattern)
                // Why only a variable: the lowering reads the view of a variable, and a
                // non-null assertion or any other expression has no view to read.
                && declaration.initializer().is_some_and(|initializer| {
                    initializer.kind() == Kind::Identifier
                        && gate.serves_a_view(checker, initializer)
                })
        })
}

/// Whether `call` is `String(argument)` of the global `String`.
fn is_global_string_call(checker: &mut Checker, call: P<Node>, argument: P<Node>) -> bool {
    let Some(callee) = call.expression() else {
        return false;
    };
    callee.kind() == Kind::Identifier
        && call.arguments().to_vec() == [argument]
        && checker
            .get_global_symbol_exported("String", SymbolFlags::Value, None)
            .is_some_and(|string| checker.get_symbol_at_location_exported(callee) == Some(string))
}

struct Gate<'a> {
    /// The library's `JSON.stringify` declarations: a base-typed argument keeps the hierarchy and
    /// the lowering refuses the base print when its view does not answer it.
    stringify: &'a [P<Node>],
    storage: &'a super::host_registry::StorageTypes,
    extending: Vec<(P<Node>, P<Node>)>,
    instances: Vec<(P<Node>, P<Type>)>,
    /// Only a view lists the shapes of what is built.
    constructions: Constructions,
    own: HashSet<P<Node>>,
}

impl<'a> Gate<'a> {
    fn new(
        checker: &mut Checker,
        nodes: &[P<Node>],
        bases: &[P<Node>],
        host: &'a super::host_registry::HostRegistry,
        extending: &[(P<Node>, P<Node>)],
    ) -> Self {
        let instances = bases
            .iter()
            .filter_map(|base| {
                let symbol = checker.get_symbol_at_location_exported(base.name()?)?;
                Some((*base, checker.get_declared_type_of_symbol_exported(symbol)))
            })
            .collect();
        Gate {
            stringify: &host.library.json_stringify_declarations,
            storage: &host.native.storage_types,
            extending: extending.to_vec(),
            instances,
            constructions: Constructions::collect(checker, nodes),
            own: nodes.iter().copied().collect(),
        }
    }

    /// Whether the class of the test `binary` is one the view answers: a class of the program,
    /// built or not (a test of one that nothing builds is false, or true for the classes below
    /// it). A read narrowed to an unmade class is left to the lowering, which refuses it where the
    /// view cannot name the class.
    fn names_a_served_class(&self, class: P<Node>) -> bool {
        self.own.contains(&class) && class.kind() == Kind::ClassDeclaration
    }

    /// Whether `ty`, without `null` and `undefined`, is a union of one base and one other class.
    /// Why no more arms and no second base: the view answers a test of the one class it is made
    /// for, and lowering has no test of a value that may hold two views or a third shape.
    fn is_base_in_union(&self, checker: &mut Checker, ty: P<Type>) -> bool {
        let ty = checker.get_non_nullable_type(ty);
        ty.flags() == TypeFlags::Union
            && ty.types().len() == 2
            && ty
                .types()
                .iter()
                .filter(|arm| self.instances.iter().any(|(_, instance)| instance == *arm))
                .count()
                == 1
    }

    /// Whether `ty`, without `null` and `undefined`, is an interface the program declares. The
    /// checker resolves an alias of it to the interface, so the alias needs no case of its own.
    fn is_program_interface(&self, checker: &mut Checker, ty: P<Type>) -> bool {
        let ty = checker.get_non_nullable_type(ty);
        ty.symbol().is_some_and(|symbol| {
            !symbol.declarations().is_empty()
                && symbol.declarations().iter().all(|declaration| {
                    declaration.kind() == Kind::InterfaceDeclaration
                        && self.own.contains(declaration)
                })
        })
    }

    /// Whether `ty` is a program interface, an arm of a union that is one, or an element or value
    /// of a container of one: a slot such a type names takes the view of the interface.
    fn holds_program_interface(&self, checker: &mut Checker, ty: P<Type>, depth: u32) -> bool {
        let ty = checker.get_non_nullable_type(ty);
        let arms: Vec<P<Type>> = if ty.flags() == TypeFlags::Union {
            ty.types().to_vec()
        } else {
            vec![ty]
        };
        arms.into_iter().any(|arm| {
            self.is_program_interface(checker, arm)
                || (depth < 3
                    && arm.flags() == TypeFlags::Object
                    && arm.object_flags().intersects(ObjectFlags::Reference)
                    && crate::type_arguments(checker, arm)
                        .to_vec()
                        .into_iter()
                        .any(|argument| self.holds_program_interface(checker, argument, depth + 1)))
        })
    }

    /// Whether `ty`, without `null` and `undefined`, is one base: the view of a union has no
    /// single class table to answer a test.
    fn is_one_base(&self, checker: &mut Checker, ty: P<Type>) -> bool {
        let ty = checker.get_non_nullable_type(ty);
        self.instances.iter().any(|(_, instance)| *instance == ty)
    }

    /// Whether `ty` is a base itself (or a union with one) and no container of it.
    fn is_direct_type(&self, checker: &mut Checker, ty: P<Type>) -> bool {
        let ty = checker.get_non_nullable_type(ty);
        let ty = bound_of(checker, ty);
        let arms: Vec<P<Type>> = if ty.flags() == TypeFlags::Union {
            ty.types().to_vec()
        } else {
            vec![ty]
        };
        arms.iter()
            .any(|arm| self.instances.iter().any(|(_, instance)| instance == arm))
    }
}

impl Gate<'_> {
    /// The bases a value of the type `ty` may hold: the type itself, an arm of a union, or an
    /// element or value of a container (an array or a map) of one.
    fn held(&self, checker: &mut Checker, ty: P<Type>, depth: u32) -> Vec<P<Node>> {
        let ty = checker.get_non_nullable_type(ty);
        let ty = bound_of(checker, ty);
        let arms: Vec<P<Type>> = if ty.flags() == TypeFlags::Union {
            ty.types().to_vec()
        } else {
            vec![ty]
        };
        let mut found = Vec::new();
        for arm in arms {
            if let Some((base, _)) = self.instances.iter().find(|(_, instance)| *instance == arm) {
                found.push(*base);
            } else if depth < 3
                && arm.flags() == TypeFlags::Object
                && arm.object_flags().intersects(ObjectFlags::Reference)
            {
                for argument in crate::type_arguments(checker, arm).to_vec() {
                    found.extend(self.held(checker, argument, depth + 1));
                }
            }
        }
        found
    }

    /// Whether the slot `node` flows into is typed with a base again, or is not typed at all.
    fn slot_keeps_view(&self, checker: &mut Checker, node: P<Node>) -> bool {
        match checker.get_contextual_type_exported(node, ContextFlags::None) {
            None => true,
            Some(slot) => {
                // Imported signatures refer to the original class. Judge its
                // contextual slot by the same local layout as the invocation.
                let slot = self.storage.local(checker, slot);
                !self.held(checker, slot, 0).is_empty()
                    || self.holds_program_interface(checker, slot, 0)
            }
        }
    }

    /// Whether the type of `node` is a base itself (or a union with one) and no container of it.
    fn is_direct(&self, checker: &mut Checker, node: P<Node>) -> bool {
        let ty = crate::check::element_types::type_at(checker, node);
        self.is_direct_type(checker, ty)
    }

    /// Whether the call `parent` takes the value `node` as an argument that a view serves.
    fn serves_an_argument(&self, checker: &mut Checker, node: P<Node>, parent: P<Node>) -> bool {
        // Why a library call only when its argument slot is typed with the base: a library
        // function whose parameter is untyped reads the value's own properties (`Object.keys`),
        // while one whose slot names the base keeps the value in that slot and the lowering
        // refuses a use it does not model (the thenable refusal of `Promise.resolve`).
        // Why a generic function only for a parameter typed by a type parameter that
        // is bound to a base: the call instantiates it with the base or a class below
        // it, and the uses of the value in the body are judged as uses of the bound
        // (`bound_of`). A type parameter with no such bound would hide them. Why not
        // the slot: a check of one instance types every call of the function by it.
        // Why not a generic class: its parameter is typed by a type parameter that the
        // call instantiates with the base, and the body is not checked as a use.
        if !parent.arguments().contains(&node) {
            return false;
        }
        let Some(declaration) = checker
            .get_resolved_signature_exported(parent)
            .declaration()
        else {
            return self.slot_keeps_view(checker, node);
        };
        if !self.own.contains(&declaration) {
            return self.slot_keeps_view(checker, node);
        }
        if declaration.kind() == Kind::FunctionDeclaration
            && !declaration.type_parameters().is_empty()
        {
            // Why not a function that returns a type parameter: its instances for a viewed base
            // and for a class below it give the result two representations, which one use of
            // the result cannot read.
            let returns_a_type_parameter = declaration
                .name()
                .and_then(|name| checker.get_symbol_at_location_exported(name))
                .map(|symbol| crate::check::element_types::symbol_type(checker, symbol))
                .map(|function| {
                    checker.get_signatures_of_type_exported(function, SignatureKind::Call)
                })
                .is_none_or(|signatures| {
                    let [signature] = signatures else {
                        return true;
                    };
                    let returned = checker.get_return_type_of_signature_exported(*signature);
                    mentions_function_type_parameter(checker, returned, 0)
                });
            if returns_a_type_parameter {
                return false;
            }
            let Some(index) = parent
                .arguments()
                .iter()
                .position(|argument| *argument == node)
            else {
                return false;
            };
            let Some(parameter) = declaration.parameters().get(index) else {
                return false;
            };
            // Why the annotation and not the checker's type of the parameter: a check
            // of one instance binds the type parameter, and the parameter has the bound
            // type there.
            let Some(annotation) = parameter.type_node() else {
                return false;
            };
            return annotation.kind() == Kind::TypeReference
                && checker
                    .get_symbol_at_location_exported(
                        annotation.as_type_reference_node().type_name(),
                    )
                    .is_some_and(|symbol| {
                        let [owner] = symbol.declarations() else {
                            return false;
                        };
                        owner.kind() == Kind::TypeParameter
                            && owner.parent() == Some(declaration)
                            && owner
                                .as_type_parameter_declaration()
                                .constraint()
                                .is_some_and(|constraint| {
                                    let bound =
                                        crate::check::element_types::type_at(checker, constraint);
                                    !self.held(checker, bound, 0).is_empty()
                                })
                    });
        }
        if declaration.parent().is_some_and(|owner| {
            owner.kind() == Kind::ClassDeclaration && !owner.type_parameters().is_empty()
        }) || (!declaration.type_parameters().is_empty()
            && declaration.kind() != Kind::FunctionDeclaration)
        {
            return false;
        }
        self.slot_keeps_view(checker, node)
    }

    /// Whether some `new` builds `class` or a class below it.
    fn builds(&self, class: P<Node>) -> bool {
        self.constructions.builds(class)
            || inheritance::below_in(&self.extending, class)
                .iter()
                .any(|sub| self.constructions.builds(*sub))
    }

    /// Whether the use of the value `node` (of the type of a viewed base, or a container of it) is
    /// one a view serves. A use is served when it
    ///
    /// 1. reads no member of the value (`observes_only`),
    /// 2. moves the value to a place that keeps the view (`moves_to_a_view`), or
    /// 3. asks the view for something it answers by the class that was built
    ///    (`asks_the_view`).
    ///
    /// Why a use in none of these is not served: it needs the layout of the class that was built,
    /// which a view of the base does not have.
    fn serves_a_view(&self, checker: &mut Checker, node: P<Node>) -> bool {
        let Some(parent) = node.parent() else {
            return false;
        };
        // The argument of `nameof` is syntax: neither the value nor its member is read.
        let argument = if parent.kind() == Kind::PropertyAccessExpression
            && parent.as_property_access_expression().expression() == node
        {
            parent
        } else {
            node
        };
        super::method_values::is_nameof_argument(checker, argument)
            || crate::check::tested::observes_only(checker, node, parent)
            // A method held as a value leaves its receiver unread.
            || (parent.kind() == Kind::PropertyAccessExpression
                && parent.as_property_access_expression().expression() == node
                && super::method_values::method_read(
                    checker,
                    parent,
                    |declaration| self.own.contains(&declaration),
                    None,
                )
                .is_some())
            || self.moves_to_a_view(checker, node, parent)
            || self.asks_the_view(checker, node, parent)
    }

    fn moves_to_a_view(&self, checker: &mut Checker, node: P<Node>, parent: P<Node>) -> bool {
        match parent.kind() {
            // The expression around the value has the value: it is judged by its own use.
            Kind::ParenthesizedExpression
            | Kind::NonNullExpression
            | Kind::ConditionalExpression => self.serves_a_view(checker, parent),
            // Why a cast is admitted: a cast that changes a base to a class below it is served
            // where the class table can project the value, and the lowering refuses the rest.
            Kind::AsExpression | Kind::TypeAssertionExpression | Kind::SatisfiesExpression => true,
            // Why an await is served: a Promise of a base is held only to await it, and the
            // lowering refuses an awaited value that may be a thenable.
            Kind::AwaitExpression => true,
            Kind::ReturnStatement
            | Kind::ArrayLiteralExpression
            | Kind::SpreadElement
            | Kind::PropertyAssignment
            | Kind::ShorthandPropertyAssignment => self.slot_keeps_view(checker, node),
            Kind::ArrowFunction => {
                parent.body() == Some(node) && self.slot_keeps_view(checker, node)
            }
            Kind::VariableDeclaration => {
                parent.initializer() == Some(node)
                    && parent.name().is_some_and(|name| match name.kind() {
                        Kind::Identifier => self.slot_keeps_view(checker, node),
                        // Why only a base itself: a container has no field to read by key.
                        Kind::ObjectBindingPattern => {
                            self.is_direct(checker, node) && reads_plain_fields(checker, node, name)
                        }
                        _ => false,
                    })
            }
            Kind::PropertyDeclaration => {
                if parent.initializer() != Some(node) || !self.slot_keeps_view(checker, node) {
                    return false;
                }
                // A field in a subclass of the field's base class cannot be a view field: its
                // own layout already holds the class's base fields.
                let nested = if node.kind() != Kind::NewExpression {
                    None
                } else {
                    parent
                        .name()
                        .and_then(|name| checker.get_symbol_at_location_exported(name))
                        .and_then(|field| {
                            let declared = crate::check::element_types::symbol_type(checker, field);
                            if crate::check::element_types::type_at(checker, node) != declared {
                                return None;
                            }
                            self.instances
                                .iter()
                                .find(|(_, instance)| *instance == declared)
                                .map(|(base, _)| *base)
                        })
                };
                if let Some(base) = nested
                    && let Some(owner) = parent
                        .parent()
                        .filter(|owner| owner.kind() == Kind::ClassDeclaration)
                {
                    let mut at = Some(owner);
                    for _ in 0..=self.extending.len() {
                        let Some(class) = at else { break };
                        if class == base {
                            return false;
                        }
                        at = self
                            .extending
                            .iter()
                            .find(|(sub, _)| *sub == class)
                            .map(|(_, parent)| *parent);
                    }
                }
                true
            }
            Kind::BinaryExpression => {
                let binary = parent.as_binary_expression();
                match binary.operator_token().kind() {
                    // Why a field declaration is a served target: the assignment writes the
                    // slot, not a read of the stored value; the initializer is judged as its own
                    // value use by the `PropertyDeclaration` branch, and a nested object built
                    // as its own class in the hierarchy spoils its base there.
                    Kind::EqualsToken
                        if binary.left() == node
                            && node.kind() == Kind::PropertyAccessExpression =>
                    {
                        let member = node.as_property_access_expression();
                        checker
                            .get_symbol_at_location_exported(member.name())
                            .is_some_and(|field| {
                                matches!(field.declarations(), [declaration]
                                    if declaration.kind() == Kind::PropertyDeclaration)
                            })
                    }
                    // Why a variable target: it is a slot, not a read; the value stored has its
                    // own use checked against the slot's type.
                    Kind::EqualsToken
                        if binary.left() == node
                            && matches!(
                                node.kind(),
                                Kind::Identifier | Kind::ElementAccessExpression
                            ) =>
                    {
                        true
                    }
                    Kind::EqualsToken => {
                        binary.right() == node
                            && matches!(
                                binary.left().kind(),
                                Kind::Identifier
                                    | Kind::PropertyAccessExpression
                                    | Kind::ElementAccessExpression
                            )
                            && self.slot_keeps_view(checker, node)
                    }
                    Kind::QuestionQuestionToken
                    | Kind::BarBarToken
                    | Kind::AmpersandAmpersandToken => self.serves_a_view(checker, parent),
                    Kind::CommaToken => {
                        binary.right() == node && self.serves_a_view(checker, parent)
                    }
                    _ => false,
                }
            }
            _ => false,
        }
    }

    fn asks_the_view(&self, checker: &mut Checker, node: P<Node>, parent: P<Node>) -> bool {
        let direct = self.is_direct(checker, node);
        match parent.kind() {
            Kind::PropertyAccessExpression => {
                let access = parent.as_property_access_expression();
                if access.expression() != node {
                    return false;
                }
                let outer = wrappers::outer(parent, wrappers::ANY);
                let called = outer.parent().is_some_and(|call| {
                    call.kind() == Kind::CallExpression
                        && call.as_call_expression().expression() == outer
                });
                let Some(symbol) = checker.get_symbol_at_location_exported(access.name()) else {
                    return false;
                };
                if symbol.declarations().is_empty() {
                    return false;
                }
                if !direct {
                    // A member of the container itself (`length`, `push`), not of the program.
                    return symbol
                        .declarations()
                        .iter()
                        .all(|declaration| !self.own.contains(declaration));
                }
                let readable = |declaration: &P<Node>, kind: Kind| {
                    declaration.kind() == kind
                        && !declaration.modifier_flags().intersects(
                            ModifierFlags::Private
                                | ModifierFlags::Protected
                                | ModifierFlags::Static,
                        )
                };
                // Why a field only when it is not called: a function-valued field called through a
                // view is a method of the view, which the class's own field does not dispatch as.
                (called || super::value_flow::write_of(parent).is_none_or(|write| !write.deletes))
                    && symbol.declarations().iter().all(|declaration| {
                        if called {
                            readable(declaration, Kind::MethodDeclaration)
                                || readable(declaration, Kind::PropertyDeclaration)
                                || is_public_parameter_property(declaration)
                        } else {
                            readable(declaration, Kind::PropertyDeclaration)
                                || is_public_parameter_property(declaration)
                                || declaration.kind() == Kind::PropertySignature
                                || readable(declaration, Kind::GetAccessor)
                                || readable(declaration, Kind::SetAccessor)
                        }
                    })
                    && accessor_use_is_served(checker, symbol.declarations(), parent)
            }
            // Why a text conversion is a use: it calls `toString` of the class that was built,
            // as a call of the method through the view does. The lowering refuses the forms the
            // class table cannot answer (`valueOf` and `Symbol.toPrimitive`).
            Kind::TemplateSpan => direct && parent.as_template_span().expression() == node,
            Kind::BinaryExpression
                if parent.as_binary_expression().operator_token().kind() == Kind::PlusToken =>
            {
                let binary = parent.as_binary_expression();
                let other = if binary.left() == node {
                    binary.right()
                } else {
                    binary.left()
                };
                let other = crate::check::element_types::type_at(checker, other);
                direct
                    && other
                        .flags()
                        .intersects(TypeFlags::String | TypeFlags::StringLiteral)
            }
            // The index read of a container gives a value that is checked as a value.
            Kind::ElementAccessExpression => {
                !direct && parent.as_element_access_expression().expression() == node
            }
            Kind::ForOfStatement => !direct && parent.expression() == Some(node),
            Kind::CallExpression if direct && is_global_string_call(checker, parent, node) => true,
            Kind::CallExpression | Kind::NewExpression => {
                self.serves_an_argument(checker, node, parent)
                    || (parent.kind() == Kind::CallExpression
                        && parent.arguments().contains(&node)
                        && checker
                            .get_resolved_signature_exported(parent)
                            .declaration()
                            .is_some_and(|declaration| self.stringify.contains(&declaration)))
            }
            Kind::BinaryExpression => {
                let binary = parent.as_binary_expression();
                match binary.operator_token().kind() {
                    // Why the right operand of a test of a private static is served: a private
                    // static is on its declaring class alone, so the test is false for the value
                    // whatever class it was built as, and the lowering evaluates the value it
                    // reads.
                    Kind::InKeyword => {
                        binary.right() == node
                            && node.kind() == Kind::Identifier
                            && binary.left().kind() == Kind::PrivateIdentifier
                            && checker
                                .get_symbol_at_location_exported(binary.left())
                                .is_some_and(|member| {
                                    !member.declarations().is_empty()
                                        && member.declarations().iter().all(|declaration| {
                                            declaration
                                                .modifier_flags()
                                                .contains(ModifierFlags::Static)
                                        })
                                })
                    }
                    // Why only the left operand and a class of the program: the test is decided
                    // by the shape of the value, which the view's implementations list.
                    Kind::InstanceOfKeyword => {
                        // Why a built class, and a variable or a test that guards nothing: the
                        // lowering narrows a variable to a class the view lists, and no other
                        // operand (`xs[0]`, `this.v`).
                        binary.left() == node
                            && {
                                let left = crate::check::element_types::type_at(checker, node);
                                self.is_one_base(checker, left)
                                    || self.is_base_in_union(checker, left)
                            }
                            && checker
                                .get_symbol_at_location_exported(binary.right())
                                .is_some_and(|class| {
                                    matches!(class.declarations(), [declaration]
                                        if self.names_a_served_class(*declaration))
                                })
                    }
                    _ => false,
                }
            }
            _ => false,
        }
    }
}

/// Whether `declaration` is a constructor parameter that declares a public instance field
/// (`constructor(public legs: number)`): the layout holds it as a field of the class, which a
/// view reads as it reads a declared field.
fn is_public_parameter_property(declaration: &P<Node>) -> bool {
    declaration.kind() == Kind::Parameter
        && super::inheritance::member_declaring_owner(*declaration).is_some()
        && declaration
            .modifier_flags()
            .intersects(ModifierFlags::Public | ModifierFlags::Readonly)
        && !declaration
            .modifier_flags()
            .intersects(ModifierFlags::Private | ModifierFlags::Protected)
}

/// Whether the object pattern `pattern` destructuring `source` is made only of plain keys, each
/// read as `name` or `key: name` from a field a view serves: no default, rest or nested pattern
/// (they bind a value of their own), no method (it has no value) and no member that is not
/// readable through a view. Why these only: the lowering reads each key as the field read it is.
fn reads_plain_fields(checker: &mut Checker, source: P<Node>, pattern: P<Node>) -> bool {
    let ty = crate::check::element_types::type_at(checker, source);
    let ty = checker.get_non_nullable_type(ty);
    let elements = pattern.as_binding_pattern().elements().nodes();
    !elements.is_empty()
        && elements.iter().all(|element| {
            element.kind() == Kind::BindingElement
                && element.as_binding_element().dot_dot_dot_token().is_none()
                && element.initializer().is_none()
                && element
                    .name()
                    .is_some_and(|name| name.kind() == Kind::Identifier)
                && element
                    .property_name_or_name()
                    .filter(|key| key.kind() == Kind::Identifier)
                    .and_then(|key| checker.get_property_of_type_exported(ty, key.text()))
                    .is_some_and(|symbol| {
                        !symbol.declarations().is_empty()
                            && symbol.declarations().iter().all(|declaration| {
                                (declaration.kind() == Kind::PropertyDeclaration
                                    && !declaration.modifier_flags().intersects(
                                        ModifierFlags::Private
                                            | ModifierFlags::Protected
                                            | ModifierFlags::Static,
                                    ))
                                    || is_public_parameter_property(declaration)
                            })
                    })
        })
}

/// Whether the identifier names a declaration, a property or a type: it is no value.
fn is_a_name(node: P<Node>) -> bool {
    node.parent().is_some_and(|parent| {
        (parent.name() == Some(node) && parent.kind() != Kind::ShorthandPropertyAssignment)
            || parent.kind() == Kind::TypeReference
            || parent.kind() == Kind::ExpressionWithTypeArguments
            || (parent.kind() == Kind::PropertyAccessExpression
                && parent.as_property_access_expression().name() == node)
    })
}

/// Whether `class` is only the object a static member is reached through: `Class.member` where
/// `member` is declared static. The static storage is found by the class that declares it, so
/// this names no run-time value of the class.
fn reaches_a_static_member(checker: &mut Checker, class: P<Node>) -> bool {
    let Some(parent) = class.parent() else {
        return false;
    };
    let member = match parent.kind() {
        Kind::BinaryExpression => {
            return super::private_members::static_brand_field(checker, class).is_some();
        }
        Kind::PropertyAccessExpression => {
            let access = parent.as_property_access_expression();
            if access.expression() != class {
                return false;
            }
            checker.get_symbol_at_location_exported(access.name())
        }
        Kind::ElementAccessExpression => {
            let access = parent.as_element_access_expression();
            if access.expression() != class {
                return false;
            }
            let Some(name) =
                super::literal_keys::constant_member_name(checker, access.argument_expression())
            else {
                return false;
            };
            let ty = crate::check::element_types::type_at(checker, class);
            checker.get_property_of_type_exported(ty, &name)
        }
        _ => return false,
    };
    member.is_some_and(|member| {
        !member.declarations().is_empty()
            && member
                .declarations()
                .iter()
                .all(|declaration| declaration.modifier_flags().contains(ModifierFlags::Static))
    })
}

/// Whether `member` is named by an ECMAScript-private name (`#name`).
fn private_name(member: P<Node>) -> bool {
    member
        .name()
        .is_some_and(|name| name.kind() == Kind::PrivateIdentifier)
}

struct PrivateReceivers<'a> {
    installed: &'a super::HashSet<P<Node>>,
    methods: Option<super::HashSet<P<Node>>>,
    nodes: &'a [P<Node>],
    laid_out: &'a [P<Node>],
    held: value_flow::HeldObjects,
}

impl PrivateReceivers<'_> {
    fn installed_on_this(&mut self, checker: &mut Checker, name: P<Node>, class: P<Node>) -> bool {
        let Some(method) =
            super::private_members::installed_method_receiver(checker, name, class, self.installed)
        else {
            return false;
        };
        self.methods
            .get_or_insert_with(|| {
                super::private_members::methods_called_on_owner(checker, self.nodes)
            })
            .contains(&method)
    }

    /// Construction and slot order are checked for every retained pair by
    /// `constructors_fit`. A constructor returning a replacement is rejected
    /// by the ordinary class lowering.
    fn carries(&mut self, checker: &mut Checker, receiver: P<Node>, owner: P<Node>) -> bool {
        self.held
            .completed_instance(checker, self.nodes, receiver)
            .is_some_and(|class| {
                self.laid_out.contains(&class) && inheritance::is_or_extends(checker, class, owner)
            })
    }
}

/// Whether the ECMAScript-private names of `class` can be written as the members the
/// normalization renames them to.
///
/// A renamed field does not check a brand. Another receiver must already
/// carry the declaring class's field. Why no name of `ancestors` again:
/// each class has its own slot under a private name, and the renamed members would share one.
fn private_names_fit(
    checker: &mut Checker,
    class: P<Node>,
    ancestors: &[P<Node>],
    index: &ByPosition,
    receivers: &mut PrivateReceivers,
) -> bool {
    let declared = |class: P<Node>| -> Vec<(String, bool)> {
        class
            .as_class_declaration()
            .members()
            .nodes()
            .iter()
            .filter(|member| private_name(**member))
            .map(|member| {
                (
                    member
                        .name()
                        .map(|name| name.text().to_string())
                        .unwrap_or_default(),
                    member.modifier_flags().contains(ModifierFlags::Static),
                )
            })
            .collect()
    };
    let own = declared(class);
    // Why two statics of one name are no clash: a private static is found on the class that
    // declares it alone, so each class keeps its own storage.
    if ancestors
        .iter()
        .filter(|ancestor| **ancestor != class)
        .any(|ancestor| {
            declared(*ancestor).iter().any(|(name, ancestor_static)| {
                own.iter().any(|(own_name, own_static)| {
                    own_name == name && !(*ancestor_static && *own_static)
                })
            })
        })
    {
        return false;
    }
    let statics: Vec<&str> = own
        .iter()
        .filter(|(_, is_static)| *is_static)
        .map(|(name, _)| name.as_str())
        .collect();
    index
        .within(class)
        .filter(|node| node.kind() == Kind::PrivateIdentifier)
        .all(|node| {
            node.parent().is_some_and(|parent| match parent.kind() {
                Kind::PropertyAccessExpression => {
                    let access = parent.as_property_access_expression();
                    if access.name() != *node {
                        return false;
                    }
                    if statics.contains(&node.text()) {
                        return super::private_members::static_private_access(
                            checker, *node, class,
                        ) || receivers.installed_on_this(checker, *node, class);
                    }
                    access.expression().kind() == Kind::ThisKeyword
                        || (super::private_members::instance_field_read(checker, *node, class)
                            && receivers.carries(checker, access.expression(), class))
                }
                Kind::PropertyDeclaration
                | Kind::MethodDeclaration
                | Kind::GetAccessor
                | Kind::SetAccessor => parent.name() == Some(*node),
                // Why a test of a static is no clash: no instance has it, and the checker
                // records the test for the lowering.
                Kind::BinaryExpression => {
                    let test = parent.as_binary_expression();
                    statics.contains(&node.text())
                        && test.operator_token().kind() == Kind::InKeyword
                        && test.left() == *node
                }
                _ => false,
            })
        })
}

/// Whether no function, an arrow included, lies between `node` and `member`.
pub(super) fn is_in_no_function(node: P<Node>, member: P<Node>) -> bool {
    let mut current = node.parent();
    while let Some(parent) = current.filter(|&parent| parent != member) {
        if tsrs_ast::is_function_like(parent) {
            return false;
        }
        current = parent.parent();
    }
    true
}

/// Whether the nearest function around `node` is a method: a nested function or arrow that reads
/// `this` is closed over it by the closure conversion, which holds the object by its class.
fn is_in_method_itself(node: P<Node>) -> bool {
    let mut current = node.parent();
    while let Some(parent) = current {
        if tsrs_ast::is_function_like(parent) {
            return matches!(
                parent.kind(),
                Kind::MethodDeclaration | Kind::GetAccessor | Kind::SetAccessor | Kind::Constructor
            ) || parent
                .parent()
                .is_some_and(|field| super::method_fields::callable(field) == parent);
        }
        current = parent.parent();
    }
    false
}

/// Whether a class declares an instance member with a computed name. The checker names such a
/// member by a computed-property node rather than an identifier, which the layout checks below
/// cannot read; the class table refuses the hierarchy before reading its layout.
fn has_computed_instance_member(class: P<Node>) -> bool {
    class
        .as_class_declaration()
        .members()
        .nodes()
        .iter()
        .any(|member| {
            !member.modifier_flags().contains(ModifierFlags::Static)
                && member
                    .name()
                    .is_some_and(|name| name.kind() == Kind::ComputedPropertyName)
        })
}

/// Whether ECMAScript evaluates a parameter of the root's constructor, with code of its own,
/// after it starts the fields that the constructor here stores in its body.
fn runs_a_default_before_the_fields(class: P<Node>, extending: &[(P<Node>, P<Node>)]) -> bool {
    !extending.iter().any(|(sub, _)| *sub == class)
        && runs_field_code(class)
        && constructor_of(class).is_some_and(|constructor| {
            constructor.parameters().iter().any(|parameter| {
                parameter
                    .name()
                    .is_none_or(|name| name.kind() != Kind::Identifier)
                    || parameter
                        .initializer()
                        .is_some_and(|value| !is_constant_node(value))
            })
        })
}

/// Whether every `this` and `super` of `class` is the receiver of the member it is written in,
/// which the copy of the member for a class below moves to that class: a closure inside the member
/// captures a local the flow builder has none of for a copy. In the initializer of an instance
/// field `this` also reads a field declared no later: a literal stays on the layout instead of
/// being stored by the constructor, so no later stage sees that ECMAScript has not started a later
/// field.
fn this_stays_in_its_member(checker: &mut Checker, class: P<Node>, index: &ByPosition) -> bool {
    index
        .within(class)
        .filter(|node| matches!(node.kind(), Kind::ThisKeyword | Kind::SuperKeyword))
        .all(|node| {
            is_in_method_itself(*node)
                || this_binding::names_class(*node)
                || instance_field_access(checker, *node).is_some()
        })
}

/// The declaring field of a direct receiver access. The initialization walk
/// separately checks which inherited slots are pending for this receiver.
fn instance_field_access(checker: &mut Checker, node: P<Node>) -> Option<P<Node>> {
    let This::Instance { member, .. } = this_binding::this_at(node) else {
        return None;
    };
    (node.kind() == Kind::ThisKeyword
        && member.kind() == Kind::PropertyDeclaration
        && is_in_no_function(node, member)
        && reads_a_field(checker, node)
        && !reads_a_later_field(checker, node))
    .then_some(member)
}

/// The names of the instance fields and of the methods of a class.
fn member_names(class: P<Node>) -> (Vec<String>, Vec<String>) {
    let (members, parameters) = records::declared_fields(class);
    let fields = parameters
        .into_iter()
        .chain(members)
        .filter_map(|field| Some(field.name()?.text().to_string()))
        .collect();
    // A static member lives on its declaring class, not in the instance layout, so it shares no
    // slot with an inherited field or method.
    let methods = class
        .as_class_declaration()
        .members()
        .nodes()
        .iter()
        .filter(|member| {
            super::method_fields::member_kind(**member) == Kind::MethodDeclaration
                && !member.modifier_flags().contains(ModifierFlags::Static)
        })
        .filter_map(|member| Some(member.name()?.text().to_string()))
        .collect();
    (fields, methods)
}

/// Instance slots on one receiver path, in base-first order. The first
/// declaration owns the address even when its definition is erased. A
/// sibling's definition can never supply a start on this path.
struct FieldStarts {
    roots: HashMap<P<Node>, P<Node>>,
    first: HashMap<P<Node>, P<Node>>,
    declarations: Vec<P<Node>>,
}

impl FieldStarts {
    fn new(chain: impl Iterator<Item = P<Node>>) -> Self {
        let mut slots = HashMap::default();
        let mut roots = HashMap::default();
        let mut first = HashMap::default();
        let mut declarations = Vec::new();
        for owner in chain {
            let (fields, parameters) = records::declared_fields(owner);
            for field in fields.into_iter().chain(parameters) {
                let Some(key) = field.name() else { continue };
                let root = *slots.entry(key.text().to_string()).or_insert(field);
                roots.insert(field, root);
                declarations.push(field);
                if !field
                    .modifier_flags()
                    .intersects(ModifierFlags::Abstract | ModifierFlags::Ambient)
                {
                    first.entry(root).or_insert(field);
                }
            }
        }
        Self {
            roots,
            first,
            declarations,
        }
    }

    fn unstarted(&self, reached: &HashSet<P<Node>>) -> Option<P<Node>> {
        self.declarations
            .iter()
            .copied()
            .find(|field| reached.contains(field) && !self.first.contains_key(&self.roots[field]))
    }

    fn observed(&self, field: P<Node>, reached: &HashSet<P<Node>>) -> bool {
        reached
            .iter()
            .any(|other| self.roots.get(other) == Some(&self.roots[&field]))
    }
}

/// Whether redeclarations can share one slot. Only a declaration that
/// replaces the layout value can expose that value to ancestor code.
/// A parameter assignment leaves the inherited starting value in place.
fn redeclared_fields_fit(
    checker: &mut Checker,
    class: P<Node>,
    ancestors: &[P<Node>],
    extending: &[(P<Node>, P<Node>)],
    index: &ByPosition,
    stores: &mut Vec<(P<Node>, u32)>,
) -> bool {
    let (own_fields, own_parameters) = records::declared_fields(class);
    let (fields, methods) = member_names(class);
    let mut redeclared: Vec<String> = Vec::new();
    let mut shared = Vec::new();
    for ancestor in ancestors {
        let (base_fields, base_methods) = member_names(*ancestor);
        let (declared, parameters) = records::declared_fields(*ancestor);
        // A method in the place of a field, or a field in the place of a method.
        if fields.iter().any(|name| base_methods.contains(name))
            || methods.iter().any(|name| base_fields.contains(name))
        {
            return false;
        }
        for name in fields.iter().filter(|name| base_fields.contains(name)) {
            let (Some(own), Some(base)) = (
                own_fields
                    .iter()
                    .chain(&own_parameters)
                    .find(|field| field.name().is_some_and(|n| n.text() == name)),
                declared
                    .iter()
                    .chain(&parameters)
                    .find(|field| field.name().is_some_and(|n| n.text() == name)),
            ) else {
                return false;
            };
            let (Some(own_name), Some(base_name)) = (own.name(), base.name()) else {
                return false;
            };
            // Why an abstract base field is skipped: it has no slot or initializer of its own,
            // and the subclass's declaration may narrow its type (`name: "x"` for `name: string`).
            if base.modifier_flags().contains(ModifierFlags::Abstract) {
                // A body assignment requires a concrete layout declaration.
                if own.kind() == Kind::Parameter {
                    return false;
                }
                continue;
            }
            let own_type = crate::check::element_types::type_at(checker, own_name);
            let base_type = crate::check::element_types::type_at(checker, base_name);
            // A readonly initializer can infer a fresh literal. Its widened
            // primitive is the slot type, while an explicit narrower type
            // must still agree exactly. A post-field assignment can supply
            // the present value of a slot whose initial state admits absence.
            // Keep the base carrier, including its absence flag.
            let same_type = own_type == base_type
                || own.kind() == Kind::Parameter
                    && checker.get_union_type_exported(&[own_type, checker.get_undefined_type()])
                        == base_type
                || own.kind() == Kind::PropertyDeclaration
                    && own.modifier_flags().contains(ModifierFlags::Readonly)
                    && own.type_node().is_none()
                    && own.initializer().is_some_and(is_constant_node)
                    && checker.get_widened_literal_type_exported(own_type) == base_type;
            // Why not `override`: the lowering of a field refuses the modifier, so the text
            // stage that drops it keeps the class.
            if own.modifier_flags().contains(ModifierFlags::Override)
                || !same_type
                || own.modifier_flags().contains(ModifierFlags::Readonly)
                    != base.modifier_flags().contains(ModifierFlags::Readonly)
            {
                return false;
            }
            // A default argument initializes the binding, never the slot.
            // The ordinary construction walk keeps this assignment pending
            // throughout the declaring class's field initializers.
            if own.kind() == Kind::Parameter {
                continue;
            }
            if base.kind() == Kind::Parameter {
                return false;
            }
            // A moved initializer may use an earlier slot on its own receiver.
            // Keep nested receivers and captures out of this proof. The ordinary
            // initialization walk checks the subclass, and the ancestor walk
            // below keeps every shared slot pending across the base stores.
            if [own, base].iter().any(|field| {
                field.initializer().is_some_and(|value| {
                    !is_constant_node(value)
                        && index.within(value).any(|node| {
                            matches!(node.kind(), Kind::ThisKeyword | Kind::SuperKeyword)
                                && instance_field_access(checker, *node) != Some(**field)
                        })
                })
            }) {
                return false;
            }
            shared.push((*base, *own, own_name));
            if !redeclared.contains(name) {
                redeclared.push(name.clone());
            }
        }
    }
    if redeclared.is_empty() {
        return true;
    }
    // A call on the receiver can dispatch down to this class or any class below
    // it. Siblings never construct this slot, so their overrides are irrelevant.
    let mut reached = HashSet::new();
    let mut below = inheritance::below_in(extending, class);
    below.push(class);
    for (position, &ancestor) in ancestors.iter().enumerate() {
        if !initialization_fits(
            checker,
            ancestor,
            &ancestors[position + 1..],
            &below,
            (&redeclared, &mut reached),
            index,
        ) {
            return false;
        }
        below.push(ancestor);
    }
    // A layout literal would be visible to every ancestor. A constructor
    // can instead use its initialized slot until the next declaration runs.
    // Compare the actual declarations reached on this receiver, including
    // calls through inherited methods, with the shared slot pairs above.
    let starts = FieldStarts::new(ancestors.iter().rev().copied());
    for (base, own, own_name) in shared {
        let observed = starts.observed(base, &reached);
        if observed && base.initializer().is_none() {
            return false;
        }
        if (observed
            || base
                .initializer()
                .is_some_and(|value| !is_constant_node(value)))
            && own.initializer().is_none_or(is_constant_node)
        {
            if own.initializer().is_none()
                || own_name.kind() != Kind::Identifier
                || own.modifier_flags().contains(ModifierFlags::Ambient)
            {
                return false;
            }
            let Some(position) = own_name.global_pos() else {
                return false;
            };
            if !stores.contains(&(class, position)) {
                stores.push((class, position));
            }
        }
    }
    true
}

/// The constructor `class` declares, if any.
fn constructor_of(class: P<Node>) -> Option<P<Node>> {
    class
        .as_class_declaration()
        .members()
        .nodes()
        .iter()
        .copied()
        .find(|member| member.kind() == Kind::Constructor)
}

/// Whether the constructors of `class` can run as the admitted hierarchy runs them: the constructor
/// of a base is a method the classes below call on their instance through `super(...)`, and a
/// class that declares none below a base that does runs it through a constructor the
/// normalization writes. So a class that declares one of its own opens it with `super(...)`, and
/// passes no argument where no constructor above takes any, which nothing would evaluate. The constructor of a class that others
/// extend, and every field initializer of it, reaches only what `this_members_fit` admits: a call
/// an override of a class below would answer runs before that class initialized its fields, which
/// is the order of ECMAScript but not of the layout the classes are given.
fn constructors_fit(
    checker: &mut Checker,
    class: P<Node>,
    ancestors: &[P<Node>],
    descendants: &[P<Node>],
    index: &ByPosition,
    unstarted: &mut Vec<(P<Node>, P<Node>)>,
) -> bool {
    let extends = super::inheritance::extends_clause(class).is_some();
    if let Some(constructor) = constructor_of(class).filter(|_| extends) {
        // The `super(...)` is a statement of the constructor's own block, and nothing before it
        // touches `this`: ECMAScript has no `this` there, which the layout would give a value.
        let statements: Vec<P<Node>> = constructor
            .body()
            .map(|body| body.as_block().statements().nodes().to_vec())
            .unwrap_or_default();
        let is_super_call = |statement: &P<Node>| {
            statement.kind() == Kind::ExpressionStatement
                && statement.expression().is_some_and(|call| {
                    call.kind() == Kind::CallExpression
                        && call.as_call_expression().expression().kind() == Kind::SuperKeyword
                })
        };
        // Why exactly one: a second call throws in ECMAScript, which the layout would not.
        if statements
            .iter()
            .filter(|statement| is_super_call(statement))
            .count()
            != 1
        {
            return false;
        }
        let Some(position) = statements.iter().position(is_super_call) else {
            return false;
        };
        let before_end = statements[position].global_pos();
        if index
            .between(constructor.global_pos(), before_end)
            .any(|node| {
                // A `return` before `super(...)` leaves the object unbuilt, which throws in
                // ECMAScript and would hand back the layout's object here.
                matches!(
                    node.kind(),
                    Kind::ThisKeyword | Kind::SuperKeyword | Kind::ReturnStatement
                )
            })
        {
            return false;
        }
        // The arguments of `super(...)` are the parameters of the base constructor one by one; a
        // tuple spread is expanded by the lowering, as for any call.
        let call = statements[position].expression();
        if let Some(call) = call {
            let arguments = call.arguments();
            if !arguments.is_empty()
                && !ancestors
                    .iter()
                    .any(|ancestor| constructor_of(*ancestor).is_some())
            {
                return false;
            }
        }
    }
    let mut reached = HashSet::new();
    let fits = initialization_fits(
        checker,
        class,
        ancestors,
        descendants,
        (&[], &mut reached),
        index,
    );
    if fits && !reached.is_empty() {
        let starts = FieldStarts::new(ancestors.iter().rev().copied().chain([class]));
        if let Some(field) = starts.unstarted(&reached) {
            unstarted.push((class, field));
        }
    }
    fits
}

/// Keep redeclarations pending in field initializers. Constructor bodies
/// start after those fields and report the declarations they reach.
fn initialization_fits(
    checker: &mut Checker,
    class: P<Node>,
    ancestors: &[P<Node>],
    descendants: &[P<Node>],
    (redeclared, reached): (&[String], &mut HashSet<P<Node>>),
    index: &ByPosition,
) -> bool {
    // The classes whose fields exist while this class's code runs: its own and those above it.
    let mut ready = vec![class];
    ready.extend_from_slice(ancestors);
    // The code a `new` of a class below runs before that class's fields exist: this class's
    // constructor and the initializers of its fields, which run where the normalization writes
    // them, in that constructor.
    let members = class.as_class_declaration().members().nodes();
    // Its parameter properties, which start once every field initializer has run.
    let parameters: Vec<P<Node>> = constructor_of(class)
        .into_iter()
        .flat_map(records::parameter_fields)
        .collect();
    // The constructor body starts after its own declarations.
    let mut walks: Vec<(P<Node>, Vec<String>)> = constructor_of(class)
        .filter(|_| !descendants.is_empty())
        .map(|constructor| (constructor, Vec::new()))
        .into_iter()
        .collect();
    for (index, member) in members.iter().enumerate() {
        if super::method_fields::member_kind(*member) != Kind::PropertyDeclaration
            || member.modifier_flags().contains(ModifierFlags::Static)
        {
            continue;
        }
        let Some(value) = member.initializer() else {
            continue;
        };
        // The fields of this class that have not started when this initializer runs. Why their
        // names: a field declared again is read through the declaration of the class above.
        // Why not the methods: they exist before any initializer runs.
        let pending = members[index..]
            .iter()
            .filter(|later| later.kind() == Kind::PropertyDeclaration)
            .filter(|later| !later.modifier_flags().contains(ModifierFlags::Static))
            .chain(&parameters)
            .filter_map(|later| Some(later.name()?.text().to_string()));
        walks.push((value, pending.chain(redeclared.iter().cloned()).collect()));
    }
    walks.into_iter().all(|(owner, pending)| {
        if !redeclared.is_empty()
            && index
                .within(owner)
                .any(|node| node.kind() == Kind::ReturnStatement)
        {
            return false;
        }
        let mut visited = vec![owner];
        this_members_fit(
            checker,
            owner,
            (&ready, &pending),
            descendants,
            index,
            &mut visited,
            reached,
        )
    })
}

/// Whether nothing the code of `owner` reaches can observe a field ECMAScript has not started.
/// `owner` is the constructor or a field initializer of a class that others extend, or a member
/// that one of them reaches.
///
/// While that code runs, the layout of the object already holds the fields of the classes below,
/// which ECMAScript starts only once this class's constructor has returned, and the `pending`
/// fields of its own class, which start after the initializer that is running. So the code may
/// read and write the other fields of `ready` (its own class and those above it), and call a method or
/// accessor whose own code fits the same way: a call through `this` lands on the declaration of
/// the name in a class of `descendants` as well, one through `super` on the declaration it names.
///
/// Why every other use of `this` and `super` is refused: it hands the object to code this walk
/// does not follow (a function, a local, a container, a text conversion, a test), which can call
/// a method of it, and an override below would read a field of its own class there.
fn this_members_fit(
    checker: &mut Checker,
    owner: P<Node>,
    (ready, pending): (&[P<Node>], &[String]),
    descendants: &[P<Node>],
    index: &ByPosition,
    visited: &mut Vec<P<Node>>,
    fields: &mut HashSet<P<Node>>,
) -> bool {
    let uses: Vec<P<Node>> = index
        .between(owner.global_pos(), owner.global_end())
        .filter(|node| matches!(node.kind(), Kind::ThisKeyword | Kind::SuperKeyword))
        .filter(|node| !another_function_owns(**node, owner))
        .copied()
        .collect();
    for node in uses {
        // `super(...)` runs the constructor of the class above, which is admitted on its own, with
        // the fields of its class and of those above it as the ready ones.
        if is_super_call(node) {
            continue;
        }
        let Some(declarations) = node
            .parent()
            .filter(|access| access.kind() == Kind::PropertyAccessExpression)
            .filter(|access| access.as_property_access_expression().expression() == node)
            .and_then(|access| super::called_body::local_value_symbol(checker, access))
            .map(|symbol| symbol.declarations().to_vec())
            .filter(|declarations| !declarations.is_empty())
        else {
            return false;
        };
        for declaration in declarations {
            // Why not through `super`: it reads the member of the class above, which no later
            // field of this class has replaced yet.
            if node.kind() == Kind::ThisKeyword
                && declaration
                    .name()
                    .is_some_and(|name| pending.iter().any(|later| later == name.text()))
            {
                return false;
            }
            // Why the field of a method field is read first: the layout holds its function from
            // the start, where ECMAScript assigns it with the other fields of its class.
            // A parameter property is a field of the class of its constructor.
            match declaration.kind() {
                Kind::PropertyDeclaration | Kind::Parameter => {
                    let class = if declaration.kind() == Kind::Parameter {
                        declaration
                            .parent()
                            .and_then(|constructor| constructor.parent())
                    } else {
                        declaration.parent()
                    };
                    if !class.is_some_and(|class| ready.contains(&class)) {
                        return false;
                    }
                    fields.insert(declaration);
                    // A field that holds no function of its own runs no code.
                    if super::method_fields::member_kind(declaration) != Kind::MethodDeclaration {
                        continue;
                    }
                }
                Kind::MethodDeclaration | Kind::GetAccessor | Kind::SetAccessor => {}
                _ => return false,
            }
            let mut reached = vec![declaration];
            if node.kind() == Kind::ThisKeyword {
                let Some(name) = declaration.name().map(|name| name.text().to_string()) else {
                    return false;
                };
                // Why the ready classes below the declaring one too: the object may be an instance
                // of any of them, so theirs is the member that runs.
                let below = ready
                    .iter()
                    .position(|class| Some(*class) == declaration.parent())
                    .map_or(&[][..], |declaring| &ready[..declaring]);
                for sub in below.iter().chain(descendants) {
                    for member in sub.as_class_declaration().members().nodes() {
                        if !member.name().is_some_and(|member| member.text() == name) {
                            continue;
                        }
                        // Why a method field of a class that is not ready is refused: the layout
                        // holds its function already, where ECMAScript still runs the member it
                        // overrides.
                        let kind = if ready.contains(sub) {
                            super::method_fields::member_kind(*member)
                        } else {
                            member.kind()
                        };
                        if !matches!(
                            kind,
                            Kind::MethodDeclaration | Kind::GetAccessor | Kind::SetAccessor
                        ) {
                            return false;
                        }
                        reached.push(*member);
                    }
                }
            }
            for member in reached {
                let code = super::method_fields::callable(member);
                if !visited.contains(&code) {
                    visited.push(code);
                    let ready = (ready, pending);
                    if !this_members_fit(checker, code, ready, descendants, index, visited, fields)
                    {
                        return false;
                    }
                }
            }
        }
    }
    true
}

/// Whether a function between `node` and `owner` has a `this` and a `super` of its own: a method
/// of an object literal or a `function` expression is called on whatever its caller gives it,
/// where an arrow keeps the receiver of the code that holds it.
fn another_function_owns(node: P<Node>, owner: P<Node>) -> bool {
    let mut current = node.parent();
    while let Some(parent) = current.filter(|parent| *parent != owner) {
        if tsrs_ast::is_function_like(parent) && parent.kind() != Kind::ArrowFunction {
            return true;
        }
        current = parent.parent();
    }
    false
}

/// The names of the fields and parameter properties `class` declares under the name of an abstract
/// accessor of `kind` of a class it extends. The base's uses of the accessor are calls the class
/// below answers, which `inherit_members` turns into a read or a store of the field. Why only an
/// abstract accessor: an accessor with a body is a method of its class, whose view target the
/// class table answers for each shape.
pub(super) fn accessor_fields(class: P<Node>, ancestors: &[P<Node>], kind: Kind) -> Vec<P<Node>> {
    let (fields, parameters) = records::declared_fields(class);
    let fields: Vec<P<Node>> = fields.iter().filter_map(|field| field.name()).collect();
    let parameters: Vec<P<Node>> = parameters.iter().filter_map(|field| field.name()).collect();
    fields
        .into_iter()
        .chain(parameters)
        .filter(|name| {
            ancestors.iter().any(|ancestor| {
                ancestor
                    .as_class_declaration()
                    .members()
                    .nodes()
                    .iter()
                    .any(|member| {
                        member.kind() == kind
                            && member.modifier_flags().contains(ModifierFlags::Abstract)
                            && member.name().is_some_and(|key| key.text() == name.text())
                    })
            })
        })
        // A class above that declares the field owns the slot, which a redeclaration shares.
        .filter(|name| {
            !ancestors.iter().any(|ancestor| {
                let (fields, parameters) = records::declared_fields(*ancestor);
                let fields: Vec<P<Node>> = fields.iter().filter_map(|field| field.name()).collect();
                let parameters: Vec<P<Node>> =
                    parameters.iter().filter_map(|field| field.name()).collect();
                fields
                    .iter()
                    .chain(&parameters)
                    .any(|above| above.text() == name.text())
            })
        })
        .collect()
}

/// Whether a field of `class` has an initializer that runs code. Such an initializer is written
/// as a statement of the constructor of its class, after the `super(...)` call: the layout starts
/// the fields of a base before the arguments of the `super(...)` call of the class below it, and
/// ECMAScript starts them after.
pub fn runs_field_code(class: P<Node>) -> bool {
    class.members().iter().any(|member| {
        super::method_fields::member_kind(*member) == Kind::PropertyDeclaration
            && !member.modifier_flags().contains(ModifierFlags::Static)
            && member
                .initializer()
                .is_some_and(|value| !is_constant_node(value))
    })
}

/// Whether an instance field of `class` may hold no object or function: its type allows `null` or
/// `undefined` beside one, which no literal of a ready layout can stand for.
pub fn has_absent_object_field(checker: &mut Checker, class: P<Node>) -> bool {
    class.members().iter().any(|member| {
        if member.kind() != Kind::PropertyDeclaration
            || member
                .modifier_flags()
                .intersects(ModifierFlags::Static | ModifierFlags::Ambient)
        {
            return false;
        }
        let Some(name) = member.name() else {
            return false;
        };
        let Some(symbol) = checker.get_symbol_at_location_exported(name) else {
            return false;
        };
        let ty = crate::check::element_types::symbol_type(checker, symbol);
        let present = checker.get_non_nullable_type(ty);
        present != ty && present.flags().intersects(TypeFlags::Object)
    })
}

/// Whether an initializer that runs code names something its constructor declares: written as a
/// statement of that constructor it would read the declaration, not what its own scope names.
fn initializers_name_constructor_locals(class: P<Node>, index: &ByPosition) -> bool {
    let Some(constructor) = constructor_of(class) else {
        return false;
    };
    let declared: Vec<String> = index
        .within(constructor)
        .filter(|node| node.kind() == Kind::Identifier)
        .filter(|node| {
            node.parent().is_some_and(|parent| {
                parent.name() == Some(**node)
                    && matches!(
                        parent.kind(),
                        Kind::Parameter
                            | Kind::VariableDeclaration
                            | Kind::FunctionDeclaration
                            | Kind::ClassDeclaration
                            | Kind::BindingElement
                    )
            })
        })
        .map(|node| node.text().to_string())
        .collect();
    if declared.is_empty() {
        return false;
    }
    class
        .members()
        .iter()
        .filter(|member| {
            super::method_fields::member_kind(**member) == Kind::PropertyDeclaration
                && !member.modifier_flags().contains(ModifierFlags::Static)
        })
        .filter_map(|member| {
            member
                .initializer()
                .filter(|value| !is_constant_node(*value))
        })
        .any(|value| {
            index.within(value).any(|node| {
                node.kind() == Kind::Identifier
                    && !is_a_name(*node)
                    && declared.contains(&node.text().to_string())
            })
        })
}

/// The checked declarations of a property's read and write accessors. Every view
/// question derives its contract from this same pair, or from neither for ordinary members.
#[derive(Clone, Copy)]
struct AccessorPair {
    getter: Option<P<Node>>,
    setter: Option<P<Node>>,
}

impl AccessorPair {
    fn of(declarations: &[P<Node>]) -> Self {
        Self {
            getter: declarations
                .iter()
                .copied()
                .find(|declaration| declaration.kind() == Kind::GetAccessor),
            setter: declarations
                .iter()
                .copied()
                .find(|declaration| declaration.kind() == Kind::SetAccessor),
        }
    }

    /// Whether there are no accessors, a getter alone, or an annotated pair of one type.
    /// The view then gives the property one field type; a setter alone or a pair that
    /// disagrees has none.
    fn has_one_type(self, checker: &mut Checker) -> bool {
        match (self.getter, self.setter) {
            (None, None) => true,
            (None, Some(_)) => false,
            (Some(_), None) => true,
            (Some(getter), Some(setter)) => {
                let [parameter] = setter.parameters() else {
                    return false;
                };
                if parameter.type_node().is_none() || getter.type_node().is_none() {
                    return false;
                }
                let written = crate::check::element_types::type_at(checker, *parameter);
                let read = crate::check::element_types::type_at(checker, getter);
                written == read
            }
        }
    }

    /// A getter, or an annotated setter with one shared type or a scalar write carrier,
    /// can be served by the existing accessor contract.
    fn is_served(self, checker: &mut Checker, one_type: bool) -> bool {
        self.setter.is_none_or(|setter| {
            one_type
                || matches!(setter.parameters(), [parameter] if parameter.type_node().is_some()
                && {
                    let ty = crate::check::element_types::type_at(checker, *parameter);
                    // Why without `undefined`: a setter alone may take it, and the view's member
                    // then carries it beside the scalar.
                    let ty = checker.get_non_nullable_type(ty);
                    ty.flags().intersects(TypeFlags::Number | TypeFlags::String | TypeFlags::Boolean)
                })
        })
    }
}

/// Whether a view can carry the property, through the checked accessor pair when it has one.
pub(super) fn accessor_pair_is_served(checker: &mut Checker, declarations: &[P<Node>]) -> bool {
    let pair = AccessorPair::of(declarations);
    let one_type = pair.has_one_type(checker);
    pair.is_served(checker, one_type)
}

/// Whether a member access can use the existing view accessor contract. Ordinary members
/// are not accessors; their write rules remain with their existing owner.
pub(super) fn accessor_use_is_served(
    checker: &mut Checker,
    declarations: &[P<Node>],
    access: P<Node>,
) -> bool {
    let pair = AccessorPair::of(declarations);
    if pair.getter.is_none() && pair.setter.is_none() {
        return true;
    }
    if super::value_flow::write_of(access).is_some_and(|write| write.deletes) {
        return false;
    }
    let one_type = pair.has_one_type(checker);
    pair.is_served(checker, one_type) && (one_type || mismatched_accessor_use_fits(access))
}

/// Whether the property access `access` is a use of an accessor pair of two types, or of a setter
/// alone, that a view serves: a plain `=` write, or a read (of a setter alone it is `undefined`).
/// Why not an update: it reads one type and writes the other.
fn mismatched_accessor_use_fits(access: P<Node>) -> bool {
    super::value_flow::write_of(access)
        .is_none_or(|write| !write.deletes && !write.reads && write.is_direct())
}

/// Whether `node` is the `super` of a statement `super(...);` of a constructor's own block.
fn is_super_call(node: P<Node>) -> bool {
    let Some(call) = node
        .parent()
        .filter(|call| call.kind() == Kind::CallExpression)
        .filter(|call| call.as_call_expression().expression() == node)
    else {
        return false;
    };
    let Some(statement) = call
        .parent()
        .filter(|statement| statement.kind() == Kind::ExpressionStatement)
    else {
        return false;
    };
    statement.parent().is_some_and(|block| {
        block.kind() == Kind::Block
            && block
                .parent()
                .is_some_and(|constructor| constructor.kind() == Kind::Constructor)
    })
}

/// Whether the field `node.name` reads is declared after the field whose initializer holds
/// `node`, in the same class. Why not: a literal on the later field stays on the layout, which
/// the earlier initializer would read where ECMAScript has not started the field yet.
fn reads_a_later_field(checker: &mut Checker, node: P<Node>) -> bool {
    let Some(access) = node
        .parent()
        .filter(|parent| parent.kind() == Kind::PropertyAccessExpression)
    else {
        return false;
    };
    let mut holder = node.parent();
    while let Some(parent) = holder {
        if parent.kind() == Kind::PropertyDeclaration {
            break;
        }
        holder = parent.parent();
    }
    let Some(holder) = holder else {
        return false;
    };
    super::called_body::local_value_symbol(checker, access).is_some_and(|symbol| {
        symbol.declarations().iter().any(|declaration| {
            super::method_fields::member_kind(*declaration) == Kind::PropertyDeclaration
                && declaration.parent() == holder.parent()
                && declaration.pos() >= holder.pos()
        })
    })
}

/// Whether the member `node.name` reads is a field: a method or an accessor runs code that needs
/// the receiver published, which the constructor cannot do while a field is still unwritten.
fn reads_a_field(checker: &mut Checker, node: P<Node>) -> bool {
    let Some(access) = node
        .parent()
        .filter(|parent| parent.kind() == Kind::PropertyAccessExpression)
    else {
        return false;
    };
    super::called_body::declared_symbol(checker, access).is_some_and(|symbol| {
        !symbol.declarations().is_empty()
            && symbol.declarations().iter().all(|declaration| {
                matches!(
                    declaration.kind(),
                    Kind::PropertyDeclaration | Kind::Parameter
                )
            })
    })
}
