//! A runtime choice is one ordinary project object, including across a return.
//! It is private to the checked storage and never substitutes for the source in
//! identity comparisons. Only the selected arm is iterated, by the normal
//! consumer, so the object's reference outlives a reassignment of the slot.
use super::*;
use value_flow::Sink;

#[derive(Clone)]
pub(super) struct Join {
    declaration: P<Node>,
    returns: bool,
    element: String,
    item: P<Type>,
    inputs: Vec<(P<Node>, IterableCarrierKind)>,
}

fn projectable(candidate: &IterableCandidate) -> bool {
    !candidate.returns
        || matches!(
            candidate.declaration.kind(),
            Kind::FunctionDeclaration | Kind::MethodDeclaration
        )
}

struct Transport {
    annotations: Vec<P<Node>>,
    inputs: Vec<(P<Node>, IterableCarrierKind)>,
    reads: Vec<P<Node>>,
    selected: HashSet<P<Node>>,
}

struct Arm {
    kind: IterableCarrierKind,
    field: &'static str,
    ty: String,
    empty: String,
}

fn scalar(checker: &mut Checker, ty: P<Type>) -> Option<&'static str> {
    if ty == checker.get_number_type() {
        Some("number")
    } else if ty == checker.get_string_type() {
        Some("string")
    } else if ty == checker.get_boolean_type() {
        Some("boolean")
    } else {
        None
    }
}

impl Join {
    fn accepts(&self, checker: &mut Checker, kind: IterableCarrierKind, args: &[P<Type>]) -> bool {
        use IterableCarrierKind::{Array, Map, Set, Text};
        match kind {
            Array => args == [self.item],
            Set => !arrays::is_fixed_tuple(self.item) && args == [self.item],
            Text => self.item == checker.get_string_type(),
            Map => {
                arrays::is_fixed_tuple(self.item)
                    && crate::type_arguments(checker, self.item) == args
            }
        }
    }

    fn arms(
        &self,
        checker: &mut Checker,
        inputs: &[(P<Node>, IterableCarrierKind)],
    ) -> Option<Vec<Arm>> {
        use IterableCarrierKind::{Array, Map, Set, Text};
        let element = &self.element;
        let mut arms = Vec::new();
        // Only trailing defaults can spell constructor names at the
        // authenticated module scope. A local write may shadow either name.
        for kind in [Array, Text, Set, Map] {
            if !inputs.iter().any(|&(_, k)| k == kind) {
                continue;
            }
            let (field, ty, empty) = match kind {
                Array => ("items", format!("readonly {element}[]"), "[]".to_owned()),
                Text => ("text", "string".to_owned(), "''".to_owned()),
                Set => (
                    "values",
                    format!("ReadonlySet<{element}>"),
                    format!("new Set<{element}>()"),
                ),
                Map => {
                    let [key, value] = crate::type_arguments(checker, self.item) else {
                        return None;
                    };
                    let pair = format!("{}, {}", scalar(checker, *key)?, scalar(checker, *value)?);
                    (
                        "entries",
                        format!("ReadonlyMap<{pair}>"),
                        format!("new Map<{pair}>()"),
                    )
                }
            };
            arms.push(Arm {
                kind,
                field,
                ty,
                empty,
            });
        }
        Some(arms)
    }

    pub(super) fn new(
        checker: &mut Checker,
        candidate: &IterableCandidate,
        carriers: &[IterableCarrier],
        inputs: Vec<(P<Node>, IterableCarrierKind)>,
    ) -> Option<Self> {
        use IterableCarrierKind::{Array, Text};

        let array = carriers
            .iter()
            .find(|(kind, _, _)| *kind == Array)
            .map(|(_, args, _)| args[0]);
        let item = match array {
            Some(item) => item,
            None if carriers.iter().any(|(kind, _, _)| *kind == Text) => checker.get_string_type(),
            None => return None,
        };
        let element = if arrays::is_fixed_tuple(item) {
            let [key, value] = crate::type_arguments(checker, item) else {
                return None;
            };
            let entry = format!("[{}, {}]", scalar(checker, *key)?, scalar(checker, *value)?);
            if item.target()?.as_tuple_type().is_readonly() {
                format!("(readonly {entry})")
            } else {
                entry
            }
        } else {
            scalar(checker, item)?.to_owned()
        };
        if !projectable(candidate) {
            return None;
        }
        let join = Self {
            declaration: candidate.declaration,
            returns: candidate.returns,
            element,
            item,
            inputs,
        };
        carriers
            .iter()
            .all(|(kind, args, _)| join.accepts(checker, *kind, args))
            .then_some(join)
    }

    fn transport(
        &self,
        checker: &mut Checker,
        host: &HostRegistry,
        written: &[P<Node>],
        facts: &Facts,
    ) -> Option<Transport> {
        let mut slots: Vec<_> = facts
            .joins
            .iter()
            .filter(|j| j.item == self.item)
            .map(|j| (j.declaration, j.returns))
            .collect();
        let mut inputs: Vec<_> = facts
            .joins
            .iter()
            .filter(|j| j.item == self.item)
            .flat_map(|j| j.inputs.iter().copied())
            .collect();
        let mut reads = Vec::new();
        let mut selected = HashSet::default();
        let mut forwarding = HashSet::default();
        let mut annotations = Vec::new();
        let mut pending = HashMap::default();
        for candidate in &facts.forwarding {
            for &source in &candidate.sources {
                pending.insert(source, candidate);
            }
        }
        let mut admitted = HashSet::default();
        let mut calls = CalledBodies::default();
        // Every incoming edge must be accounted for before a forwarding
        // declaration can share this layout. An unknown caller cannot supply it.
        while let Some((declaration, returns)) = slots.pop() {
            if let Some(annotation) = declaration.type_node() {
                annotations.push(annotation);
            }
            // This inventory includes write targets. Sources already accounted for
            // those writes, but consuming an assignment result would leak the box.
            for reference in value_flow::constant_reads(checker, written, declaration)? {
                if let Some(write) = value_flow::write_of(reference) {
                    if declaration.type_node().is_none()
                        || write.reads
                        || !value_flow::unused_preserves_opaque_reference(write.node)
                    {
                        return None;
                    }
                    continue;
                }
                let read = if returns {
                    let Sink::Callee(call) = value_flow::sink(reference) else {
                        return None;
                    };
                    if call.kind() != Kind::CallExpression
                        || calls.of(checker, written, call) != Some(declaration)
                    {
                        return None;
                    }
                    call
                } else {
                    reference
                };

                let read = crate::wrappers::outer(read, crate::wrappers::PARENTHESES);
                if let Sink::Initializes(alias) = value_flow::sink(read)
                    && alias.type_node().is_none()
                    && tsrs_ast::is_variable_declaration(alias)
                    && alias.name()?.kind() == Kind::Identifier
                {
                    slots.push((alias, false));
                    forwarding.insert(read);
                }
                selected.insert(read);
                reads.push(read);
                let Some(candidate) = pending.get(&read) else {
                    continue;
                };
                let d = candidate.declaration;
                if admitted.contains(&d) {
                    continue;
                }
                let ty = checker.get_type_at_location(d.type_node()?);
                let forwarded = *iterable_arguments(checker, host, ty)?.first()?;
                if forwarded != self.item
                    && !(arrays::is_fixed_tuple(forwarded)
                        && forwarded.target()?.as_tuple_type().is_readonly()
                        && arrays::is_fixed_tuple(self.item)
                        && crate::type_arguments(checker, forwarded)
                            == crate::type_arguments(checker, self.item))
                {
                    return None;
                }
                let mut concrete = Vec::new();
                let mut ready = true;
                for &x in &candidate.sources {
                    if selected.contains(&x) {
                        continue;
                    }
                    let ty = checker.get_type_at_location(x);
                    let Some((kind, args, _)) = iterable_carrier(checker, host, ty) else {
                        ready = false;
                        break;
                    };
                    if !self.accepts(checker, kind, &args) {
                        return None;
                    }
                    concrete.push((x, kind));
                }
                if !ready {
                    continue;
                }
                if tsrs_ast::is_parameter_declaration(d) {
                    let incoming: Vec<_> = candidate
                        .sources
                        .iter()
                        .map(|x| Some((x.parent()?, ())))
                        .collect::<Option<_>>()?;
                    closed_calls(checker, written, d, &incoming)?;
                }
                if !projectable(candidate) {
                    return None;
                }
                admitted.insert(d);
                inputs.extend(concrete);
                forwarding.extend(candidate.sources.iter().copied());
                slots.push((d, candidate.returns));
            }
        }
        reads.retain(|r| !forwarding.contains(r));
        Some(Transport {
            annotations,
            inputs,
            reads,
            selected,
        })
    }

    pub(super) fn project(
        &self,
        checker: &mut Checker,
        host: &HostRegistry,
        source: &str,
        written: &[P<Node>],
        facts: &Facts,
    ) -> Option<SeparateCalls> {
        let span = |node: P<Node>| {
            Some(
                tsrs_scanner::skip_trivia(source, node.global_pos()?) as usize
                    ..node.global_end()? as usize,
            )
        };
        let mut edits = crate::edit_set::EditSet::new();
        let mut names: HashSet<_> = written
            .iter()
            .filter(|node| node.kind() == Kind::Identifier)
            .map(|n| n.text().to_owned())
            .collect();
        let mut fresh = |stem: &str| {
            let mut name = format!("__tu_{stem}");
            while !names.insert(name.clone()) {
                name.push('_');
            }
            name
        };
        let carrier = fresh("IterableChoice");
        let local = fresh("selected");
        let Transport {
            annotations,
            inputs,
            reads,
            selected,
        } = self.transport(checker, host, written, facts)?;
        for annotation in annotations {
            edits.replace(span(annotation)?, carrier.clone());
        }
        let arms = self.arms(checker, &inputs)?;
        let (first, rest) = arms.split_first()?;
        let (tag_field, tag_type) = match rest {
            [arm] => (
                match arm.kind {
                    IterableCarrierKind::Set => "useSet",
                    IterableCarrierKind::Map => "useMap",
                    IterableCarrierKind::Text => "useText",
                    IterableCarrierKind::Array => return None,
                },
                "boolean",
            ),
            _ => ("tag", "number"),
        };
        let branches: Vec<_> = rest
            .iter()
            .enumerate()
            .map(|(index, arm)| {
                let test = if rest.len() == 1 {
                    tag_field.to_owned()
                } else {
                    format!("{tag_field} === {}", index + 1)
                };
                (test, arm)
            })
            .collect();
        for (input, kind) in inputs {
            let range = span(input)?;
            let tag = arms.iter().position(|arm| arm.kind == kind)?;
            let mut args = if rest.len() == 1 {
                format!("{}, ", tag != 0)
            } else {
                format!("{tag}, ")
            };
            for arm in &arms[..tag] {
                args.push_str(&arm.empty);
                args.push_str(", ");
            }
            edits.insert(range.start, format!("new {carrier}({args}("));
            edits.insert(range.end, "))");
        }
        let mut loops = Vec::new();
        let mut copies = 0;
        let mut copy_array = false;
        let mut copy_set = false;
        let mut length = source.len();
        let mut compared = HashSet::default();
        let mut helpers = String::new();
        let mut functions = HashMap::default();
        for read in reads {
            let range = span(read)?;
            let expression = source.get(range.clone())?;
            match value_flow::sink(read) {
                Sink::Compared => {
                    let comparison = read.parent()?;
                    if !compared.insert(comparison) {
                        continue;
                    }
                    let binary = comparison.as_binary_expression();
                    let other = value_flow::compared_with(read)?;
                    let left = binary.left() == read;
                    let (negate, loose) = match binary.operator_token().kind() {
                        Kind::EqualsEqualsToken => (false, true),
                        Kind::ExclamationEqualsToken => (true, true),
                        Kind::EqualsEqualsEqualsToken => (false, false),
                        Kind::ExclamationEqualsEqualsToken => (true, false),
                        _ => return None,
                    };
                    // Loose equality with text can invoke object coercion.
                    if loose && arms.iter().any(|arm| arm.kind == IterableCarrierKind::Text) {
                        return None;
                    }
                    let (ty, test) = if selected.contains(&other) {
                        let mut same = format!("a.{} === b.{}", first.field, first.field);
                        for (test, arm) in branches.iter().rev() {
                            let field = arm.field;
                            same = format!("a.{test} ? a.{field} === b.{field} : {same}");
                        }
                        (
                            carrier.clone(),
                            format!("a.{tag_field} === b.{tag_field} && ({same})"),
                        )
                    } else {
                        let ty = checker.get_type_at_location(other);
                        let (kind, args, _) = iterable_carrier(checker, host, ty)?;
                        if !self.accepts(checker, kind, &args) {
                            return None;
                        }
                        let index = arms.iter().position(|arm| arm.kind == kind)?;
                        let arm = &arms[index];
                        let active = if rest.len() == 1 {
                            format!("{}a.{tag_field}", if index == 0 { "!" } else { "" })
                        } else {
                            format!("a.{tag_field} === {index}")
                        };
                        (arm.ty.clone(), format!("{active} && a.{} === b", arm.field))
                    };
                    // A call evaluates both operands once, in source order, even
                    // when the tags alone determine the answer.
                    let params = if left {
                        format!("a: {carrier}, b: {ty}")
                    } else {
                        format!("b: {ty}, a: {carrier}")
                    };
                    let name = functions.entry(params.clone()).or_insert_with(|| {
                        let name = fresh("sameSource");
                        helpers.push_str(&format!(
                            "function {name}({params}): boolean {{ return {test}; }}\n"
                        ));
                        name
                    });
                    let op = if negate { "!" } else { "" };
                    let outer = span(comparison)?;
                    edits.insert(outer.start, format!("({op}{name}("));
                    edits.replace(span(binary.operator_token())?, ",");
                    edits.insert(outer.end, "))");
                }
                Sink::Iterated(statement)
                    if statement.kind() == Kind::ForOfStatement
                        && statement
                            .as_for_in_or_of_statement()
                            .await_modifier()
                            .is_none()
                        && statement.as_for_in_or_of_statement().expression() == read
                        && statement.parent()?.kind() != Kind::LabeledStatement =>
                {
                    let outer = span(statement)?;
                    length = length.checked_add(outer.len().checked_mul(rest.len())?)?;
                    copies += u32::try_from(rest.len()).ok()?;
                    if length >= crate::site::MAX_INSTANCE_TEXT
                        || copies > crate::site::MAX_INSTANCES
                    {
                        return None;
                    }
                    loops.push((outer, range));
                }
                Sink::Spread(spread)
                    if spread.expression() == Some(read)
                        && matches!(
                            spread.parent()?.kind(),
                            Kind::ArrayLiteralExpression | Kind::CallExpression
                        ) =>
                {
                    copy_array = true;
                    edits.replace(range, format!("({expression}).copyArray()"));
                }
                Sink::Argument(call) if call.arguments() == [read] => {
                    if call.kind() == Kind::CallExpression
                        && super::super::set_iterators::is_array_from_call(
                            checker,
                            call,
                            &host.library.array_from_signatures,
                            host.core.array_constructor_symbol,
                        )
                    {
                        copy_array = true;
                        edits.replace(span(call)?, format!("({expression}).copyArray()"));
                    } else if host
                        .library
                        .sets
                        .declared_constructor(checker, call)
                        .is_some()
                    {
                        copy_set = true;
                        edits.replace(span(call)?, format!("({expression}).copySet()"));
                    } else {
                        return None;
                    }
                }
                _ => return None,
            }
        }
        // Only the collection names used in the generated class need to
        // resolve to library declarations in its scope.
        let root = tsrs_ast::get_source_file_of_node(self.declaration)?.as_node();
        for (kind, target, readonly) in [
            (
                IterableCarrierKind::Set,
                host.core.set_target,
                host.core.readonly_set_target,
            ),
            (
                IterableCarrierKind::Map,
                host.core.map_target,
                host.core.readonly_map_target,
            ),
        ] {
            let held = arms.iter().any(|arm| arm.kind == kind);
            if held || (copy_set && kind == IterableCarrierKind::Set) {
                let symbol = target?.symbol()?;
                for space in [SymbolFlags::Value, SymbolFlags::Type] {
                    if checker.resolve_name_exported(symbol.name(), root, space, false)
                        != Some(symbol)
                    {
                        return None;
                    }
                }
                if held {
                    let symbol = readonly?.symbol()?;
                    if checker.resolve_name_exported(symbol.name(), root, SymbolFlags::Type, false)
                        != Some(symbol)
                    {
                        return None;
                    }
                }
            }
        }
        // Keep the original body and edits in the fallback arm. Inner loops and
        // writes must already be projected when copying the other bodies.
        loops.sort_by_key(|(outer, _)| outer.len());
        for (outer, range) in loops {
            let expression = source.get(range.clone())?;
            let prefix = source.get(outer.start..range.start)?;
            let tail = edits.apply_within(source, range.end..outer.end).ok()?;
            length = length.checked_add(tail.len().checked_mul(rest.len())?)?;
            if length >= crate::site::MAX_INSTANCE_TEXT {
                return None;
            }
            let mut head = format!("{{const {local} = {expression}; ");
            for (test, arm) in &branches {
                let field = arm.field;
                head.push_str(&format!(
                    "if ({local}.{test}) {{ {prefix}{local}.{field}{tail}\n}} else "
                ));
            }
            head.push_str(&format!("{{ {prefix}{local}.{}", first.field));
            edits.replace(outer.start..range.end, head);
            edits.insert(outer.end, "\n} }");
        }
        let class = self.class(
            &carrier,
            &arms,
            &branches,
            (tag_field, tag_type),
            (copy_array, copy_set),
        );
        edits.insert(0, format!("{class}{helpers}\n"));
        let text = edits.apply(source).ok()?;
        (text.len() < crate::site::MAX_INSTANCE_TEXT).then_some(SeparateCalls {
            text,
            copies: copies.max(1),
            bound_factories: Vec::new(),
            mixed_iterable_carriers: vec![carrier],
        })
    }

    fn class(
        &self,
        carrier: &str,
        arms: &[Arm],
        branches: &[(String, &Arm)],
        (tag_field, tag_type): (&str, &str),
        (copy_array, copy_set): (bool, bool),
    ) -> String {
        let first = &arms[0];
        let t = &self.element;
        let mut fields = String::new();
        let mut params = String::new();
        let mut init = String::new();
        let mut methods = String::new();
        for (index, arm) in arms.iter().enumerate() {
            let Arm {
                field, ty, empty, ..
            } = arm;
            fields.push_str(&format!("\n    readonly {field}: {ty};"));
            params.push_str(&format!(", {field}: {ty}"));
            if index > 0 {
                params.push_str(&format!(" = {empty}"));
            }
            init.push_str(&format!("\n        this.{field} = {field};"));
        }
        if copy_array {
            methods.push_str(&format!("\n    copyArray(): {t}[] {{\n"));
            for (test, arm) in branches {
                let field = arm.field;
                // Map yields a fresh pair. Construct it in the destination
                // layout, since a readonly pair can have a different record
                // representation. Array iteration must keep each original pair.
                if arm.kind == IterableCarrierKind::Map {
                    methods.push_str(&format!(
                        r#"        if (this.{test}) {{
            const out: {t}[] = [];
            for (const [k, v] of this.{field}) out.push([k, v]);
            return out;
        }}
"#
                    ));
                } else {
                    methods.push_str(&format!(
                        "        if (this.{test}) return [...this.{field}];\n"
                    ));
                }
            }
            methods.push_str(&format!(
                "        return [...this.{}];\n    }}\n",
                first.field
            ));
        }
        if copy_set {
            methods.push_str(&format!(
                "\n    copySet(): Set<{t}> {{\n        const out = new Set<{t}>();\n        "
            ));
            for (test, arm) in branches {
                let field = arm.field;
                methods.push_str(&format!("if (this.{test}) {{\n            for (const v of this.{field}) out.add(v);\n        }} else "));
            }
            methods.push_str(&format!("{{\n            for (const v of this.{}) out.add(v);\n        }}\n        return out;\n    }}\n", first.field));
        }
        format!(
            r#"
class {carrier} {{
    readonly {tag_field}: {tag_type};{fields}
    constructor(tag: {tag_type}{params}) {{
        this.{tag_field} = tag;{init}
    }}
    {methods}
}}
"#
        )
    }
}
