//! A bound function owns the values evaluated when bind runs. Give those
//! values ordinary factory parameters: a closure over the caller's mutable
//! variables would instead observe subsequent assignments.
use super::*;
use crate::check::type_projection::PrintableType;
use crate::files::GlobalPosition as _;

pub(super) struct Bound {
    pub operand: P<Node>,
    pub target: P<Node>,
    pub steps: Vec<(P<Node>, InvocationStep)>,
    pub domain: CallDomain,
    pub result: P<Type>,
}

fn scalar(checker: &mut Checker, ty: P<Type>) -> Option<&'static str> {
    match PrintableType::checked(checker, ty)? {
        PrintableType::Number => Some("number"),
        PrintableType::String => Some("string"),
        PrintableType::Boolean => Some("boolean"),
        _ => None,
    }
}

impl Bound {
    fn factory(
        &self,
        checker: &mut Checker,
        source: &str,
        name: &str,
        shapes: Shapes<'_>,
        edits: &mut crate::edit_set::EditSet<'_>,
    ) -> Option<()> {
        let start =
            |node: P<Node>| Some(tsrs_scanner::skip_trivia(source, node.global_pos()?) as usize);
        let text = |node: P<Node>| source.get(start(node)?..node.global_end()? as usize);
        let result = if self.result.flags() == TypeFlags::Void {
            "void"
        } else {
            scalar(checker, self.result)?
        };
        let mut signature = Vec::new();
        let mut captures = Vec::new();
        let mut actuals = vec![text(self.operand)?.to_owned()];
        let mut forwarded = Vec::new();

        let mut position = 0;
        let mut invoke = "target";
        let params = self
            .domain
            .arguments
            .iter()
            .enumerate()
            .map(|(i, part)| {
                let Part::Type(ty) = part else { return None };
                Some(format!("p{i}: {}", scalar(checker, *ty)?))
            })
            .collect::<Option<Vec<_>>>()?;
        for (index, &(member, step)) in self.steps.iter().enumerate() {
            let call = member.parent()?;
            let (&receiver, args) = call
                .as_call_expression()
                .arguments()
                .nodes()
                .split_first()?;
            if step.forward_receiver {
                let ty = self.domain.receiver?;
                let PrintableType::RootClass(class) =
                    PrintableType::source_class(checker, source, ty, shapes)?
                else {
                    return None;
                };
                let class = class.home().name();
                signature.push(format!("this: {class}"));
                captures.push(format!("receiver: {class}"));
                actuals.push(text(receiver)?.to_owned());
                forwarded.push("receiver".to_owned());
                invoke = "target.call";
            } else if step.receiver_before.is_some() {
                // A later bind still evaluates its receiver, but does not
                // retain it. Keep that evaluation in its own argument slot.
                captures.push(format!("discard{index}: number"));
                actuals.push(format!("(void ({}), 0)", text(receiver)?));
            }
            for &arg in args {
                actuals.push(text(arg)?.to_owned());
                captures.push(params.get(position)?.clone());
                position += 1;
            }
        }
        signature.extend_from_slice(&params);

        forwarded.extend((0..params.len()).map(|i| format!("p{i}")));
        captures.insert(0, format!("target: ({}) => {result}", signature.join(", ")));
        let remaining = params[position..].join(", ");
        let declaration = format!(
            "\nfunction {name}({}): ({remaining}) => {result} {{ return ({remaining}): {result} => {invoke}({}); }}\n",
            captures.join(", "),
            forwarded.join(", ")
        );
        let end = self.target.global_end()? as usize;
        edits.replace(
            start(self.operand)?..end,
            format!("{name}({})", actuals.join(", ")),
        );
        edits.insert(source.len(), declaration);
        Some(())
    }
}

pub(super) type Shapes<'a> = &'a [(P<Node>, P<Type>, crate::hir::ShapeId)];

pub(super) fn record_targets(
    input: &crate::check::source::SourceInventory<'_>,
    generated: &GeneratedNames,
    facts: &mut FunctionTagFacts,
) {
    if generated.bound_factories.is_empty() {
        return;
    }
    for &function in &input.function_declarations {
        if let Some(name) = function.name()
            && generated.bound_factories.contains(name.text())
            && let Some(target) = function
                .parameters()
                .first()
                .and_then(|parameter| parameter.name())
            && let Some(start) = target.global_pos()
        {
            facts
                .bound_targets
                .insert(crate::site::InstancePosition::authored(
                    tsrs_scanner::skip_trivia(input.text, start),
                ));
        }
    }
}
pub(super) fn factories(
    checker: &mut Checker,
    input: &crate::check::source::SourceInventory<'_>,
    shapes: Shapes<'_>,
    mut stored: Vec<Bound>,
) -> Option<SeparateCalls> {
    let source = input.text;
    let mut names: HashSet<_> = input
        .written_nodes
        .iter()
        .filter(|n| n.kind() == Kind::Identifier)
        .map(|n| n.text().to_owned())
        .collect();
    let mut edits = crate::edit_set::EditSet::new();
    stored.sort_by_key(|b| b.operand.pos());
    let mut end = None;
    let mut bound_factories = Vec::new();
    for binding in stored {
        if end.is_some_and(|end| binding.operand.pos() < end) {
            continue;
        }
        let mut name = format!("__bound{}", bound_factories.len());
        while !names.insert(name.clone()) {
            name.push('_');
        }
        binding.factory(checker, source, &name, shapes, &mut edits)?;
        end = Some(binding.target.end());
        bound_factories.push(name);
    }
    let text = edits.apply(source).ok()?;
    (text.len() < crate::site::MAX_INSTANCE_TEXT).then_some(SeparateCalls {
        text,
        copies: bound_factories.len() as u32,
        bound_factories,
        mixed_iterable_carriers: Vec::new(),
    })
}
