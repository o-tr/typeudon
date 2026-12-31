//! Checked direct flow conditions and their actual lexical dependencies. This
//! is the shared condition-path authority for capture and member proofs.
use super::*;
use crate::files::GlobalPosition as _;
use tsrs_ast::{FlowFlags, FlowNode};

pub struct FlowAuthority<'a> {
    pub assigned: &'a HashSet<P<Node>>,
    pub inert: &'a dyn Fn(&mut Checker, P<Node>) -> bool,
}

/// A data-flow node for a plain unrelated declaration is transparent to this
/// immutable identifier. Writes, branch joins, assertions and loop flow remain
/// opaque. The checker supplies the condition and narrowed type; this walk only
/// compares actual identities and uses the shared call-flow authority.
pub fn unrelated_declaration(
    checker: &mut Checker,
    flow: P<FlowNode>,
    captured: P<Symbol>,
) -> Option<P<FlowNode>> {
    if !flow.flags().intersects(FlowFlags::Assignment) {
        return None;
    }
    let declaration = flow.node()?;
    if declaration.kind() != Kind::VariableDeclaration
        || declaration.parent()?.parent()?.kind() != Kind::VariableStatement
    {
        return None;
    }
    let name = declaration
        .name()
        .filter(|name| name.kind() == Kind::Identifier)?;
    (checker.symbol_at(name)? != captured)
        .then(|| flow.antecedent())
        .flatten()
}

/// The declaration fixes the nearest condition. A direct invocation must
/// reach that exact flow node, even when a nearer condition is independent.
pub fn preceding_condition(
    checker: &mut Checker,
    flow: P<FlowNode>,
    captured: P<Symbol>,
    authority: &FlowAuthority<'_>,
    target: Option<P<FlowNode>>,
) -> Option<P<FlowNode>> {
    preceding_matching_condition(
        checker,
        flow,
        captured,
        authority,
        |_, condition| target.is_none_or(|wanted| wanted == condition),
        entry_preserving_edge,
    )
}

/// A selected direct invocation may cross an entirely independent nested
/// test, but an independent term of the same compound guard must retain
/// that guard's actual final flow edge. Held allocations keep their own
/// nearest-condition placement proof.
pub fn preceding_invocation_condition(
    checker: &mut Checker,
    flow: P<FlowNode>,
    captured: P<Symbol>,
    authority: &FlowAuthority<'_>,
) -> Option<P<FlowNode>> {
    bounded_condition_edge(
        checker,
        flow,
        captured,
        authority,
        |_, _| ConditionSelection::NearestDependent,
        entry_preserving_edge,
        |_, _| false,
    )
}

/// Calls with an exact non-narrowing checked contract preserve the immutable
/// reader's entry. The independent source-binding proof is established by the
/// callers of this flow walk; executing a call is not assumed effect-free.
fn entry_preserving_edge(
    checker: &mut Checker,
    edge: P<FlowNode>,
    symbol: P<Symbol>,
) -> Option<P<FlowNode>> {
    if edge.flags().intersects(FlowFlags::Call)
        && super::super::declared_types::transparent_call_flow(checker, edge.node()?)
    {
        edge.antecedent()
    } else {
        unrelated_declaration(checker, edge, symbol)
    }
}

/// Either authenticate an exact edge or find the nearest condition that
/// the shared dependency proof cannot establish to be independent.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ConditionSelection {
    Match,
    Continue,
    NearestDependent,
}

/// A bounded direct condition path. An intervening condition must be code-free
/// and independent of the actual binding, and a join/back edge is never a
/// proof. The caller supplies the non-condition flow policy appropriate for
/// its own already-authenticated source identity. A caller may additionally
/// authenticate a condition that mentions the binding through
/// `verified_condition`, which receives the condition expression only after
/// the same size and code-free bounds have passed.
fn bounded_condition_edge(
    checker: &mut Checker,
    mut flow: P<FlowNode>,
    binding: P<Symbol>,
    authority: &FlowAuthority<'_>,
    mut accepts: impl FnMut(&mut Checker, P<FlowNode>) -> ConditionSelection,
    mut other: impl FnMut(&mut Checker, P<FlowNode>, P<Symbol>) -> Option<P<FlowNode>>,
    mut verified_condition: impl FnMut(&mut Checker, P<Node>) -> bool,
) -> Option<P<FlowNode>> {
    let mut dependency = Dependency::new(binding, authority);
    for _ in 0..64 {
        if flow.flags().intersects(FlowFlags::Condition) {
            let selection = accepts(checker, flow);
            if selection == ConditionSelection::Match {
                return Some(flow);
            }
            let expression = flow.node()?;
            if selection == ConditionSelection::NearestDependent {
                let Some(test) = super::super::tested::condition_root(expression) else {
                    return Some(flow);
                };
                if !dependency.independent(checker, test) {
                    return Some(flow);
                }
                flow = flow.antecedent()?;
                continue;
            }
            if dependency.independent(checker, expression) {
                flow = flow.antecedent()?;
                continue;
            }
            let bounded = expression
                .global_pos()
                .zip(expression.global_end())
                .is_some_and(|(start, end)| {
                    end.checked_sub(start).is_some_and(|width| width <= 4096)
                });
            if !bounded || !(authority.inert)(checker, expression) {
                return None;
            }
            if !verified_condition(checker, expression) {
                return None;
            }
            flow = flow.antecedent()?;
        } else {
            flow = other(checker, flow, binding)?;
        }
    }
    None
}

pub fn preceding_matching_condition(
    checker: &mut Checker,
    flow: P<FlowNode>,
    binding: P<Symbol>,
    authority: &FlowAuthority<'_>,
    mut accepts: impl FnMut(&mut Checker, P<FlowNode>) -> bool,
    other: impl FnMut(&mut Checker, P<FlowNode>, P<Symbol>) -> Option<P<FlowNode>>,
) -> Option<P<FlowNode>> {
    bounded_condition_edge(
        checker,
        flow,
        binding,
        authority,
        |checker, condition| exact_selection(accepts(checker, condition)),
        other,
        |_, _| false,
    )
}

fn exact_selection(matches: bool) -> ConditionSelection {
    if matches {
        ConditionSelection::Match
    } else {
        ConditionSelection::Continue
    }
}

/// Flow edges after an immutable iteration binding's checked guard that cannot
/// rewrite that scalar binding: plain unrelated declarations and assignments or
/// array mutations to other targets. Calls, joins and loop edges stay opaque;
/// an assignment to the binding itself also stays opaque.
fn iteration_flow(
    checker: &mut Checker,
    flow: P<FlowNode>,
    binding: P<Symbol>,
) -> Option<P<FlowNode>> {
    if let Some(antecedent) = unrelated_declaration(checker, flow, binding) {
        return Some(antecedent);
    }
    let flags = flow.flags();
    if !flags.intersects(FlowFlags::Assignment | FlowFlags::ArrayMutation)
        || flags.intersects(
            FlowFlags::Call
                | FlowFlags::Label
                | FlowFlags::Condition
                | FlowFlags::Start
                | FlowFlags::SwitchClause
                | FlowFlags::ReduceLabel
                | FlowFlags::Unreachable,
        )
    {
        return None;
    }
    let node = flow.node()?;
    if tsrs_ast::is_variable_declaration(node) {
        return None;
    }
    let target = tsrs_ast::skip_parentheses(node);
    if tsrs_ast::is_identifier(target) && use_symbol(checker, target) == Some(binding) {
        return None;
    }
    flow.antecedent()
}

/// The same bounded condition path for an immutable iteration binding whose
/// dependent conditions were already guarded by the accepted edge. Plain
/// unrelated declarations and assignments or array mutations to other targets
/// are transparent between conditions; calls, joins and loop edges stay opaque.
pub(in crate::check) fn preceding_protected_condition(
    checker: &mut Checker,
    flow: P<FlowNode>,
    binding: P<Symbol>,
    authority: &FlowAuthority<'_>,
    mut accepts: impl FnMut(&mut Checker, P<FlowNode>) -> bool,
    verified_condition: impl FnMut(&mut Checker, P<Node>) -> bool,
) -> Option<P<FlowNode>> {
    bounded_condition_edge(
        checker,
        flow,
        binding,
        authority,
        |checker, condition| exact_selection(accepts(checker, condition)),
        iteration_flow,
        verified_condition,
    )
}

/// The checker computes the captured read's type. An internal branch only
/// preserves its entry receipt when its actual expression and immutable alias
/// dependencies cannot refer to the captured binding. Reuse the project's
/// shared code-free and initialized-const proofs; do not re-evaluate any guard.
pub fn reaches_entry(
    checker: &mut Checker,
    mut flow: P<FlowNode>,
    captured: P<Symbol>,
    function: P<Node>,
    authority: &FlowAuthority<'_>,
) -> Option<()> {
    if !super::super::lexical_type_homes::source_immutable_local(
        captured.value_declaration()?,
        authority.assigned,
    ) {
        return None;
    }
    let mut dependency = Dependency::new(captured, authority);
    for _ in 0..64 {
        let flags = flow.flags();
        if flags.intersects(FlowFlags::Start) {
            return (flow.node() == Some(function)).then_some(());
        }
        if flags.intersects(FlowFlags::Condition) {
            flow = dependency.independent_antecedent(checker, flow)?;
        } else {
            flow = entry_preserving_edge(checker, flow, captured)?;
        }
    }
    None
}

pub struct Dependency<'a> {
    captured: P<Symbol>,
    authority: &'a FlowAuthority<'a>,
    remaining: usize,
    active: HashSet<P<Node>>,
}
impl<'a> Dependency<'a> {
    pub fn new(captured: P<Symbol>, authority: &'a FlowAuthority<'a>) -> Self {
        Self {
            captured,
            authority,
            remaining: 128,
            active: HashSet::default(),
        }
    }

    pub fn independent_antecedent(
        &mut self,
        checker: &mut Checker,
        flow: P<FlowNode>,
    ) -> Option<P<FlowNode>> {
        self.independent(checker, flow.node()?).then_some(())?;
        flow.antecedent()
    }

    fn independent(&mut self, checker: &mut Checker, expression: P<Node>) -> bool {
        expression
            .global_pos()
            .zip(expression.global_end())
            .is_some_and(|(start, end)| end.checked_sub(start).is_some_and(|width| width <= 4096))
            && (self.authority.inert)(checker, expression)
            && self.walk(checker, expression)
    }

    fn walk(&mut self, checker: &mut Checker, node: P<Node>) -> bool {
        if self.remaining == 0 {
            return false;
        }
        self.remaining -= 1;
        if node.kind() == Kind::Identifier {
            let Some(symbol) = use_symbol(checker, node) else {
                return false;
            };
            if symbol == self.captured {
                return false;
            }
            if checker.is_undefined_symbol(symbol) {
                return true;
            }
            // An enum name is not a flow alias. Only its actual named constant
            // member access is terminal in this lexical dependency graph. The
            // shared code-free query checks evaluating the access; the checker
            // constant here is NOT used as the member's runtime value (which
            // may not yet have been assigned by a reached enum fragment).
            if symbol
                .flags()
                .intersects(SymbolFlags::RegularEnum | SymbolFlags::ConstEnum)
            {
                let Some(access) = node.parent().filter(|parent| {
                    parent.kind() == Kind::PropertyAccessExpression
                        && parent.expression() == Some(node)
                }) else {
                    return false;
                };
                return access
                    .name()
                    .and_then(|name| use_symbol(checker, name))
                    .is_some_and(|member| constant_enum_member(checker, member));
            }
            if symbol.flags().intersects(SymbolFlags::EnumMember) {
                return constant_enum_member(checker, symbol);
            }
            // A distinct required immutable scalar parameter is already
            // initialized at this lexical occurrence. It has its own authored
            // value, not an alias initializer to chase.
            if let Some(declaration) = symbol.value_declaration()
                && super::super::lexical_type_homes::source_required_parameter(
                    declaration,
                    self.authority.assigned,
                )
                && super::super::initialized::parameter_initialized_before(declaration, node)
                && {
                    let ty = super::super::element_types::symbol_type(checker, symbol);
                    super::super::type_projection::PrintableType::checked(checker, ty)
                        .is_some_and(|ty| ty.scalar_domain(true))
                }
            {
                return true;
            }
            let Some((declaration, initializer)) =
                super::super::held_literal::constant_at(checker, node)
            else {
                return false;
            };
            if self.authority.assigned.contains(&declaration) || !self.active.insert(declaration) {
                return false;
            }
            let independent = self.independent(checker, initializer);
            self.active.remove(&declaration);
            return independent;
        }
        let mut independent = true;
        node.for_each_child(&mut |child| {
            independent &= self.walk(checker, child);
            !independent
        });
        independent
    }
}

fn constant_enum_member(checker: &mut Checker, member: P<Symbol>) -> bool {
    member.value_declaration().is_some_and(|declaration| {
        declaration.kind() == Kind::EnumMember && checker.get_constant_value(declaration).is_some()
    })
}
