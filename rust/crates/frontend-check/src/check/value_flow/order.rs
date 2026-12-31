//! Checked-tree statement order and reaching definitions.
//! A nested store has no position in the enclosing statement's sequence.

use super::{Kind, Node, P};
use crate::check::HashMap;
use crate::syntax_effects::is_constant_node;

#[derive(Default)]
pub struct Order {
    positions: HashMap<P<Node>, usize>,
    steps: Vec<Step>,
}

pub enum Step {
    Barrier,
    Evaluate(P<Node>),
    Assign(P<Node>),
}

impl Order {
    pub fn block(&mut self, block: P<Node>) {
        for &statement in block.statements() {
            self.positions.insert(statement, self.steps.len());
            self.steps.push(step(statement).unwrap_or(Step::Barrier));
        }
        self.steps.push(Step::Barrier);
    }

    pub fn precedes(&self, first: P<Node>, second: P<Node>) -> Option<bool> {
        Some(
            first.parent() == second.parent()
                && self.positions.get(&first)? < self.positions.get(&second)?,
        )
    }

    /// An initialized lexical binding is live in the nested statement that
    /// follows its declaration. Ascending actual enclosing statement lists
    /// proves execution order without crossing a separately executing function.
    pub fn precedes_nested(&self, first: P<Node>, mut second: P<Node>) -> Option<bool> {
        loop {
            if first.parent() == second.parent() {
                return self.precedes(first, second);
            }
            second = direct_member(second.parent()?)?;
        }
    }

    /// Only block and branch bodies can contribute nested events. The
    /// envelope establishes retained order, never completion of a write.
    pub fn envelope(&self, mut statement: P<Node>) -> Option<P<Node>> {
        while !self.positions.contains_key(&statement) {
            let parent = statement.parent()?;
            if !tsrs_ast::is_block(parent) && !tsrs_ast::is_if_statement(parent) {
                return None;
            }
            statement = parent;
        }
        Some(statement)
    }

    /// Reaching definitions of a closed lexical binding. Each pair is the
    /// actual statement and the binder's assignment target (declaration or
    /// LHS). A direct list admits a cheaper proof even across unrelated flow.
    pub fn reaching_writes(
        &self,
        read: P<Node>,
        writes: &[(P<Node>, P<Node>)],
    ) -> Option<Vec<usize>> {
        if writes
            .iter()
            .all(|(statement, _)| self.positions.contains_key(statement))
            && let Some(member) = direct_member(read)
            && self.positions.contains_key(&member)
            && !writes.iter().any(|(statement, _)| *statement == member)
        {
            return self
                .reaching_write(read, writes.iter().map(|&(statement, _)| statement))
                .map(|index| vec![index]);
        }
        use tsrs_ast::FlowFlags;
        let targets: HashMap<_, _> = writes
            .iter()
            .enumerate()
            .map(|(index, &(_, target))| (target, index))
            .collect();
        if targets.len() != writes.len() {
            return None;
        }
        let mut pending = vec![read.flow_node()?];
        let mut seen = crate::check::HashSet::default();
        let mut result = Vec::new();
        while let Some(flow) = pending.pop() {
            if !seen.insert(flow) {
                continue;
            }
            if seen.len() > 512 {
                return None;
            }
            let flags = flow.flags();
            if flags.intersects(FlowFlags::Assignment)
                && let Some(index) = targets.get(&tsrs_ast::skip_parentheses(flow.node()?))
            {
                result.push(*index);
            } else if flags.intersects(FlowFlags::BranchLabel)
                && !flags.intersects(FlowFlags::FinallyLabel)
            {
                let mut edge = flow.antecedents()?;
                loop {
                    pending.push(edge.flow);
                    let Some(next) = edge.next.get() else { break };
                    edge = next;
                }
            } else if flags.intersects(
                FlowFlags::Assignment
                    | FlowFlags::Condition
                    | FlowFlags::Call
                    | FlowFlags::ArrayMutation,
            ) {
                pending.push(flow.antecedent()?);
            } else {
                // No reaching initialization, a back edge, or nonlocal flow.
                return None;
            }
        }
        (!result.is_empty()).then_some(result)
    }

    /// The exact latest completed write before a use in the same direct
    /// statement sequence. Every write must have an actual position in this
    /// sequence, so an unproved branch/nested write cannot disappear.
    fn reaching_write(
        &self,
        use_: P<Node>,
        writes: impl IntoIterator<Item = P<Node>>,
    ) -> Option<usize> {
        let read = direct_member(use_)?;
        let at = *self.positions.get(&read)?;
        let mut latest = None;
        let mut seen = crate::check::HashSet::default();
        for (index, statement) in writes.into_iter().enumerate() {
            if statement.parent() != read.parent() {
                return None;
            }
            let position = *self.positions.get(&statement)?;
            if !seen.insert(position) {
                return None;
            }
            if position < at && latest.is_none_or(|(prior, _)| position > prior) {
                latest = Some((position, index));
            }
        }
        latest.map(|(_, index)| index)
    }

    /// Actual direct statement members that contain all sites, in execution
    /// sequence order. The same statement may contain several sites.
    pub fn sequence(
        &self,
        block: P<Node>,
        sites: impl IntoIterator<Item = P<Node>>,
    ) -> Option<Vec<P<Node>>> {
        let mut members = Vec::new();
        for site in sites {
            let member = direct_member(site)?;
            if member.parent() != Some(block) {
                return None;
            }
            members.push((*self.positions.get(&member)?, member));
        }
        members.sort_by_key(|(position, _)| *position);
        members.dedup_by_key(|(position, _)| *position);
        Some(members.into_iter().map(|(_, member)| member).collect())
    }

    /// The first standalone assignment after a store, if every path must
    /// reach it. Only the caller can prove a particular read inert. The
    /// returned target and RHS still need their own evaluation proofs.
    pub(in crate::check) fn next_store(
        &self,
        statement: P<Node>,
        mut inert_read: impl FnMut(P<Node>) -> bool,
    ) -> Option<P<Node>> {
        let start = *self.positions.get(&statement)?;
        for step in &self.steps[start + 1..] {
            match *step {
                Step::Barrier => return None,
                Step::Assign(target) => return Some(target),
                Step::Evaluate(expression) => {
                    if !is_constant_node(expression) && !inert_read(read_operand(expression)?) {
                        return None;
                    }
                }
            }
        }
        None
    }
}

/// The nearest actual member of a block's statement list. Do not ascribe a
/// nested independently executing expression body to its surrounding statement.
pub fn direct_member(node: P<Node>) -> Option<P<Node>> {
    let mut current = node;
    loop {
        if current != node && tsrs_ast::is_function_like(current) {
            return None;
        }
        let parent = current.parent()?;
        if parent.kind() == Kind::Block && tsrs_ast::is_statement(current) {
            return Some(current);
        }
        current = parent;
    }
}

/// A variable declaration's own statement, not a declaration in an enclosing
/// loop entry or nested expression.
pub fn declaration_statement(declaration: P<Node>) -> Option<P<Node>> {
    declaration
        .parent()
        .and_then(|list| list.parent())
        .filter(|statement| statement.kind() == Kind::VariableStatement)
}

/// Only a standalone assignment can terminate the proof. An initializer with
/// implicit destructuring, disposal or other evaluations is a barrier.
fn step(statement: P<Node>) -> Option<Step> {
    if tsrs_ast::is_expression_statement(statement) {
        let expression = statement.expression()?;
        if let Some(target) = super::assignment_or_update_target(expression) {
            let target = tsrs_ast::skip_parentheses(target);
            let write = super::write_of(target)?;
            return (write.is_direct() && !write.reads && write.value.is_some())
                .then_some(Step::Assign(target));
        }
        return Some(Step::Evaluate(expression));
    }
    if !tsrs_ast::is_variable_statement(statement) {
        return None;
    }
    let list = statement.as_variable_statement().declaration_list();
    let [declaration] = list.as_variable_declaration_list().declarations().nodes()[..] else {
        return None;
    };
    if !tsrs_ast::is_var_const(declaration) || declaration.name()?.kind() != Kind::Identifier {
        return None;
    }
    declaration.initializer().map(Step::Evaluate)
}

/// An evaluation whose only possible effect is reading a value. The nullish
/// fallback must itself be inert even if the read produces no value.
fn read_operand(expression: P<Node>) -> Option<P<Node>> {
    let expression = tsrs_ast::skip_parentheses(expression);
    if expression.kind() != Kind::BinaryExpression {
        return Some(expression);
    }
    let binary = expression.as_binary_expression();
    (binary.operator_token().kind() == Kind::QuestionQuestionToken
        && is_constant_node(binary.right()))
    .then(|| tsrs_ast::skip_parentheses(binary.left()))
}
