//! The test mode that checks proven facts while the program runs: each fact the analyses
//! published of an expression is recorded on the calls that write or read the cell holding the value. Nothing
//! here changes what is emitted.
use super::*;
use instruction::{Claim, Holds, access_at, code_mark};

/// The facts of a value waiting for a reader.
#[derive(Clone)]
pub(super) struct Waiting {
    end: usize,
    /// What the code before `end` was: an emitter that discards or moves code leaves `end` to
    /// point into other code.
    mark: Box<[Instruction]>,
    cell: SlotId,
    facts: Vec<Holds>,
}

impl Emitter<'_> {
    /// How many values with facts are waiting for a reader: what `claim_facts` of an expression that
    /// starts now leaves to the expressions around it.
    pub(super) fn claim_depth(&self) -> usize {
        self.buffer.claims.len()
    }

    /// Records what is proven of `expression`, whose instructions begin at `start` and left its value
    /// in `slot`: on the call that wrote it, and on the calls of the expression that read what the
    /// expressions inside it left (those past `depth`).
    pub(super) fn claim_facts(
        &mut self,
        start: usize,
        depth: usize,
        expression: &Expr,
        value: &Value,
    ) {
        if !self.diagnostics.claims {
            return;
        }
        let end = self.buffer.code.len();
        let inner = self
            .buffer
            .claims
            .split_off(depth.min(self.buffer.claims.len()));
        if start > end {
            return;
        }
        // Why only the type's set past an expression that branches: what else is proven of a value
        // may hold under a test the branch makes.
        let straight_through = self.buffer.code[start..end].iter().all(straight);
        for mut waiting in inner {
            if waiting.end >= start && waiting.end <= end {
                if !straight_through {
                    waiting.facts.retain(Self::of_the_type);
                }
                self.claim_reads(&waiting);
            }
        }
        let mixed = Self::is_mixed(value.ty);
        if let Some(slot) = value.payload {
            let facts = self.claimed(expression, value);
            self.claim_cell(start, mixed, slot, facts);
        }
    }

    /// Records `facts` of the value `expression` left in `slot`: on the call that wrote it, and
    /// for the readers around the expression.
    fn claim_cell(&mut self, start: usize, mixed: bool, slot: SlotId, facts: Vec<Holds>) {
        let end = self.buffer.code.len();
        if facts.is_empty() {
            return;
        }
        // Why only back to the last jump or label: a loop the expression emits may write the cell
        // with values on the way to the result.
        // Why a mixed value only where it took no code (a variable) or with a write found: a
        // field read of one may hand on its receiver's cell, for its consumer to read it out of.
        let mut holds_value = !mixed || start == end;
        for index in (start..end).rev() {
            if !straight(&self.buffer.code[index]) {
                break;
            }
            let Some(access) = access_at(&self.buffer.code, index, &self.buffer.extern_inputs)
            else {
                continue;
            };
            if access.writes().any(|cell| cell == slot) {
                holds_value = true;
                if let Some(operand) = from_last(access.cells(), slot) {
                    record(&mut self.buffer.code[index], operand, true, &facts);
                }
                break;
            }
        }
        if holds_value && let Some(mark) = code_mark(&self.buffer.code, end) {
            self.buffer.claims.push(Waiting {
                end,
                mark,
                cell: slot,
                facts,
            });
        }
    }

    /// What the analyses published of the value of `expression`, from the same sources and under
    /// the same conditions as the emitter takes them.
    fn claimed(&self, expression: &Expr, value: &Value) -> Vec<Holds> {
        let mut facts = Vec::new();
        if let Some(range) = self.refined_range(expression) {
            facts.push(Holds::Range {
                min: range.min,
                max: range.max,
            });
        }
        // What a narrowing or a type proved never null is read without a test.
        if value.payload.is_some() && !value.ty.nullable() {
            facts.push(Holds::Present);
        }
        let frame = self.proof.frames.last();
        match self.expression_fact(expression, value) {
            Some(proof::Fact::Number(bits)) => facts.push(Holds::OneOf(Box::new([bits]))),
            Some(proof::Fact::Int32(number)) => facts.push(Holds::Range {
                min: number.into(),
                max: number.into(),
            }),
            Some(proof::Fact::Boolean(true)) => facts.push(Holds::True),
            Some(proof::Fact::Boolean(false)) => facts.push(Holds::False),
            Some(proof::Fact::String(text)) if text.is_ascii() => facts.push(Holds::Ascii),
            Some(proof::Fact::AsciiString) => facts.push(Holds::Ascii),
            Some(
                proof::Fact::String(_)
                | proof::Fact::Unknown
                | proof::Fact::Null
                | proof::Fact::Undefined,
            )
            | None => {}
        }
        // Why not the set of a wrapped read: its cell holds the low bits of the values.
        let wrapped = typeudon_analysis::numeric_demand::Locus::read_by(expression)
            .is_some_and(|locus| self.facts.storage.wrapped().contains(&locus));
        if value.ty == ValueType::plain(ScalarKind::Number) && !wrapped {
            let domain = frame
                .and_then(|frame| frame.finite_numbers.get(&expression.id))
                .map(Vec::as_slice)
                .or_else(|| self.facts.field_facts.number_domain(expression.id));
            if let Some(values) = domain {
                facts.push(Holds::OneOf(values.into()));
            }
        }
        if value.ty == ValueType::plain(ScalarKind::String)
            && self.facts.ascii_strings.contains(&expression.id)
        {
            facts.push(Holds::Ascii);
        }
        // Why not the type of a tested read: the test looks at the value, so a narrowing that is
        // out of date there is relied on by nothing. Why not of a wrapped read: its cell holds the
        // low bits of the value. Why not beside a tag of a value that may be absent: the payload
        // is then whatever it held.
        let literals = &self.program.literals;
        let tested = literals
            .tests
            .get(&expression.id)
            .is_some_and(|test| test.literals)
            || literals.narrowed_tests.contains(&expression.id)
            || self.program.tested_types.contains_key(&expression.id);
        // Why the origin too: lowering drops some expressions it built, and a pass may give a new
        // one the id of a dropped one.
        if let Some(claimed) = literals.claimed.get(&expression.id)
            && let Some(values) = claimed.observed_values()
            && claimed.origin == (expression.origin.start, expression.origin.end)
            && !tested
            && !wrapped
            && !(value.tag.is_some() && (value.ty.nullable() || claimed.absent))
        {
            // Why `boxed`: the payload of a union of primitive kinds is the box of the value.
            facts.push(Holds::Among(if Self::is_mixed(value.ty) {
                format!("boxed {values}").into()
            } else {
                values.into()
            }));
        }
        facts
    }

    /// Records what is still waiting past `depth` on the reads a statement itself makes, which no
    /// expression around the value takes over: a `switch` subject, a `return`ed or stored value.
    pub(super) fn claim_statement(&mut self, depth: usize) {
        if !self.diagnostics.claims {
            return;
        }
        let pending = self
            .buffer
            .claims
            .split_off(depth.min(self.buffer.claims.len()));
        for mut waiting in pending {
            waiting.facts.retain(Self::of_the_type);
            self.claim_reads(&waiting);
        }
    }

    fn of_the_type(holds: &Holds) -> bool {
        match holds {
            Holds::Among(_) => true,
            Holds::Range { .. }
            | Holds::Present
            | Holds::OneOf(_)
            | Holds::True
            | Holds::False
            | Holds::Ascii => false,
        }
    }

    /// The reads of a waiting value, up to the first write of its cell.
    fn claim_reads(&mut self, waiting: &Waiting) {
        if code_mark(&self.buffer.code, waiting.end).as_ref() != Some(&waiting.mark) {
            return;
        }
        let (slot, facts) = (waiting.cell, &waiting.facts);
        for index in waiting.end..self.buffer.code.len() {
            // Why: past a jump or a label a cell need not hold the value, and code the emitter moves
            // to another arm would be read under tests that did not prove the fact.
            if !straight(&self.buffer.code[index]) {
                return;
            }
            let Some(access) = access_at(&self.buffer.code, index, &self.buffer.extern_inputs)
            else {
                continue;
            };
            if access.writes().any(|cell| cell == slot) {
                return;
            }
            if let Some(operand) = from_last(access.cells(), slot) {
                record(&mut self.buffer.code[index], operand, false, facts);
            }
        }
    }
}

/// Where `slot` is among the operands, counted back from the last one.
fn from_last(
    mut cells: impl DoubleEndedIterator<Item = SlotId> + ExactSizeIterator,
    slot: SlotId,
) -> Option<usize> {
    let count = cells.len();
    cells
        .rposition(|cell| cell == slot)
        .map(|position| count - 1 - position)
}

fn straight(instruction: &Instruction) -> bool {
    match instruction {
        Instruction::Push(_) | Instruction::Copy | Instruction::Extern(..) => true,
        Instruction::Label(_)
        | Instruction::Jump(_)
        | Instruction::JumpIfFalse(_)
        | Instruction::JumpIndirect(_)
        | Instruction::Return
        | Instruction::SaveFrame(_)
        | Instruction::RestoreFrame(_) => false,
    }
}

/// A `COPY` carries no claim; the value is checked at the calls that read its source or write it.
fn record(instruction: &mut Instruction, operand: usize, after: bool, facts: &[Holds]) {
    if let Some(signature) = instruction.called_mut() {
        for holds in facts {
            signature.claim(Claim {
                operand,
                after,
                holds: holds.clone(),
            });
        }
    }
}
