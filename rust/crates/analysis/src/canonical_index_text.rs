//! Prove that an evaluated String index is a canonical decimal representation
//! of a present nonnegative Int32 Number. The same fact is consumed by the array
//! layout property classifier and by the emitted index carrier.
use crate::{integer_ranges, refine};
use typeudon_hir::flow::{Index, Repeated, TextOrigin, UnitId, UnitKind, text_origin};
use typeudon_hir::{BindingId, Expr, ExprId, HashMap, HashSet, ScalarKind, ValueType};

#[derive(Default)]
pub struct Analysis {
    known: HashSet<ExprId>,
}

impl Analysis {
    pub fn holds(&self, index: ExprId) -> bool {
        self.known.contains(&index)
    }
}

struct Proof<'a, 'p> {
    index: &'a Index<'p>,
    ranges: &'a integer_ranges::Analysis,
    presence: &'a refine::Analysis,
    memo: HashMap<ExprId, bool>,
    /// A binding's complete mention inventory is checked once, not once per index read.
    initializers: HashMap<BindingId, Option<(UnitId, &'p Expr)>>,
}

impl<'p> Proof<'_, 'p> {
    fn initializer(&mut self, binding: BindingId) -> Option<(UnitId, &'p Expr)> {
        if let Some(&answer) = self.initializers.get(&binding) {
            return answer;
        }
        let answer = self
            .index
            .text_initializer(binding)
            .and_then(|declaration| {
                let unit = self.index.expr_unit(declaration.initializer.id)?;
                let UnitKind::Function(function) = self.index.unit(unit).kind else {
                    return None;
                };
                (self.index.sole_local_initialization(
                    binding,
                    declaration.initializer.id,
                    function,
                ) == Some(unit))
                .then_some((unit, &declaration.initializer))
            });
        self.initializers.insert(binding, answer);
        answer
    }

    /// Follow only an actual unique initializer in its own function unit.
    /// An iterative chain and a pessimistic in-progress marker bound cyclic
    /// or arbitrarily long alias chains without recursive stack growth.
    fn text(&mut self, mut expression: &'p Expr) -> bool {
        let mut pending = Vec::new();
        let known = loop {
            if let Some(&known) = self.memo.get(&expression.id) {
                break known;
            }
            self.memo.insert(expression.id, false);
            pending.push(expression.id);
            if !self.presence.present_value(expression.id)
                || self
                    .index
                    .repeated()
                    .contains(&Repeated::Expr(expression.id))
            {
                break false;
            }
            match text_origin(expression) {
                TextOrigin::Number(value) => {
                    // The unconditional range, never the range of only defined alternatives.
                    let typed = self.index.program().operand_types.get(&value.id);
                    break typed.is_none_or(|ty| *ty == ValueType::plain(ScalarKind::Number))
                        && self.presence.present_value(value.id)
                        && self
                            .ranges
                            .get(value.id)
                            .is_some_and(|range| range.array_length());
                }
                TextOrigin::Local(binding) => {
                    let Some((unit, initializer)) = self.initializer(binding) else {
                        break false;
                    };
                    if self.index.expr_unit(expression.id) != Some(unit) {
                        break false;
                    }
                    expression = initializer;
                }
                TextOrigin::Other => break false,
            }
        };
        for id in pending {
            self.memo.insert(id, known);
        }
        known
    }
}

pub fn analyze<'p>(
    index: &Index<'p>,
    ranges: &integer_ranges::Analysis,
    presence: &refine::Analysis,
) -> Analysis {
    let mut proof = Proof {
        index,
        ranges,
        presence,
        memo: HashMap::default(),
        initializers: HashMap::default(),
    };
    let known = index
        .index_text_operands()
        .iter()
        .filter_map(|expression| proof.text(expression).then_some(expression.id))
        .collect();
    Analysis { known }
}
