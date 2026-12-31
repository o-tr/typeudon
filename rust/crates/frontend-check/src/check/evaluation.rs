//! Source facts at checked occurrences. The binder owns execution
//! order. A type-narrowing flow node can cover both a loop body and its exit.
use super::held_literal::written_literal;
use super::registration::SymbolAt;
use super::variants::TagLiteral;
use super::{Checker, HashMap, Kind, Node, P};
use tsrs_ast::{Evaluation as Event, EvaluationTarget as Target};
use typeudon_hir::BinaryOperator as Op;
use typeudon_hir::integer_range::Range;

type State<F = Range> = HashMap<P<Node>, F>;

trait Fact: Copy + PartialEq {
    fn join(self, other: Self) -> Option<Self>;
    fn initial(checker: &mut Checker, state: &State<Self>, node: P<Node>) -> Option<Self>;
    fn guard(
        checker: &mut Checker,
        state: &mut State<Self>,
        test: P<Node>,
        truth: bool,
    ) -> Option<bool>;
    fn update(self, node: P<Node>) -> Option<Option<Self>>;
}

/// Every reachable visit of this lexical read in its own function.
/// A missing fact is unknown, including on a single incoming edge.
pub fn integer_at(checker: &mut Checker, read: P<Node>) -> Option<Range> {
    at(checker, read)
}

fn at<F: Fact>(checker: &mut Checker, read: P<Node>) -> Option<F> {
    let read = tsrs_ast::skip_parentheses(read);
    if read.kind() != Kind::Identifier
        || !tsrs_ast::is_expression_node(read)
        || tsrs_ast::is_declaration_name(read)
        || tsrs_ast::is_part_of_type_node(read)
        || super::is_written(read)
    {
        return None;
    }
    let file = tsrs_ast::get_source_file_of_node(read)?;
    let mut owner = read.parent()?;
    while !tsrs_ast::is_function_like_declaration(owner.parent()) {
        owner = owner.parent()?;
    }
    let body = file
        .evaluation_bodies
        .get()
        .iter()
        .find(|b| b.block == owner)?;
    let key = binding(checker, read)?;
    let mut labels = HashMap::default();
    let mut point = None;
    for (pc, event) in body.events.iter().enumerate() {
        match *event {
            Event::Label(label) if labels.insert(label, pc).is_some() => return None,
            Event::Occurrence(node) if node == read && point.replace(pc).is_some() => return None,
            // Missing control edges can jump over an apparently dominating write.
            Event::Opaque(_) => return None,
            _ => {}
        }
    }
    let point = point?;
    let mut walk = Walk::<F> {
        labels,
        entry: vec![None; body.events.len()],
        pending: Vec::new(),
    };
    walk.enter(0, State::default())?;
    // The budget bounds both wide states and tall ascending chains. Never
    // publish provisional observations when an edge has not settled.
    let mut remaining = 65536usize;
    while let Some(pc) = walk.pending.pop() {
        let incoming = walk.entry[pc].as_ref()?;
        remaining = remaining.checked_sub(incoming.len() + 1)?;
        let mut state = incoming.clone();
        match body.events[pc] {
            Event::Label(_) | Event::Occurrence(_) => {}
            Event::Opaque(_) => return None,
            Event::Stop(_) => continue,
            Event::Jump(_, dest) => {
                walk.enter(*walk.labels.get(&dest)?, state)?;
                continue;
            }
            Event::Iterate(_, dest) => {
                // next(), done and value can all invoke user code.
                state.clear();
                walk.enter(*walk.labels.get(&dest)?, state.clone())?;
            }
            Event::Guard(test, dest) => {
                let mut otherwise = state.clone();
                if F::guard(checker, &mut otherwise, test, false)? {
                    walk.enter(*walk.labels.get(&dest)?, otherwise)?;
                }
                if !F::guard(checker, &mut state, test, true)? {
                    continue;
                }
            }
            Event::Initialize(decl) => {
                if tsrs_ast::is_var_let(decl) || tsrs_ast::is_var_const(decl) {
                    state.remove(&decl);
                    if let Some(fact) = decl
                        .initializer()
                        .and_then(|init| F::initial(checker, &state, init))
                    {
                        state.insert(decl, fact);
                    }
                }
            }
            Event::Call(_) => state.clear(),
            Event::Write(node) => write(checker, &mut state, node)?,
        }
        walk.enter(pc + 1, state)?;
    }
    walk.entry[point].as_ref()?.get(&key).copied()
}

struct Walk<F> {
    labels: HashMap<Target, usize>,
    entry: Vec<Option<State<F>>>,
    pending: Vec<usize>,
}

impl<F: Fact> Walk<F> {
    fn enter(&mut self, pc: usize, state: State<F>) -> Option<()> {
        if state.len() > 64 {
            return None;
        }
        if pc == self.entry.len() {
            return Some(());
        }
        let slot = self.entry.get_mut(pc)?;
        if let Some(known) = slot {
            let mut changed = false;
            known.retain(|key, old| {
                if let Some(joined) = state.get(key).and_then(|new| old.join(*new)) {
                    changed |= *old != joined;
                    *old = joined;
                    true
                } else {
                    changed = true;
                    false
                }
            });
            if !changed {
                return Some(());
            }
        } else {
            *slot = Some(state);
        }
        self.pending.push(pc);
        Some(())
    }
}

fn binding(checker: &mut Checker, node: P<Node>) -> Option<P<Node>> {
    let node = tsrs_ast::skip_parentheses(node);
    if node.kind() != Kind::Identifier {
        return None;
    }
    let symbol = checker.symbol_at(node)?;
    let [declaration] = symbol.declarations() else {
        return None;
    };
    Some(*declaration)
}

fn value(checker: &mut Checker, state: &State, node: P<Node>) -> Option<Range> {
    if let Some(id) = binding(checker, node) {
        return state.get(&id).copied();
    }
    let TagLiteral::Number(bits) = written_literal(checker, node)? else {
        return None;
    };
    Range::number(f64::from_bits(bits))
}

fn comparison(checker: &mut Checker, state: &State, test: P<Node>) -> Option<(P<Node>, Op, Range)> {
    let test = tsrs_ast::skip_parentheses(test);
    if test.kind() != Kind::BinaryExpression {
        return None;
    }
    let binary = test.as_binary_expression();
    let op = super::operand_effects::ordering(binary.operator_token().kind())?;
    for (left, operator, right) in [
        (binary.left(), op, binary.right()),
        (binary.right(), op.mirrored()?, binary.left()),
    ] {
        if let Some(id) = binding(checker, left)
            && state.contains_key(&id)
        {
            return Some((id, operator, value(checker, state, right)?));
        }
    }
    None
}

fn write<F: Fact>(checker: &mut Checker, state: &mut State<F>, node: P<Node>) -> Option<()> {
    let target = tsrs_ast::skip_parentheses(super::value_flow::target_of(node)?);
    // No captured scalar survives an opaque body or call. An element
    // store cannot rebind a lexical name, even through a receiver alias.
    if tsrs_ast::is_access_expression(target) {
        return Some(());
    }
    let id = binding(checker, target)?;
    if let Some(old) = state.remove(&id)
        && !tsrs_ast::is_binary_expression(node)
        && super::value_flow::assignment_or_update_target(node).is_some()
        && let Some(next) = old.update(node)?
    {
        state.insert(id, next);
    }
    Some(())
}

impl Fact for Range {
    fn join(self, other: Self) -> Option<Self> {
        self.typed_join(other)
    }

    fn initial(checker: &mut Checker, state: &State, node: P<Node>) -> Option<Self> {
        value(checker, state, node)
    }

    fn guard(checker: &mut Checker, state: &mut State, test: P<Node>, truth: bool) -> Option<bool> {
        if let Some((id, op, rhs)) = comparison(checker, state, test) {
            let op = if truth { op } else { op.negated()? };
            let Some(taken) = state[&id].restrict(op, rhs) else {
                return Some(false);
            };
            state.insert(id, taken);
        }
        Some(true)
    }

    fn update(self, node: P<Node>) -> Option<Option<Self>> {
        // The target authority has authenticated a unary update.
        let operator = if tsrs_ast::is_prefix_unary_expression(node) {
            node.as_prefix_unary_expression().operator()
        } else {
            node.as_postfix_unary_expression().operator()
        };
        let op = if operator == Kind::PlusPlusToken {
            Op::Addition
        } else {
            Op::Subtraction
        };
        Some(Some(self.binary(op, Range::number(1.)?)?))
    }
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub(super) enum Presence {
    Defined,
    Undefined,
}

/// A wider declaration needs evidence at the evaluated read, never
/// the checker's transient narrowing.
pub(super) fn presence_at(checker: &mut Checker, node: P<Node>) -> Option<Presence> {
    at(checker, node)
}

fn declared_presence(checker: &mut Checker, node: P<Node>) -> Option<Presence> {
    let ty = super::declared_types::declared_value(checker, node)?;
    if super::nullability::is_undefined(ty) {
        Some(Presence::Undefined)
    } else {
        (!super::nullability::may_be_undefined(ty)).then_some(Presence::Defined)
    }
}

impl Fact for Presence {
    fn join(self, other: Self) -> Option<Self> {
        (self == other).then_some(self)
    }

    fn initial(checker: &mut Checker, state: &State<Self>, node: P<Node>) -> Option<Self> {
        let node = tsrs_ast::skip_parentheses(node);
        binding(checker, node)
            .and_then(|id| state.get(&id).copied())
            .or_else(|| declared_presence(checker, node))
    }

    fn guard(
        checker: &mut Checker,
        state: &mut State<Self>,
        test: P<Node>,
        truth: bool,
    ) -> Option<bool> {
        let test = tsrs_ast::skip_parentheses(test);
        if let Some(id) = binding(checker, test) {
            if truth {
                state.insert(id, Self::Defined);
            }
        } else if test.kind() == Kind::BinaryExpression {
            let binary = test.as_binary_expression();
            for (read, other) in [
                (binary.left(), binary.right()),
                (binary.right(), binary.left()),
            ] {
                let other = tsrs_ast::skip_parentheses(other);
                if other.kind() == Kind::Identifier
                    && checker
                        .symbol_at(other)
                        .is_some_and(|symbol| checker.is_undefined_symbol(symbol))
                    && let Some(id) = binding(checker, read)
                    && let Some(test) = super::tested::absent_comparison(
                        checker,
                        binary.operator_token().kind(),
                        other,
                    )
                    && test.strict
                {
                    state.insert(
                        id,
                        if test.absent == truth {
                            Self::Undefined
                        } else {
                            Self::Defined
                        },
                    );
                }
            }
        }
        Some(true)
    }

    fn update(self, _: P<Node>) -> Option<Option<Self>> {
        Some(None)
    }
}
