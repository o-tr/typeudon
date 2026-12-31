//! What a relation says at the other end of a write or a call: over the new value of a local that
//! moved by a known amount, and over a callee's parameters and the receiver's fields.
use super::*;
use typeudon_hir::actions::runs_no_code;

fn receiver_field(reference: &Reference) -> bool {
    match reference {
        Reference::This => true,
        Reference::Field(root, ..) => receiver_field(root),
        _ => false,
    }
}

impl Walk<'_> {
    /// The relations after `local` became `local + sign * amount` without wrapping, or `None`
    /// when the amount is not a linear form that leaves `local` out.
    pub(in super::super) fn moved_local(
        &self,
        local: BindingId,
        sign: i64,
        amount: Option<&Expr>,
        state: &State,
    ) -> Option<Facts> {
        if state.relations.is_empty() {
            return None;
        }
        let mut delta = Form::default();
        let linear = match amount {
            Some(amount) => self
                .linear(amount, &mut None, false)
                .and_then(|amount| delta.add(&amount, sign))
                .is_some(),
            None => {
                delta.constant = sign;
                true
            }
        };
        if !linear || delta.terms.iter().any(|(term, _)| term.uses_binding(local)) {
            // Why the range of the amount when it is no linear form (a call, a product of two
            // locals): the local moved by some value in it, so a relation over the local holds
            // with each bound moved by the end of that range that keeps it true.
            let range = self.analysis.raw(amount?.id)?;
            let (least, greatest) = if sign > 0 {
                (range.min, range.max)
            } else {
                (range.max.checked_neg()?, range.min.checked_neg()?)
            };
            let mut facts = state.relations.clone();
            facts.raise_local(local, least, greatest);
            return Some(facts);
        }
        Some(self.shifted_local(local, &delta, state))
    }
    /// An exact assignment moves the local by the stored form minus its old value.
    /// The HIR cannot commute addition in general because it can concatenate strings.
    pub(in super::super) fn moved_by_assignment(
        &self,
        local: BindingId,
        value: &Expr,
        state: &State,
    ) -> Option<Facts> {
        if state.relations.is_empty() {
            return None;
        }
        let mut delta = self.linear(value, &mut None, false)?;
        delta.add_term(&Term::Value(Reference::Local(local)), -1)?;
        if delta.terms.iter().any(|(term, _)| term.uses_binding(local)) {
            return None;
        }
        Some(self.shifted_local(local, &delta, state))
    }
    fn shifted_local(&self, local: BindingId, delta: &Form, state: &State) -> Facts {
        let bound = |form: &Form| {
            self.upper(form, state, 0)
                .and_then(|value| i64::try_from(value).ok())
        };
        let greatest = bound(delta);
        let least = delta
            .clone()
            .scaled(-1)
            .as_ref()
            .and_then(bound)
            .and_then(i64::checked_neg);
        let mut facts = state.relations.clone();
        facts.shift_local(local, delta, least, greatest);
        facts
    }
    /// The relations after `local` took each of `steps` in turn (`spine.rs`), the first of which
    /// is tried against `state` and the later ones against the relations the one before left.
    pub(in super::super) fn moved_steps(
        &self,
        local: BindingId,
        steps: &[(i64, &Expr)],
        state: &State,
    ) -> Option<Facts> {
        let (first, rest) = steps.split_first()?;
        let mut facts = self.moved_local(local, first.0, Some(first.1), state)?;
        if rest.is_empty() {
            return Some(facts);
        }
        let mut staged = state.clone();
        for (sign, amount) in rest {
            staged.relations = facts;
            facts = self.moved_local(local, *sign, Some(amount), &staged)?;
        }
        Some(facts)
    }
    /// The relations after `local = local op amount` for a shift left by a constant or an `|` with
    /// a non-negative amount, when `old` is the range `local` had. A shift that cannot wrap
    /// multiplies `local` by a power of two, which `scale_local` restates the relations under;
    /// `|` with a non-negative Int32 sets bits below the sign bit, so it adds an amount between
    /// zero and the amount itself. `None` for any other step.
    pub(in super::super) fn rewritten_local(
        &self,
        local: BindingId,
        operator: BinaryOperator,
        amount: &Expr,
        old: Option<Range>,
        state: &State,
    ) -> Option<Facts> {
        if state.relations.is_empty() {
            return None;
        }
        let int32 = |range: Range| range.kind != IntegerKind::BigInt && range.fits_int32();
        let old = old.filter(|old| int32(*old))?;
        let amount = self.analysis.raw(amount.id)?;
        let mut facts = state.relations.clone();
        match operator {
            BinaryOperator::ShiftLeft
                if amount.min == amount.max && (1..=8).contains(&amount.min) =>
            {
                let factor = 1_i64 << amount.min;
                let scaled = Range {
                    min: old.min.checked_mul(factor)?,
                    max: old.max.checked_mul(factor)?,
                    ..old
                };
                if !scaled.fits_int32() {
                    return None;
                }
                facts.scale_local(local, factor);
            }
            BinaryOperator::BitwiseOR if amount.min >= 0 && int32(amount) => {
                facts.raise_local(local, 0, amount.max);
            }
            _ => return None,
        }
        Some(facts)
    }
    /// Lowers each bound on `local` to what the other relations imply, so that a later join
    /// compares the best bound of each path rather than the one each path happened to state.
    pub(in super::super) fn tighten(&self, local: BindingId, state: &mut State) {
        // Why one query for every fact: the state does not change while they are read, and a
        // query keeps the ranges it filled for the next fact.
        let better: Vec<_> = {
            let mut query = self.upper_query(state);
            state
                .relations
                .iter()
                .filter(|(key, _)| key.iter().any(|(term, _)| term.uses_binding(local)))
                .filter_map(|(key, bound)| {
                    let implied = query.upper(&Form::of(key)?, DEPTH)?;
                    let tighter = i64::try_from(implied)
                        .ok()
                        .filter(|implied| *implied < bound)?;
                    Some((key.to_vec(), tighter))
                })
                .collect()
        };
        for (key, bound) in better {
            state.relations.at_most(&key, bound);
        }
    }
    /// Whether `sum(key) <= bound` follows from the ranges and relations of `state`.
    pub(in super::super) fn holds(&self, key: &[(Term, i64)], bound: i64, state: &State) -> bool {
        self.relation_excess(key, bound, state) == Some(0)
    }
    /// An upper bound on how far `sum(key)` can exceed `bound`: zero proves the relation,
    /// a positive result is a conservative excess (not evidence of a violating execution),
    /// and none means no bound was proved. A weakening consumer can reuse the same proof
    /// that a Boolean consumer tests, without constructing and searching the form again.
    pub(in super::super) fn relation_excess(
        &self,
        key: &[(Term, i64)],
        bound: i64,
        state: &State,
    ) -> Option<i128> {
        // Why the lookup first: most hypotheses are carried unchanged along an edge, and the
        // search below costs a query to find what the state records as it is.
        if state
            .relations
            .linear
            .mutable
            .get(key)
            .is_some_and(|held| *held <= bound)
        {
            return Some(0);
        }
        let value = self.upper(&Form::of(key)?, state, DEPTH)?;
        if value <= i128::from(bound) {
            return Some(0);
        }
        value.checked_sub(i128::from(bound))
    }
    /// The relations of the caller that the callee may assume on entry. A local passed as an
    /// argument becomes the parameter, a field of `this` stays when the callee runs on the same
    /// object, and every other term is replaced by the end of its range that keeps the relation
    /// true.
    pub(in super::super) fn exported(
        &self,
        parameters: &HashMap<BindingId, BindingId>,
        same_receiver: bool,
        state: &State,
    ) -> Facts {
        let mut exported = Facts::default();
        let kept_term = |term: &Term| match term {
            Term::Value(Reference::Local(id)) => parameters
                .get(id)
                .map(|parameter| Term::Value(Reference::Local(*parameter))),
            Term::Length(Reference::Local(id)) => parameters
                .get(id)
                .map(|parameter| Term::Length(Reference::Local(*parameter))),
            Term::Value(reference) | Term::Length(reference)
                if same_receiver && receiver_field(reference) =>
            {
                Some(term.clone())
            }
            _ => None,
        };
        // Retain the original facts too: the constant bound from a dropped term can
        // survive a subsequent write to the path chosen for its equal length.
        let mut projected = std::borrow::Cow::Borrowed(&state.relations);
        for (from, to) in state.relations.equal_lengths() {
            if kept_term(from).is_none()
                && kept_term(to).is_some()
                && let (Term::Length(source), Term::Length(target)) = (from, to)
            {
                projected.to_mut().copy_length(source, target);
            }
        }
        'facts: for (key, bound) in projected.iter() {
            // Why not at the end of its range: the counter of a loop that the caller is in means
            // nothing to the callee, and the weak fact it would leave differs from call to call.
            if key.iter().any(|(term, _)| term.ghost()) {
                continue;
            }
            // Why before any term is bounded: a fact with no term the callee can name leaves
            // only a constant, which is dropped below, and bounding its terms costs a query each.
            if key.iter().all(|(term, _)| kept_term(term).is_none()) {
                continue;
            }
            let mut form = Form {
                terms: Vec::new(),
                constant: -bound,
            };
            for (term, coefficient) in key {
                let kept = kept_term(term);
                let added = match kept {
                    Some(kept) => form.add(&Form::term(kept), *coefficient),
                    None => {
                        // The least value of `coefficient * term` moves to the bound.
                        let mut single = Form::term(term.clone());
                        if *coefficient > 0 {
                            single = single.negated();
                        }
                        let Some(extreme) = self
                            .upper(&single, state, DEPTH)
                            .and_then(|value| i64::try_from(value).ok())
                        else {
                            continue 'facts;
                        };
                        // `extreme` is `-min(term)` or `max(term)`, so the least value of the
                        // product is `-|coefficient| * extreme`.
                        form.add(&Form::constant(extreme), -coefficient.abs())
                    }
                };
                if added.is_none() {
                    continue 'facts;
                }
            }
            if !form.terms.is_empty() {
                exported.at_most_zero(&form);
            }
        }
        exported
    }
    /// The orderings of the caller's arguments that hold at the call, in the callee's parameters:
    /// for each two arguments, an integer expression or an array local, the greatest value the
    /// first minus the second can have. An argument that is not a plain local (`position + size`)
    /// would otherwise reach the callee as an unrelated parameter, though the caller's guards
    /// bound it against the array it indexes.
    pub(in super::super) fn exported_arguments(
        &self,
        arguments: &[Expr],
        parameters: &[BindingId],
        same_receiver: bool,
        state: &State,
    ) -> Facts {
        let mut operands = Vec::new();
        let mut exported = Facts::default();
        // Why only arguments that call and write nothing: a relation of an argument to a field
        // would name the field as an earlier argument read it, and a later one may have moved it.
        let plain_arguments = arguments
            .iter()
            .all(|argument| runs_no_code(argument, &|_| false));
        for (argument, parameter) in arguments.iter().zip(parameters) {
            // `x & mask` with `x` not negative is at most `x`: the sign bit of `x` is clear, so
            // the result is not negative and has no bit `x` lacks below the sign bit.
            if plain_arguments
                && let ExprKind::Binary {
                    operator: BinaryOperator::BitwiseAnd,
                    left,
                    right,
                } = &argument.kind
            {
                for operand in [left, right] {
                    let not_negative = self
                        .analysis
                        .raw(operand.id)
                        .is_some_and(|range| range.kind != IntegerKind::BigInt && range.min >= 0);
                    let Some(mut form) = not_negative
                        .then(|| self.linear(operand, &mut None, true))
                        .flatten()
                    else {
                        continue;
                    };
                    if form
                        .add(&Form::term(Term::Value(Reference::Local(*parameter))), -1)
                        .is_some()
                    {
                        exported.at_most_zero(&form.negated());
                    }
                }
            }
            let operand = match &argument.kind {
                ExprKind::Local(id) if state.lengths().contains_key(&Reference::Local(*id)) => (
                    Term::Length(Reference::Local(*parameter)),
                    Form::term(Term::Length(Reference::Local(*id))),
                ),
                _ => match self.linear(argument, &mut None, true) {
                    Some(form) => (Term::Value(Reference::Local(*parameter)), form),
                    None => continue,
                },
            };
            operands.push(operand);
        }
        // The argument against each field of the receiver the callee runs on: a constant or a
        // guarded value that the field covers (`this.bits >= 3` before `drop(3)`) is at most that
        // field plus the bound the caller's ranges give the difference.
        if same_receiver && plain_arguments {
            for (first, first_form) in &operands {
                for reference in state.fields().keys() {
                    if !receiver_field(&reference) {
                        continue;
                    }
                    let field = Term::Value(reference.clone());
                    let mut difference = first_form.clone();
                    if difference.add(&Form::term(field.clone()), -1).is_none() {
                        continue;
                    }
                    let Some(bound) = self
                        .upper(&difference, state, DEPTH)
                        .and_then(|value| i64::try_from(value).ok())
                    else {
                        continue;
                    };
                    exported.at_most(&[(first.clone(), 1), (field, -1)], bound);
                }
            }
        }
        for (at, (first, first_form)) in operands.iter().enumerate() {
            for (other, (second, second_form)) in operands.iter().enumerate() {
                if at == other {
                    continue;
                }
                let mut difference = first_form.clone();
                if difference.add(second_form, -1).is_none() {
                    continue;
                }
                let Some(bound) = self
                    .upper(&difference, state, DEPTH)
                    .and_then(|value| i64::try_from(value).ok())
                else {
                    continue;
                };
                exported.at_most(&[(first.clone(), 1), (second.clone(), -1)], bound);
            }
        }
        exported
    }
    /// What a callee that answered `true` promised about the arguments and the receiver's fields:
    /// `argument + receiver.field <= bound` for an argument that is a local nothing in the test
    /// writes, as a relation.
    /// Why a plain local argument and a plain receiver: the relation names them, and a write to
    /// either drops it.
    pub(in super::super) fn import_true_facts(
        &self,
        summary: &calls::Summary,
        receiver: Option<&Expr>,
        arguments: &[Expr],
        writes: &Writes,
        footprint: Option<&write_effects::Effects>,
        state: &mut State,
    ) {
        let Some(facts) = summary.true_facts() else {
            return;
        };
        let root = match receiver {
            Some(receiver) => Reference::array(receiver),
            None => Some(Reference::This),
        };
        // Why nothing is imported when the test writes a binding of the receiver: the method ran on
        // the object the receiver named before the write, and the relation would name the new one.
        // Why nothing is imported when the callee's footprint touches the receiver path either: it
        // may have replaced the holder of the receiver before answering, and the summary describes
        // the object it ran on, not the one the path names afterwards.
        let Some(root) = root.filter(|root| {
            !writes.0.iter().any(|id| root.uses_binding(*id))
                && footprint.is_some_and(|footprint| !footprint.touches(root))
        }) else {
            return;
        };
        for fact in facts {
            let Some(ExprKind::Local(binding)) = arguments.get(fact.parameter).map(|a| &a.kind)
            else {
                continue;
            };
            let field = Reference::Field(Box::new(root.clone()), fact.shape, fact.field);
            let count = Term::Value(Reference::Local(*binding));
            let used = Term::Value(field.clone());
            let (Some(count_range), Some(used_range)) = (
                self.term_range(&count, state),
                self.term_range(&used, state),
            ) else {
                continue;
            };
            if writes.0.contains(binding)
                || [count_range, used_range]
                    .iter()
                    .any(|range| range.kind == IntegerKind::BigInt || range.min < 0)
            {
                continue;
            }
            if let Some((shape, array)) = fact.capacity {
                let capacity = Term::Length(Reference::Field(Box::new(root.clone()), shape, array));
                let mut form = Form::default().with_constant(-fact.bound);
                let kept = [(used, 1), (count, 1), (capacity, -1)]
                    .into_iter()
                    .all(|(term, sign)| form.add(&Form::term(term), sign).is_some());
                if kept {
                    state.relations.ordered(&form, &Form::default(), false);
                }
                continue;
            }
            state
                .relations
                .at_most(&[(used, 1), (count, 1)], fact.bound);
        }
    }
}
