//! Lengths of arrays as relations: the length a fresh typed array has, the arrays a store hands
//! the same length on to, what a call that answered `true` left of a field against the length of
//! an array field of the receiver, whether `target.set(source.subarray(begin, end), offset)`
//! fits, and the least length of the copy a `subarray` or `slice` call makes.
//!
//! ```ts
//! reserve(extra: number): boolean {
//!   const needed = this.length + extra;
//!   if (needed > MAX) return false;
//!   if (needed > this.data.length) {
//!     const grown = new Uint8Array(Math.min(Math.max(needed, this.data.length * 2), MAX));
//!     this.data = grown;
//!   }
//!   return true;                       // this.length + extra <= this.data.length
//! }
//! ```
use super::*;
use lengths::Reference;
use relations::{DEPTH, Form, Term};

/// The most lower bounds recorded for one allocation.
const BOUNDS: usize = 4;

/// Whether a store to `target` may change what `reference` reads.
pub(super) fn stored_through(reference: &Reference, target: &Reference) -> bool {
    match target {
        Reference::Field(_, shape, field) => reference.through_field(*shape, *field),
        Reference::Local(id) | Reference::Module(id) => reference.uses_binding(*id),
        Reference::Entry(_) => false,
        _ => true,
    }
}

/// An array field of a constructed object: `least <= field - form <= most`.
pub(super) struct ConstructedLength {
    pub(super) field: (ShapeId, FieldId),
    pub(super) form: Form,
    pub(super) least: Option<i64>,
    pub(super) most: Option<i64>,
}

/// The caller paths a callee's return-length summary can still name after the call.
struct ResultLinkInputs<'arguments, 'summary> {
    arguments: &'arguments [Expr],
    links: &'summary [calls::ResultLink],
    preserved: Vec<bool>,
    /// The length form of each argument at call entry, where the caller can use it after the
    /// call. Empty-term forms are exact literal/allocated lengths; a single current length term
    /// additionally needs the return-preserved path and a read-only callee parameter.
    entry: Vec<Option<Form>>,
}

impl ResultLinkInputs<'_, '_> {
    /// The caller path a return-time link names, still holding the array it named when the
    /// callee returned.
    fn source(&self, link: &calls::ResultLink, target: Option<&Reference>) -> Option<Reference> {
        if self.preserved.get(link.parameter) != Some(&true) {
            return None;
        }
        let source = Reference::array(self.arguments.get(link.parameter)?)?;
        (!target.is_some_and(|target| stored_through(&source, target))).then_some(source)
    }
    /// The length form of the argument captured at call entry for an entry-base link.
    fn entry_form(&self, link: &calls::ResultLink) -> Option<&Form> {
        self.entry.get(link.parameter)?.as_ref()
    }
}

impl Walk<'_> {
    /// Relations about the length of `target` once `target = value` ran, for a fresh typed array
    /// and for an array another path holds. Call it after the store dropped what `target` held;
    /// a returned copy interval is recorded after the store's own length invalidation.
    pub(super) fn relate_array_store(
        &self,
        target: &Reference,
        value: &Expr,
        state: &mut State,
    ) -> Option<lengths::CopyRange> {
        if !state.live {
            return None;
        }
        if let ExprKind::New {
            target: NewTarget::TypedArray(_),
            arguments,
        } = &value.kind
        {
            if let [length] = arguments.as_slice() {
                self.relate_new_length(target, length, state);
            }
            return None;
        }
        if let ExprKind::New {
            target: NewTarget::Array(_),
            arguments,
        } = &value.kind
            && let [length] = arguments.as_slice()
        {
            self.relate_new_list_length(target, length, state);
            return None;
        }
        let count = match &value.kind {
            ExprKind::Array { items, .. }
                if items
                    .iter()
                    .any(|item| matches!(item, ArrayItem::Spread(_))) =>
            {
                self.relate_spread_length(target, items, state);
                return None;
            }
            ExprKind::Array { items, .. } => items
                .iter()
                .all(|item| matches!(item, ArrayItem::Element(_)))
                .then(|| i64::try_from(items.len()).ok())
                .flatten(),
            // This target is a checked list of actual items, not a length expression.
            // Outside an immutable unaliased local, keep the existing conservative path.
            ExprKind::New {
                target: NewTarget::TypedArrayLiteral(_),
                arguments,
            } => self
                .private_array(target)
                .then(|| i32::try_from(arguments.len()).ok().map(i64::from))
                .flatten(),
            ExprKind::Conditional { yes, no, .. } => {
                self.relate_conditional_length(target, yes, no, state);
                return None;
            }
            ExprKind::New {
                target: NewTarget::Constructor { .. },
                ..
            } => {
                self.relate_constructed_lengths(target, value, state);
                return None;
            }
            ExprKind::Call {
                target: called,
                receiver,
                arguments,
            } => {
                // The producer's actual evaluated snapshot receipt is
                // independent of the Map's subsequent cardinality/effects.
                if collection_sizes::snapshot_call(value).is_some()
                    && let Some(least) = self
                        .analysis
                        .local_length
                        .get(value.id)
                        .and_then(i64::checked_neg)
                        .filter(|least| *least > 0)
                {
                    state
                        .relations
                        .at_most(&[(Term::Length(target.clone()), -1)], -least);
                    return Some(lengths::CopyRange {
                        target: target.clone(),
                        least: Some(least),
                        most: None,
                    });
                }
                self.relate_result_links(target, value, state);
                self.relate_object_links(target, value, state);
                let view = self.relate_view(target, value, state);
                return view.or_else(|| {
                    self.relate_copy_length(target, called, receiver.as_deref(), arguments, state)
                });
            }
            _ => {
                if let Some(source) = Reference::array(value)
                    && !stored_through(&source, target)
                {
                    state.relations.copy_length(&source, target);
                    // A copy only restates facts already known. Keep the equality for guards
                    // encountered later, until a write invalidates either path.
                    if self.carriers.write_effects.fixed_length(value)
                        && matches!(target, Reference::Local(_))
                    {
                        state.relations.equal(&Form::difference(
                            &Term::Length(target.clone()),
                            &Term::Length(source),
                        ));
                    }
                }
                return None;
            }
        };
        if let Some(count) = count {
            // Why both ends: a loop that pushes once per step relates its counter to the
            // length only from an exact start.
            let length = Term::Length(target.clone());
            state.relations.at_most(&[(length.clone(), 1)], count);
            state.relations.at_most(&[(length, -1)], -count);
        }
        None
    }
    /// `target = [a, ...b, c]`: the new list has as many items as the elements written out and
    /// the arrays spread into it have together.
    fn relate_spread_length(&self, target: &Reference, items: &[ArrayItem], state: &mut State) {
        let Some(form) = self.spread_length_form(items, Some(target)) else {
            return;
        };
        let list = Form::term(Term::Length(target.clone()));
        state.relations.ordered(&form, &list, false);
        state.relations.ordered(&list, &form, false);
    }
    /// The length of the array `value` evaluates to, as a form over the lengths of the arrays it
    /// names: an array held in a path, or a literal that spreads such arrays. `target` is the path
    /// the value is stored to, when it is stored, which no source may run through.
    pub(super) fn array_length_form(
        &self,
        value: &Expr,
        target: Option<&Reference>,
    ) -> Option<Form> {
        match &value.kind {
            ExprKind::Array { items, .. } => self.spread_length_form(items, target),
            ExprKind::Call { .. } => self.exact_result_form(value, target),
            _ => {
                let source = Reference::array(value)?;
                (!target.is_some_and(|target| stored_through(&source, target)))
                    .then(|| Form::term(Term::Length(source)))
            }
        }
    }
    /// Whether the array `reference` names is the same, and as long, after evaluating all of
    /// `value` as before: the owner's answer for the whole expression.
    fn length_holds(&self, reference: &Reference, value: &Expr) -> bool {
        let mut writes = Writes::default();
        writes.expr(value);
        let effects = self.carriers.write_effects.evaluation(value);
        length_survives(reference, Some(&effects), &writes)
    }
    /// The count of the written items plus the lengths of the spread arrays. Why every source is
    /// asked of every item: the form is read after all of them ran.
    fn spread_length_form(&self, items: &[ArrayItem], target: Option<&Reference>) -> Option<Form> {
        let mut form = Form::default();
        let mut sources = Vec::new();
        for item in items {
            match item {
                ArrayItem::Element(_) => {
                    form.add(&Form::default().with_constant(1), 1)?;
                }
                ArrayItem::Spread(operand) => {
                    let source = Reference::array(operand)?;
                    if target.is_some_and(|target| stored_through(&source, target)) {
                        return None;
                    }
                    let terms = form.terms().len();
                    form.add(&Form::term(Term::Length(source.clone())), 1)?;
                    // Only the first positive contribution adds a term. Each copy still counts,
                    // but the effect check need only visit that reference once.
                    if form.terms().len() > terms {
                        sources.push(source);
                    }
                }
                ArrayItem::Guarded { .. } => return None,
            }
        }
        for item in items {
            match item {
                ArrayItem::Element(value) | ArrayItem::Spread(value) => {
                    if !sources
                        .iter()
                        .all(|source| self.length_holds(source, value))
                    {
                        return None;
                    }
                }
                ArrayItem::Guarded { .. } => return None,
            }
        }
        Some(form)
    }
    /// Whether the callee's parameter at `index` is required and its entry array's length is not
    /// changed by the call, so the caller's current reference still has the length it had at
    /// entry. Why the write footprint and not `read_only_parameters`: a parameter local reassigned
    /// after the copy changes which array the local names, not the entry array's length.
    fn entry_parameter_unchanged(&self, function: FunctionId, index: usize) -> bool {
        let Some(program) = self.program else {
            return false;
        };
        let Some(callee) = program.functions.get(&function) else {
            return false;
        };
        let Some(parameter) = callee.parameters.get(index) else {
            return false;
        };
        if !matches!(parameter.initialization, ParameterInit::Required) {
            return false;
        }
        self.carriers
            .write_effects
            .get(function)
            .is_some_and(|effects| {
                !effects.unknown
                    && !effects.unnamed
                    && !effects.resizes.may(&Reference::Local(parameter.binding))
            })
    }

    /// A ResultLink bounds the evaluated parameter's length at normal return, or its required
    /// entry allocation length. Using a return-time link also requires the caller's path to
    /// still hold that same array. The array itself may resize for a return-time link: this
    /// checks the argument expression, not its length read. An entry-base link uses only the
    /// entry length form that `array_length_form` or `fresh_length` actually proves; a current
    /// path additionally needs the preserved allocation and a callee that does not resize it.
    fn result_link_inputs<'a>(
        &self,
        value: &'a Expr,
        target: Option<&Reference>,
    ) -> Option<ResultLinkInputs<'a, '_>> {
        let ExprKind::Call {
            target: CallTarget::Project { function, .. },
            receiver,
            arguments,
        } = &value.kind
        else {
            return None;
        };
        if self.is_async(*function) || self.carriers.write_effects.recursive(*function) {
            return None;
        }
        let links = self.observed.summary(function)?.result_links();
        if links.is_empty() {
            return None;
        }
        // Keep the existing lexical-write restriction for the enclosing store, whose
        // target receiver may already have been evaluated when the arguments run.
        let mut writes = Writes::default();
        arguments.iter().for_each(|argument| writes.expr(argument));
        if let Some(receiver) = receiver {
            writes.expr(receiver);
        }
        if !writes.0.is_empty() {
            return None;
        }
        let preserved = self
            .carriers
            .write_effects
            .preserved_call_arguments(*function, arguments);
        let mut entry = Vec::with_capacity(arguments.len());
        for (index, argument) in arguments.iter().enumerate() {
            let form = self.array_length_form(argument, target).or_else(|| {
                let length = crate::array_arguments::fresh_length(argument)?;
                Some(Form::default().with_constant(i64::from(length)))
            });
            let form = form.filter(|form| {
                if form.terms().is_empty() {
                    return true;
                }
                let Some(source) = Reference::array(argument) else {
                    return false;
                };
                let direct = form.addend() == 0
                    && matches!(form.terms(), [(Term::Length(reference), 1)] if *reference == source);
                direct
                    && preserved.get(index) == Some(&true)
                    && self.entry_parameter_unchanged(*function, index)
            });
            entry.push(form);
        }
        Some(ResultLinkInputs {
            arguments,
            links,
            preserved,
            entry,
        })
    }

    /// The length of what a call returns, as the length of a still-current argument, or the
    /// argument's entry length form, plus the constant the callee's summary proved.
    fn exact_result_form(&self, value: &Expr, target: Option<&Reference>) -> Option<Form> {
        let inputs = self.result_link_inputs(value, target)?;
        inputs.links.iter().find_map(|link| {
            let exact = link.least.filter(|least| Some(*least) == link.most)?;
            let mut form = match link.base {
                calls::ResultBase::AtReturn => {
                    Form::term(Term::Length(inputs.source(link, target)?))
                }
                calls::ResultBase::AtEntry => inputs.entry_form(link)?.clone(),
            };
            form.add(&Form::default().with_constant(exact), 1)?;
            Some(form)
        })
    }
    /// Forms that each bound the length of the evaluated call result from below: the result is
    /// at least each of them. An entry-base link uses the argument's captured entry length form;
    /// a return-base link uses the preserved caller path the callee measured at its return.
    pub(super) fn result_link_lower_forms(&self, value: &Expr) -> Vec<Form> {
        let Some(inputs) = self.result_link_inputs(value, None) else {
            return Vec::new();
        };
        inputs
            .links
            .iter()
            .filter_map(|link| {
                let least = link.least?;
                let mut form = match link.base {
                    calls::ResultBase::AtReturn => {
                        let source = inputs.source(link, None)?;
                        Form::term(Term::Length(source))
                    }
                    calls::ResultBase::AtEntry => inputs.entry_form(link)?.clone(),
                };
                form.add(&Form::default().with_constant(least), 1)?;
                Some(form)
            })
            .collect()
    }
    /// After `target = test ? a : b` where both arms have the same length form: the target's
    /// length is that form, whichever arm ran.
    fn relate_conditional_length(
        &self,
        target: &Reference,
        yes: &Expr,
        no: &Expr,
        state: &mut State,
    ) {
        let (Some(first), Some(second)) = (
            self.array_length_form(yes, Some(target)),
            self.array_length_form(no, Some(target)),
        ) else {
            return;
        };
        if first != second {
            return;
        }
        let list = Form::term(Term::Length(target.clone()));
        state.relations.ordered(&first, &list, false);
        state.relations.ordered(&list, &first, false);
    }
    /// For `new C(args)`: each array field of the object with the length form of the array the
    /// constructor was given for it and the bounds its summary states, `least <= field - form <=
    /// most`. An omitted argument is the parameter's default, which must be a list of a known
    /// count. Nothing for a form that reads a path the construction may change.
    pub(super) fn constructed_forms(
        &self,
        value: &Expr,
        target: Option<&Reference>,
    ) -> Vec<ConstructedLength> {
        let ExprKind::New {
            target: NewTarget::Constructor { function, .. },
            arguments,
        } = &value.kind
        else {
            return Vec::new();
        };
        let (Some(program), Some(summary)) = (self.program, self.observed.summary(function)) else {
            return Vec::new();
        };
        let Some(callee) = program.functions.get(function) else {
            return Vec::new();
        };
        summary
            .length_links()
            .iter()
            .filter_map(|link| {
                let form = match arguments.get(link.parameter) {
                    Some(argument) => self.array_length_form(argument, target),
                    None => callee
                        .parameters
                        .get(link.parameter)
                        .and_then(|parameter| match &parameter.initialization {
                            ParameterInit::Default(default) => {
                                self.array_length_form(default, None)
                            }
                            _ => None,
                        })
                        .filter(|form| form.terms().is_empty()),
                }?;
                // Why the whole construction: the form is read after every argument and the
                // constructor ran.
                let holds = form.terms().iter().all(|(term, _)| match term {
                    Term::Value(source) | Term::Length(source) | Term::Resized(source) => {
                        self.length_holds(source, value)
                    }
                    Term::Elem(..) | Term::Moved(_) | Term::Covered(..) => false,
                });
                holds.then_some(ConstructedLength {
                    field: link.field,
                    form,
                    least: link.least,
                    most: link.most,
                })
            })
            .collect()
    }
    /// After `target = new C(args)`: the lengths of the array fields of the object against the
    /// arrays passed to the constructor, as its summary states them.
    fn relate_constructed_lengths(&self, target: &Reference, value: &Expr, state: &mut State) {
        if !state.live {
            return;
        }
        for ConstructedLength {
            field,
            form: parameter,
            least,
            most,
        } in self.constructed_forms(value, Some(target))
        {
            let mut difference = Form::term(Term::Length(Reference::Field(
                Box::new(target.clone()),
                field.0,
                field.1,
            )));
            if difference.add(&parameter, -1).is_none() {
                continue;
            }
            self.relate_difference(&difference, least, most, state);
        }
    }
    /// `least <= difference <= most` where an end is known.
    fn relate_difference(
        &self,
        difference: &Form,
        least: Option<i64>,
        most: Option<i64>,
        state: &mut State,
    ) {
        if let Some(most) = most {
            let mut form = difference.clone();
            if form.add(&Form::default().with_constant(-most), 1).is_some() {
                state.relations.at_most_zero(&form);
            }
        }
        if let Some(least) = least {
            let mut form = difference.negated();
            if form.add(&Form::default().with_constant(least), 1).is_some() {
                state.relations.at_most_zero(&form);
            }
        }
    }
    /// After `target = receiver.f(args)` for a method that returns a new object whose array
    /// fields have the length of array fields of its receiver: the fields of the target against
    /// the fields of the receiver. Why only a receiver that is a local or `this` and an object
    /// the callee made: no other path names it, and the receiver's fields are read as they stand
    /// after the call, which is where the callee measured them.
    fn relate_object_links(&self, target: &Reference, value: &Expr, state: &mut State) {
        let ExprKind::Call {
            target: CallTarget::Project { function, .. },
            receiver: Some(receiver),
            arguments,
        } = &value.kind
        else {
            return;
        };
        if !state.live
            || self.is_async(*function)
            || self.carriers.write_effects.recursive(*function)
        {
            return;
        }
        let root = match &receiver.kind {
            ExprKind::This => Reference::This,
            ExprKind::Local(id) => Reference::Local(*id),
            _ => return,
        };
        if stored_through(&root, target) {
            return;
        }
        let Some(summary) = self.observed.summary(function) else {
            return;
        };
        let mut writes = Writes::default();
        arguments.iter().for_each(|argument| writes.expr(argument));
        if !writes.0.is_empty() {
            return;
        }
        for link in summary.object_links() {
            let mut difference = Form::term(Term::Length(Reference::Field(
                Box::new(target.clone()),
                link.field.0,
                link.field.1,
            )));
            let source = Form::term(Term::Length(Reference::Field(
                Box::new(root.clone()),
                link.source.0,
                link.source.1,
            )));
            if difference.add(&source, -1).is_none() {
                continue;
            }
            self.relate_difference(&difference, link.least, link.most, state);
        }
    }
    /// Relate the result's length to a caller path that still holds the evaluated array.
    fn relate_result_links(&self, target: &Reference, value: &Expr, state: &mut State) {
        if !state.live {
            return;
        }
        let Some(inputs) = self.result_link_inputs(value, Some(target)) else {
            return;
        };
        for link in inputs.links {
            let mut difference = Form::term(Term::Length(target.clone()));
            let subtracted = match link.base {
                calls::ResultBase::AtReturn => {
                    let Some(source) = inputs.source(link, Some(target)) else {
                        continue;
                    };
                    Form::term(Term::Length(source))
                }
                calls::ResultBase::AtEntry => {
                    let Some(form) = inputs.entry_form(link) else {
                        continue;
                    };
                    form.clone()
                }
            };
            if difference.add(&subtracted, -1).is_none() {
                continue;
            }
            self.relate_difference(&difference, link.least, link.most, state);
        }
    }
    /// `new Array(length)` with a whole-number length makes a list of exactly that length: the
    /// length argument is not a read of the list, so relating both ends is the allocation's own
    /// fact. A length that may not be a whole number from zero throws or builds a one-item list,
    /// so the argument must be a proven array index.
    fn relate_new_list_length(&self, target: &Reference, length: &Expr, state: &mut State) {
        if !crate::effects::reads_only(length)
            || !self
                .analysis
                .get(length.id)
                .is_some_and(|r| r.min >= 0 && r.max < i64::from(u32::MAX))
        {
            return;
        }
        let Some(form) = self.linear(length, &mut None, true) else {
            return;
        };
        if form.terms().iter().any(|(term, _)| match term {
            Term::Value(reference) | Term::Length(reference) | Term::Resized(reference) => {
                stored_through(reference, target)
            }
            Term::Elem(..) | Term::Moved(..) | Term::Covered(..) => false,
        }) {
            return;
        }
        let list = Form::term(Term::Length(target.clone()));
        state.relations.ordered(&form, &list, false);
        state.relations.ordered(&list, &form, false);
    }
    /// `target.length >= bound` for each linear form the length argument is at least, so far as a
    /// bound reads no path the store wrote.
    fn relate_new_length(&self, target: &Reference, length: &Expr, state: &mut State) {
        // Why pure only: a bound names what an operand holds after the whole argument ran.
        if !crate::effects::reads_only(length) {
            return;
        }
        let mut leaves = Vec::new();
        self.leaves(length, &mut leaves);
        let mut recorded = 0;
        for leaf in leaves {
            let Some(bound) = self.linear(leaf, &mut None, true) else {
                continue;
            };
            if bound.terms().iter().any(|(term, _)| match term {
                Term::Value(reference) | Term::Length(reference) | Term::Resized(reference) => {
                    stored_through(reference, target)
                }
                Term::Elem(..) | Term::Moved(_) | Term::Covered(..) => false,
            }) || !self.at_least(length, &bound, state)
            {
                continue;
            }
            state
                .relations
                .ordered(&bound, &Form::term(Term::Length(target.clone())), false);
            recorded += 1;
            if recorded == BOUNDS {
                break;
            }
        }
    }
    /// The operands of the `Math.max` and `Math.min` the expression is made of.
    fn leaves<'e>(&self, expr: &'e Expr, found: &mut Vec<&'e Expr>) {
        match min_max(expr) {
            Some((_, left, right)) => {
                self.leaves(left, found);
                self.leaves(right, found);
            }
            None => found.push(expr),
        }
    }
    /// Whether `expr` is at least `bound`, an exact integer form. A `Math.max` operand that is
    /// not known to be a number could be `NaN`, which the result would then be.
    fn at_least(&self, expr: &Expr, bound: &Form, state: &State) -> bool {
        let exact = |operand: &Expr| self.analysis.raw(operand.id).is_some();
        match min_max(expr) {
            Some((true, left, right)) => {
                self.at_least(left, bound, state) && self.at_least(right, bound, state)
            }
            Some((false, left, right)) => {
                (self.at_least(left, bound, state) && exact(right))
                    || (self.at_least(right, bound, state) && exact(left))
            }
            None => {
                // By the relations, and by the range of an operand no form names (a constant).
                let by_relation = self.linear(expr, &mut None, true).is_some_and(|value| {
                    let mut gap = bound.clone();
                    gap.add(&value, -1).is_some()
                        && self
                            .upper(&gap, state, relations::DEPTH)
                            .is_some_and(|gap| gap <= 0)
                });
                by_relation
                    || self.analysis.raw(expr.id).is_some_and(|range| {
                        self.upper(bound, state, relations::DEPTH)
                            .is_some_and(|greatest| greatest <= i128::from(range.min))
                    })
            }
        }
    }
    /// Records whether the `set` call fits whatever the operands are at run time: the range
    /// `begin..end` lies inside the source and `offset` leaves room for it in the target, so the
    /// call raises no `RangeError` and clamps nothing.
    pub(super) fn record_set(&mut self, call: &Expr, state: &State) {
        let ExprKind::Call {
            target: CallTarget::Host(HostCall::TypedArraySet),
            receiver: Some(target),
            arguments,
        } = &call.kind
        else {
            return;
        };
        let room = self.set_room(target, arguments, state);
        self.analysis.set_room.record(call.id, room);
    }
    /// `Some(0)` when the call fits whatever the operands are at run time, `Some(1)` when it raises
    /// no `RangeError` but may clamp the end of the range to the source's length, and `None`.
    fn set_room(&self, target: &Expr, arguments: &[Expr], state: &State) -> Option<i64> {
        let [source, begin, end, offset] = arguments else {
            return None;
        };
        // Why every operand is pure: the forms below read the state after all of them ran, so an
        // operand that writes what an earlier one read would make them describe other values.
        if !crate::effects::reads_only(target) || !arguments.iter().all(crate::effects::reads_only)
        {
            return None;
        }
        let (Some(target), Some(source)) = (Reference::array(target), Reference::array(source))
        else {
            return None;
        };
        let (target, source) = (Term::Length(target), Term::Length(source));
        let absent = |operand: &Expr| matches!(operand.kind, ExprKind::Literal(Literal::Undefined));
        let form = |operand: &Expr, missing: Form| {
            if absent(operand) {
                Some(missing)
            } else {
                self.linear(operand, &mut None, true)
            }
        };
        let (Some(begin), Some(end), Some(offset)) = (
            form(begin, Form::default()),
            form(end, Form::term(source.clone())),
            form(offset, Form::default()),
        ) else {
            return None;
        };
        let at_most_zero = |terms: &[(&Form, i64)], extra: &[(Term, i64)]| {
            let mut gap = Form::default();
            let built = terms
                .iter()
                .all(|(form, sign)| gap.add(form, *sign).is_some())
                && extra
                    .iter()
                    .all(|(term, sign)| gap.add(&Form::term(term.clone()), *sign).is_some());
            built
                && self
                    .upper(&gap, state, relations::DEPTH)
                    .is_some_and(|gap| gap <= 0)
        };
        let r = [
            at_most_zero(&[(&begin, -1)], &[]),
            at_most_zero(&[(&begin, 1), (&end, -1)], &[]),
            at_most_zero(&[(&end, 1)], &[(source.clone(), -1)]),
            at_most_zero(&[(&offset, -1)], &[]),
            at_most_zero(
                &[(&offset, 1), (&end, 1), (&begin, -1)],
                &[(target.clone(), -1)],
            ),
        ];
        // Why the end may leave the source: the copy takes `min(end, source length) - begin` bytes
        // from a begin that is not below zero, which is at most `end - begin`, so the room for
        // `end - begin` in the target is room for the copy.
        let clamped = r[0] && r[1] && r[3] && r[4];
        if r.iter().all(|r| *r) {
            Some(0)
        } else {
            clamped.then_some(1)
        }
    }
    /// What a function that answered `true` left of a field of `this` plus a parameter against
    /// the length of an array field of `this`: `field + parameter <= array.length`.
    pub(super) fn capacity_facts_at(&self, state: &State) -> Vec<calls::TrueFact> {
        let (mut fields, mut arrays) = (Vec::new(), Vec::new());
        for (key, _) in state.relations.iter() {
            for (term, _) in key {
                match term {
                    Term::Value(Reference::Field(root, shape, field))
                        if **root == Reference::This =>
                    {
                        fields.push((*shape, *field));
                    }
                    Term::Length(Reference::Field(root, shape, field))
                        if **root == Reference::This =>
                    {
                        arrays.push((*shape, *field));
                    }
                    _ => {}
                }
            }
        }
        fields.sort_unstable_by_key(|(shape, field)| (shape.0, field.0));
        fields.dedup();
        arrays.sort_unstable_by_key(|(shape, field)| (shape.0, field.0));
        arrays.dedup();
        let this = |shape, field| Reference::Field(Box::new(Reference::This), shape, field);
        let mut facts = Vec::new();
        for &(shape, field) in &fields {
            for &(array_shape, array) in &arrays {
                for (parameter, id) in self.parameters.iter().enumerate() {
                    if !self.unassigned.contains(id) {
                        continue;
                    }
                    let mut form = Form::default();
                    let built = [
                        (Term::Value(this(shape, field)), 1),
                        (Term::Value(Reference::Local(*id)), 1),
                        (Term::Length(this(array_shape, array)), -1),
                    ]
                    .into_iter()
                    .all(|(term, sign)| form.add(&Form::term(term), sign).is_some());
                    let Some(bound) = self
                        .upper(&form, state, relations::DEPTH)
                        .and_then(|bound| i64::try_from(bound).ok())
                        .filter(|_| built)
                        .filter(|bound| bound.abs() <= i64::from(i32::MAX))
                    else {
                        continue;
                    };
                    facts.push(calls::TrueFact {
                        parameter,
                        shape,
                        field,
                        capacity: Some((array_shape, array)),
                        bound,
                    });
                }
            }
        }
        facts
    }
}

/// `Math.min(left, right)` as `(true, ..)` and `Math.max(left, right)` as `(false, ..)`.
fn min_max(expr: &Expr) -> Option<(bool, &Expr, &Expr)> {
    let ExprKind::Call {
        target: CallTarget::Host(HostCall::Math(operation)),
        arguments,
        ..
    } = &expr.kind
    else {
        return None;
    };
    let [left, right] = arguments.as_slice() else {
        return None;
    };
    match operation {
        MathIntrinsic::Min => Some((true, left, right)),
        MathIntrinsic::Max => Some((false, left, right)),
        _ => None,
    }
}

// `source.subarray(begin, end)` and `source.slice(begin, end)` clamp a begin and an end that are
// not below zero to the source's length, so the copy has `max(0, min(end, length) - min(begin,
// length))` elements. A begin or an end that may be below zero counts from the end and is not
// modelled: the call is then left without a bound.
/// The operands of a view call as forms of the current terms.
struct Window {
    begin: Form,
    end: Form,
    length: Form,
    slice: bool,
}

impl Walk<'_> {
    /// Records the least length of the copy `call` makes, after all of its operands were evaluated.
    pub(super) fn record_view(&mut self, call: &Expr, state: &State) {
        if !matches!(
            call.kind,
            ExprKind::Call {
                target: CallTarget::Host(HostCall::TypedArraySubarray | HostCall::ArraySlice),
                ..
            }
        ) {
            return;
        }
        let least = self.view_least(call, state);
        self.analysis
            .view_room
            .record(call.id, least.map(|least| -least));
    }
    /// Relates the length of `target` to the operands of the view call that was stored into it.
    pub(super) fn relate_view(
        &self,
        target: &Reference,
        call: &Expr,
        state: &mut State,
    ) -> Option<lengths::CopyRange> {
        let window = self.view_window(call, state)?;
        let length = Form::term(Term::Length(target.clone()));
        if let Some(least) = self.view_count(&window, state).filter(|least| *least > 0) {
            state
                .relations
                .ordered(&Form::default().with_constant(least), &length, false);
        }
        // The copy has at least `end - begin` elements when the end does not pass the source's
        // length, and at least `length - begin` when the end does not stop short of it.
        let measured = |from: &Form| {
            let mut count = from.clone();
            count.add(&window.begin, -1)?;
            Some(count)
        };
        for (inside, count) in [
            (
                self.least_difference(&window.length, &window.end, state),
                measured(&window.end),
            ),
            (
                self.least_difference(&window.end, &window.length, state),
                measured(&window.length),
            ),
        ] {
            let Some(count) = count.filter(|_| inside.is_some_and(|inside| inside >= 0)) else {
                continue;
            };
            let through_target = count.terms().iter().any(|(term, _)| match term {
                Term::Value(reference) | Term::Length(reference) | Term::Resized(reference) => {
                    super::store_lengths::stored_through(reference, target)
                }
                Term::Elem(..) | Term::Moved(_) | Term::Covered(..) => false,
            });
            if !through_target {
                state.relations.ordered(&count, &length, false);
            }
        }
        if !window.slice {
            return None;
        }
        // Every slice copies no more elements than the source holds.
        if self.copy_form_free(&window.length, target) {
            state.relations.ordered(&length, &window.length, false);
        }
        let exact = if window.begin.terms().is_empty()
            && window.begin.addend() == 0
            && window.end == window.length
        {
            Some(window.length.clone())
        } else {
            let at_least = |to: &Form, from: &Form| {
                self.least_difference(to, from, state)
                    .is_some_and(|difference| difference >= 0)
            };
            if at_least(&window.end, &window.length) && at_least(&window.length, &window.begin) {
                let mut count = window.length.clone();
                count.add(&window.begin, -1).map(|()| count)
            } else if at_least(&window.length, &window.end) && at_least(&window.end, &window.begin)
            {
                let mut count = window.end.clone();
                count.add(&window.begin, -1).map(|()| count)
            } else {
                None
            }
        };
        exact.and_then(|exact| self.relate_exact_length(target, exact, state))
    }
    /// Whether `form` reads only source lengths the store to `target` cannot overwrite.
    fn copy_form_free(&self, form: &Form, target: &Reference) -> bool {
        form.terms().iter().all(|(term, _)| match term {
            Term::Length(source) => !stored_through(source, target),
            _ => false,
        })
    }
    /// `target` is a fresh copy whose length is exactly `form` after evaluating the call.
    fn relate_exact_length(
        &self,
        target: &Reference,
        form: Form,
        state: &mut State,
    ) -> Option<lengths::CopyRange> {
        if !self.copy_form_free(&form, target) {
            return None;
        }
        let most = self
            .upper(&form, state, DEPTH)
            .and_then(|value| i64::try_from(value).ok())
            .filter(|most| (0..=i64::from(i32::MAX)).contains(most));
        let least = self
            .upper(&form.negated(), state, DEPTH)
            .and_then(|value| i64::try_from(value).ok())
            .filter(|least| *least <= 0)
            .map(|least| least.saturating_neg().min(i64::from(i32::MAX)))
            .filter(|least| *least > 0);
        let length = Form::term(Term::Length(target.clone()));
        state.relations.ordered(&form, &length, false);
        state.relations.ordered(&length, &form, false);
        if let Some(most) = most {
            state
                .relations
                .at_most(&[(Term::Length(target.clone()), 1)], most);
        }
        if let Some(least) = least {
            state
                .relations
                .at_most(&[(Term::Length(target.clone()), -1)], -least);
        }
        Some(lengths::CopyRange {
            target: target.clone(),
            least,
            most,
        })
    }
    /// `target = receiver.concat(args)` or another copy of whole arrays: it is as long as all of
    /// them and the elements appended to them, once all operands are pure.
    fn relate_copy_length(
        &self,
        target: &Reference,
        called: &CallTarget,
        receiver: Option<&Expr>,
        arguments: &[Expr],
        state: &mut State,
    ) -> Option<lengths::CopyRange> {
        let host = match called {
            CallTarget::Host(host) => host,
            CallTarget::Project { .. } => return None,
        };
        let receiver = receiver?;
        let kinds = &self.carriers.kinds;
        let copy = crate::array_kinds::copy_sources(kinds, host, receiver, arguments)?;
        // Why no undecided operand: it adds one element or its own length.
        if !copy.whole || !copy.undecided.is_empty() {
            return None;
        }
        if !crate::effects::reads_only(receiver)
            || !arguments.iter().all(crate::effects::reads_only)
        {
            return None;
        }
        let mut form = Form::default().with_constant(i64::try_from(copy.elements.len()).ok()?);
        for array in &copy.arrays {
            form.add(&self.array_length_form(array, Some(target))?, 1)?;
        }
        self.relate_exact_length(target, form, state)
    }
    /// The operands of `call` when it is a view call whose forms mean what the clamp formula says.
    fn view_window(&self, call: &Expr, state: &State) -> Option<Window> {
        let ExprKind::Call {
            target: CallTarget::Host(host @ (HostCall::TypedArraySubarray | HostCall::ArraySlice)),
            receiver: Some(source),
            arguments,
        } = &call.kind
        else {
            return None;
        };
        // Why every operand is pure: the forms below read the state after all of them ran, so an
        // operand that writes what an earlier one read would make them describe other values.
        if arguments.len() > 2
            || !crate::effects::reads_only(source)
            || !arguments.iter().all(crate::effects::reads_only)
        {
            return None;
        }
        let length = self.array_length_form(source, None)?;
        let operand = |at: usize, missing: &Form| match arguments.get(at) {
            Some(operand) if !matches!(operand.kind, ExprKind::Literal(Literal::Undefined)) => {
                self.linear(operand, &mut None, true)
            }
            _ => Some(missing.clone()),
        };
        let begin = operand(0, &Form::default())?;
        let end = operand(1, &length)?;
        // Why each must be at least zero: the formula clamps from above only.
        let zero = Form::default();
        if self.least_difference(&begin, &zero, state)? < 0
            || self.least_difference(&end, &zero, state)? < 0
        {
            return None;
        }
        Some(Window {
            begin,
            end,
            length,
            slice: *host == HostCall::ArraySlice,
        })
    }
    fn view_least(&self, call: &Expr, state: &State) -> Option<i64> {
        self.view_count(&self.view_window(call, state)?, state)
    }
    /// `min(end, length) - min(begin, length) >= min(end - begin, length - begin)` for a begin and
    /// an end of at least zero, by cases on which of the three the length is below.
    fn view_count(&self, window: &Window, state: &State) -> Option<i64> {
        let count = self
            .least_difference(&window.end, &window.begin, state)?
            .min(self.least_difference(&window.length, &window.begin, state)?);
        Some(count.clamp(0, i64::from(i32::MAX)))
    }
    /// The least value `to - from` can have.
    fn least_difference(&self, to: &Form, from: &Form, state: &State) -> Option<i64> {
        let mut gap = Form::default();
        gap.add(from, 1)?;
        gap.add(to, -1)?;
        i64::try_from(self.upper(&gap, state, DEPTH)?.checked_neg()?).ok()
    }
}
