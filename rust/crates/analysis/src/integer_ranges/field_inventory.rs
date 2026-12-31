//! The facts about the number and bigint fields of class instances that the program fixes: where
//! each starts and every store that writes it. The hypotheses about their ranges are not here.
use super::*;
use typeudon_hir::write::{Change, Operand};

type Key = (ShapeId, FieldId);

/// What the program says about a number or bigint field of a class instance, apart from what is
/// assumed about it: where it starts and what every store writes.
#[derive(Clone)]
pub(super) struct Inventory {
    pub(super) bases: Vec<ExprId>,
    pub(super) initializers: Vec<ExprId>,
    /// The ranges of the literals a `Ready` object's fields start as. Why not initializer
    /// expressions: such an object has no constructor, so nothing in the program writes them.
    pub(super) literals: Vec<Range>,
    pub(super) stores: Vec<ExprId>,
    /// The values the stores write, which decide whether the field can hold `-0`.
    pub(super) values: Vec<Expr>,
    /// A store whose result can be `-0` although its range does not show it (`*=`, `/=`, `%=`).
    pub(super) may_be_negative_zero: bool,
    /// A record spread also writes the field, with a value this inventory does not follow.
    pub(super) unfollowed: bool,
    /// A bigint field: its one hypothesis is the safe-integer range, which `remove_unproved`
    /// never widens. Why no growth: a bigint outside that range has no Int64 cell to fall back to.
    pub(super) big: bool,
    /// The stores the entry-value proof proves leave the field at or above zero, though the range of
    /// what they store (`d - 1`) reaches below it.
    pub(super) balanced: HashSet<ExprId>,
    /// The upper bound the entry-value proof proves from the runs of the methods that step the field up
    /// (`executions`), with the plan it was summed from; it holds only while the trips it was
    /// computed from do.
    pub(super) cap: Option<(field_entries::Cap, i64)>,
    /// The stores that copy another object field, by the field they read: what they leave in the
    /// field is what that field holds, gap included.
    pub(super) copies: HashMap<ExprId, Key>,
}

impl Inventory {
    /// The inventory of every field in `eligible` and `eligible_bigints`.
    pub(super) fn scan(
        program: &Program,
        eligible: HashSet<Key>,
        eligible_bigints: HashSet<Key>,
        ready_starts: &HashMap<Key, Range>,
    ) -> HashMap<Key, Inventory> {
        struct Scan<'a> {
            fields: &'a mut HashMap<Key, Inventory>,
            constructor: Option<ShapeId>,
        }
        impl Visit for Scan<'_> {
            fn expr(&mut self, expression: &Expr) {
                // A record writes each of its fields once, before anything can read the object.
                if let ExprKind::Record { shape, fields } = &expression.kind {
                    for item in fields {
                        match item {
                            RecordItem::Field(field, value) => {
                                if let Some(evidence) = self.fields.get_mut(&(*shape, *field)) {
                                    evidence.initializers.push(value.id);
                                    evidence.values.push(value.clone());
                                }
                            }
                            // It writes the presence of a field, not its value.
                            RecordItem::Presence(..) => {}
                            RecordItem::Spread { .. } => {
                                for (_, evidence) in
                                    self.fields.iter_mut().filter(|(key, _)| key.0 == *shape)
                                {
                                    evidence.unfollowed = true;
                                    evidence.may_be_negative_zero = true;
                                }
                            }
                        }
                    }
                }
                if let Some(write) = expression.write()
                    && let ExprKind::Assign { .. } = &expression.kind
                    && let Place::Field {
                        target: FieldTarget::Object { shape, field },
                        ..
                    } = write.target
                    && let Some(evidence) = self.fields.get_mut(&(*shape, *field))
                {
                    match write.change {
                        // Why these stay safe: the old value is never `-0` by the same induction
                        // that proves the range, and a sum, a difference or a bitwise result is
                        // `-0` only where an operand is `-0`.
                        Change::Combine(
                            BinaryOperator::Addition
                            | BinaryOperator::Subtraction
                            | BinaryOperator::BitwiseAnd
                            | BinaryOperator::BitwiseOR
                            | BinaryOperator::BitwiseXor
                            | BinaryOperator::ShiftLeft
                            | BinaryOperator::ShiftRight
                            | BinaryOperator::ShiftRightZeroFill,
                            _,
                        ) => {}
                        Change::Combine(..) if write.stored.is_none() => {
                            evidence.may_be_negative_zero = true;
                        }
                        Change::Logical(_, value) => evidence.values.push(value.clone()),
                        Change::Replace(value) | Change::Combine(_, Operand::Value(value)) => {
                            let value = write.stored.unwrap_or(value);
                            // A sum of the same field of another object stays safe by the same
                            // induction, which is over every object's field.
                            let own_field_sum = matches!(&value.kind, ExprKind::Binary {
                                operator: BinaryOperator::Addition | BinaryOperator::Subtraction,
                                left,
                                ..
                            } if matches!(&left.kind, ExprKind::Get {
                                target: FieldTarget::Object { shape: s, field: f },
                                ..
                            } if s == shape && f == field));
                            if !own_field_sum {
                                if let ExprKind::Get {
                                    target: FieldTarget::Object { shape, field },
                                    ..
                                } = &value.kind
                                {
                                    evidence.copies.insert(expression.id, (*shape, *field));
                                }
                                evidence.values.push(value.clone())
                            }
                        }
                        Change::Combine(_, Operand::One) => {}
                    }
                }
                if let ExprKind::Assign {
                    target:
                        Place::Field {
                            target: FieldTarget::Object { shape, field },
                            ..
                        },
                    ..
                }
                | ExprKind::Update {
                    target:
                        Place::Field {
                            target: FieldTarget::Object { shape, field },
                            ..
                        },
                    ..
                } = &expression.kind
                    && let Some(evidence) = self.fields.get_mut(&(*shape, *field))
                {
                    evidence.stores.push(expression.id);
                    if self.constructor == Some(*shape) {
                        evidence.bases.push(expression.id);
                    }
                }
                visit::walk_expr(self, expression);
            }
        }
        let mut fields: HashMap<_, _> = eligible
            .into_iter()
            .map(|key| (key, false))
            .chain(eligible_bigints.into_iter().map(|key| (key, true)))
            .map(|(key, big)| {
                (
                    key,
                    Inventory {
                        big,
                        bases: Vec::new(),
                        initializers: Vec::new(),
                        literals: ready_starts.get(&key).copied().into_iter().collect(),
                        stores: Vec::new(),
                        values: Vec::new(),
                        may_be_negative_zero: false,
                        unfollowed: false,
                        balanced: HashSet::default(),
                        cap: None,
                        copies: HashMap::default(),
                    },
                )
            })
            .collect();
        // Modules/defaults/field expressions are included by the common inventory;
        // constructor stores receive the additional independent-base obligation.
        visit::program(
            &mut Scan {
                fields: &mut fields,
                constructor: None,
            },
            program,
        );
        // Why constructor methods too: `super()` of a class kept in the table runs a copy of the
        // base constructor on the subclass shape, and its stores are the only bases that shape has.
        for function in program.functions.values().filter(|f| {
            f.kind == CallableKind::Constructor
                || program.objects.constructor_methods.contains(&f.id)
        }) {
            let mut inventory = Scan {
                fields: &mut fields,
                constructor: function.object_shape,
            };
            if let Some(initializers) = &function.object_fields {
                for field in initializers {
                    if let Some(value) = &field.initializer {
                        if let Some(shape) = function.object_shape
                            && let Some(evidence) =
                                inventory.fields.get_mut(&(shape, field.identity))
                        {
                            evidence.initializers.push(value.id);
                            evidence.values.push(value.clone());
                        }
                        inventory.expr(value);
                    }
                }
            }
            for parameter in &function.parameters {
                if let ParameterInit::Default(value) = &parameter.initialization {
                    inventory.expr(value);
                }
            }
            for statement in &function.body.statements {
                inventory.stmt(statement);
            }
        }
        fields
    }

    /// The intervals every store, initializer and start of the field leaves it in, or `None`
    /// where one has no range.
    pub(super) fn stored_pieces(
        &self,
        analysis: &Analysis,
        copies: bool,
    ) -> Option<Vec<(i64, i64)>> {
        let mut all = Vec::new();
        for id in &self.stores {
            if !copies && self.copies.contains_key(id) {
                continue;
            }
            let range = self.certified(*id, analysis.stored(*id))?;
            if range.kind != IntegerKind::Number {
                return None;
            }
            all.extend(points::clip(analysis.stored_shape(*id), range));
        }
        let others = self
            .initializers
            .iter()
            .map(|id| analysis.raw(*id))
            .chain(self.literals.iter().map(|range| Some(*range)));
        for range in others {
            let range = range.filter(|range| range.kind == IntegerKind::Number)?;
            all.push((range.min, range.max));
        }
        Some(all)
    }
    /// Whether every store that is no copy of a field, and every start, leaves the field in
    /// `shape`.
    pub(super) fn keeps_without_copies(&self, analysis: &Analysis, shape: &[(i64, i64)]) -> bool {
        self.stored_pieces(analysis, false).is_some_and(|pieces| {
            pieces
                .iter()
                .all(|(low, high)| points::covers(shape, *low, *high))
        })
    }
    /// Whether every store, initializer and start leaves the field in `shape`.
    pub(super) fn keeps(&self, analysis: &Analysis, shape: &[(i64, i64)]) -> bool {
        self.stored_pieces(analysis, true).is_some_and(|pieces| {
            pieces
                .iter()
                .all(|(low, high)| points::covers(shape, *low, *high))
        })
    }
    /// The range of every value the field takes, its starts and its stores, which a bound of the
    /// field has to hold. Why the starts in every check and not only where the field is first
    /// proposed: a later round may give it a bound that was not built from them.
    ///
    /// Before the hypotheses have `settled`, a value no walk reached yet is left out.
    pub(super) fn taken<'a>(
        &'a self,
        analysis: &'a Analysis,
        settled: bool,
    ) -> impl Iterator<Item = Option<Range>> + 'a {
        let starts = self
            .initializers
            .iter()
            .map(|id| analysis.raw(*id))
            .filter(move |range| settled || range.is_some())
            .chain(self.literals.iter().map(|range| Some(*range)));
        let stores = self
            .stores
            .iter()
            .filter(move |id| settled || !analysis.store_unreached(**id))
            .map(|id| self.certified(*id, analysis.stored(*id)));
        starts.chain(stores)
    }
    /// The range of what the store `id` leaves in the field: a store the entry-value proof proved
    /// keeps the field at or above zero cannot leave it lower, whatever its arithmetic shows.
    pub(super) fn certified(&self, id: ExprId, stored: Option<Range>) -> Option<Range> {
        let mut stored = stored?;
        if self.balanced.contains(&id) {
            stored.min = stored.min.max(0);
        }
        // Why the clamp: the bound sums the steps over the runs of the program, which the range of
        // one store (`d + 1` of a field read at its own bound) cannot show.
        if let Some((cap, bound)) = &self.cap
            && cap.steps.contains(&id)
        {
            stored.max = stored.max.min(*bound);
        }
        Some(stored)
    }
}
