use super::*;
use crate::check::{FieldRole, TupleSpread};

/// The checked tuple that a spread operand holds.
enum SpreadTuple {
    /// Carried by an array: `positions` elements, and what else is known of the array's length.
    Array {
        positions: usize,
        length: ArrayLength,
    },
    /// Carried by a record.
    Record(TupleSpread),
}

enum ArrayLength {
    /// It has exactly the positions.
    Fixed,
    /// It may end before a position.
    Shorter,
    /// It may go on after the positions, for the rest parameter of a call.
    Longer,
}

/// What a spread tuple gives, in order.
pub(super) enum TuplePart {
    /// A position that every value of the tuple has.
    Position(h::Expr),
    /// A position that is there only where `tuple_covers` holds. The read gives `undefined` where
    /// it does not, which is what an omitted argument is.
    Optional { read: h::Expr, position: usize },
    /// The array of the elements after the positions.
    Rest(h::Expr),
}

impl Builder<'_> {
    fn spread_tuple(&self, spread: &SpreadElement<'_>) -> Option<SpreadTuple> {
        let at = self.generated.tuple_spread_site(&spread.argument);
        let calls = &self.checked.host_calls;
        if let Some(&tuple) = self.checked.object_facts.tuple_spreads.get(&at) {
            return Some(SpreadTuple::Record(tuple));
        }
        let array = |positions: &usize, length| SpreadTuple::Array {
            positions: *positions,
            length,
        };
        if let Some(positions) = calls.call_tuple_spreads.get(&at) {
            return Some(array(positions, ArrayLength::Fixed));
        }
        if let Some(positions) = calls.optional_call_tuple_spreads.get(&at) {
            return Some(array(positions, ArrayLength::Shorter));
        }
        calls
            .rest_call_tuple_spreads
            .get(&at)
            .map(|positions| array(positions, ArrayLength::Longer))
    }
    /// Whether the spread is a variable of a tuple type whose positions are all of the arguments
    /// it gives.
    pub(super) fn is_tuple_spread(&self, spread: &SpreadElement<'_>) -> bool {
        is_variable(spread)
            && match self.spread_tuple(spread) {
                Some(SpreadTuple::Array { length, .. }) => match length {
                    ArrayLength::Fixed | ArrayLength::Shorter => true,
                    ArrayLength::Longer => false,
                },
                Some(SpreadTuple::Record(_)) => true,
                None => false,
            }
    }
    /// What the spread of a checked tuple gives, read left to right where the spread stands, or
    /// `None` for the spread of anything else. Why reading each position is the same as the
    /// spread: the reads follow one another, so nothing runs between them that could write the
    /// tuple.
    pub(super) fn tuple_parts(
        &mut self,
        spread: &SpreadElement<'_>,
    ) -> Result<Option<Vec<TuplePart>>> {
        let Some(tuple) = self.spread_tuple(spread) else {
            return Ok(None);
        };
        // Why a name only: each position reads the operand, and one that runs code would run
        // once per position; the normalization reads such a tuple into a constant first.
        match tuple {
            SpreadTuple::Record(tuple) => {
                typeudon_hir::ensure_supported!(
                    is_variable(spread),
                    "a tuple whose elements differ in type is spread in an array literal only through a variable"
                );
                self.record_tuple_parts(spread, tuple).map(Some)
            }
            SpreadTuple::Array { positions, length } if is_variable(spread) => {
                self.array_tuple_parts(spread, positions, length).map(Some)
            }
            SpreadTuple::Array { .. } => Ok(None),
        }
    }
    fn array_tuple_parts(
        &mut self,
        spread: &SpreadElement<'_>,
        positions: usize,
        length: ArrayLength,
    ) -> Result<Vec<TuplePart>> {
        let span = spread.span;
        let (optional, tail) = match length {
            ArrayLength::Fixed => (false, false),
            ArrayLength::Shorter => (true, false),
            ArrayLength::Longer => (false, true),
        };
        let mut parts = Vec::with_capacity(positions + 1);
        for position in 0..positions {
            let array = self.expr(&spread.argument)?;
            let index = self.literal(h::Literal::Number(position as f64), span);
            let read = self.synthetic(h::ExprKind::boundary_checked_index(array, index), span);
            parts.push(if optional {
                TuplePart::Optional { read, position }
            } else {
                TuplePart::Position(read)
            });
        }
        if tail {
            let array = self.expr(&spread.argument)?;
            let from = self.literal(h::Literal::Number(positions as f64), span);
            parts.push(TuplePart::Rest(self.synthetic(
                h::ExprKind::Call {
                    target: h::CallTarget::Host(h::HostCall::ArraySlice),
                    receiver: Some(Box::new(array)),
                    arguments: vec![from],
                },
                span,
            )));
        }
        Ok(parts)
    }
    fn record_tuple_parts(
        &mut self,
        spread: &SpreadElement<'_>,
        tuple: TupleSpread,
    ) -> Result<Vec<TuplePart>> {
        let fields = &self.checked.object_facts.record_shapes[&tuple.shape].fields;
        let mut parts = Vec::with_capacity(fields.len());
        let mut rest = None;
        for (index, field) in fields.iter().enumerate() {
            match field.role {
                FieldRole::TupleLength => continue,
                FieldRole::TupleRest => {
                    rest = Some(field.identity);
                    continue;
                }
                FieldRole::Declared | FieldRole::TupleOptional(_) => {}
            }
            let read = self.tuple_field(spread, tuple.shape, field.identity)?;
            if field.ty.undefined {
                // The density analysis asks whether a stored element can be `undefined`.
                self.absent_exprs.insert(read.id);
            }
            if index < tuple.required {
                parts.push(TuplePart::Position(read));
                continue;
            }
            typeudon_hir::ensure_supported!(
                field.role == FieldRole::TupleOptional(index),
                "optional tuple position does not match its checked index"
            );
            parts.push(TuplePart::Optional {
                read,
                position: index,
            });
        }
        if let Some(rest) = rest {
            parts.push(TuplePart::Rest(self.tuple_field(
                spread,
                tuple.shape,
                rest,
            )?));
        }
        Ok(parts)
    }
    /// Whether the spread tuple is long enough to have `position`. Why the length and not the
    /// value: a present `undefined` still takes a place.
    pub(super) fn tuple_covers(
        &mut self,
        spread: &SpreadElement<'_>,
        position: usize,
    ) -> Result<h::Expr> {
        let span = spread.span;
        let length = match self.spread_tuple(spread) {
            Some(SpreadTuple::Record(tuple)) => {
                let length = self.checked.object_facts.record_shapes[&tuple.shape]
                    .fields
                    .iter()
                    .find(|field| field.role == FieldRole::TupleLength)
                    .map(|field| field.identity)
                    .ok_or_else(|| {
                        typeudon_hir::Unsupported::reject(
                            "optional tuple projection requires a checked length",
                        )
                    })?;
                self.tuple_field(spread, tuple.shape, length)?
            }
            Some(SpreadTuple::Array { .. }) => {
                let array = self.expr(&spread.argument)?;
                self.synthetic(
                    h::ExprKind::Get {
                        target: h::FieldTarget::ArrayLength,
                        receiver: Some(Box::new(array)),
                    },
                    span,
                )
            }
            None => typeudon_hir::bail_unsupported!("the length of a spread needs a checked tuple"),
        };
        let covered = self.literal(h::Literal::Number((position + 1) as f64), span);
        Ok(self.synthetic(
            h::ExprKind::Binary {
                operator: h::BinaryOperator::GreaterEqualThan,
                left: Box::new(length),
                right: Box::new(covered),
            },
            span,
        ))
    }
    fn tuple_field(
        &mut self,
        spread: &SpreadElement<'_>,
        shape: h::ShapeId,
        identity: u32,
    ) -> Result<h::Expr> {
        let receiver = self.expr(&spread.argument)?;
        Ok(self.synthetic(
            h::ExprKind::Get {
                target: h::FieldTarget::Object {
                    shape,
                    field: h::FieldId(identity),
                },
                receiver: Some(Box::new(receiver)),
            },
            spread.span,
        ))
    }
}

fn is_variable(spread: &SpreadElement<'_>) -> bool {
    matches!(
        spread.argument.get_inner_expression(),
        Expression::Identifier(_)
    )
}
