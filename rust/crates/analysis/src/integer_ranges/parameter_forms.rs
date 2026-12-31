//! The range of an expression where its function is inlined at one call.
//!
//! The solve publishes one range per expression, the join over every call of its function, so one
//! caller that passes an unbounded argument widens an index for all of them. A parameter the
//! callee never writes holds exactly its argument, so the walk publishes, for an integer
//! expression made of such parameters, the linear form of them it equals at every visit. A caller
//! that knows the ranges of the arguments of one call evaluates the form over them.
use super::relations::Term;
use super::*;
use lengths::Reference;

/// `sum(coefficient * parameter) + constant`, an integer of `kind` that wraps nowhere: every
/// intermediate sum had a proved range where the form was made.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct ParameterForm {
    /// `None` for a parameter alone, which holds its argument whatever its range is.
    kind: Option<IntegerKind>,
    terms: Vec<(BindingId, i64)>,
    constant: i64,
    /// Whether the form is only equal to the expression where the evaluated range is in Int32.
    fits_int32: bool,
}

impl ParameterForm {
    fn evaluate(&self, parameters: &HashMap<BindingId, Range>) -> Option<Range> {
        if let [(binding, 1)] = self.terms[..]
            && self.constant == 0
            && self.kind.is_none()
        {
            let range = parameters.get(&binding).copied()?;
            if self.fits_int32 && (range.kind != IntegerKind::Number || !range.fits_int32()) {
                return None;
            }
            return Some(range);
        }
        let mut kind = self.kind;
        let (mut least, mut most) = (i128::from(self.constant), i128::from(self.constant));
        for (binding, coefficient) in &self.terms {
            let range = parameters.get(binding)?;
            if *kind.get_or_insert(range.kind) != range.kind {
                return None;
            }
            let (low, high) = (
                i128::from(*coefficient) * i128::from(range.min),
                i128::from(*coefficient) * i128::from(range.max),
            );
            least += low.min(high);
            most += low.max(high);
        }
        let result = Range::new(least, most)?.cast(kind?)?;
        (!self.fits_int32 || result.fits_int32()).then_some(result)
    }
}

impl Walk<'_> {
    /// Records the form `expr` has over the parameters its function never writes, or that it has
    /// none at this visit. Why only a form every visit agrees on: a visit that cannot make one
    /// leaves the expression without.
    pub(super) fn record_parameter_form(&mut self, expr: &Expr) {
        if self.unwritten.is_empty()
            || !matches!(expr.kind, ExprKind::Local(_) | ExprKind::Binary { .. })
        {
            return;
        }
        let form = self.parameter_form(expr);
        self.analysis
            .parameter_forms
            .upsert(expr.id, form.clone(), |slot| {
                if *slot != form {
                    *slot = None;
                }
            });
    }

    fn parameter_form(&self, expr: &Expr) -> Option<ParameterForm> {
        use BinaryOperator as Op;
        let mut kind = None;
        let mut fits_int32 = false;
        let form = match &expr.kind {
            ExprKind::Local(id) if self.unwritten.contains(id) => {
                return Some(ParameterForm {
                    kind: None,
                    terms: vec![(*id, 1)],
                    constant: 0,
                    fits_int32: false,
                });
            }
            ExprKind::Local(_) => return None,
            ExprKind::Binary {
                operator: Op::Addition | Op::Subtraction | Op::Multiplication,
                ..
            } => self.linear(expr, &mut kind, true)?,
            // Why only `x | 0`: it is the identity on an Int32, which is how an index is written
            // in the source; other bit operations are left to the solve.
            ExprKind::Binary {
                operator: Op::BitwiseOR,
                left,
                right,
            } => {
                let zero = self.analysis.raw(right.id)?;
                if zero.kind != IntegerKind::Number || (zero.min, zero.max) != (0, 0) {
                    return None;
                }
                if let Some(id) = typeudon_hir::actions::direct_binding_read(left)
                    && self.unwritten.contains(&id)
                {
                    return Some(ParameterForm {
                        kind: None,
                        terms: vec![(id, 1)],
                        constant: 0,
                        fits_int32: true,
                    });
                }
                let inside = self.analysis.raw(left.id)?;
                if inside.kind != IntegerKind::Number || !inside.fits_int32() {
                    return None;
                }
                kind = Some(inside.kind);
                fits_int32 = true;
                self.linear(left, &mut kind, false)?
            }
            _ => return None,
        };
        let terms = form
            .terms()
            .iter()
            .map(|(term, coefficient)| match term {
                Term::Value(Reference::Local(id)) if self.unwritten.contains(id) => {
                    Some((*id, *coefficient))
                }
                _ => None,
            })
            .collect::<Option<Vec<_>>>()?;
        (!terms.is_empty()).then_some(ParameterForm {
            kind: Some(kind?),
            terms,
            constant: form.addend(),
            fits_int32,
        })
    }
}

impl Analysis {
    fn instantiate_published(
        &self,
        expression: &Expr,
        parameters: &HashMap<BindingId, Range>,
        published: Option<Range>,
    ) -> Option<Range> {
        let narrowed = self
            .parameter_forms
            .get(&expression.id)
            .and_then(Option::as_ref)
            .and_then(|form| form.evaluate(parameters));
        match (published, narrowed) {
            (Some(published), Some(narrowed)) if published.kind == narrowed.kind => {
                let (min, max) = (
                    published.min.max(narrowed.min),
                    published.max.min(narrowed.max),
                );
                Some(if min <= max {
                    Range {
                        min,
                        max,
                        ..published
                    }
                } else {
                    published
                })
            }
            (published, None) => published,
            (None, narrowed) => narrowed,
            (published, Some(_)) => published,
        }
    }

    /// The Number range of `expression` at a call whose arguments have `parameters` for the
    /// parameters the callee never writes: the published range narrowed by what those ranges imply.
    pub fn instantiate(
        &self,
        expression: &Expr,
        parameters: &HashMap<BindingId, Range>,
    ) -> Option<Range> {
        self.instantiate_published(expression, parameters, self.get(expression.id))
    }

    /// Like `instantiate`, keeping the published kind of every integer rather than only Numbers.
    pub fn instantiate_raw(
        &self,
        expression: &Expr,
        parameters: &HashMap<BindingId, Range>,
    ) -> Option<Range> {
        self.instantiate_published(expression, parameters, self.raw(expression.id))
    }
}
