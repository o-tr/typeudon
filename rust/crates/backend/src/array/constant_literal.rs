//! Constant primitive arrays. A direct read can consume the elements without storage.
//! A materialized array must still get its own writable copy on every evaluation.
use super::*;
use crate::fold::Const;

/// The fewest elements worth a copy. Why not every constant literal: each element store costs four
/// instructions, as the copy does, and the passes that follow a short array through its element
/// stores cannot see through a copy.
const MIN_ELEMENTS: usize = 8;

fn literal_elements<T>(
    items: &[ArrayItem],
    mut project: impl FnMut(&Expr) -> Option<T>,
) -> Option<Vec<T>> {
    items
        .iter()
        .map(|item| match item {
            ArrayItem::Element(expression) => project(expression),
            ArrayItem::Spread(_) | ArrayItem::Guarded { .. } => None,
        })
        .collect()
}

impl Emitter<'_> {
    pub(crate) fn constant_literal_includes(
        &mut self,
        array: &Expr,
        needle: &Expr,
    ) -> Result<Option<ScalarValue>> {
        let Some((ArrayElementKind::Scalar(kind), items)) = array.direct_array_literal() else {
            return Ok(None);
        };
        // Only the immediate receiver has no other holder. Bound the straight-line
        // code to the short literals for which we already emit individual stores.
        let ty = ValueType::plain(kind);
        if !matches!(
            kind,
            ScalarKind::Number | ScalarKind::String | ScalarKind::Boolean
        ) || items.len() >= MIN_ELEMENTS
            || !analysis::effects::pure(&HostCall::ArrayIncludes)
            || self.facts.array_layout.sparse_allocation(array.id)
            || self.facts.expr_types().semantic(needle.id) != Some(ty)
        {
            return Ok(None);
        }
        let Some(elements) = literal_elements(items, |expr| {
            if !analysis::effects::reads_only(expr) {
                return None;
            }
            let value = typeudon_hir::constant::closed(expr)?;
            let nan = value.number().is_some_and(f64::is_nan);
            let literal = value.into_literal();
            (literal.value_type() == ty).then_some((literal, nan))
        }) else {
            return Ok(None);
        };
        let needle = self.expression(needle)?.plain()?;
        let needle = self.search_scalar_needle(kind, needle)?;
        let found = self.temporary(ScalarKind::Boolean);
        let yes = self.constant_scalar(Const::Bool(true));
        let no = self.constant_scalar(Const::Bool(false));
        self.copy(yes.slot, found.slot);
        let done = self.label();
        for (literal, nan) in elements {
            let element = self.literal_value(&literal).plain()?;
            let next = self.label();
            // Only a NaN element can add a match beyond strict equality.
            self.require_same_element(element.into(), needle.into(), nan, next)?;
            self.buffer.code.push(Instruction::Jump(done));
            self.mark(&next);
        }
        self.copy(no.slot, found.slot);
        self.mark(&done);
        Ok(Some(found))
    }

    /// Fills `backing`, the storage of the new array `array`, from a heap constant, or returns
    /// `false` when the literal has to store its elements one at a time.
    pub(super) fn copy_constant_elements(
        &mut self,
        array: ArrayDescriptor,
        backing: ArrayBacking,
        items: &[ArrayItem],
    ) -> bool {
        // Why only flag-free arrays: the element stores are what set presence cells.
        if items.len() < MIN_ELEMENTS || !self.presence_free(array.element, array.density) {
            return false;
        }
        let Some(values) = literal_elements(items, |expr| element_text(array.element, expr)) else {
            return false;
        };
        let constant = SlotId(self.buffer.heap.len());
        self.buffer.heap.push(HeapSlot {
            kind: SlotKind::Internal,
            symbol: format!("__constant_elements_{}", constant.0),
            ty: backing_type_name(array.element).into(),
            initializer: Some(values.join(",")),
        });
        let count = self.int32_literal(values.len() as i32);
        self.abi_void(
            KnownExtern::ArrayCopyArrayArrayInt32.signature(),
            &[constant, backing.slot, count.0],
        );
        true
    }
}

/// The header text of a constant element of an array of `element`, or `None` when the expression is
/// not a constant that the array's storage holds as it is.
fn element_text(element: ArrayElementKind, expression: &Expr) -> Option<String> {
    match element {
        ArrayElementKind::Scalar(ScalarKind::Number) => {
            analysis::proof::constant_number(expression).map(|bits| format!("{bits:016x}"))
        }
        // Why compared by bits: an Int32 cell holds neither a fraction nor the sign of -0.
        ArrayElementKind::Int32Number => {
            let bits = analysis::proof::constant_number(expression)?;
            let integer = f64::from_bits(bits) as i32;
            (f64::from(integer).to_bits() == bits).then(|| integer.to_string())
        }
        ArrayElementKind::Scalar(ScalarKind::UdonInt) => {
            constant_int32(expression).map(|value| value.to_string())
        }
        ArrayElementKind::Scalar(ScalarKind::Boolean) => match expression.kind {
            ExprKind::Literal(Literal::Boolean(value)) => Some(value.to_string()),
            _ => None,
        },
        _ => None,
    }
}

fn constant_int32(expression: &Expr) -> Option<i32> {
    match &expression.kind {
        ExprKind::Literal(Literal::Int32(value)) => Some(*value),
        ExprKind::Unary {
            operator: UnaryOperator::UnaryNegation,
            argument,
        } => constant_int32(argument).map(i32::wrapping_neg),
        _ => None,
    }
}
