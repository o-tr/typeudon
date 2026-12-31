//! Initial values of checked generated bindings whose first observation follows a store.
//! Both AST and text emitters share the ordinary scalar literal policy; typed empty arrays
//! reuse the checked synthetic-literal construction of generator collections.
use oxc_allocator::GetAllocator;
use oxc_ast::{
    ast::{Expression, ObjectPropertyKind, PropertyKey, PropertyKind},
    builder::AstBuilder,
};
use oxc_span::{SPAN, Span};
use oxc_syntax::number::{BigintBase, NumberBase};
use oxc_syntax::operator::UnaryOperator;
use typeudon_frontend_registration::{
    check::{CheckedSource, FieldRole, type_projection::PrintableType},
    site::Site,
};
use typeudon_hir::{ArrayElementKind, PayloadKind, ScalarKind, ShapeId, ValueType};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum NeutralLiteral {
    Number,
    Boolean,
    String,
    BigInt,
}

impl NeutralLiteral {
    /// Only ordinary unbranded scalars with their own literal. A branded scalar
    /// is not approximated by a Number or BigInt.
    pub(super) fn scalar(kind: ScalarKind) -> Option<Self> {
        match kind {
            ScalarKind::Number => Some(Self::Number),
            ScalarKind::Boolean => Some(Self::Boolean),
            ScalarKind::String => Some(Self::String),
            ScalarKind::BigInt => Some(Self::BigInt),
            _ => None,
        }
    }

    /// A present mixed carrier may start from a real member value of its checked union.
    /// The mixed-kind catalog defines the members and their order; no carrier is invented.
    /// The caller must have proved that the site's first read follows a store.
    pub(super) fn present(ty: ValueType) -> Option<Self> {
        if ty.null || ty.undefined {
            return None;
        }
        match ty.payload? {
            PayloadKind::Scalar(kind) => Self::scalar(kind),
            PayloadKind::Mixed(kinds) => kinds.kinds().find_map(Self::scalar),
            _ => None,
        }
    }

    pub(super) fn source(self) -> &'static str {
        match self {
            Self::Number => "0",
            Self::Boolean => "false",
            Self::String => "\"\"",
            Self::BigInt => "0n",
        }
    }

    pub(super) fn expression<'a>(self, b: &AstBuilder<'a>) -> Expression<'a> {
        match self {
            Self::Number => {
                Expression::new_numeric_literal(SPAN, 0.0, None, NumberBase::Decimal, b)
            }
            Self::Boolean => Expression::new_boolean_literal(SPAN, false, b),
            Self::String => Expression::new_string_literal(SPAN, "", None, b),
            Self::BigInt => {
                Expression::new_big_int_literal(SPAN, "0", None, BigintBase::Decimal, b)
            }
        }
    }
}

/// A generated slot may begin with a value of its checked type when the
/// caller has proved that no read can observe that value. Array and record
/// literals use the same checked synthetic-literal authority; they never
/// assert a type on an arbitrary source expression.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum UnobservedSlotInitial {
    Undefined,
    Null,
    Scalar(NeutralLiteral),
    EmptyArray(ArrayElementKind),
    Record(ShapeId),
    /// A checked non-null reference slot with no constructor or structural
    /// object: lowering fills it with `Literal::Unset` at this synthetic site.
    Unset(PayloadKind),
}

/// Synthetic literal sites are committed only after the whole tree was built,
/// so a refused slot leaves no partial array or record registration behind.
#[derive(Default)]
struct SyntheticLiterals {
    next: u32,
    records: Vec<(u32, ShapeId)>,
    arrays: Vec<(u32, ArrayElementKind)>,
    unset: Vec<(u32, PayloadKind)>,
}

impl SyntheticLiterals {
    fn record<'a>(
        &mut self,
        b: &AstBuilder<'a>,
        checked: &CheckedSource,
        shape: ShapeId,
        printable: &PrintableType,
        depth: usize,
    ) -> Option<Expression<'a>> {
        if depth >= 32 {
            return None;
        }
        let PrintableType::Record(printable_fields) = printable else {
            return None;
        };
        let layout = checked.object_facts.record_shapes.get(&shape)?;
        let fields = layout.fields.clone();
        if fields.len() != printable_fields.len() {
            return None;
        }
        let mut properties = oxc_allocator::Vec::new_in(b);
        for field in fields {
            if field.role != FieldRole::Declared {
                return None;
            }
            let print = printable_fields
                .iter()
                .find(|print| print.name == field.name)?;
            if print.optional != field.optional {
                return None;
            }
            if field.optional {
                continue;
            }
            let value = self.value(field.ty, &print.ty, b, checked, depth + 1)?;
            properties.push(ObjectPropertyKind::new_object_property(
                SPAN,
                PropertyKind::Init,
                PropertyKey::new_string_literal(
                    SPAN,
                    b.allocator().alloc_str(&field.name),
                    None,
                    b,
                ),
                value,
                false,
                false,
                false,
                b,
            ));
        }
        let at = self.take();
        self.records.push((at, shape));
        Some(Expression::new_object_expression(
            Span::new(at, at + 1),
            properties,
            b,
        ))
    }

    fn array<'a>(&mut self, b: &AstBuilder<'a>, element: ArrayElementKind) -> Expression<'a> {
        let at = self.take();
        self.arrays.push((at, element));
        Expression::new_array_expression(Span::new(at, at + 1), oxc_allocator::Vec::new_in(b), b)
    }

    fn unset<'a>(&mut self, b: &AstBuilder<'a>, payload: PayloadKind) -> Expression<'a> {
        let at = self.take();
        self.unset.push((at, payload));
        let span = Span::new(at, at + 1);
        Expression::new_ts_non_null_expression(span, Expression::new_null_literal(SPAN, b), b)
    }

    fn value<'a>(
        &mut self,
        ty: ValueType,
        printable: &PrintableType,
        b: &AstBuilder<'a>,
        checked: &CheckedSource,
        depth: usize,
    ) -> Option<Expression<'a>> {
        if !printable.compatible_with(ty) {
            return None;
        }
        if ty.undefined {
            return printable_includes(printable, &PrintableType::Undefined).then(|| {
                Expression::new_unary_expression(
                    SPAN,
                    UnaryOperator::Void,
                    Expression::new_numeric_literal(SPAN, 0.0, None, NumberBase::Decimal, b),
                    b,
                )
            });
        }
        if ty.null {
            return printable_includes(printable, &PrintableType::Null)
                .then(|| Expression::new_null_literal(SPAN, b));
        }
        match ty.payload {
            Some(PayloadKind::Array(element)) => Some(self.array(b, element)),
            Some(PayloadKind::Object(shape)) => {
                self.record(b, checked, shape, printable, depth + 1)
            }
            Some(PayloadKind::Scalar(_) | PayloadKind::Mixed(_)) => {
                NeutralLiteral::present(ty)?;
                printable_scalar(printable, ty, b)
            }
            _ => None,
        }
    }

    fn take(&mut self) -> u32 {
        let at = self.next;
        self.next += 1;
        at
    }
}

fn printable_includes(printable: &PrintableType, wanted: &PrintableType) -> bool {
    match printable {
        PrintableType::Union(parts) => parts.iter().any(|part| printable_includes(part, wanted)),
        other => other == wanted,
    }
}

fn printable_scalar<'a>(
    printable: &PrintableType,
    ty: ValueType,
    b: &AstBuilder<'a>,
) -> Option<Expression<'a>> {
    use typeudon_frontend_registration::check::type_projection::PrintableType as P;
    let plain = |kind: ScalarKind| {
        if ty.accepts(ValueType::plain(kind)) {
            Some(kind)
        } else {
            None
        }
    };
    match printable {
        P::TaggedFunction(_) => {
            plain(ScalarKind::Number)?;
            Some(Expression::new_numeric_literal(
                SPAN,
                0.0,
                None,
                NumberBase::Decimal,
                b,
            ))
        }
        P::StringLiteral(value) => {
            plain(ScalarKind::String)?;
            Some(Expression::new_string_literal(
                SPAN,
                b.allocator().alloc_str(value),
                None,
                b,
            ))
        }
        P::NumberLiteral(bits) => {
            plain(ScalarKind::Number)?;
            let number = f64::from_bits(*bits);
            Some(if number < 0.0 {
                Expression::new_unary_expression(
                    SPAN,
                    UnaryOperator::UnaryNegation,
                    Expression::new_numeric_literal(SPAN, -number, None, NumberBase::Decimal, b),
                    b,
                )
            } else {
                Expression::new_numeric_literal(SPAN, number, None, NumberBase::Decimal, b)
            })
        }
        P::BooleanLiteral(value) => {
            plain(ScalarKind::Boolean)?;
            Some(Expression::new_boolean_literal(SPAN, *value, b))
        }
        P::String => {
            plain(ScalarKind::String)?;
            Some(Expression::new_string_literal(SPAN, "", None, b))
        }
        P::Number => {
            plain(ScalarKind::Number)?;
            Some(Expression::new_numeric_literal(
                SPAN,
                0.0,
                None,
                NumberBase::Decimal,
                b,
            ))
        }
        P::Boolean => {
            plain(ScalarKind::Boolean)?;
            Some(Expression::new_boolean_literal(SPAN, false, b))
        }
        P::BigInt => {
            plain(ScalarKind::BigInt)?;
            Some(Expression::new_big_int_literal(
                SPAN,
                "0",
                None,
                BigintBase::Decimal,
                b,
            ))
        }
        P::Union(parts) => parts.iter().find_map(|part| printable_scalar(part, ty, b)),
        _ => None,
    }
}

impl UnobservedSlotInitial {
    pub(super) fn for_type(ty: ValueType) -> Option<Self> {
        if ty.undefined {
            return Some(Self::Undefined);
        }
        if ty.null {
            return Some(Self::Null);
        }
        if let Some(PayloadKind::Array(element)) = ty.payload {
            return Some(Self::EmptyArray(element));
        }
        if let Some(PayloadKind::Object(shape)) = ty.payload {
            return Some(Self::Record(shape));
        }
        NeutralLiteral::present(ty).map(Self::Scalar)
    }

    /// The completion slot's initial value uses the checked source projection.
    /// A present class or retained callable record cannot be fabricated from
    /// its data fields. Use the same unobserved unset reference for both.
    pub(super) fn for_completion(ty: ValueType, source: Option<&PrintableType>) -> Option<Self> {
        if matches!(
            source,
            Some(PrintableType::RootClass(_) | PrintableType::RegisteredCallableRecord(_))
        ) {
            if ty.null || ty.undefined || !matches!(ty.payload, Some(PayloadKind::Object(_))) {
                return None;
            }
            return ty.payload.map(Self::Unset);
        }
        Self::for_type(ty)
    }

    pub(super) fn expression<'a>(
        self,
        b: &AstBuilder<'a>,
        checked: &mut CheckedSource,
        source: Option<&PrintableType>,
    ) -> Option<Expression<'a>> {
        let mut slots = SyntheticLiterals {
            next: checked.view_facts.next_synthetic,
            ..SyntheticLiterals::default()
        };
        let expression = match self {
            Self::Undefined => Some(Expression::new_unary_expression(
                SPAN,
                UnaryOperator::Void,
                Expression::new_numeric_literal(SPAN, 0.0, None, NumberBase::Decimal, b),
                b,
            )),
            Self::Null => Some(Expression::new_null_literal(SPAN, b)),
            Self::Scalar(literal) => Some(literal.expression(b)),
            Self::EmptyArray(element) => Some(slots.array(b, element)),
            Self::Record(shape) => slots.value(ValueType::object(shape), source?, b, checked, 0),
            Self::Unset(payload) => Some(slots.unset(b, payload)),
        }?;
        checked.view_facts.next_synthetic = slots.next;
        for (at, shape) in slots.records {
            checked
                .object_facts
                .record_literals
                .insert(Site::synthetic(at, at + 1), shape);
        }
        for (at, element) in slots.arrays {
            checked
                .arrays
                .array_types
                .insert(Site::synthetic(at, at + 1), element);
        }
        for (at, payload) in slots.unset {
            checked
                .held_iterators
                .unset
                .insert(Site::synthetic(at, at + 1), payload);
        }
        Some(expression)
    }
}

/// Write a fresh, empty array whose element representation is already known
/// from a checked array slot or a checked generator-collector signature.
pub(super) fn checked_empty_array<'a>(
    b: &AstBuilder<'a>,
    checked: &mut CheckedSource,
    at: u32,
    element: ArrayElementKind,
) -> Expression<'a> {
    checked
        .arrays
        .array_types
        .insert(Site::synthetic(at, at + 1), element);
    Expression::new_array_expression(Span::new(at, at + 1), oxc_allocator::Vec::new_in(b), b)
}
