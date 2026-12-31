//! Written operand observations, without a proof that either operand is stable.
use crate::{BinaryOperator, BindingId, Expr, ExprKind, LogicalOperator};

impl BinaryOperator {
    /// Whether the operator orders its operands: `<`, `<=`, `>` or `>=`.
    pub fn is_ordering(self) -> bool {
        self.mirrored().is_some_and(|mirrored| mirrored != self)
    }
    /// The operator that says of `b` and `a` what this comparison says of `a` and `b`. The
    /// operands are still evaluated in their written order.
    pub fn mirrored(self) -> Option<Self> {
        use BinaryOperator as B;
        Some(match self {
            B::LessThan => B::GreaterThan,
            B::LessEqualThan => B::GreaterEqualThan,
            B::GreaterThan => B::LessThan,
            B::GreaterEqualThan => B::LessEqualThan,
            B::Equality | B::Inequality | B::StrictEquality | B::StrictInequality => self,
            B::Addition
            | B::Subtraction
            | B::Multiplication
            | B::Division
            | B::Remainder
            | B::Exponential
            | B::BitwiseAnd
            | B::BitwiseOR
            | B::BitwiseXor
            | B::ShiftLeft
            | B::ShiftRight
            | B::ShiftRightZeroFill => return None,
        })
    }
    /// The comparison that holds where this one is false, for operands that are ordered: with a
    /// NaN both an ordering and its negation are false, which the caller rules out. `==` and
    /// `===` negate to the strict forms, which say the same of operands of one type.
    pub fn negated(self) -> Option<Self> {
        use BinaryOperator as B;
        Some(match self {
            B::LessThan => B::GreaterEqualThan,
            B::LessEqualThan => B::GreaterThan,
            B::GreaterThan => B::LessEqualThan,
            B::GreaterEqualThan => B::LessThan,
            B::Equality | B::StrictEquality => B::StrictInequality,
            B::Inequality | B::StrictInequality => B::StrictEquality,
            B::Addition
            | B::Subtraction
            | B::Multiplication
            | B::Division
            | B::Remainder
            | B::Exponential
            | B::BitwiseAnd
            | B::BitwiseOR
            | B::BitwiseXor
            | B::ShiftLeft
            | B::ShiftRight
            | B::ShiftRightZeroFill => return None,
        })
    }
}

/// An ordering read one way round: the comparison holds where `lower < upper`, or `<=` where it
/// is not strict.
#[derive(Clone, Copy, Debug)]
pub struct Ordering<T> {
    pub lower: T,
    pub upper: T,
    pub strict: bool,
}

/// `left operator right` as an ordering, so that `a < b` and `b > a` read alike. The operands may
/// be anything that stands for the two sides.
pub fn ordering<T>(operator: BinaryOperator, left: T, right: T) -> Option<Ordering<T>> {
    use BinaryOperator as B;
    let (lower, upper) = match operator {
        B::LessThan | B::LessEqualThan => (left, right),
        _ if operator.is_ordering() => (right, left),
        _ => return None,
    };
    Some(Ordering {
        lower,
        upper,
        strict: matches!(operator, B::LessThan | B::GreaterThan),
    })
}

/// The written expression shapes needed by conjunct search, comparisons and additive observation.
/// Other expressions stay opaque; neither projection implies an effect or stability proof.
enum WrittenTest<'a> {
    Binary {
        operator: BinaryOperator,
        left: &'a Expr,
        right: &'a Expr,
    },
    Conjunction(&'a Expr, &'a Expr),
    Other,
}

fn written_test(test: &Expr) -> WrittenTest<'_> {
    match &test.kind {
        ExprKind::Binary {
            operator,
            left,
            right,
        } => WrittenTest::Binary {
            operator: *operator,
            left,
            right,
        },
        ExprKind::Logical {
            operator: LogicalOperator::And,
            left,
            right,
        } => WrittenTest::Conjunction(left, right),
        _ => WrittenTest::Other,
    }
}

/// Both original operands of a written addition or subtraction and the sign of
/// the right operand in an additive form. This proves neither a numeric carrier
/// (addition may concatenate) nor stability of either operand.
pub fn additive_operands(expr: &Expr) -> Option<(&Expr, &Expr, i64)> {
    let WrittenTest::Binary {
        operator,
        left,
        right,
    } = written_test(expr)
    else {
        return None;
    };
    let sign = match operator {
        BinaryOperator::Addition => 1,
        BinaryOperator::Subtraction => -1,
        _ => return None,
    };
    Some((left, right, sign))
}

/// Observe both sides of a written ordering, naming the mathematical lower and
/// upper operands independently. This does not change their written evaluation order,
/// prove either stable, or discard an occurrence when both operands name one local.
pub fn written_ordering(test: &Expr) -> Option<Ordering<&Expr>> {
    let WrittenTest::Binary {
        operator,
        left,
        right,
    } = written_test(test)
    else {
        return None;
    };
    ordering(operator, left, right)
}

/// The operands of a written comparison, in the original order. This observes the ordering
/// and equality operator family, without swapping operands or certifying their effects.
pub fn comparison_operands(test: &Expr) -> Option<(&Expr, &Expr)> {
    let WrittenTest::Binary {
        operator,
        left,
        right,
    } = written_test(test)
    else {
        return None;
    };
    operator.mirrored().is_some().then_some((left, right))
}

/// The operands of a written conjunction, without treating other logical forms as And.
pub fn conjunction_operands(test: &Expr) -> Option<(&Expr, &Expr)> {
    match written_test(test) {
        WrittenTest::Conjunction(left, right) => Some((left, right)),
        WrittenTest::Binary { .. } | WrittenTest::Other => None,
    }
}

/// Find the first proved conjunct of an `&&` tree. The leaf reader owns the proof it asks for;
/// the sibling predicate decides whether the chosen leaf can be used in the presence of the
/// entire opposite subtree. It runs only after a leaf proof succeeds, before trying the other
/// side. A non-`&&` expression, including an `||` tree, is one opaque leaf.
/// This observes the written condition, not the runtime order of its operands.
pub fn find_conjunct<'a, T>(
    test: &'a Expr,
    leaf: &impl Fn(&'a Expr) -> Option<T>,
    sibling: &impl Fn(&Expr) -> bool,
) -> Option<T> {
    if let Some((left, right)) = conjunction_operands(test) {
        find_conjunct(left, leaf, sibling)
            .filter(|_| sibling(right))
            .or_else(|| find_conjunct(right, leaf, sibling).filter(|_| sibling(left)))
    } else {
        leaf(test)
    }
}

/// The relation read from the local's point of view.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OrderedRelation {
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
}

/// Where the local occurs in the written operand order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LocalSide {
    Left,
    Right,
}

pub struct OrderedComparison<'a> {
    pub relation: OrderedRelation,
    pub local_side: LocalSide,
    pub other: &'a Expr,
}

/// Observe a direct local in a written ordered comparison. This records the relation
/// from the local's point of view, but neither swaps operands nor certifies moving
/// either evaluation. When both operands name the local, keep the left occurrence.
pub fn ordered_comparison(test: &Expr, local: BindingId) -> Option<OrderedComparison<'_>> {
    let WrittenTest::Binary {
        operator,
        left,
        right,
    } = written_test(test)
    else {
        return None;
    };
    let is_local = |expr: &Expr| expr.direct_local() == Some(local);
    let (local_side, other) = if is_local(left) {
        (LocalSide::Left, right)
    } else if is_local(right) {
        (LocalSide::Right, left)
    } else {
        return None;
    };
    observe_order(operator, local_side, other)
}

/// Observe the ordering whose written left operand is a direct local, without swapping either
/// side or certifying that evaluating the other operand is stable.
pub fn written_left_ordering(test: &Expr) -> Option<(BindingId, OrderedComparison<'_>)> {
    let WrittenTest::Binary {
        operator,
        left,
        right,
    } = written_test(test)
    else {
        return None;
    };
    let local = left.direct_local()?;
    Some((local, observe_order(operator, LocalSide::Left, right)?))
}

fn observe_order(
    operator: BinaryOperator,
    local_side: LocalSide,
    other: &Expr,
) -> Option<OrderedComparison<'_>> {
    use OrderedRelation::{Greater, GreaterEqual, Less, LessEqual};
    let order = ordering(operator, LocalSide::Left, LocalSide::Right)?;
    let relation = match (order.lower == local_side, order.strict) {
        (true, true) => Less,
        (true, false) => LessEqual,
        (false, true) => Greater,
        (false, false) => GreaterEqual,
    };
    Some(OrderedComparison {
        relation,
        local_side,
        other,
    })
}
