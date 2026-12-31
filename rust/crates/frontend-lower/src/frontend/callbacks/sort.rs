//! `xs.sort((a, b) => a - b)` as a statement: a stable merge sort over the receiver with the
//! comparison inlined (`loops`). Why not call the comparison as a function: no function value exists (see
//! the parent module). Why only a consistent key comparison: V8 calls the comparison in a
//! different order than these loops, which only a comparison without effects that orders by a key
//! cannot tell apart. Both are proved on the lowered program: the order by
//! `typeudon_analysis::comparator_order`, the absence of effects in what it calls by
//! `typeudon_analysis::order_only`.
use super::*;

mod loops;
use loops::Comparison;

impl Builder<'_> {
    /// `first < second ? -1 : first > second ? 1 : 0`, the order of two strings by UTF-16 unit;
    /// numbers are ordered by their text, as the default order of `sort` does.
    fn default_string_order(
        &mut self,
        first: &h::Binding,
        second: &h::Binding,
        element: h::ValueType,
        span: oxc_span::Span,
    ) -> Result<h::Expr> {
        let textual = element.payload == Some(h::PayloadKind::Scalar(h::ScalarKind::Number));
        let compare = |this: &mut Self, operator: h::BinaryOperator| -> Result<h::Expr> {
            let mut sides = Vec::with_capacity(2);
            for binding in [first, second] {
                // Why a fresh read for each use: a node that two parents shared would carry one
                // identity at two places, and the analyses key their results by identity.
                let mut text = this.read(binding, span);
                if textual {
                    this.number_text.ok_or_else(|| {
                        typeudon_hir::Unsupported::ask(typeudon_hir::DYNAMIC_NUMBER_TEXT)
                    })?;
                    let call = Self::number_text_kind(this.read(binding, span));
                    text = this.synthetic(call, span);
                }
                // A `null` element is ordered by its text, `"null"`; the string is read through
                // `??` so that its type is not nullable in the comparison.
                if element.nullable() {
                    let written = this.literal(h::Literal::String("null".to_owned()), span);
                    if textual {
                        let null = this.literal(h::Literal::Null, span);
                        let tested = this.read(binding, span);
                        let is_null = this.synthetic(
                            h::ExprKind::Binary {
                                operator: h::BinaryOperator::StrictEquality,
                                left: Box::new(tested),
                                right: Box::new(null),
                            },
                            span,
                        );
                        text = this.synthetic(
                            h::ExprKind::Conditional {
                                test: Box::new(is_null),
                                yes: Box::new(written),
                                no: Box::new(text),
                            },
                            span,
                        );
                    } else {
                        text = this.synthetic(
                            h::ExprKind::Logical {
                                operator: h::LogicalOperator::Coalesce,
                                left: Box::new(text),
                                right: Box::new(written),
                            },
                            span,
                        );
                    }
                }
                sides.push(text);
            }
            let right = sides.pop().expect("two sides");
            let left = sides.pop().expect("two sides");
            Ok(this.synthetic(
                h::ExprKind::Binary {
                    operator,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
            ))
        };
        let before = compare(self, h::BinaryOperator::LessThan)?;
        let after = compare(self, h::BinaryOperator::GreaterThan)?;
        let low = self.literal(h::Literal::Number(-1.0), span);
        let high = self.literal(h::Literal::Number(1.0), span);
        let equal = self.literal(h::Literal::Number(0.0), span);
        let upper = self.synthetic(
            h::ExprKind::Conditional {
                test: Box::new(after),
                yes: Box::new(high),
                no: Box::new(equal),
            },
            span,
        );
        Ok(self.synthetic(
            h::ExprKind::Conditional {
                test: Box::new(before),
                yes: Box::new(low),
                no: Box::new(upper),
            },
            span,
        ))
    }

    pub(super) fn array_sort(&mut self, found: &Found<'_, '_>) -> Result<h::Block> {
        let Found { call, member, fact } = *found;
        let span = call.span;
        typeudon_hir::ensure_supported!(
            !call.optional && !member.optional && call.type_arguments.is_none(),
            "sort takes its comparison directly"
        );
        let (names, arrow) = Self::sort_comparison(call, fact)?;

        let element = fact.element_argument();
        let array = self.binding("__array", fact.array, false);
        let receiver = self.expr(&member.object)?;

        let comparison = Comparison {
            names,
            arrow,
            element,
            proved: Default::default(),
            absent_last: element.undefined,
            on_copy: Default::default(),
        };
        let (outer, runs) = self.sort_runs(&array, &comparison, span)?;
        // The insertion loop holds a whole copy of the comparison, which stands for all of them.
        if comparison.on_copy.get() {
            self.sort_loops.push((runs.id, outer.id));
        }
        let merging = self.merge_runs(&array, &comparison, fact.array, span)?;

        // Node leaves the array as it was until the order is known. A comparison that may read it
        // is given that too: the sort works on a copy and writes it back.
        let mut bindings = vec![array.clone(), outer];
        let mut statements = Vec::new();
        let mut written = None;
        if comparison.on_copy.get() {
            let source = self.binding("__sorted_from", fact.array, false);
            statements.push(self.declare(&source, receiver, span));
            self.check_sort_source(&source, fact, &mut statements, span);
            let held = self.read(&source, span);
            let copy = self.synthetic(
                h::ExprKind::Call {
                    target: h::CallTarget::Host(h::HostCall::ArraySlice),
                    receiver: Some(Box::new(held)),
                    arguments: Vec::new(),
                },
                span,
            );
            statements.push(self.declare(&array, copy, span));
            let (index, back) = self.copy_back(&array, &source, span);
            // The expression hoist returns the first binding. The working
            // copy is private even after its elements have been written back.
            bindings.insert(0, source);
            bindings.push(index);
            written = Some(back);
        } else {
            statements.push(self.declare(&array, receiver, span));
            // `require_dense` is set for an array whose elements may be `undefined`; see
            // `check_sort_source`.
            self.check_sort_source(&array, fact, &mut statements, span);
        }
        statements.extend([runs, merging]);
        statements.extend(written);
        Ok(h::Block {
            bindings,
            statements,
        })
    }

    /// The names the comparison binds and its body (`None` for the default order). Whether the
    /// body is a consistent order is asked of the lowered code, after lowering
    /// (`typeudon_analysis::comparator_order`).
    fn sort_comparison<'e, 'a>(
        call: &'e CallExpression<'a>,
        fact: ArrayCallback,
    ) -> Result<(Vec<String>, Option<&'e ArrowFunctionExpression<'a>>)> {
        // Without a comparison the order is that of the text of the elements. For strings that is
        // the order of their UTF-16 units, which is what `a < b` compares, so it is the three-way
        // test of the elements themselves; a number is ordered by its spelling, which the template gives; any other element is refused.
        if call.arguments.is_empty() {
            typeudon_hir::ensure_supported!(
                matches!(
                    fact.element.payload,
                    Some(h::PayloadKind::Scalar(
                        h::ScalarKind::String | h::ScalarKind::Number
                    ))
                ),
                "sort without a comparison orders strings and numbers only: the default order of other elements compares their text"
            );
            return Ok((vec!["__first".to_owned(), "__second".to_owned()], None));
        }
        let [argument] = call.arguments.as_slice() else {
            typeudon_hir::bail_unsupported!("sort takes a comparison and no other argument");
        };
        let Some(Expression::ArrowFunctionExpression(arrow)) = argument.as_expression() else {
            typeudon_hir::bail_unsupported!("sort takes an arrow function written in place");
        };
        let parameters = &arrow.params;
        typeudon_hir::ensure_supported!(
            !arrow.r#async
                && !super::callback_body::uses_own_frame(arrow)
                && parameters.rest.is_none()
                && parameters.items.len() == 2,
            "a sort comparison takes two plain parameters"
        );
        let mut names = Vec::new();
        for parameter in &parameters.items {
            let BindingPattern::BindingIdentifier(name) = &parameter.pattern else {
                typeudon_hir::bail_unsupported!("sort comparison parameters must be plain names");
            };
            typeudon_hir::ensure_supported!(
                parameter.initializer.is_none() && !parameter.optional,
                "sort comparison parameters must be plain names"
            );
            names.push(name.name.to_string());
        }
        Ok((names, Some(arrow)))
    }

    /// The proof that the array holds no hole the sort could misplace, when one is needed.
    fn check_sort_source(
        &mut self,
        array: &h::Binding,
        fact: ArrayCallback,
        statements: &mut Vec<h::Stmt>,
        span: oxc_span::Span,
    ) {
        // Sorting partitions stored undefined before holes. Knowing their physical
        // distinction does not make the existing two-way permutation sufficient.
        let presence = if fact.element_argument().undefined {
            Presence::NeedsProof(ElementProof::UniformUnset)
        } else if fact.element.nullable() {
            Presence::BoundaryChecked
        } else {
            Presence::NeedsProof(ElementProof::Dense)
        };
        // The original receiver owns the check. The runs can instead operate on
        // a private slice and the merge also reads initialized scratch slots.
        ElementSource::capture(self, array, presence, statements, span);
    }

    /// Orders an `undefined` element after every other: it never reaches the comparison.
    fn undefined_last(
        &mut self,
        value: h::Expr,
        first: &h::Binding,
        second: &h::Binding,
        span: oxc_span::Span,
    ) -> h::Expr {
        // `undefined` is ordered after every other element and never reaches the comparison:
        // the key stays where it is (`1`), an `undefined` it meets moves up (`-1`).
        let undefined = |this: &mut Self, binding: &h::Binding| {
            let read = this.read(binding, span);
            let none = this.literal(h::Literal::Undefined, span);
            this.synthetic(
                h::ExprKind::Binary {
                    operator: h::BinaryOperator::StrictEquality,
                    left: Box::new(read),
                    right: Box::new(none),
                },
                span,
            )
        };
        let key_absent = undefined(self, first);
        let element_absent = undefined(self, second);
        let down = self.literal(h::Literal::Number(-1.0), span);
        let up = self.literal(h::Literal::Number(1.0), span);
        let inner = self.synthetic(
            h::ExprKind::Conditional {
                test: Box::new(element_absent),
                yes: Box::new(down),
                no: Box::new(value),
            },
            span,
        );
        self.synthetic(
            h::ExprKind::Conditional {
                test: Box::new(key_absent),
                yes: Box::new(up),
                no: Box::new(inner),
            },
            span,
        )
    }
}
