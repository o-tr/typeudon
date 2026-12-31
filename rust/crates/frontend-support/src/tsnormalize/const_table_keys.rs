//! A read of a readonly constant table by a string key, `table["a-b"]`, written as the literal
//! the table holds there:
//!
//! ```text
//! const Level = { "lo-w": "low" } as const;  Level["lo-w"]  =>  "low"
//! ```
//!
//! The table is a `const` and its entries are readonly, so the read is that literal wherever it
//! runs. Why not the member read `table.name` is lowered as: the fields of a record are named by
//! identifiers, which `a-b` is not, and a key that is an identifier has been rewritten to the
//! static access before the type check. A string enum is such a table, and a member whose name is
//! not an identifier can only be read this way.
use crate::check::{CheckedSource, ConstTableEntry};
use oxc_allocator::Allocator;
use oxc_ast::{ast::*, builder::AstBuilder};
use oxc_ast_visit::{VisitMut, walk_mut};
use oxc_syntax::{number::NumberBase, operator::UnaryOperator};

pub fn normalize<'a>(allocator: &'a Allocator, program: &mut Program<'a>, checked: &CheckedSource) {
    KeyReads {
        allocator,
        builder: AstBuilder::new(allocator),
        checked,
    }
    .visit_program(program);
}

struct KeyReads<'a, 'b> {
    allocator: &'a Allocator,
    builder: AstBuilder<'a>,
    checked: &'b CheckedSource,
}

impl<'a> VisitMut<'a> for KeyReads<'a, '_> {
    fn visit_expression(&mut self, expression: &mut Expression<'a>) {
        if let Expression::ComputedMemberExpression(member) = expression
            && let Expression::StringLiteral(key) = &member.expression
            && let Some(entry) = self
                .checked
                .literals
                .const_table_keys
                .get(&typeudon_frontend_registration::site::Site::<
                    typeudon_frontend_registration::site::Expr,
                >::of_oxc_span(key.span))
                // An Int32 entry has no plain literal spelling, so its read stays for the lowering
                // of the field it starts.
                .filter(|entry| !matches!(entry, ConstTableEntry::UdonInt(_)))
        {
            let span = member.span;
            *expression = match entry {
                ConstTableEntry::Number(value) => {
                    let literal = Expression::new_numeric_literal(
                        span,
                        value.abs(),
                        None,
                        NumberBase::Decimal,
                        &self.builder,
                    );
                    if value.is_sign_negative() {
                        Expression::new_unary_expression(
                            span,
                            UnaryOperator::UnaryNegation,
                            literal,
                            &self.builder,
                        )
                    } else {
                        literal
                    }
                }
                ConstTableEntry::UdonInt(_) => unreachable!("filtered above"),
                ConstTableEntry::Boolean(value) => {
                    Expression::new_boolean_literal(span, *value, &self.builder)
                }
                ConstTableEntry::String(value) => Expression::new_string_literal(
                    span,
                    self.allocator.alloc_str(value),
                    None,
                    &self.builder,
                ),
            };
            return;
        }
        walk_mut::walk_expression(self, expression);
    }
}
