//! Which helper families a program may ask for, read from its syntax before any stage runs.
//!
//! This is a prefilter: it only decides whether the check reads a family that the attempt does
//! not link yet. Why a wrong "no" costs time and nothing else: the attempt that links the family
//! finds a helper text other than the one that was checked, and checks again.
use oxc_ast::ast::*;
use oxc_ast_visit::{Visit, walk};

/// The names whose presence can lead a number to be written as text or read from it.
const NUMBER_NAMES: [&str; 13] = [
    "String",
    "Number",
    "parseInt",
    "parseFloat",
    "toString",
    "toLocaleString",
    "toFixed",
    "toPrecision",
    "toExponential",
    "join",
    "concat",
    "sort",
    "toSorted",
];
/// The names of the built-ins that the string helper source implements.
const STRING_NAMES: [&str; 18] = [
    "padStart",
    "padEnd",
    "fromCodePoint",
    "fromCharCode",
    "from",
    "cbrt",
    "log2",
    "expm1",
    "log1p",
    "asinh",
    "acosh",
    "atanh",
    "at",
    "flat",
    "replace",
    "replaceAll",
    "is",
    "stringify",
];
/// The Udon integer types are bigints to the checker, so their arithmetic is a bigint operation.
const BIGINT_NAMES: [&str; 5] = ["BigInt", "UdonInt", "UdonUInt", "UdonLong", "UdonULong"];

/// Whether `program` may ask for the number, bigint and string helpers, in that order.
pub(crate) fn may_ask(program: &Program<'_>) -> [bool; 3] {
    let mut demand = Demand::default();
    demand.visit_program(program);
    [
        demand.number || demand.bigint,
        demand.bigint,
        demand.strings,
    ]
}

#[derive(Default)]
struct Demand {
    number: bool,
    bigint: bool,
    strings: bool,
}

impl Demand {
    fn name(&mut self, name: &str) {
        let strings = STRING_NAMES.contains(&name);
        // Some of the string helpers write numbers as text, so linking one asks for the printer.
        self.number |= strings || NUMBER_NAMES.contains(&name);
        self.bigint |= BIGINT_NAMES.contains(&name);
        self.strings |= strings;
    }
}

impl<'a> Visit<'a> for Demand {
    fn visit_identifier_reference(&mut self, identifier: &IdentifierReference<'a>) {
        self.name(&identifier.name);
    }

    fn visit_identifier_name(&mut self, identifier: &IdentifierName<'a>) {
        self.name(&identifier.name);
    }

    /// A computed access names its member by a string.
    fn visit_string_literal(&mut self, literal: &StringLiteral<'a>) {
        if let Some(text) = literal.value.as_str() {
            self.name(text);
        }
    }

    fn visit_big_int_literal(&mut self, _: &BigIntLiteral<'a>) {
        self.bigint = true;
    }

    fn visit_ts_big_int_keyword(&mut self, _: &TSBigIntKeyword) {
        self.bigint = true;
    }

    fn visit_template_literal(&mut self, template: &TemplateLiteral<'a>) {
        self.number |= !template.expressions.is_empty();
        walk::walk_template_literal(self, template);
    }

    fn visit_binary_expression(&mut self, binary: &BinaryExpression<'a>) {
        self.number |= binary.operator == BinaryOperator::Addition;
        walk::walk_binary_expression(self, binary);
    }

    fn visit_assignment_expression(&mut self, assignment: &AssignmentExpression<'a>) {
        self.number |= assignment.operator == AssignmentOperator::Addition;
        walk::walk_assignment_expression(self, assignment);
    }

    fn visit_unary_expression(&mut self, unary: &UnaryExpression<'a>) {
        self.number |= unary.operator == UnaryOperator::UnaryPlus;
        walk::walk_unary_expression(self, unary);
    }

    /// A caught value can be anything, a number included, and the keys of `for...in` are text.
    fn visit_catch_clause(&mut self, clause: &CatchClause<'a>) {
        self.number = true;
        walk::walk_catch_clause(self, clause);
    }

    fn visit_for_in_statement(&mut self, statement: &ForInStatement<'a>) {
        self.number = true;
        walk::walk_for_in_statement(self, statement);
    }

    /// A spread, a `for...of` or a destructuring pattern can walk the characters of a string.
    fn visit_spread_element(&mut self, spread: &SpreadElement<'a>) {
        self.strings = true;
        walk::walk_spread_element(self, spread);
    }

    fn visit_for_of_statement(&mut self, statement: &ForOfStatement<'a>) {
        self.strings = true;
        walk::walk_for_of_statement(self, statement);
    }

    fn visit_array_pattern(&mut self, pattern: &ArrayPattern<'a>) {
        self.strings = true;
        walk::walk_array_pattern(self, pattern);
    }
}
