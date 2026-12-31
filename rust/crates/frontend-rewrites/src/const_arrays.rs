//! `as const` on a literal that holds an array, dropped before the type check.
//!
//! `[[0, 1], [1, 0]] as const` has the type `readonly [readonly [0, 1], readonly [1, 0]]`, a tuple
//! whose elements differ in type, which no representation here covers; without the assertion it
//! is `number[][]`, which is. The assertion does nothing at run time, so Node runs the same
//! program; it only narrows types, and dropping it can only make the checker accept more. Why
//! only a literal that holds an array: an object of literals under `as const` is supported as it
//! is, and its literal types are what a `switch` or a union parameter may depend on. Inside an
//! object that holds an array, the assertion moves to the properties that are not arrays, so
//! `{ kind: "a", values: [1, 2] } as const` still has `kind: "a"`.
//!
//! The element type of a constant list of literals, `(typeof SUITS)[number]` or `SUITS[i]` after
//! `const SUITS = ["m", "p", "s"] as const`, is `string` once the assertion is gone, though the
//! author's type is the union of the literals: the declaration is annotated
//! `: ("m" | "p" | "s")[]` instead. Why the declaration only: another way to reach the list (a
//! parameter, a property) has no literal list to read here and keeps the widened type.
use crate::shared_parse::Syntax;
use crate::syntax_edits::Edits;
use oxc_ast::ast::*;
use oxc_ast_visit::{Visit, walk};
use oxc_span::GetSpan;
use oxc_syntax::operator::UnaryOperator;
use typeudon_frontend_registration::syntax_effects::writes_a_literal_type;

/// Records the edits that drop each such assertion and annotate each constant list, and returns
/// whether any was found. The caller holds the text to TypeScript as written first, which is where
/// the assertion is checked (a write to a readonly tuple is an error it reports), and counts the
/// text as rewritten: the edits shift the offsets after them.
pub fn collect(syntax: &Syntax<'_>, edits: &mut Edits) -> bool {
    let source = syntax.program.source_text;
    let mut found = Assertions::default();
    let mut tuples = Tuples {
        source,
        ..Tuples::default()
    };
    tuples.visit_program(&syntax.program);
    found.visit_program(&syntax.program);
    if found.edits.is_empty() {
        return false;
    }
    for (start, end, text) in found.edits {
        edits.rewrite(start as usize..end as usize, text.to_owned());
    }
    for (start, end, text) in tuples.annotations {
        edits.rewrite(start as usize..end as usize, text);
    }
    true
}

#[derive(Default)]
struct Assertions {
    /// Text edits as (start, end, replacement); an insertion has `start == end`.
    edits: Vec<(u32, u32, &'static str)>,
}

impl<'a> Visit<'a> for Assertions {
    fn visit_ts_as_expression(&mut self, assertion: &TSAsExpression<'a>) {
        if is_const(&assertion.type_annotation) && holds_array(&assertion.expression) {
            self.edits
                .push((assertion.expression.span().end, assertion.span.end, ""));
            self.keep_literals(&assertion.expression);
        }
        walk::walk_ts_as_expression(self, assertion);
    }
}

impl Assertions {
    /// Under an object that holds an array, the properties that do not keep the assertion.
    fn keep_literals(&mut self, expression: &Expression<'_>) {
        match expression {
            Expression::ParenthesizedExpression(inner) => self.keep_literals(&inner.expression),
            Expression::ObjectExpression(object) => {
                for property in &object.properties {
                    let ObjectPropertyKind::ObjectProperty(property) = property else {
                        continue;
                    };
                    if property.shorthand || property.method {
                        continue;
                    }
                    let value = &property.value;
                    if holds_array(value) {
                        self.keep_literals(value);
                    } else if writes_a_literal_type(value)
                        || matches!(value, Expression::ObjectExpression(_))
                    {
                        let end = value.span().end;
                        self.edits.push((end, end, " as const"));
                    }
                }
            }
            _ => {}
        }
    }
}

fn is_const(ty: &TSType<'_>) -> bool {
    matches!(ty, TSType::TSTypeReference(reference)
        if matches!(&reference.type_name, TSTypeName::IdentifierReference(name) if name.name == "const"))
}

/// Whether an array literal occurs in `expression`, outside any function it contains.
fn holds_array(expression: &Expression<'_>) -> bool {
    #[derive(Default)]
    struct Arrays(bool);
    impl<'a> Visit<'a> for Arrays {
        fn visit_array_expression(&mut self, _: &ArrayExpression<'a>) {
            self.0 = true;
        }
        fn visit_function(&mut self, _: &Function<'a>, _: oxc_syntax::scope::ScopeFlags) {}
        fn visit_arrow_function_expression(&mut self, _: &ArrowFunctionExpression<'a>) {}
    }
    let mut arrays = Arrays::default();
    arrays.visit_expression(expression);
    arrays.0
}

/// The constants declared as a flat `as const` tuple of string or number literals, annotated with
/// the array of the union of their literal types.
#[derive(Default)]
struct Tuples<'s> {
    source: &'s str,
    /// Insertions as (offset, offset, annotation).
    annotations: Vec<(u32, u32, String)>,
}

impl<'a> Visit<'a> for Tuples<'_> {
    fn visit_variable_declaration(&mut self, declaration: &VariableDeclaration<'a>) {
        if declaration.kind == VariableDeclarationKind::Const && !declaration.declare {
            for declarator in &declaration.declarations {
                if let Some(text) = self.annotation(declarator) {
                    let end = declarator.id.span().end;
                    self.annotations.push((end, end, text));
                }
            }
        }
        walk::walk_variable_declaration(self, declaration);
    }
}

impl Tuples<'_> {
    fn annotation(&self, declarator: &VariableDeclarator<'_>) -> Option<String> {
        if declarator.type_annotation.is_some()
            || !matches!(declarator.id, BindingPattern::BindingIdentifier(_))
        {
            return None;
        }
        let Expression::TSAsExpression(assertion) = declarator.init.as_ref()?.without_parentheses()
        else {
            return None;
        };
        let Expression::ArrayExpression(array) = assertion.expression.without_parentheses() else {
            return None;
        };
        if !is_const(&assertion.type_annotation) || array.elements.is_empty() {
            return None;
        }
        let mut literals: Vec<&str> = Vec::new();
        for element in &array.elements {
            let element = element.as_expression()?;
            // `+1` is not a literal type, though it is a literal expression.
            if !writes_a_literal_type(element)
                || matches!(element, Expression::UnaryExpression(unary)
                    if unary.operator == UnaryOperator::UnaryPlus)
            {
                return None;
            }
            let span = element.span();
            let text = &self.source[span.start as usize..span.end as usize];
            if !literals.contains(&text) {
                literals.push(text);
            }
        }
        Some(format!(": ({})[]", literals.join(" | ")))
    }
}
