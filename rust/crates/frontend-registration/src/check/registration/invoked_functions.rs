use super::*;
use crate::files::GlobalPosition as _;
use crate::wrappers;

/// The function expression an invoked module-level initializer calls: `const T = (() => 1)()` is
/// the arrow, found through the parentheses, when the declarator has no annotation.
fn invoked(declaration: P<Node>) -> Option<P<Node>> {
    if declaration.kind() != Kind::VariableDeclaration
        || declaration.type_node().is_some()
        || !declaration
            .parent()
            .and_then(|list| list.parent())
            .and_then(|statement| statement.parent())
            .is_some_and(|root| root.kind() == Kind::SourceFile)
    {
        return None;
    }
    let call = declaration.initializer()?;
    if call.kind() != Kind::CallExpression || call.as_call_expression().type_arguments().is_some() {
        return None;
    }
    let mut callee = call.as_call_expression().expression();
    callee = wrappers::skip_outer_expressions(callee, wrappers::PARENTHESES);
    matches!(
        callee.kind(),
        Kind::ArrowFunction | Kind::FunctionExpression
    )
    .then_some(callee)
}

impl Registration<'_> {
    /// The signatures of the function expressions that `InvokedFunctions` lists: a module-level
    /// declarator initialized by a call of a function expression written in it. A function that
    /// has no signature the lowering can state gets none and stays as written.
    pub fn invoked_functions(&mut self) {
        let source = self.input.text;
        let assigned = self.input.assigned(self.checker);
        for declaration in self.input.judged().1.iter().copied() {
            let Some(function) = invoked(declaration) else {
                continue;
            };
            let (Some(start), Some(end)) = (function.global_pos(), function.global_end()) else {
                continue;
            };
            let Ok(signature) = method_signature(
                self.checker,
                function,
                SignatureContext {
                    udon_int: self.host.core.udon_int,
                    array_targets: self.host.core.array_targets,
                    assigned,
                    source_shapes: &self.project.source_shapes,
                    records: &self.project.records,
                    return_carriers: self.returns,
                },
            ) else {
                continue;
            };
            let span = SourceSpan {
                start: tsrs_scanner::skip_trivia(source, start),
                end,
            };
            self.checked.invoked_functions.insert(span, signature);
        }
    }
}
