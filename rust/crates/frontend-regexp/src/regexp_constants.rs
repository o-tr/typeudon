//! Constant string folding for `new RegExp(pattern, flags)` and `RegExp(pattern, flags)`
//! constructor calls whose arguments are known before the program runs.
use oxc_ast::ast::*;
use oxc_ast_visit::{Visit, walk};
use oxc_semantic::Scoping;
use oxc_span::{GetSpan, Span};
use oxc_syntax::symbol::SymbolId;
use typeudon_frontend_check::check::{CheckedSource, ConstantPattern};
use typeudon_frontend_check::site::{CallExpr, Site};
use typeudon_hir::HashMap;
use typeudon_semantics::constant::{Constant, evaluate_source};

/// The calls whose pattern operand can be lowered as its literal, as the check recorded them.
pub fn substitutable_patterns(checked: &CheckedSource) -> HashMap<Site<CallExpr>, ConstantPattern> {
    checked
        .regexp_constant_patterns
        .iter()
        .filter(|(_, constant)| {
            constant.acts_as_literal
                && (constant.source.literal_text().is_some()
                    // A checked constructor origin is not necessarily a supported matcher.
                    // Keep its ordinary value-construction refusal if the common parser rejects it.
                    || crate::regexp_lower::compile_constant(constant, true, true, true).is_some())
        })
        .map(|(site, constant)| (*site, constant.clone()))
        .collect()
}

/// A constructor call whose non-literal string arguments fold to literal text.
pub struct FoldedConstructor {
    /// The constructor expression span.
    pub expression: u32,
    pub expression_end: u32,
    pub pattern: String,
    pub flags: String,
}

/// Before the check, only an unshadowed global `RegExp` can name the library constructor.
/// The main checker's authenticated construction facts still authorize the lowering.
pub(crate) fn could_be_library_constructor(callee: &Expression<'_>, scoping: &Scoping) -> bool {
    let Expression::Identifier(name) = callee else {
        return false;
    };
    name.name == "RegExp"
        && name
            .reference_id
            .get()
            .and_then(|reference| scoping.get_reference(reference).symbol_id())
            .is_none()
}

struct Known {
    text: String,
    end: u32,
    depth: usize,
}

struct Folder<'s> {
    scoping: &'s Scoping,
    depth: usize,
    in_case: bool,
    known: HashMap<SymbolId, Known>,
    found: Vec<FoldedConstructor>,
    all: bool,
}

impl Folder<'_> {
    fn fold(&self, expression: &Expression<'_>) -> Option<String> {
        evaluate_source(expression, &mut |leaf| {
            let Expression::Identifier(name) = leaf else {
                return None;
            };
            let symbol = self
                .scoping
                .get_reference(name.reference_id.get()?)
                .symbol_id()?;
            let known = self.known.get(&symbol)?;
            (name.span.start >= known.end && known.depth == self.depth)
                .then(|| Constant::string(&known.text))
        })?
        .text()
    }

    fn constructor(&mut self, callee: &Expression<'_>, arguments: &[Argument<'_>], span: Span) {
        if !could_be_library_constructor(callee, self.scoping) {
            return;
        }
        if !matches!(arguments.len(), 1 | 2) {
            return;
        }
        let mut folded = Vec::new();
        let mut changed = false;
        for argument in arguments {
            let Some(expression) = argument.as_expression() else {
                return;
            };
            if let Expression::StringLiteral(literal) = expression {
                let Some(text) = literal.value.as_str() else {
                    return;
                };
                folded.push(text.to_owned());
                continue;
            }
            let Some(text) = self.fold(expression) else {
                return;
            };
            changed = true;
            folded.push(text);
        }
        if !changed && !self.all {
            return;
        }
        let pattern = folded.remove(0);
        let flags = folded.pop().unwrap_or_default();
        if self.all || crate::regexp_lower::compile_constructor(&pattern, &flags).is_some() {
            self.found.push(FoldedConstructor {
                expression: span.start,
                expression_end: span.end,
                pattern,
                flags: if self.all {
                    flags
                } else {
                    crate::regexp_lower::canonical_flags(&flags)
                },
            });
        }
    }
}

impl<'a> Visit<'a> for Folder<'_> {
    fn visit_function(&mut self, function: &Function<'a>, flags: oxc_semantic::ScopeFlags) {
        self.depth += 1;
        walk::walk_function(self, function, flags);
        self.depth -= 1;
    }
    fn visit_arrow_function_expression(&mut self, arrow: &ArrowFunctionExpression<'a>) {
        self.depth += 1;
        walk::walk_arrow_function_expression(self, arrow);
        self.depth -= 1;
    }
    fn visit_class(&mut self, class: &Class<'a>) {
        self.depth += 1;
        walk::walk_class(self, class);
        self.depth -= 1;
    }
    fn visit_switch_case(&mut self, case: &SwitchCase<'a>) {
        let before = std::mem::replace(&mut self.in_case, true);
        walk::walk_switch_case(self, case);
        self.in_case = before;
    }
    fn visit_statement(&mut self, statement: &Statement<'a>) {
        walk::walk_statement(self, statement);
        if !self.in_case
            && let Statement::VariableDeclaration(declaration) = statement
            && declaration.kind == VariableDeclarationKind::Const
            && let [declarator] = declaration.declarations.as_slice()
            && declarator.type_annotation.is_none()
            && let BindingPattern::BindingIdentifier(id) = &declarator.id
            && let Some(symbol) = id.symbol_id.get()
            && let Some(init) = &declarator.init
            && let Some(text) = self.fold(init)
        {
            self.known.insert(
                symbol,
                Known {
                    text,
                    end: statement.span().end,
                    depth: self.depth,
                },
            );
        }
    }
    fn visit_new_expression(&mut self, new: &NewExpression<'a>) {
        if new.type_arguments.is_none() {
            self.constructor(&new.callee, &new.arguments, new.span);
        }
        walk::walk_new_expression(self, new);
    }
    fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
        if call.type_arguments.is_none() && !call.optional {
            self.constructor(&call.callee, &call.arguments, call.span);
        }
        walk::walk_call_expression(self, call);
    }
}

/// The constructor calls of `program` whose non-literal arguments fold to compile-time strings.
pub fn folded_constructors(program: &Program<'_>, scoping: &Scoping) -> Vec<FoldedConstructor> {
    let mut folder = Folder {
        scoping,
        depth: 0,
        in_case: false,
        known: HashMap::default(),
        found: Vec::new(),
        all: false,
    };
    folder.visit_program(program);
    folder.found
}

/// Every constructor call whose arguments are compile-time strings, whether or not the pattern
/// compiles: the typed lowering validates refused patterns against the same arguments.
pub fn constant_constructors(program: &Program<'_>, scoping: &Scoping) -> Vec<FoldedConstructor> {
    let mut folder = Folder {
        scoping,
        depth: 0,
        in_case: false,
        known: HashMap::default(),
        found: Vec::new(),
        all: true,
    };
    folder.visit_program(program);
    folder.found
}
