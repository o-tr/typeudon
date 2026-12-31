//! `const { [u]: v } = a` with a key that is read at run time written as `const v = a[u]`, before
//! the type check.
//!
//! The pattern is flattened into the reads it stands for, in the order ECMAScript performs them:
//! the value once, then each key and its property, a default for `undefined` alone, and a nested
//! pattern where it is met. Why a rewrite of the text and not a fact of the checker: every stage
//! that follows a binding key follows a name, while a computed read is already a form of its own,
//! with its own proofs and refusals. So the pattern compiles exactly where the reads do, and a
//! constant key is decided by the checker as it is for a read.
//!
//! What stays refused: a pattern with an object rest (which names to leave out is not known), the
//! parameters of a generator (they are read at the call, its body only at the first `next`), a
//! parameter that a later one with a default or a pattern of its own would be bound before, a
//! parameter whose keys or defaults use a name the body declares too, and an array pattern in
//! which a computed key stands before another position, which would be read first.
use crate::syntax_edits::Edits;
use oxc_ast::ast::*;
use oxc_ast_visit::{Visit, walk};
use oxc_semantic::{Semantic, SemanticBuilder};
use oxc_span::{GetSpan, Span};
use oxc_syntax::line_terminator::is_line_terminator;
use oxc_syntax::scope::{ScopeFlags, ScopeId};
use typeudon_frontend_registration::spelled_names::SpelledNames;

/// The text with every such pattern flattened, or `None` when there is none.
pub fn rewrite(source: &str) -> Option<String> {
    let mut text: Option<String> = None;
    // A pattern inside the initializer or default of another is copied with it and flattened by
    // the next round, so the rounds are as many as the patterns nest.
    while let Some(next) = round(text.as_deref().unwrap_or(source)) {
        text = Some(next);
    }
    text
}

fn round(source: &str) -> Option<String> {
    crate::shared_parse::with(source, |syntax| {
        let program = &syntax?.program;
        let mut found = HasComputedKey(false);
        found.visit_program(program);
        if !found.0 {
            return None;
        }
        let semantic = SemanticBuilder::new()
            .with_build_nodes(true)
            .build(program)
            .semantic;
        let mut patterns = Patterns {
            source,
            semantic: &semantic,
            edits: Edits::default(),
            names: SpelledNames::of(program),
            temporaries: 0,
        };
        patterns.visit_program(program);
        patterns.edits.apply(source)
    })
}

/// Whether a binding pattern under the visited node has a computed key.
struct HasComputedKey(bool);

impl<'a> Visit<'a> for HasComputedKey {
    fn visit_binding_property(&mut self, property: &BindingProperty<'a>) {
        self.0 |= property.computed;
        walk::walk_binding_property(self, property);
    }
}

fn has_computed_key(pattern: &BindingPattern<'_>) -> bool {
    let mut found = HasComputedKey(false);
    found.visit_binding_pattern(pattern);
    found.0
}

/// Whether the pattern has a computed key and every read it stands for can be written out.
fn flattens(pattern: &BindingPattern<'_>) -> bool {
    has_computed_key(pattern) && writable(pattern)
}

fn writable(pattern: &BindingPattern<'_>) -> bool {
    match pattern {
        BindingPattern::BindingIdentifier(_) => true,
        BindingPattern::AssignmentPattern(default) => writable(&default.left),
        BindingPattern::ObjectPattern(object) => {
            object.rest.is_none()
                && object
                    .properties
                    .iter()
                    .all(|property| writable(&property.value))
        }
        BindingPattern::ArrayPattern(array) => {
            array.elements.iter().enumerate().all(|(index, element)| {
                element.as_ref().is_none_or(|element| {
                    // Behind the last position there is nothing to move its reads past.
                    let last = index + 1 == array.elements.len() && array.rest.is_none();
                    writable(element) && (last || !has_computed_key(element))
                })
            }) && array
                .rest
                .as_ref()
                .is_none_or(|rest| !has_computed_key(&rest.argument))
        }
    }
}

/// The names a pattern reads in its keys and defaults.
struct UsedNames<'a>(Vec<&'a str>);

impl<'a> Visit<'a> for UsedNames<'a> {
    fn visit_identifier_reference(&mut self, id: &IdentifierReference<'a>) {
        self.0.push(id.name.as_str());
    }
}

impl UsedNames<'_> {
    /// Whether one of them is a name the pattern binds.
    fn reads_one_of(&self, pattern: &BindingPattern<'_>) -> bool {
        pattern
            .get_binding_identifiers()
            .iter()
            .any(|id| self.0.contains(&id.name.as_str()))
    }
}

/// Whether the key is a name, a literal, or a field or element read, which the computed read of a
/// record takes as written.
fn reads_only(key: &Expression<'_>) -> bool {
    matches!(
        key.without_parentheses(),
        Expression::Identifier(_)
            | Expression::StringLiteral(_)
            | Expression::NumericLiteral(_)
            | Expression::StaticMemberExpression(_)
            | Expression::ComputedMemberExpression(_)
    )
}

/// An expression to read from.
struct Value {
    text: String,
    /// Whether it can be written again for a second read: a name that nothing assigns.
    stable: bool,
    /// Whether a member access can follow it without parentheses.
    primary: bool,
}

impl Value {
    fn name(name: String) -> Self {
        Self {
            text: name,
            stable: true,
            primary: true,
        }
    }

    fn receiver(&self) -> String {
        if self.primary {
            self.text.clone()
        } else {
            format!("({})", self.text)
        }
    }
}

struct Patterns<'s, 'a> {
    source: &'s str,
    semantic: &'s Semantic<'a>,
    edits: Edits,
    names: SpelledNames,
    temporaries: usize,
}

impl Patterns<'_, '_> {
    fn text(&self, span: Span) -> &str {
        &self.source[span.start as usize..span.end as usize]
    }

    fn temporary(&mut self) -> String {
        loop {
            self.temporaries += 1;
            let name = format!("_read{}", self.temporaries);
            if !self.names.contains(&name) {
                return name;
            }
        }
    }

    /// Appends to `out` a declarator that holds `value` under a new name, which it returns.
    fn hold(&mut self, value: &Value, out: &mut Vec<String>) -> Value {
        let name = self.temporary();
        out.push(format!("{name} = {}", value.text));
        Value::name(name)
    }

    /// The declarators that bind `pattern` from `value`.
    fn flatten(&mut self, pattern: &BindingPattern<'_>, value: Value, out: &mut Vec<String>) {
        match pattern {
            BindingPattern::BindingIdentifier(id) => {
                out.push(format!("{} = {}", self.text(id.span), value.text));
            }
            BindingPattern::AssignmentPattern(default) => {
                let read = self.hold(&value, out).text;
                let fallback = self.text(default.right.span());
                let chosen = Value {
                    text: format!("{read} === (void 0) ? {fallback} : {read}"),
                    stable: false,
                    primary: false,
                };
                self.flatten(&default.left, chosen, out);
            }
            BindingPattern::ObjectPattern(object) => {
                // A key that is more than a read is bound first, and the value before it.
                let bound_keys = object.properties.iter().any(|property| {
                    property
                        .key
                        .as_expression()
                        .is_some_and(|key| property.computed && !reads_only(key))
                });
                let reads = object.properties.len();
                let value = if value.stable || (reads == 1 && !bound_keys) {
                    value
                } else {
                    self.hold(&value, out)
                };
                if reads == 0 {
                    self.hold(&value, out);
                }
                for property in &object.properties {
                    let receiver = value.receiver();
                    let text = match &property.key {
                        PropertyKey::StaticIdentifier(key) if !property.computed => {
                            format!("{receiver}.{}", self.text(key.span))
                        }
                        key => {
                            let mut name = self.text(key.span()).to_owned();
                            if key.as_expression().is_some_and(|key| !reads_only(key)) {
                                let written = Value {
                                    text: name,
                                    stable: false,
                                    primary: false,
                                };
                                name = self.hold(&written, out).text;
                            }
                            format!("{receiver}[{name}]")
                        }
                    };
                    let read = Value {
                        text,
                        stable: false,
                        primary: true,
                    };
                    self.flatten(&property.value, read, out);
                }
            }
            BindingPattern::ArrayPattern(array) => {
                // The positions stay an array pattern; an object pattern with a computed key is
                // bound from a name of its own after it.
                let mut nested = Vec::new();
                for element in array.elements.iter().flatten() {
                    computed_objects(element, &mut nested);
                }
                let mut text = String::new();
                let mut cursor = array.span.start;
                let mut later = Vec::new();
                for object in nested {
                    let name = self.temporary();
                    text.push_str(&self.source[cursor as usize..object.span().start as usize]);
                    text.push_str(&name);
                    cursor = object.span().end;
                    later.push((object, name));
                }
                text.push_str(&self.source[cursor as usize..array.span.end as usize]);
                out.push(format!("{text} = {}", value.text));
                for (object, name) in later {
                    self.flatten(object, Value::name(name), out);
                }
            }
        }
    }

    /// The value an initializer gives a pattern.
    fn initial(&self, init: &Expression<'_>) -> Value {
        let stable = match init {
            Expression::ThisExpression(_) => true,
            Expression::Identifier(id) => id
                .reference_id
                .get()
                .and_then(|reference| self.semantic.scoping().get_reference(reference).symbol_id())
                .is_some_and(|symbol| !self.semantic.scoping().symbol_is_mutated(symbol)),
            _ => false,
        };
        let primary = matches!(
            init,
            Expression::ThisExpression(_)
                | Expression::Identifier(_)
                | Expression::StaticMemberExpression(_)
                | Expression::ComputedMemberExpression(_)
                | Expression::ParenthesizedExpression(_)
        );
        Value {
            text: self.text(init.span()).to_owned(),
            stable,
            primary,
        }
    }

    /// Replaces `range` with `text`, keeping the later lines at their numbers.
    fn replace(&mut self, range: Span, mut text: String) {
        let breaks = |text: &str| text.chars().filter(|&c| is_line_terminator(c)).count();
        let kept = breaks(&text);
        // The terminators of the replaced text that the new one does not already hold.
        let lost: String = self
            .text(range)
            .chars()
            .filter(|&c| is_line_terminator(c))
            .skip(kept)
            .collect();
        text.push_str(&lost);
        self.edits
            .rewrite(range.start as usize..range.end as usize, text);
    }

    fn insert(&mut self, at: u32, text: String) {
        self.edits.rewrite(at as usize..at as usize, text);
    }

    /// Whether a key or default of the pattern reads a name that the body declares, which would
    /// shadow the outer one once the read stands in the body.
    fn uses_a_name_of_the_body(
        &self,
        pattern: &BindingPattern<'_>,
        scope: Option<ScopeId>,
        body: Span,
    ) -> bool {
        let Some(scope) = scope else {
            return true;
        };
        let mut used = UsedNames(Vec::new());
        used.visit_binding_pattern(pattern);
        let scoping = self.semantic.scoping();
        scoping.iter_bindings_in(scope).any(|symbol| {
            let declared = scoping.symbol_span(symbol);
            declared.start >= body.start
                && declared.end <= body.end
                && used.0.contains(&scoping.symbol_name(symbol))
        })
    }

    /// Binds the parameters that have such a pattern to names of their own, and returns the
    /// statement that binds the patterns from them.
    fn parameters(
        &mut self,
        parameters: &FormalParameters<'_>,
        scope: Option<ScopeId>,
        body: Span,
    ) -> Option<String> {
        // Only a suffix of the list can move into the body and keep its order: from the end, a
        // parameter is flattened only while every later one is flattened too or binds by name
        // alone.
        let mut moved = Vec::new();
        for parameter in parameters.items.iter().rev() {
            let flattened = flattens(&parameter.pattern)
                && !self.uses_a_name_of_the_body(&parameter.pattern, scope, body);
            if flattened {
                moved.push(parameter);
            } else if !matches!(parameter.pattern, BindingPattern::BindingIdentifier(_)) {
                break;
            }
        }
        // A default of the list runs while the list binds, so nothing before it moves.
        if let Some(last) = parameters
            .items
            .iter()
            .rposition(|parameter| parameter.initializer.is_some())
        {
            let from = parameters.items[last].span.start;
            moved.retain(|parameter| parameter.span.start >= from);
        }
        if parameters
            .rest
            .as_ref()
            .is_some_and(|rest| !matches!(rest.rest.argument, BindingPattern::BindingIdentifier(_)))
        {
            moved.clear();
        }
        // What stays in the list and reads a name that would move to the body, a closure in a
        // default, would find an outer binding of that name instead.
        let mut stays = UsedNames(Vec::new());
        for parameter in &parameters.items {
            if let Some(initializer) = &parameter.initializer {
                stays.visit_expression(initializer);
            }
            if !moved.iter().any(|other| other.span == parameter.span) {
                stays.visit_binding_pattern(&parameter.pattern);
            }
        }
        if moved
            .iter()
            .any(|parameter| stays.reads_one_of(&parameter.pattern))
        {
            moved.clear();
        }
        let mut declarators = Vec::new();
        for parameter in moved.into_iter().rev() {
            let name = self.temporary();
            let span = parameter.pattern.span();
            self.edits
                .rewrite(span.start as usize..span.end as usize, name.clone());
            self.flatten(&parameter.pattern, Value::name(name), &mut declarators);
        }
        (!declarators.is_empty()).then(|| format!("let {};", declarators.join(", ")))
    }
}

/// The outermost object patterns under `pattern` that have a computed key, in source order.
fn computed_objects<'p, 'a>(
    pattern: &'p BindingPattern<'a>,
    found: &mut Vec<&'p BindingPattern<'a>>,
) {
    match pattern {
        BindingPattern::BindingIdentifier(_) => {}
        BindingPattern::AssignmentPattern(default) => computed_objects(&default.left, found),
        BindingPattern::ObjectPattern(_) => {
            if has_computed_key(pattern) {
                found.push(pattern);
            }
        }
        BindingPattern::ArrayPattern(array) => {
            for element in array.elements.iter().flatten() {
                computed_objects(element, found);
            }
        }
    }
}

impl<'a> Visit<'a> for Patterns<'_, 'a> {
    fn visit_variable_declaration(&mut self, declaration: &VariableDeclaration<'a>) {
        let lexical = matches!(
            declaration.kind,
            VariableDeclarationKind::Const | VariableDeclarationKind::Let
        ) && !declaration.declare;
        for declarator in &declaration.declarations {
            let Some(init) = declarator.init.as_ref() else {
                continue;
            };
            if !lexical || !flattens(&declarator.id) {
                self.visit_variable_declarator(declarator);
                continue;
            }
            let mut out = Vec::new();
            let mut value = self.initial(init);
            if let Some(annotation) = &declarator.type_annotation {
                let name = self.temporary();
                out.push(format!(
                    "{name}{} = {}",
                    self.text(annotation.span),
                    value.text
                ));
                value = Value::name(name);
            }
            self.flatten(&declarator.id, value, &mut out);
            self.replace(declarator.span, out.join(", "));
        }
    }

    fn visit_for_of_statement(&mut self, statement: &ForOfStatement<'a>) {
        if let ForStatementLeft::VariableDeclaration(declaration) = &statement.left
            && let [declarator] = declaration.declarations.as_slice()
            && matches!(
                declaration.kind,
                VariableDeclarationKind::Const | VariableDeclarationKind::Let
            )
            && flattens(&declarator.id)
            // The expression iterated sees the pattern's names as not yet initialized.
            && !{
                let mut used = UsedNames(Vec::new());
                used.visit_expression(&statement.right);
                used.reads_one_of(&declarator.id)
            }
        {
            let name = self.temporary();
            let span = declarator.id.span();
            let bound = format!(
                "{{ {} {} = {name}; ",
                declaration.kind.as_str(),
                self.text(span)
            );
            self.edits
                .rewrite(span.start as usize..span.end as usize, name);
            let body = statement.body.span();
            self.insert(body.start, bound);
            self.visit_expression(&statement.right);
            self.visit_statement(&statement.body);
            self.insert(body.end, " }".to_owned());
            return;
        }
        walk::walk_for_of_statement(self, statement);
    }

    fn visit_function(&mut self, function: &Function<'a>, flags: ScopeFlags) {
        if let Some(body) = &function.body
            && !function.generator
            && let Some(binding) =
                self.parameters(&function.params, function.scope_id.get(), body.span)
        {
            let start = body
                .directives
                .last()
                .map_or(body.span.start + 1, |directive| directive.span.end);
            // The `;` ends a directive written without one.
            self.insert(start, format!("; {binding}"));
            self.visit_function_body(body);
            return;
        }
        walk::walk_function(self, function, flags);
    }

    fn visit_arrow_function_expression(&mut self, arrow: &ArrowFunctionExpression<'a>) {
        let body = arrow.body.span();
        let Some(binding) = self.parameters(&arrow.params, arrow.scope_id.get(), body) else {
            walk::walk_arrow_function_expression(self, arrow);
            return;
        };
        if let ArrowFunctionBody::FunctionBody(block) = &arrow.body {
            let start = block
                .directives
                .last()
                .map_or(block.span.start + 1, |directive| directive.span.end);
            self.insert(start, format!("; {binding}"));
            self.visit_arrow_function_body(&arrow.body);
        } else {
            self.insert(body.start, format!("{{ {binding} return "));
            self.visit_arrow_function_body(&arrow.body);
            self.insert(body.end, "; }".to_owned());
        }
    }
}
