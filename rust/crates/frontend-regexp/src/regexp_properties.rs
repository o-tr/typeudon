//! Refuses unsupported regular expression properties and case folding in the typed lowering.
//! Why a refusal and not a table: a compiled program must need no third-party notice, and such a
//! set is data of the Unicode Character Database.
use anyhow::Result;
use oxc_ast::ast::*;
use oxc_ast_visit::{Visit, walk};
use oxc_span::GetSpan;
use oxc_syntax::operator::{LogicalOperator, UnaryOperator};
use typeudon_semantics::property_name::property_name;

/// The properties `regexp_program::Parser::property` has a program for.
const ADMITTED: [&str; 4] = ["Any", "ASCII", "ASCII_Hex_Digit", "AHex"];

/// Validates every compiled regular expression pattern the typed lowering may carry: property
/// escapes outside the admitted set, and case folding beyond ASCII under `i`.
pub fn validate(
    program: &Program<'_>,
    scoping: &oxc_semantic::Scoping,
    checked: &typeudon_frontend_check::check::CheckedSource,
    source: &str,
) -> Result<()> {
    struct Literals(Vec<(oxc_span::Span, String, String)>);
    impl<'a> Visit<'a> for Literals {
        fn visit_reg_exp_literal(&mut self, literal: &RegExpLiteral<'a>) {
            self.0.push((
                literal.span,
                literal.regex.pattern.text.to_string(),
                literal.regex.flags.to_string(),
            ));
        }
    }
    let mut literals = Literals(Vec::new());
    literals.visit_program(program);
    let mut patterns: Vec<(oxc_span::Span, String, String, bool)> = literals
        .0
        .into_iter()
        .map(|(span, pattern, flags)| (span, pattern, flags, false))
        .collect();
    let constructors = crate::regexp_constants::constant_constructors(program, scoping);
    let construction_starts: std::collections::HashSet<u32> = checked
        .regexp_value_constructions
        .iter()
        .map(|site| site.start())
        .chain(
            checked
                .regexp_value_call_constructions
                .iter()
                .map(|site| site.start()),
        )
        .collect();
    for constructor in constructors {
        if construction_starts.contains(&constructor.expression) {
            patterns.push((
                oxc_span::Span::new(constructor.expression, constructor.expression_end),
                constructor.pattern,
                constructor.flags,
                true,
            ));
        }
    }
    patterns.sort_by_key(|(span, _, _, _)| span.start);
    for (span, pattern, flags, constructor) in &patterns {
        if needs_folding(pattern, flags) {
            let error = crate::check::unsupported(
                "the regular expression needs case folding beyond ASCII under the `i` flag, which is not supported: a compiled program carries no case folding tables, so `i` folds only the ASCII letters (and `ſ` and the Kelvin sign under `u`)"
                    .to_owned(),
                *span,
            );
            return Err(if *constructor {
                typeudon_frontend_check::shared::in_reprinted(error, source)
            } else {
                error
            });
        }
    }
    for (span, pattern, flags, constructor) in &patterns {
        if !(flags.contains('u') || flags.contains('v')) {
            continue;
        }
        if let Some(name) = unadmitted(pattern) {
            let error = crate::check::unsupported(
                format!(
                    "the regular expression property escape \\p{{{name}}} is not supported: a compiled program carries no Unicode Character Database tables, so only \\p{{Any}}, \\p{{ASCII}} and \\p{{ASCII_Hex_Digit}} are available"
                ),
                *span,
            );
            return Err(if *constructor {
                typeudon_frontend_check::shared::in_reprinted(error, source)
            } else {
                error
            });
        }
    }
    let iterated = iterated_match_all_calls(program, checked);
    let mut annotations = Annotations {
        scoping,
        checked,
        iterated,
        labelled: 0,
        annotated_matches: std::collections::HashSet::new(),
        constants: crate::regexp_constants::substitutable_patterns(checked),
        error: None,
    };
    annotations.visit_program(program);
    if let Some(error) = annotations.error {
        return Err(error);
    }
    if let Some(error) = groups_value_refusal(program, scoping, checked) {
        return Err(error);
    }
    if let Some(error) = projected_match_array_refusal(program, scoping, checked) {
        return Err(error);
    }
    Ok(())
}

/// The calls whose result is read through once from the start and then dropped: the iterable of
/// a `for...of`, a spread in an array literal, and the argument of `Array.from`. Why only those
/// for `matchAll`: its iterator is spent by one pass, and the array that stands for it is not, so
/// a result held and read twice would give the matches again where Node gives none.
struct Iterated<'c> {
    checked: &'c typeudon_frontend_check::check::CheckedSource,
    calls: std::collections::HashSet<u32>,
}

impl Iterated<'_> {
    fn mark(&mut self, expression: &Expression<'_>) {
        if let Expression::CallExpression(call) = expression.without_parentheses() {
            self.calls.insert(call.span.start);
        }
    }
}

impl<'a> Visit<'a> for Iterated<'_> {
    fn visit_for_of_statement(&mut self, statement: &ForOfStatement<'a>) {
        if !statement.r#await {
            self.mark(&statement.right);
        }
        walk::walk_for_of_statement(self, statement);
    }

    fn visit_array_expression(&mut self, array: &ArrayExpression<'a>) {
        for element in &array.elements {
            if let ArrayExpressionElement::SpreadElement(spread) = element {
                self.mark(&spread.argument);
            }
        }
        walk::walk_array_expression(self, array);
    }

    fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
        if self
            .checked
            .host_calls
            .array_from_calls
            .contains(&typeudon_frontend_check::site::Site::of_oxc_call(call))
            && let [Argument::CallExpression(inner)] = call.arguments.as_slice()
        {
            self.calls.insert(inner.span.start);
        }
        walk::walk_call_expression(self, call);
    }
}

/// The starts of the calls whose `matchAll` result is iterated directly: the right of a
/// `for...of`, a spread element or the argument of `Array.from`.
fn iterated_match_all_calls(
    program: &Program<'_>,
    checked: &typeudon_frontend_check::check::CheckedSource,
) -> std::collections::HashSet<u32> {
    let mut iterated = Iterated {
        checked,
        calls: std::collections::HashSet::new(),
    };
    iterated.visit_program(program);
    iterated.calls
}

/// Refuses a match's `groups` object anywhere but where it is read by name, tested or held.
/// Why: it has no prototype, so ECMAScript throws where a plain object would become text, and no
/// later stage tells it from one.
fn groups_value_refusal(
    program: &Program<'_>,
    scoping: &oxc_semantic::Scoping,
    checked: &typeudon_frontend_check::check::CheckedSource,
) -> Option<anyhow::Error> {
    let mut values = GroupsValues {
        scoping,
        checked,
        allowed: std::collections::HashSet::new(),
        bindings: std::collections::HashSet::new(),
        error: None,
    };
    values.visit_program(program);
    values.error
}

struct GroupsValues<'a, 's> {
    scoping: &'s oxc_semantic::Scoping,
    checked: &'a typeudon_frontend_check::check::CheckedSource,
    /// The starts of the expressions whose value reaches only a use that does not convert it.
    allowed: std::collections::HashSet<(u32, u32)>,
    bindings: std::collections::HashSet<oxc_syntax::symbol::SymbolId>,
    error: Option<anyhow::Error>,
}

impl GroupsValues<'_, '_> {
    fn allow(&mut self, expression: &Expression<'_>) {
        match expression.get_inner_expression() {
            Expression::ConditionalExpression(conditional) => {
                self.allow(&conditional.consequent);
                self.allow(&conditional.alternate);
            }
            Expression::LogicalExpression(logical) => {
                if logical.operator != LogicalOperator::And {
                    self.allow(&logical.left);
                }
                self.allow(&logical.right);
            }
            Expression::ChainExpression(chain) => {
                let span = chain.expression.span();
                self.allowed.insert((span.start, span.end));
            }
            other => {
                let span = other.span();
                self.allowed.insert((span.start, span.end));
            }
        }
    }

    fn check(&mut self, span: Span) {
        if self.error.is_none() && !self.allowed.contains(&(span.start, span.end)) {
            self.error = Some(crate::check::unsupported(
                "a match's `groups` is only read by name, tested or held in a `const`: it has no prototype, so converting it to text throws".to_owned(),
                span,
            ));
        }
    }
}

impl<'a> Visit<'a> for GroupsValues<'_, '_> {
    fn visit_variable_declarator(&mut self, declarator: &VariableDeclarator<'a>) {
        if let BindingPattern::BindingIdentifier(id) = &declarator.id
            && let Some(symbol) = id.symbol_id.get()
            && self.checked.regexp_groups_bindings.contains_key(
                &typeudon_frontend_check::site::InstancePosition::from_oxc(id.span.start),
            )
        {
            self.bindings.insert(symbol);
        }
        // `const { groups: g } = m` binds the object as `const g = m.groups` does.
        if let BindingPattern::ObjectPattern(pattern) = &declarator.id
            && matches!(
                self.checked.regexp_groups_patterns.get(
                    &typeudon_frontend_check::site::InstancePosition::from_oxc(pattern.span.start)
                ),
                Some(typeudon_frontend_check::check::RegexpGroupsPattern::Alias { .. })
            )
        {
            for property in &pattern.properties {
                if let BindingPattern::BindingIdentifier(id) = &property.value
                    && let Some(symbol) = id.symbol_id.get()
                {
                    self.bindings.insert(symbol);
                }
            }
        }
        // Only a registered alias or a pattern that takes names apart is followed further.
        if let Some(init) = &declarator.init
            && match &declarator.id {
                BindingPattern::BindingIdentifier(id) => id
                    .symbol_id
                    .get()
                    .is_some_and(|symbol| self.bindings.contains(&symbol)),
                _ => true,
            }
        {
            self.allow(init);
        }
        walk::walk_variable_declarator(self, declarator);
    }
    fn visit_member_expression(&mut self, member: &MemberExpression<'a>) {
        self.allow(member.object());
        walk::walk_member_expression(self, member);
    }
    fn visit_expression_statement(&mut self, statement: &ExpressionStatement<'a>) {
        self.allow(&statement.expression);
        walk::walk_expression_statement(self, statement);
    }
    fn visit_if_statement(&mut self, statement: &IfStatement<'a>) {
        self.allow(&statement.test);
        walk::walk_if_statement(self, statement);
    }
    fn visit_while_statement(&mut self, statement: &WhileStatement<'a>) {
        self.allow(&statement.test);
        walk::walk_while_statement(self, statement);
    }
    fn visit_do_while_statement(&mut self, statement: &DoWhileStatement<'a>) {
        self.allow(&statement.test);
        walk::walk_do_while_statement(self, statement);
    }
    fn visit_for_statement(&mut self, statement: &ForStatement<'a>) {
        if let Some(test) = &statement.test {
            self.allow(test);
        }
        walk::walk_for_statement(self, statement);
    }
    fn visit_conditional_expression(&mut self, conditional: &ConditionalExpression<'a>) {
        self.allow(&conditional.test);
        walk::walk_conditional_expression(self, conditional);
    }
    fn visit_logical_expression(&mut self, logical: &LogicalExpression<'a>) {
        if logical.operator == LogicalOperator::And {
            self.allow(&logical.left);
        }
        walk::walk_logical_expression(self, logical);
    }
    fn visit_unary_expression(&mut self, unary: &UnaryExpression<'a>) {
        if matches!(
            unary.operator,
            UnaryOperator::LogicalNot | UnaryOperator::Typeof
        ) {
            self.allow(&unary.argument);
        }
        walk::walk_unary_expression(self, unary);
    }
    fn visit_binary_expression(&mut self, binary: &BinaryExpression<'a>) {
        if binary.operator.is_equality() {
            for (side, other) in [(&binary.left, &binary.right), (&binary.right, &binary.left)] {
                // `undefined` is the identifier no declaration binds.
                let nothing = match other.get_inner_expression() {
                    Expression::NullLiteral(_) => true,
                    Expression::Identifier(id) => {
                        identifier_symbol(self.scoping, other).is_none() && !id.name.is_empty()
                    }
                    _ => false,
                };
                if nothing {
                    self.allow(side);
                }
            }
        }
        walk::walk_binary_expression(self, binary);
    }
    fn visit_static_member_expression(&mut self, member: &StaticMemberExpression<'a>) {
        if self
            .checked
            .regexp_metadata_reads
            .get(&typeudon_frontend_check::site::Site::of_oxc(member))
            == Some(&typeudon_frontend_check::check::RegexpMetadataMember::Groups)
        {
            self.check(member.span);
        }
        self.allow(&member.object);
        walk::walk_static_member_expression(self, member);
    }
    fn visit_identifier_reference(&mut self, id: &IdentifierReference<'a>) {
        if id
            .reference_id
            .get()
            .and_then(|reference| self.scoping.get_reference(reference).symbol_id())
            .is_some_and(|symbol| self.bindings.contains(&symbol))
        {
            self.check(id.span);
        }
    }
}

struct Annotations<'a, 's> {
    scoping: &'s oxc_semantic::Scoping,
    checked: &'a typeudon_frontend_check::check::CheckedSource,
    iterated: std::collections::HashSet<u32>,
    labelled: usize,
    /// Match results whose annotation is written: the library's array types declare no `groups`.
    annotated_matches: std::collections::HashSet<oxc_syntax::symbol::SymbolId>,
    /// The calls whose pattern is lowered as a constant's literal.
    constants: typeudon_hir::HashMap<
        typeudon_frontend_check::site::Site<typeudon_frontend_check::site::CallExpr>,
        typeudon_frontend_check::check::ConstantPattern,
    >,
    error: Option<anyhow::Error>,
}
impl<'a> Visit<'a> for Annotations<'_, '_> {
    fn visit_labeled_statement(&mut self, statement: &LabeledStatement<'a>) {
        self.labelled += 1;
        walk::walk_labeled_statement(self, statement);
        self.labelled -= 1;
    }
    fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
        if self.error.is_none() {
            let site = typeudon_frontend_check::site::Site::of_oxc_call(call);
            if self.checked.regexp_string_match_alls.contains(&site) {
                let global = self.constants.get(&site).map_or_else(
                    || !call.arguments.is_empty(),
                    |constant| {
                        crate::regexp_lower::compile_constant(constant, true, true, true)
                            .is_some_and(|(compiled, _)| compiled.global)
                    },
                );
                if self.labelled > 0 || !self.iterated.contains(&call.span.start) || !global {
                    self.error = Some(crate::check::unsupported(
                        "matchAll must be called on a global regular expression and its iterator read once directly by a loop, a spread or Array.from".to_owned(),
                        call.span,
                    ));
                }
            }
            if self.error.is_none()
                && self.constants.contains_key(&site)
                && (self.checked.regexp_string_replaces.contains(&site)
                    || self.checked.regexp_string_replace_alls.contains(&site))
                && call
                    .arguments
                    .get(1)
                    .and_then(Argument::as_expression)
                    .is_some_and(|callback| {
                        crate::regexp_lower::later_parameter_is_any(
                            callback,
                            &self.checked.regexp_callback_parameters,
                        )
                    })
            {
                self.error = Some(crate::check::unsupported(
                    "the library types a replacement callback's parameters after the first as `any` unless the pattern is a literal or held by an unannotated `const`: annotate them (`string`, `string | undefined` for a group that may take no part, `number` for the offset)".to_owned(),
                    call.span,
                ));
            }
            if self.error.is_none() && self.checked.regexp_value_replace_callbacks.contains(&site) {
                let supported = call
                    .arguments
                    .get(1)
                    .and_then(Argument::as_expression)
                    .is_some_and(|argument| {
                        value_callback_supported(call, argument, &self.checked.primitive_aliases)
                    });
                if !supported {
                    self.error = Some(crate::check::unsupported(
                        "a replacement function over a RegExp value takes the match alone: a value that has only `test`, `exec`, `lastIndex`, `source`, `flags` and the flag accessors does not tell the callback the groups, offset or whole text".to_owned(),
                        call.span,
                    ));
                }
            }
        }
        walk::walk_call_expression(self, call);
    }
    fn visit_variable_declarator(&mut self, declarator: &VariableDeclarator<'a>) {
        if let BindingPattern::BindingIdentifier(id) = &declarator.id
            && let Some(symbol) = id.symbol_id.get()
            && declarator.type_annotation.is_some()
            && self.checked.regexp_match_holders.contains_key(
                &typeudon_frontend_check::site::InstancePosition::from_oxc(id.span.start),
            )
        {
            self.annotated_matches.insert(symbol);
        }
        walk::walk_variable_declarator(self, declarator);
    }
    fn visit_static_member_expression(&mut self, member: &StaticMemberExpression<'a>) {
        if self.error.is_none()
            && let Some(holder) = self
                .checked
                .regexp_match_reads
                .get(&typeudon_frontend_check::site::Site::of_oxc(member))
            && self.checked.regexp_match_holders[holder]
                .records()
                .is_none()
        {
            self.error = Some(crate::check::unsupported(
                format!(
                    "Property '{}' does not exist on type 'string[]'",
                    member.property.name
                ),
                member.property.span,
            ));
        }
        if self.error.is_none()
            && typeudon_frontend_check::check::regexp_patterns::is_groups_member(
                member.property.name.as_str(),
            )
            && let Some(symbol) =
                identifier_symbol(self.scoping, member.object.get_inner_expression())
            && self.annotated_matches.contains(&symbol)
        {
            self.error = Some(crate::check::unsupported(
                "Property 'groups' does not exist on type 'string[]'".to_owned(),
                member.property.span,
            ));
        }
        walk::walk_static_member_expression(self, member);
    }
}

#[derive(Clone, Debug)]
enum TypeShape {
    Named(String),
    Tuple(Vec<TypeShape>),
    Projected,
    Other,
}

type TypeDefs = std::collections::HashMap<String, TypeShape>;

fn type_shape(ty: &TSType<'_>) -> TypeShape {
    let mut ty = ty;
    while let TSType::TSParenthesizedType(inner) = ty {
        ty = &inner.type_annotation;
    }
    match ty {
        TSType::TSTypeReference(reference) => match &reference.type_name {
            TSTypeName::IdentifierReference(name) => TypeShape::Named(name.name.to_string()),
            _ => TypeShape::Other,
        },
        TSType::TSTupleType(tuple) => TypeShape::Tuple(
            tuple
                .element_types
                .iter()
                .filter_map(|element| element.as_ts_type().map(type_shape))
                .collect(),
        ),
        _ => TypeShape::Other,
    }
}

fn resolve_shape(shape: &TypeShape, defs: &TypeDefs, depth: u32) -> TypeShape {
    if depth > 32 {
        return TypeShape::Other;
    }
    match shape {
        TypeShape::Named(name) => defs
            .get(name)
            .map(|shape| resolve_shape(shape, defs, depth + 1))
            .unwrap_or(TypeShape::Other),
        other => other.clone(),
    }
}

fn is_projected_shape(shape: &TypeShape, defs: &TypeDefs) -> bool {
    matches!(resolve_shape(shape, defs, 0), TypeShape::Projected)
}

fn required_member_names(members: &[TSSignature<'_>]) -> Option<Vec<String>> {
    let mut names = Vec::new();
    for member in members {
        let TSSignature::TSPropertySignature(property) = member else {
            return None;
        };
        if property.computed || property.optional {
            return None;
        }
        names.push(property_name(&property.key)?.into_owned());
    }
    let has = |cache: usize| {
        names.iter().any(|name| {
            typeudon_frontend_check::check::regexp_patterns::metadata_member_index(name)
                == Some(cache)
        })
    };
    if has(0) && has(1) && names.iter().any(|name| name.parse::<u32>() == Ok(0)) {
        Some(names)
    } else {
        None
    }
}

fn is_string_type(ty: &TSType<'_>) -> bool {
    let mut ty = ty;
    while let TSType::TSParenthesizedType(inner) = ty {
        ty = &inner.type_annotation;
    }
    matches!(ty, TSType::TSStringKeyword(_))
}

/// Whether a type reference or an `extends` clause names the library's array type
/// with strings as its elements.
fn names_string_array(
    name: &TSTypeName<'_>,
    arguments: Option<&TSTypeParameterInstantiation<'_>>,
    checked: &typeudon_frontend_check::check::CheckedSource,
) -> bool {
    matches!(
        name,
        TSTypeName::IdentifierReference(name)
            if checked.library_array_type_references.contains(
                &typeudon_frontend_check::site::Site::<typeudon_frontend_check::site::Ident>::of_oxc_ident(name)
            )
    ) && arguments.is_some_and(|arguments| {
        matches!(arguments.params.as_slice(), [TSType::TSStringKeyword(_)])
    })
}

fn contains_string_array(
    ty: &TSType<'_>,
    checked: &typeudon_frontend_check::check::CheckedSource,
) -> bool {
    let mut ty = ty;
    while let TSType::TSParenthesizedType(inner) = ty {
        ty = &inner.type_annotation;
    }
    match ty {
        TSType::TSArrayType(array) => is_string_type(&array.element_type),
        TSType::TSTypeReference(reference) => names_string_array(
            &reference.type_name,
            reference.type_arguments.as_deref(),
            checked,
        ),
        TSType::TSIntersectionType(intersection) => intersection
            .types
            .iter()
            .any(|ty| contains_string_array(ty, checked)),
        _ => false,
    }
}

fn contains_match_shape(ty: &TSType<'_>) -> bool {
    let mut ty = ty;
    while let TSType::TSParenthesizedType(inner) = ty {
        ty = &inner.type_annotation;
    }
    match ty {
        TSType::TSTypeLiteral(literal) => required_member_names(&literal.members).is_some(),
        TSType::TSIntersectionType(intersection) => {
            intersection.types.iter().any(contains_match_shape)
        }
        _ => false,
    }
}

fn projected_match_array_refusal(
    program: &Program<'_>,
    scoping: &oxc_semantic::Scoping,
    checked: &typeudon_frontend_check::check::CheckedSource,
) -> Option<anyhow::Error> {
    let mut defs = TypeDefs::new();
    struct Collect<'a> {
        defs: &'a mut TypeDefs,
        checked: &'a typeudon_frontend_check::check::CheckedSource,
    }
    impl<'a> Visit<'a> for Collect<'_> {
        fn visit_ts_type_alias_declaration(&mut self, declaration: &TSTypeAliasDeclaration<'a>) {
            let projected = contains_string_array(&declaration.type_annotation, self.checked)
                && contains_match_shape(&declaration.type_annotation);
            let shape = if projected {
                TypeShape::Projected
            } else {
                type_shape(&declaration.type_annotation)
            };
            self.defs.insert(declaration.id.name.to_string(), shape);
            walk::walk_ts_type_alias_declaration(self, declaration);
        }
        fn visit_ts_interface_declaration(&mut self, declaration: &TSInterfaceDeclaration<'a>) {
            let projected = declaration.extends.iter().any(|heritage| {
                names_string_array(
                    &heritage.type_name,
                    heritage.type_arguments.as_deref(),
                    self.checked,
                )
            }) && required_member_names(&declaration.body.body).is_some();
            if projected {
                self.defs
                    .insert(declaration.id.name.to_string(), TypeShape::Projected);
            }
            walk::walk_ts_interface_declaration(self, declaration);
        }
    }
    Collect {
        defs: &mut defs,
        checked,
    }
    .visit_program(program);
    let mut bindings: std::collections::HashMap<oxc_syntax::symbol::SymbolId, TypeShape> =
        std::collections::HashMap::new();
    struct BindingTypes<'a> {
        bindings: &'a mut std::collections::HashMap<oxc_syntax::symbol::SymbolId, TypeShape>,
    }
    impl<'a> Visit<'a> for BindingTypes<'_> {
        fn visit_variable_declarator(&mut self, declarator: &VariableDeclarator<'a>) {
            if let BindingPattern::BindingIdentifier(id) = &declarator.id
                && let Some(symbol) = id.symbol_id.get()
                && let Some(annotation) = declarator.type_annotation.as_deref()
            {
                self.bindings
                    .insert(symbol, type_shape(&annotation.type_annotation));
            }
            walk::walk_variable_declarator(self, declarator);
        }
        fn visit_formal_parameter(&mut self, parameter: &FormalParameter<'a>) {
            if let BindingPattern::BindingIdentifier(id) = &parameter.pattern
                && let Some(symbol) = id.symbol_id.get()
                && let Some(annotation) = parameter.type_annotation.as_deref()
            {
                self.bindings
                    .insert(symbol, type_shape(&annotation.type_annotation));
            }
            walk::walk_formal_parameter(self, parameter);
        }
    }
    BindingTypes {
        bindings: &mut bindings,
    }
    .visit_program(program);

    fn expression_shape(
        expression: &Expression<'_>,
        scoping: &oxc_semantic::Scoping,
        bindings: &std::collections::HashMap<oxc_syntax::symbol::SymbolId, TypeShape>,
        defs: &TypeDefs,
    ) -> Option<TypeShape> {
        match expression {
            Expression::Identifier(id) => {
                let symbol = id
                    .reference_id
                    .get()
                    .and_then(|reference| scoping.get_reference(reference).symbol_id())?;
                bindings.get(&symbol).cloned()
            }
            Expression::ComputedMemberExpression(member) => {
                let base = expression_shape(&member.object, scoping, bindings, defs)?;
                let index = match &member.expression {
                    Expression::NumericLiteral(literal)
                        if literal.value.fract() == 0.0
                            && literal.value >= 0.0
                            && literal.value < usize::MAX as f64 =>
                    {
                        literal.value as usize
                    }
                    _ => return None,
                };
                match resolve_shape(&base, defs, 0) {
                    TypeShape::Tuple(elements) => elements.get(index).cloned(),
                    _ => None,
                }
            }
            Expression::ParenthesizedExpression(inner) => {
                expression_shape(&inner.expression, scoping, bindings, defs)
            }
            Expression::TSNonNullExpression(inner) => {
                expression_shape(&inner.expression, scoping, bindings, defs)
            }
            Expression::TSAsExpression(inner) => {
                expression_shape(&inner.expression, scoping, bindings, defs)
            }
            Expression::TSSatisfiesExpression(inner) => {
                expression_shape(&inner.expression, scoping, bindings, defs)
            }
            Expression::TSTypeAssertion(inner) => {
                expression_shape(&inner.expression, scoping, bindings, defs)
            }
            _ => None,
        }
    }

    struct ProjectedReads<'a, 's> {
        scoping: &'s oxc_semantic::Scoping,
        bindings: &'a std::collections::HashMap<oxc_syntax::symbol::SymbolId, TypeShape>,
        defs: &'a TypeDefs,
        error: Option<anyhow::Error>,
    }
    impl<'a> Visit<'a> for ProjectedReads<'_, '_> {
        fn visit_static_member_expression(&mut self, member: &StaticMemberExpression<'a>) {
            if self.error.is_none()
                && typeudon_frontend_check::check::regexp_patterns::metadata_member_index(
                    member.property.name.as_str(),
                )
                .is_some()
                && expression_shape(&member.object, self.scoping, self.bindings, self.defs)
                    .is_some_and(|shape| is_projected_shape(&shape, self.defs))
            {
                self.error = Some(crate::check::unsupported(
                    format!(
                        "Property '{}' does not exist on type 'string[]'",
                        member.property.name
                    ),
                    member.property.span,
                ));
            }
            walk::walk_static_member_expression(self, member);
        }
    }
    let mut reads = ProjectedReads {
        scoping,
        bindings: &bindings,
        defs: &defs,
        error: None,
    };
    reads.visit_program(program);
    reads.error
}

fn value_callback_supported(
    call: &CallExpression<'_>,
    argument: &Expression<'_>,
    primitive_aliases: &typeudon_frontend_check::check::primitive_aliases::References,
) -> bool {
    if crate::regexp_lower::value_replace_callback_param_with_aliases(call, primitive_aliases)
        .is_none()
    {
        return false;
    }
    struct ArgumentsUse(bool);
    impl<'a> Visit<'a> for ArgumentsUse {
        fn visit_identifier_reference(&mut self, id: &IdentifierReference<'a>) {
            if id.name == "arguments" {
                self.0 = true;
            }
            walk::walk_identifier_reference(self, id);
        }
    }
    let callback = argument.without_parentheses();
    let body = match callback {
        Expression::ArrowFunctionExpression(arrow) => match &arrow.body {
            ArrowFunctionBody::FunctionBody(block) => Some(block.as_ref()),
            body => {
                let Some(expression) = body.as_expression() else {
                    return false;
                };
                let mut use_ = ArgumentsUse(false);
                use_.visit_expression(expression);
                return !use_.0;
            }
        },
        Expression::FunctionExpression(function) => function.body.as_deref(),
        _ => return false,
    };
    let Some(body) = body else {
        return false;
    };
    let mut use_ = ArgumentsUse(false);
    use_.visit_function_body(body);
    !use_.0
}

fn identifier_symbol(
    scoping: &oxc_semantic::Scoping,
    mut expression: &Expression<'_>,
) -> Option<oxc_syntax::symbol::SymbolId> {
    loop {
        match expression {
            Expression::Identifier(id) => {
                return id
                    .reference_id
                    .get()
                    .and_then(|reference| scoping.get_reference(reference).symbol_id());
            }
            Expression::ParenthesizedExpression(inner) => expression = &inner.expression,
            Expression::TSNonNullExpression(inner) => expression = &inner.expression,
            Expression::TSAsExpression(inner) => expression = &inner.expression,
            Expression::TSTypeAssertion(inner) => expression = &inner.expression,
            Expression::TSSatisfiesExpression(inner) => expression = &inner.expression,
            _ => return None,
        }
    }
}

fn needs_folding(pattern: &str, flags: &str) -> bool {
    if !flags.contains('i') {
        return false;
    }
    crate::regexp_program::clear_folding_refusal();
    crate::regexp_test::compile_parts(pattern, flags, true, true, true).is_none()
        && crate::regexp_program::refused_for_folding()
}

/// The first property name of `pattern` outside `ADMITTED`. A backslash escapes the character
/// after it, so `\\p{L}` (an escaped backslash then text) is not a property.
fn unadmitted(pattern: &str) -> Option<String> {
    let mut chars = pattern.char_indices();
    while let Some((at, c)) = chars.next() {
        if c != '\\' {
            continue;
        }
        let (_, escaped) = chars.next()?;
        if matches!(escaped, 'p' | 'P')
            && let Some(rest) = pattern[at + 2..].strip_prefix('{')
            && let Some(close) = rest.find('}')
        {
            let name = &rest[..close];
            if !ADMITTED.contains(&name) {
                return Some(name.to_owned());
            }
        }
    }
    None
}
