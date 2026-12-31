//! Programs whose regular-expression uses are direct `.test` calls on literal patterns, which
//! the typed lowering compiles to checked matcher helper calls instead of pre-check text edits.
use oxc_allocator::CloneIn;
use oxc_ast::ast::*;
use oxc_ast_visit::{Visit, VisitMut, walk, walk_mut};
use oxc_span::GetSpan;
use oxc_syntax::symbol::SymbolId;
use typeudon_frontend_check::check::ReplaceParameterType;
use typeudon_frontend_check::check::primitive_aliases;
use typeudon_frontend_check::check::regexp_patterns;
use typeudon_frontend_check::site::{Ident as IdentSite, Site};
use typeudon_semantics::property_name::property_name;

/// The types the checker gave unannotated replacement callback parameters, by binding.
pub type CallbackTypes = typeudon_hir::HashMap<Site<IdentSite>, ReplaceParameterType>;

/// The exact generated helper class and its service method names.
pub fn value_class_name(prefix: &str) -> String {
    format!("{prefix}_RegExp")
}

pub const VALUE_TEST_METHOD: &str = "test";
pub const VALUE_EXEC_METHOD: &str = "exec";
pub const VALUE_LAST_INDEX_WRITE_METHOD: &str = "setLastIndexValue";
pub const VALUE_EXEC_INDEX_METHOD: &str = "execIndex";

/// The `RegExp.prototype.flags` canonical order of the flags a literal or constructor wrote.
pub fn canonical_flags(seen: &str) -> String {
    "dgimsuvy"
        .chars()
        .filter(|flag| seen.contains(*flag))
        .collect()
}

/// The checked constructor body and its matching compiled program. Keep the body with the
/// parser's lexical receipt so rendering cannot use offsets belonging to a different pattern.
pub struct ConstructedPattern<'a> {
    compiled: crate::regexp_program::Compiled,
    body: &'a str,
    flags: String,
}

impl ConstructedPattern<'_> {
    pub fn into_program(self) -> crate::regexp_program::Compiled {
        self.compiled
    }

    /// EscapeRegExpPattern for the accepted constructor grammar: preserve the original
    /// spelling except for delimiters that the parser read as ordinary terms. Escapes and
    /// class contents were parsed independently and are not delimiter positions.
    pub fn into_value_parts(self) -> (crate::regexp_program::Compiled, String, String) {
        let source = if self.body.is_empty() {
            "(?:)".to_owned()
        } else if self.compiled.source_slashes.is_empty() {
            self.body.to_owned()
        } else {
            let mut source =
                String::with_capacity(self.body.len() + self.compiled.source_slashes.len());
            let mut slashes = self.compiled.source_slashes.iter().copied().peekable();
            let mut offset = 0;
            for c in self.body.chars() {
                if slashes.peek() == Some(&offset) {
                    source.push('\\');
                    slashes.next();
                }
                source.push(c);
                offset += c.len_utf16();
            }
            source
        };
        (self.compiled, source, self.flags)
    }
}

/// Compile literal constructor strings directly. Actual line terminators remain unsupported.
pub fn compile_constructor<'a>(pattern: &'a str, flags: &str) -> Option<ConstructedPattern<'a>> {
    let (compiled, seen) = compile_constructor_parts(pattern, flags, true, true, true)?;
    let ordered = canonical_flags(&seen);
    Some(ConstructedPattern {
        compiled,
        body: pattern,
        flags: ordered,
    })
}

fn compile_constructor_parts(
    pattern: &str,
    flags: &str,
    global_ok: bool,
    ordered: bool,
    sticky_ok: bool,
) -> Option<(crate::regexp_program::Compiled, String)> {
    if pattern
        .chars()
        .any(|c| matches!(c, '\n' | '\r' | '\u{2028}' | '\u{2029}'))
    {
        return None;
    }
    crate::regexp_test::compile_parts(pattern, flags, global_ok, ordered, sticky_ok)
}

/// Compile the actual checked origin, without manufacturing literal syntax from cooked text.
pub fn compile_constant(
    pattern: &typeudon_frontend_check::check::ConstantPattern,
    global_ok: bool,
    ordered: bool,
    sticky_ok: bool,
) -> Option<(crate::regexp_program::Compiled, String)> {
    use typeudon_frontend_check::check::CheckedPatternSource;
    match &pattern.source {
        CheckedPatternSource::Literal(raw) => {
            crate::regexp_test::compile_raw(raw, global_ok, ordered, sticky_ok)
        }
        CheckedPatternSource::Constructed { body, flags } => {
            compile_constructor_parts(body, flags, global_ok, ordered, sticky_ok)
        }
    }
}

/// Split uses a fresh matcher and does not observe the sticky cursor.
pub fn compile_split_constant(
    pattern: &typeudon_frontend_check::check::ConstantPattern,
) -> Option<(crate::regexp_program::Compiled, String)> {
    if let Some(raw) = pattern.source.literal_text() {
        return compile_split_pattern(raw);
    }
    let (mut compiled, flags) = compile_constant(pattern, true, true, true)?;
    compiled.sticky = false;
    Some((compiled, crate::regexp_test::flags_without_sticky(&flags)))
}

/// Compiles the literal pattern of `split`, which matches with a copy of the expression that has
/// `y`, so the flag changes nothing and is read without it.
pub fn compile_split_pattern(raw: &str) -> Option<(crate::regexp_program::Compiled, String)> {
    let unsticky = crate::regexp_test::without_sticky(raw);
    crate::regexp_test::compile_raw(&unsticky, true, true, true)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReplaceCallbackParam {
    Match,
    Group { optional: bool },
    Offset,
    Whole,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PrimitiveAlias {
    Number,
    String,
}

/// The primitive type aliases of the program, by the primitive-alias reference span.
struct CallbackAliases<'a> {
    kinds: &'a primitive_aliases::References,
}

impl CallbackAliases<'_> {
    fn resolve(&self, reference: &TSTypeReference<'_>) -> Option<PrimitiveAlias> {
        match *self
            .kinds
            .get(&(reference.span.start, reference.span.end))?
        {
            primitive_aliases::Primitive::Number => Some(PrimitiveAlias::Number),
            primitive_aliases::Primitive::String => Some(PrimitiveAlias::String),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CallbackAnnotation {
    Missing,
    Number,
    String,
    StringOrUndefined,
    Other,
}

fn callback_annotation(
    ty: Option<&TSType<'_>>,
    aliases: Option<&CallbackAliases<'_>>,
) -> CallbackAnnotation {
    fn unwrap<'a>(mut ty: &'a TSType<'a>) -> &'a TSType<'a> {
        while let TSType::TSParenthesizedType(inner) = ty {
            ty = &inner.type_annotation;
        }
        ty
    }
    let Some(ty) = ty else {
        return CallbackAnnotation::Missing;
    };
    match unwrap(ty) {
        TSType::TSNumberKeyword(_) => CallbackAnnotation::Number,
        TSType::TSStringKeyword(_) => CallbackAnnotation::String,
        TSType::TSUnionType(union) => {
            let (mut string, mut undefined) = (false, false);
            for member in &union.types {
                match unwrap(member) {
                    TSType::TSStringKeyword(_) => string = true,
                    TSType::TSUndefinedKeyword(_) => undefined = true,
                    _ => return CallbackAnnotation::Other,
                }
            }
            if string && undefined && union.types.len() == 2 {
                CallbackAnnotation::StringOrUndefined
            } else {
                CallbackAnnotation::Other
            }
        }
        TSType::TSTypeReference(reference) => {
            match aliases.and_then(|aliases| aliases.resolve(reference)) {
                Some(PrimitiveAlias::Number) => CallbackAnnotation::Number,
                Some(PrimitiveAlias::String) => CallbackAnnotation::String,
                None => CallbackAnnotation::Other,
            }
        }
        _ => CallbackAnnotation::Other,
    }
}

fn callback_annotation_matches(annotation: CallbackAnnotation, kind: ReplaceCallbackParam) -> bool {
    match annotation {
        // The library types the first argument alone: the later ones are `any`.
        CallbackAnnotation::Missing => matches!(kind, ReplaceCallbackParam::Match),
        CallbackAnnotation::Number => matches!(kind, ReplaceCallbackParam::Offset),
        CallbackAnnotation::String => matches!(
            kind,
            ReplaceCallbackParam::Match
                | ReplaceCallbackParam::Group { optional: false }
                | ReplaceCallbackParam::Whole
        ),
        CallbackAnnotation::StringOrUndefined => {
            matches!(kind, ReplaceCallbackParam::Group { optional: true })
        }
        CallbackAnnotation::Other => false,
    }
}

#[derive(Clone, Debug)]
struct CallbackParamDecl {
    name: String,
    site: Site<IdentSite>,
    annotation: CallbackAnnotation,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ReplaceCallbackKind {
    Arrow,
    FunctionExpression,
    FunctionDeclaration,
}

#[derive(Clone, Debug)]
struct ReplaceCallbackDecl {
    kind: ReplaceCallbackKind,
    params: Vec<CallbackParamDecl>,
}

#[derive(Clone, Debug, Default)]
struct ReplaceCallbacks {
    targets: std::collections::HashMap<SymbolId, ReplaceCallbackDecl>,
    remove_statements: std::collections::HashSet<u32>,
    /// The bindings a use declares under a name the callback reads from outside: the copy
    /// written there would read them, so they take a fresh name.
    shadows: std::collections::HashSet<SymbolId>,
}

impl ReplaceCallbackDecl {
    fn parameters(
        &self,
        compiled: &crate::regexp_program::Compiled,
        typed: &CallbackTypes,
    ) -> Option<Vec<(String, ReplaceCallbackParam)>> {
        let mut params = Vec::with_capacity(self.params.len());
        for (index, param) in self.params.iter().enumerate() {
            let kind = if index == 0 {
                ReplaceCallbackParam::Match
            } else if index <= compiled.groups {
                ReplaceCallbackParam::Group {
                    optional: compiled
                        .optional_groups
                        .get(index - 1)
                        .copied()
                        .unwrap_or(false),
                }
            } else if index == compiled.groups + 1 {
                ReplaceCallbackParam::Offset
            } else if index == compiled.groups + 2 {
                ReplaceCallbackParam::Whole
            } else {
                return None;
            };
            // An unannotated parameter has the type the checker gave it, which the pattern of the
            // matcher has to agree with.
            let annotation = match (param.annotation, typed.get(&param.site)) {
                (CallbackAnnotation::Missing, Some(ReplaceParameterType::String)) => {
                    CallbackAnnotation::String
                }
                (CallbackAnnotation::Missing, Some(ReplaceParameterType::StringOrUndefined)) => {
                    CallbackAnnotation::StringOrUndefined
                }
                (CallbackAnnotation::Missing, Some(ReplaceParameterType::Number)) => {
                    CallbackAnnotation::Number
                }
                (annotation, _) => annotation,
            };
            if !callback_annotation_matches(annotation, kind) {
                return None;
            }
            params.push((param.name.clone(), kind));
        }
        Some(params)
    }
}

fn callback_parameters(
    params: &FormalParameters<'_>,
    aliases: Option<&CallbackAliases<'_>>,
) -> Option<Vec<CallbackParamDecl>> {
    if params.rest.is_some() {
        return None;
    }
    let mut result = Vec::with_capacity(params.items.len());
    for parameter in &params.items {
        if parameter.optional || parameter.initializer.is_some() || !parameter.decorators.is_empty()
        {
            return None;
        }
        let BindingPattern::BindingIdentifier(name) = &parameter.pattern else {
            return None;
        };
        result.push(CallbackParamDecl {
            name: name.name.to_string(),
            site: Site::of_oxc_binding(name),
            annotation: callback_annotation(
                parameter
                    .type_annotation
                    .as_ref()
                    .map(|annotation| &annotation.type_annotation),
                aliases,
            ),
        });
    }
    Some(result)
}

/// Whether a callback written in a `replace` call has a parameter after the first that nothing
/// types.
pub(crate) fn later_parameter_is_any(callback: &Expression<'_>, typed: &CallbackTypes) -> bool {
    let params = match callback.without_parentheses() {
        Expression::ArrowFunctionExpression(arrow) => &arrow.params,
        Expression::FunctionExpression(function) => &function.params,
        _ => return false,
    };
    params.items.iter().skip(1).any(|parameter| {
        parameter.type_annotation.is_none()
            && !matches!(&parameter.pattern, BindingPattern::BindingIdentifier(name)
                    if typed.contains_key(&Site::of_oxc_binding(name)))
    })
}

fn callback_return_is_string(
    annotation: Option<&TSTypeAnnotation<'_>>,
    aliases: Option<&CallbackAliases<'_>>,
) -> bool {
    let Some(annotation) = annotation else {
        return true;
    };
    let mut ty = &annotation.type_annotation;
    while let TSType::TSParenthesizedType(inner) = ty {
        ty = &inner.type_annotation;
    }
    match ty {
        TSType::TSStringKeyword(_) => true,
        TSType::TSTypeReference(reference) => {
            aliases.and_then(|aliases| aliases.resolve(reference)) == Some(PrimitiveAlias::String)
        }
        _ => false,
    }
}

struct CallbackBodyCheck {
    bad: bool,
    /// Why only then: an arrow written in the call is inlined where its `this` is the enclosing
    /// one, while a function expression has its own and a named arrow is moved.
    lexical_this: bool,
}

impl<'a> Visit<'a> for CallbackBodyCheck {
    fn visit_this_expression(&mut self, _: &ThisExpression) {
        self.bad |= !self.lexical_this;
    }
    fn visit_new_target(&mut self, _: &NewTarget) {
        self.bad = true;
    }
    fn visit_super(&mut self, _: &Super) {
        self.bad = true;
    }
}

fn callback_decl_from_arrow(
    arrow: &ArrowFunctionExpression<'_>,
    aliases: Option<&CallbackAliases<'_>>,
    written_in_call: bool,
) -> Option<ReplaceCallbackDecl> {
    if arrow.r#async || arrow.type_parameters.is_some() {
        return None;
    }
    if !callback_return_is_string(arrow.return_type.as_deref(), aliases) {
        return None;
    }
    let params = callback_parameters(&arrow.params, aliases)?;
    let mut check = CallbackBodyCheck {
        bad: false,
        lexical_this: written_in_call,
    };
    match &arrow.body {
        ArrowFunctionBody::FunctionBody(block) => check.visit_function_body(block),
        body => check.visit_expression(body.as_expression()?),
    }
    if check.bad {
        return None;
    }
    Some(ReplaceCallbackDecl {
        kind: ReplaceCallbackKind::Arrow,
        params,
    })
}

fn callback_decl_from_function(
    function: &Function<'_>,
    kind: ReplaceCallbackKind,
    aliases: Option<&CallbackAliases<'_>>,
) -> Option<ReplaceCallbackDecl> {
    if function.r#async
        || function.generator
        || function.type_parameters.is_some()
        || function.this_param.is_some()
        || function.params.rest.is_some()
        || (kind == ReplaceCallbackKind::FunctionExpression && function.id.is_some())
        || (kind == ReplaceCallbackKind::FunctionDeclaration && function.id.is_none())
    {
        return None;
    }
    if !callback_return_is_string(function.return_type.as_deref(), aliases) {
        return None;
    }
    let params = callback_parameters(&function.params, aliases)?;
    let body = function.body.as_ref()?;
    let mut check = CallbackBodyCheck {
        bad: false,
        lexical_this: false,
    };
    check.visit_function_body(body);
    if check.bad {
        return None;
    }
    Some(ReplaceCallbackDecl { kind, params })
}

/// The parameters of a direct replacement function expression, with primitive aliases resolved
/// from the checked program's primitive-alias references.
pub fn direct_replace_callback_params_with_aliases(
    call: &CallExpression<'_>,
    compiled: &crate::regexp_program::Compiled,
    kinds: &primitive_aliases::References,
    typed: &CallbackTypes,
) -> Option<Vec<(String, ReplaceCallbackParam)>> {
    let aliases = Some(&CallbackAliases { kinds });
    let argument = call
        .arguments
        .get(1)?
        .as_expression()?
        .without_parentheses();
    let decl = match argument {
        Expression::ArrowFunctionExpression(arrow) => {
            callback_decl_from_arrow(arrow, aliases, true)?
        }
        Expression::FunctionExpression(function) => {
            callback_decl_from_function(function, ReplaceCallbackKind::FunctionExpression, aliases)?
        }
        _ => return None,
    };
    decl.parameters(compiled, typed)
}

/// The one parameter of a direct replacement callback over a RegExp value, with primitive
/// aliases resolved from the checked program's primitive-alias references.
pub fn value_replace_callback_param_with_aliases(
    call: &CallExpression<'_>,
    kinds: &primitive_aliases::References,
) -> Option<Option<String>> {
    let aliases = Some(&CallbackAliases { kinds });
    let argument = call
        .arguments
        .get(1)?
        .as_expression()?
        .without_parentheses();
    let decl = match argument {
        Expression::ArrowFunctionExpression(arrow) => {
            callback_decl_from_arrow(arrow, aliases, true)?
        }
        Expression::FunctionExpression(function) => {
            callback_decl_from_function(function, ReplaceCallbackKind::FunctionExpression, aliases)?
        }
        _ => return None,
    };
    if decl.params.len() > 1 {
        return None;
    }
    if let Some(param) = decl.params.first() {
        if !callback_annotation_matches(param.annotation, ReplaceCallbackParam::Match) {
            return None;
        }
        return Some(Some(param.name.clone()));
    }
    Some(None)
}

struct FreeNames<'s> {
    scoping: &'s oxc_semantic::Scoping,
    inside: oxc_span::Span,
    names: std::collections::HashMap<String, Option<SymbolId>>,
}

impl<'a> Visit<'a> for FreeNames<'_> {
    fn visit_identifier_reference(&mut self, name: &IdentifierReference<'a>) {
        let symbol = name
            .reference_id
            .get()
            .and_then(|reference| self.scoping.get_reference(reference).symbol_id());
        let declared_inside = symbol.is_some_and(|symbol| {
            let span = self.scoping.symbol_span(symbol);
            self.inside.start <= span.start && span.end <= self.inside.end
        });
        if !declared_inside {
            self.names.insert(name.name.to_string(), symbol);
        }
    }
}

/// The replacer of `text.replace(/pattern/, name)` or `replaceAll`.
fn named_replacer<'c, 'a>(call: &'c CallExpression<'a>) -> Option<&'c IdentifierReference<'a>> {
    if !call.optional
        && call.type_arguments.is_none()
        && let Expression::StaticMemberExpression(member) = &call.callee
        && !member.optional
        && (regexp_patterns::is_replace_member(member.property.name.as_str())
            || regexp_patterns::is_replace_all_member(member.property.name.as_str()))
        && let [_, Argument::Identifier(name)] = call.arguments.as_slice()
    {
        Some(name)
    } else {
        None
    }
}

/// A read of a callback passed by name to `replace`.
struct ConstUse {
    reference_scope: oxc_semantic::ScopeId,
    span_start: u32,
    depth: usize,
}

/// Adds to `shadows` the bindings that give a free name of a callback another meaning at one
/// of `uses`.
fn shadowing(
    scoping: &oxc_semantic::Scoping,
    free: &[(String, Option<SymbolId>)],
    uses: &[ConstUse],
    shadows: &mut std::collections::HashSet<SymbolId>,
) {
    for use_ in uses {
        for (name, original) in free {
            let found = scoping.find_binding(use_.reference_scope, Ident::from(name.as_str()));
            if found != *original
                && let Some(shadow) = found
            {
                shadows.insert(shadow);
            }
        }
    }
}

/// The replacement functions named by a program that the checked lowering can inline: function
/// declarations at the module scope, and `const` functions whose every use is a replacement
/// callback, evaluated after the declaration in the same function and with the names they read
/// resolving to the same bindings at each use.
fn replacer_callbacks(
    program: &Program<'_>,
    scoping: &oxc_semantic::Scoping,
    checked: &crate::check::CheckedSource,
) -> ReplaceCallbacks {
    struct Uses<'s> {
        scoping: &'s oxc_semantic::Scoping,
        checked: &'s crate::check::CheckedSource,
        depth: usize,
        in_case: bool,
        targets: std::collections::HashMap<SymbolId, ReplaceCallbackDecl>,
        functions: std::collections::HashMap<SymbolId, CallbackCandidate>,
        consts: std::collections::HashMap<SymbolId, ConstCandidate>,
        uses: std::collections::HashMap<SymbolId, Vec<ConstUse>>,
        remove_statements: std::collections::HashSet<u32>,
        shadows: std::collections::HashSet<SymbolId>,
    }
    struct CallbackCandidate {
        decl: ReplaceCallbackDecl,
        free: Vec<(String, Option<SymbolId>)>,
        statement_start: u32,
        local: bool,
    }
    struct ConstCandidate {
        decl: ReplaceCallbackDecl,
        statement: oxc_span::Span,
        free: Vec<(String, Option<SymbolId>)>,
        depth: usize,
    }
    impl<'a> Visit<'a> for Uses<'_> {
        fn visit_function(&mut self, function: &Function<'a>, flags: oxc_semantic::ScopeFlags) {
            if function.r#type == FunctionType::FunctionDeclaration
                && let Some(id) = &function.id
                && let Some(symbol) = id.symbol_id.get()
                && function.body.is_some()
                && self.scoping.symbol_redeclarations(symbol).is_empty()
                && self
                    .scoping
                    .get_resolved_references(symbol)
                    .all(|reference| !reference.is_write())
                && let Some(decl) = callback_decl_from_function(
                    function,
                    ReplaceCallbackKind::FunctionDeclaration,
                    Some(&CallbackAliases {
                        kinds: &self.checked.primitive_aliases,
                    }),
                )
                && decl
                    .params
                    .iter()
                    .all(|param| param.annotation != CallbackAnnotation::Missing)
                && let Some(body) = &function.body
            {
                let mut free = FreeNames {
                    scoping: self.scoping,
                    inside: function.span,
                    names: std::collections::HashMap::new(),
                };
                free.visit_function_body(body);
                self.functions.insert(
                    symbol,
                    CallbackCandidate {
                        decl,
                        free: free.names.into_iter().collect(),
                        statement_start: function.span.start,
                        local: self.scoping.symbol_scope_id(symbol) != self.scoping.root_scope_id(),
                    },
                );
            }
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
            if !self.in_case
                && let Statement::VariableDeclaration(declaration) = statement
                && declaration.kind == VariableDeclarationKind::Const
                && !declaration.declare
                && let [declarator] = declaration.declarations.as_slice()
                && declarator.type_annotation.is_none()
                && let BindingPattern::BindingIdentifier(id) = &declarator.id
                && let Some(symbol) = id.symbol_id.get()
                && let Some(init) = &declarator.init
                && !self.scoping.symbol_is_mutated(symbol)
            {
                let callback_aliases = CallbackAliases {
                    kinds: &self.checked.primitive_aliases,
                };
                let decl = match init {
                    Expression::ArrowFunctionExpression(arrow) => {
                        callback_decl_from_arrow(arrow, Some(&callback_aliases), false)
                    }
                    Expression::FunctionExpression(function) => callback_decl_from_function(
                        function,
                        ReplaceCallbackKind::FunctionExpression,
                        Some(&callback_aliases),
                    ),
                    _ => None,
                };
                if let Some(decl) = decl
                    && decl
                        .params
                        .iter()
                        .all(|param| param.annotation != CallbackAnnotation::Missing)
                {
                    let inside = init.span();
                    let mut free = FreeNames {
                        scoping: self.scoping,
                        inside,
                        names: std::collections::HashMap::new(),
                    };
                    free.visit_expression(init);
                    self.consts.insert(
                        symbol,
                        ConstCandidate {
                            decl,
                            statement: statement.span(),
                            free: free.names.into_iter().collect(),
                            depth: self.depth,
                        },
                    );
                }
            }
            walk::walk_statement(self, statement);
        }
        fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
            if let Some(name) = named_replacer(call)
                && {
                    let site = Site::of_oxc_call(call);
                    self.checked.regexp_constant_patterns.contains_key(&site)
                        && (self.checked.regexp_string_replaces.contains(&site)
                            || self.checked.regexp_string_replace_alls.contains(&site))
                }
                && let Some(reference) = name.reference_id.get()
                && let Some(symbol) = self.scoping.get_reference(reference).symbol_id()
            {
                self.uses.entry(symbol).or_default().push(ConstUse {
                    reference_scope: self.scoping.get_reference(reference).scope_id(),
                    span_start: name.span.start,
                    depth: self.depth,
                });
            }
            walk::walk_call_expression(self, call);
        }
    }
    let mut uses = Uses {
        scoping,
        checked,
        depth: 0,
        in_case: false,
        targets: std::collections::HashMap::new(),
        functions: std::collections::HashMap::new(),
        consts: std::collections::HashMap::new(),
        uses: std::collections::HashMap::new(),
        remove_statements: std::collections::HashSet::new(),
        shadows: std::collections::HashSet::new(),
    };
    uses.visit_program(program);
    for (symbol, candidate) in uses.functions {
        let Some(found) = uses.uses.get(&symbol) else {
            continue;
        };
        if found.is_empty() {
            continue;
        }
        shadowing(scoping, &candidate.free, found, &mut uses.shadows);
        if candidate.local && found.len() == scoping.get_resolved_reference_ids(symbol).len() {
            uses.remove_statements.insert(candidate.statement_start);
        }
        uses.targets.insert(symbol, candidate.decl);
    }
    for (symbol, candidate) in uses.consts {
        let references = scoping.get_resolved_reference_ids(symbol);
        let Some(found) = uses.uses.get(&symbol) else {
            continue;
        };
        if found.is_empty()
            || found.len() != references.len()
            || found.iter().any(|use_| {
                use_.depth != candidate.depth || use_.span_start < candidate.statement.end
            })
        {
            continue;
        }
        shadowing(scoping, &candidate.free, found, &mut uses.shadows);
        uses.targets.insert(symbol, candidate.decl);
    }
    ReplaceCallbacks {
        targets: uses.targets,
        remove_statements: uses.remove_statements,
        shadows: uses.shadows,
    }
}

/// Replaces a replacement callback named by an authenticated string `replace`/`replaceAll`
/// call with a copy of its function expression, so the checked lowering sees a function written
/// at the call. The original declaration stays for its own validity and any other read.
pub fn inline_replacer_callbacks<'a>(
    allocator: &'a oxc_allocator::Allocator,
    program: &mut Program<'a>,
    checked: &crate::check::CheckedSource,
) {
    if checked.regexp_string_replaces.is_empty() && checked.regexp_string_replace_alls.is_empty() {
        return;
    }
    struct Candidate(bool);
    impl<'a> Visit<'a> for Candidate {
        fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
            if !call.optional
                && call.type_arguments.is_none()
                && let Expression::StaticMemberExpression(member) = &call.callee
                && !member.optional
                && (regexp_patterns::is_replace_member(member.property.name.as_str())
                    || regexp_patterns::is_replace_all_member(member.property.name.as_str()))
                && let [_, Argument::Identifier(_)] = call.arguments.as_slice()
            {
                self.0 = true;
            }
            walk::walk_call_expression(self, call);
        }
    }
    let mut candidate = Candidate(false);
    candidate.visit_program(program);
    if !candidate.0 {
        return;
    }
    let semantic = oxc_semantic::SemanticBuilder::new().build(&*program);
    if !semantic.diagnostics.is_empty() {
        return;
    }
    let scoping = semantic.semantic.into_scoping();
    let callbacks = replacer_callbacks(&*program, &scoping, checked);
    if callbacks.targets.is_empty() {
        return;
    }
    struct CloneTargets<'a, 'b> {
        allocator: &'a oxc_allocator::Allocator,
        targets: &'b std::collections::HashMap<SymbolId, ReplaceCallbackDecl>,
        cloned: std::collections::HashMap<SymbolId, Expression<'a>>,
    }
    impl<'a> Visit<'a> for CloneTargets<'a, '_> {
        fn visit_variable_declarator(&mut self, declarator: &VariableDeclarator<'a>) {
            if let BindingPattern::BindingIdentifier(id) = &declarator.id
                && let Some(symbol) = id.symbol_id.get()
                && let Some(target) = self.targets.get(&symbol)
                && target.kind != ReplaceCallbackKind::FunctionDeclaration
                && let Some(
                    Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_),
                ) = &declarator.init
            {
                let init = declarator.init.as_ref().expect("checked initializer");
                self.cloned
                    .entry(symbol)
                    .or_insert_with(|| init.clone_in_with_semantic_ids(self.allocator));
            }
            walk::walk_variable_declarator(self, declarator);
        }
        fn visit_function(&mut self, function: &Function<'a>, flags: oxc_semantic::ScopeFlags) {
            if function.r#type == FunctionType::FunctionDeclaration
                && let Some(id) = &function.id
                && let Some(symbol) = id.symbol_id.get()
                && let Some(target) = self.targets.get(&symbol)
                && target.kind == ReplaceCallbackKind::FunctionDeclaration
            {
                let mut cloned = function.clone_in_with_semantic_ids(self.allocator);
                cloned.r#type = FunctionType::FunctionExpression;
                cloned.id = None;
                let expression = Expression::FunctionExpression(oxc_allocator::Box::new_in(
                    cloned,
                    &self.allocator,
                ));
                self.cloned.entry(symbol).or_insert(expression);
            }
            walk::walk_function(self, function, flags);
        }
    }
    let mut cloner = CloneTargets {
        allocator,
        targets: &callbacks.targets,
        cloned: std::collections::HashMap::new(),
    };
    cloner.visit_program(&*program);
    let cloned = cloner.cloned;
    if cloned.is_empty() {
        return;
    }
    struct Inliner<'a, 'b> {
        allocator: &'a oxc_allocator::Allocator,
        scoping: &'b oxc_semantic::Scoping,
        checked: &'b crate::check::CheckedSource,
        cloned: &'b std::collections::HashMap<SymbolId, Expression<'a>>,
        remove_statements: &'b std::collections::HashSet<u32>,
    }
    impl<'a> VisitMut<'a> for Inliner<'a, '_> {
        fn visit_statements(&mut self, statements: &mut oxc_allocator::Vec<'a, Statement<'a>>) {
            walk_mut::walk_statements(self, statements);
            statements
                .retain(|statement| !self.remove_statements.contains(&statement.span().start));
        }
        fn visit_call_expression(&mut self, call: &mut CallExpression<'a>) {
            if !call.optional
                && call.type_arguments.is_none()
                && let Expression::StaticMemberExpression(member) = &call.callee
                && !member.optional
                && let [_, Argument::Identifier(name)] = call.arguments.as_slice()
                && let site = Site::of_oxc_call(call)
                && let Some(constant) = self.checked.regexp_constant_patterns.get(&site)
                && let Some((compiled, _)) = compile_constant(constant, true, true, true)
            {
                let replace = self.checked.regexp_string_replaces.contains(&site);
                let replace_all = self.checked.regexp_string_replace_alls.contains(&site);
                if (replace || replace_all) && (!replace_all || compiled.global) {
                    let symbol = name
                        .reference_id
                        .get()
                        .and_then(|reference| self.scoping.get_reference(reference).symbol_id());
                    let identifier_span = name.span;
                    let replacement = symbol
                        .and_then(|symbol| self.cloned.get(&symbol))
                        .map(|expression| expression.clone_in_with_semantic_ids(self.allocator));
                    if let Some(mut replacement) = replacement {
                        match &mut replacement {
                            Expression::ArrowFunctionExpression(arrow) => {
                                arrow.span = identifier_span;
                            }
                            Expression::FunctionExpression(function) => {
                                function.span = identifier_span;
                            }
                            _ => {}
                        }
                        call.arguments[1] = Argument::from(replacement);
                    }
                }
            }
            walk_mut::walk_call_expression(self, call);
        }
    }
    let mut inliner = Inliner {
        allocator,
        scoping: &scoping,
        checked,
        cloned: &cloned,
        remove_statements: &callbacks.remove_statements,
    };
    inliner.visit_program(program);
    if !callbacks.shadows.is_empty() {
        let spelled = typeudon_frontend_check::spelled_names::SpelledNames::of(program);
        let names = callbacks
            .shadows
            .iter()
            .map(|&symbol| {
                let mut name = format!("{}_{}", scoping.symbol_name(symbol), symbol.index());
                while spelled.contains(&name) {
                    name.push('_');
                }
                (symbol, allocator.alloc_str(&name))
            })
            .collect();
        Rename {
            scoping: &scoping,
            names,
        }
        .visit_program(program);
    }
}

/// Writes each binding of `names`, and every reference to it, under the new name, the reads
/// in the copies the inliner wrote included: a copy keeps the references of its original.
struct Rename<'a, 's> {
    scoping: &'s oxc_semantic::Scoping,
    names: std::collections::HashMap<SymbolId, &'a str>,
}

impl<'a> VisitMut<'a> for Rename<'a, '_> {
    fn visit_binding_identifier(&mut self, identifier: &mut BindingIdentifier<'a>) {
        if let Some(name) = identifier
            .symbol_id
            .get()
            .and_then(|symbol| self.names.get(&symbol))
        {
            identifier.name = (*name).into();
        }
    }

    fn visit_identifier_reference(&mut self, identifier: &mut IdentifierReference<'a>) {
        if let Some(name) = identifier
            .reference_id
            .get()
            .and_then(|reference| self.scoping.get_reference(reference).symbol_id())
            .and_then(|symbol| self.names.get(&symbol))
        {
            identifier.name = (*name).into();
        }
    }

    fn visit_object_property(&mut self, property: &mut ObjectProperty<'a>) {
        walk_mut::walk_object_property(self, property);
        // `{ tag }` keeps its key.
        if property.shorthand
            && let Expression::Identifier(value) = &property.value
            && property_name(&property.key).is_some_and(|key| key != value.name.as_str())
        {
            property.shorthand = false;
        }
    }
}

/// The helper names the typed lowering records for one fresh prefix.
pub fn helper_names(prefix: &str) -> [String; 21] {
    [
        format!("{prefix}_test"),
        format!("{prefix}_test_groups"),
        format!("{prefix}_at_start"),
        format!("{prefix}_match"),
        format!("{prefix}_match_groups"),
        format!("{prefix}_match_at_start"),
        format!("{prefix}_match_first"),
        format!("{prefix}_match_first_optional"),
        format!("{prefix}_search"),
        format!("{prefix}_search_groups"),
        format!("{prefix}_replace"),
        format!("{prefix}_replace_groups"),
        format!("{prefix}_split"),
        format!("{prefix}_split_groups"),
        format!("{prefix}_replace_at_start"),
        format!("{prefix}_split_optional"),
        format!("{prefix}_match_all"),
        format!("{prefix}_match_all_optional"),
        format!("{prefix}_match_all_starts"),
        format!("{prefix}_find_all"),
        format!("{prefix}_held"),
    ]
}

/// The helper prefix when every regular-expression literal of `source` is a direct pattern of a
/// non-optional `.test`/`.exec` call or a literal string method (`search`, `replace`) whose
/// pattern the matcher compiles, and the program has no other type or value that names the
/// library `RegExp` or match-array types. `None` keeps the existing stages for every other
/// program.
/// The matcher's name prefix when the program may use a regular expression, and whether one may
/// be held as a value, which needs the value helper class. The first is a use of a literal, the
/// library constructor or a string method that reads a string as a pattern; the second is the
/// constructor or a literal that is not used where it is written, or has the `y` flag. Why
/// over-approximations: what a use may do is decided on the checked tree. Why the second is not
/// always true: the value helpers declare function parameters, which holds the program's
/// functions of those signatures as values.
pub fn lowerable_prefix(source: &str) -> Option<(String, bool)> {
    #[derive(Default)]
    struct Literals {
        any: bool,
        held: bool,
        in_place: std::collections::HashSet<u32>,
    }
    impl Literals {
        fn written_where_used(&mut self, expression: &Expression<'_>) {
            if let Expression::RegExpLiteral(literal) = expression.without_parentheses() {
                self.in_place.insert(literal.span.start);
            }
        }
    }
    impl<'a> Visit<'a> for Literals {
        fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
            if let Expression::StaticMemberExpression(member) = &call.callee {
                let name = member.property.name.as_str();
                if regexp_patterns::is_test_member(name) || regexp_patterns::is_exec_member(name) {
                    self.written_where_used(&member.object);
                } else if (regexp_patterns::is_search_member(name)
                    || regexp_patterns::is_match_member(name)
                    || regexp_patterns::is_match_all_member(name)
                    || regexp_patterns::is_split_member(name)
                    || regexp_patterns::is_replace_member(name)
                    || regexp_patterns::is_replace_all_member(name))
                    && let Some(pattern) = call.arguments.first().and_then(Argument::as_expression)
                {
                    self.written_where_used(pattern);
                }
            }
            walk::walk_call_expression(self, call);
        }
        fn visit_reg_exp_literal(&mut self, literal: &RegExpLiteral<'a>) {
            self.any = true;
            self.held |= !self.in_place.contains(&literal.span.start)
                || literal.regex.flags.contains(oxc_ast::ast::RegExpFlags::Y);
        }
    }
    let (used, held) = crate::shared_parse::with(source, |syntax| {
        let program = &syntax?.program;
        let mut literals = Literals::default();
        literals.visit_program(program);
        let names = typeudon_frontend_check::spelled_names::SpelledNames::of(program);
        let constructor = names.spells_any(&["RegExp"]);
        Some((
            literals.any || constructor || names.spells_any(&["search", "match", "matchAll"]),
            literals.held || constructor,
        ))
    })?;
    used.then(|| (crate::regexp_test::matcher_prefix(source), held))
}
