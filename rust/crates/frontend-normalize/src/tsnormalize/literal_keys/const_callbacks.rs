//! A `const` arrow function given by name as an array callback, written in place instead.
//!
//! `const double = (x: number) => x * k; xs.map(double)` has no function value to pass, so the
//! name is replaced by the arrow itself and the declaration is deleted once nothing else uses it.
//! Why inline rather than lift: the arrow then runs where the method calls it, reading the
//! variables it captures at that moment, which is what Node does for a closure called there.
use super::*;
use oxc_allocator::CloneIn;
use oxc_ast::builder::AstBuilder;
use oxc_ast_visit::{Visit, VisitMut, walk, walk_mut};
use oxc_semantic::ScopeId;
use oxc_span::GetSpan;
use typeudon_frontend_registration::check::primitive_aliases;
use typeudon_frontend_registration::module_reach::ModuleReach;
use typeudon_frontend_registration::site::InstanceSpan;

pub(super) struct ConstArrow<'a> {
    arrow: oxc_allocator::Box<'a, ArrowFunctionExpression<'a>>,
    /// Where the declaration statement ends; a use must come after it.
    end: u32,
    /// The function nesting of the declaration.
    depth: usize,
    /// The names the body reads that it does not declare, with what each resolves to.
    free: Vec<(String, Option<SymbolId>)>,
    /// Declared in the module body and reached by nothing the module runs before it, so a
    /// function that names it runs after it is declared.
    module_safe: bool,
    /// The body reads `this`, which is the call's where it is written in a method and not where
    /// the module declares it.
    reads_this: bool,
    /// The parameters the function takes by its own text or by its declared type. Why: a use
    /// that gives the callback fewer arguments is a type error that the rewrite would hide.
    arity: usize,
}

/// Collects the `const` arrows that may be inlined.
struct Collect<'a, 's, 'c> {
    allocator: &'a Allocator,
    scoping: &'s Scoping,
    source: &'s str,
    primitives: &'c primitive_aliases::References,
    found: &'c mut HashMap<SymbolId, ConstArrow<'a>>,
    /// The function types that a non-generic type alias names, by the alias's symbol.
    aliases: &'c HashMap<SymbolId, AliasType<'a>>,
    functions: Vec<bool>,
    depth: usize,
    switch_depth: usize,
    reach: &'s ModuleReach,
}

/// Whether a result type is one that no contextual rule relaxes: a `void` (or an alias or union
/// that may hold one) lets a body return a value that the callee ignores, and the same type
/// written on the arrow as an explicit annotation does not.
fn plain_result(result: &TSType<'_>) -> bool {
    matches!(
        result,
        TSType::TSNumberKeyword(_)
            | TSType::TSStringKeyword(_)
            | TSType::TSBooleanKeyword(_)
            | TSType::TSBigIntKeyword(_)
    )
}

/// Whether a type names nothing, so a parameter the arrow leaves out loses no diagnostic when the
/// declaration is deleted (`extra: Missing` is an error that only the declaration reports).
fn names_nothing(ty: &TSType<'_>) -> bool {
    match ty {
        TSType::TSArrayType(array) => names_nothing(&array.element_type),
        other => plain_result(other),
    }
}

/// Whether an arrow has a value to return: an expression body, or a `return` with an operand.
fn returns_a_value(arrow: &ArrowFunctionExpression<'_>) -> bool {
    struct Valued(bool);
    impl<'a> Visit<'a> for Valued {
        fn visit_return_statement(&mut self, statement: &ReturnStatement<'a>) {
            self.0 |= statement.argument.is_some();
        }
    }
    if arrow.is_expression() {
        return true;
    }
    let mut valued = Valued(false);
    if let Some(body) = arrow.get_function_body() {
        valued.visit_function_body(body);
    }
    valued.0
}

/// Copies the parameter and result types of a function type onto the parameters and result of
/// an arrow that leaves them out; false when the arrow does not fit that shape (more parameters
/// than the type, a rest, an optional or generic type) and so keeps today's refusal.
fn apply_function_type<'a>(
    allocator: &'a Allocator,
    arrow: &mut ArrowFunctionExpression<'a>,
    function: &TSFunctionType<'a>,
) -> bool {
    // The arrow takes every type from the annotation, so the rewrite cannot change what the
    // declaration says: a type written on the arrow would stand in for the declared one, which
    // the deleted declaration would no longer check. A predicate names the declared parameter,
    // and a `void` result of an expression body is allowed only where the type is contextual.
    let returns = &function.return_type.type_annotation;
    if arrow.return_type.is_some()
        || arrow
            .params
            .items
            .iter()
            .any(|parameter| parameter.type_annotation.is_some())
        || matches!(returns, TSType::TSTypePredicate(_))
        || (!plain_result(returns) && returns_a_value(arrow))
        || function.type_parameters.is_some()
        || function.this_param.is_some()
        || function.params.rest.is_some()
        || arrow.params.rest.is_some()
        || arrow.params.items.len() > function.params.items.len()
        || function.params.items.iter().any(|parameter| {
            parameter.optional || !matches!(parameter.pattern, BindingPattern::BindingIdentifier(_))
        })
    {
        return false;
    }
    if function.params.items[arrow.params.items.len()..]
        .iter()
        .any(|omitted| {
            !omitted
                .type_annotation
                .as_ref()
                .is_some_and(|annotation| names_nothing(&annotation.type_annotation))
        })
    {
        return false;
    }
    for (parameter, declared) in arrow.params.items.iter_mut().zip(&function.params.items) {
        if parameter.type_annotation.is_none() {
            parameter.type_annotation = declared.type_annotation.clone_in(allocator);
        }
    }
    if arrow.return_type.is_none() {
        arrow.return_type = Some(function.return_type.clone_in(allocator));
    }
    true
}

/// Writes a primitive keyword in place of an alias the checker resolved to one, so a copy of the
/// annotation in another scope still means that primitive.
struct RewriteAliases<'a, 's> {
    builder: AstBuilder<'a>,
    source: &'s str,
    primitives: &'s primitive_aliases::References,
}

impl<'a> VisitMut<'a> for RewriteAliases<'a, '_> {
    fn visit_ts_type(&mut self, ty: &mut TSType<'a>) {
        if let TSType::TSTypeReference(_) = ty {
            let span = ty.span();
            if let Some(primitive) =
                primitive_aliases::at(self.primitives, self.source, span.start, span.end)
            {
                *ty = match primitive {
                    primitive_aliases::Primitive::Number => {
                        TSType::new_ts_number_keyword(span, &self.builder)
                    }
                    primitive_aliases::Primitive::String => {
                        TSType::new_ts_string_keyword(span, &self.builder)
                    }
                    primitive_aliases::Primitive::Boolean => {
                        TSType::new_ts_boolean_keyword(span, &self.builder)
                    }
                    primitive_aliases::Primitive::BigInt => {
                        TSType::new_ts_big_int_keyword(span, &self.builder)
                    }
                };
                return;
            }
        }
        walk_mut::walk_ts_type(self, ty);
    }
}

fn rewrite_primitive_aliases<'a>(
    allocator: &'a Allocator,
    source: &str,
    primitives: &primitive_aliases::References,
    arrow: &mut ArrowFunctionExpression<'a>,
) {
    let mut rewrite = RewriteAliases {
        builder: AstBuilder::new(allocator),
        source,
        primitives,
    };
    rewrite.visit_arrow_function_expression(arrow);
}

fn rewrite_function_aliases<'a>(
    allocator: &'a Allocator,
    source: &str,
    primitives: &primitive_aliases::References,
    function: &mut TSFunctionType<'a>,
) {
    let mut rewrite = RewriteAliases {
        builder: AstBuilder::new(allocator),
        source,
        primitives,
    };
    rewrite.visit_ts_function_type(function);
}

impl<'a> Collect<'a, '_, '_> {
    /// The function type an annotation is or names through a non-generic alias, with the names
    /// it reads.
    fn function_type(&self, annotation: &TSType<'a>) -> Option<AliasType<'a>> {
        match annotation {
            TSType::TSFunctionType(function) => {
                let mut free = Free {
                    scoping: self.scoping,
                    scope: None,
                    names: Vec::new(),
                    source: self.source,
                    primitives: self.primitives,
                };
                free.visit_ts_function_type(function);
                Some(((**function).clone_in(self.allocator), free.names))
            }
            TSType::TSTypeReference(reference) if reference.type_arguments.is_none() => {
                let TSTypeName::IdentifierReference(name) = &reference.type_name else {
                    return None;
                };
                let symbol = name
                    .reference_id
                    .get()
                    .and_then(|id| self.scoping.get_reference(id).symbol_id())?;
                let (function, names) = self.aliases.get(&symbol)?;
                Some((function.clone_in(self.allocator), names.clone()))
            }
            _ => None,
        }
    }

    fn declaration(&mut self, declaration: &VariableDeclaration<'a>) {
        if declaration.kind != VariableDeclarationKind::Const
            || declaration.declare
            || self.switch_depth != 0
        {
            return;
        }
        for declarator in &declaration.declarations {
            let (
                BindingPattern::BindingIdentifier(binding),
                Some(Expression::ArrowFunctionExpression(arrow)),
            ) = (&declarator.id, &declarator.init)
            else {
                continue;
            };
            let Some(symbol) = binding.symbol_id.get() else {
                continue;
            };
            let mut arrow = arrow.clone_in(self.allocator);
            rewrite_primitive_aliases(self.allocator, self.source, self.primitives, &mut arrow);
            // The annotation `const f: F = (x) => ...` types the arrow's parameters and result,
            // which the callback position would otherwise type from the method. Why copy them
            // onto the arrow rather than wrap it in `as F`: the callback lowering reads only a
            // bare arrow.
            let mut type_names = Vec::new();
            let mut arity = arrow.params.items.len();
            if let Some(annotation) = &declarator.type_annotation {
                let Some((mut function, names)) = self.function_type(&annotation.type_annotation)
                else {
                    continue;
                };
                rewrite_function_aliases(
                    self.allocator,
                    self.source,
                    self.primitives,
                    &mut function,
                );
                if !apply_function_type(self.allocator, &mut arrow, &function) {
                    continue;
                }
                type_names = names;
                arity = arity.max(function.params.items.len());
            }
            // A parameter or result with no annotation is typed from the position the arrow is
            // written in, which is not the one it is declared in: standalone a parameter is an
            // implicit `any` the checker reports and a result is inferred from the body alone
            // (`(x: number) => "a"` returns `string`), and in place both come from the call.
            if arrow.r#async
                || arrow.return_type.is_none()
                || arrow.type_parameters.is_some()
                || arrow
                    .params
                    .items
                    .iter()
                    .any(|parameter| parameter.type_annotation.is_none())
                || arrow
                    .params
                    .rest
                    .as_ref()
                    .is_some_and(|rest| rest.type_annotation.is_none())
            {
                continue;
            }
            // The original is walked, not the copy: the copy has no scope of its own.
            let Some(Expression::ArrowFunctionExpression(original)) = &declarator.init else {
                continue;
            };
            let mut free = Free {
                scoping: self.scoping,
                scope: original.scope_id.get(),
                names: Vec::new(),
                source: self.source,
                primitives: self.primitives,
            };
            free.visit_arrow_function_expression(original);
            for name in type_names {
                if !free.names.contains(&name) {
                    free.names.push(name);
                }
            }
            let mut this = ReadsThis(false);
            this.visit_arrow_function_expression(&arrow);
            self.found.insert(
                symbol,
                ConstArrow {
                    arrow,
                    end: declaration.span.end,
                    depth: self.depth,
                    free: free.names,
                    module_safe: self.depth == 0
                        && !self.reach.reached_before(self.scoping, symbol),
                    reads_this: this.0,
                    arity,
                },
            );
        }
    }
}

/// A function type with the names it reads, resolved on the original node: a copy has lost the
/// semantic ids that say what a name means.
type AliasType<'a> = (TSFunctionType<'a>, Vec<(String, Option<SymbolId>)>);

/// The function types that non-generic type aliases of the module name.
struct Aliases<'a, 's> {
    aliases: HashMap<SymbolId, AliasType<'a>>,
    allocator: &'a Allocator,
    scoping: &'s Scoping,
    source: &'s str,
    primitives: &'s primitive_aliases::References,
}

impl<'a> Visit<'a> for Aliases<'a, '_> {
    fn visit_ts_type_alias_declaration(&mut self, alias: &TSTypeAliasDeclaration<'a>) {
        if let (None, TSType::TSFunctionType(function), Some(symbol)) = (
            &alias.type_parameters,
            &alias.type_annotation,
            alias.id.symbol_id.get(),
        ) {
            let mut free = Free {
                scoping: self.scoping,
                scope: None,
                names: Vec::new(),
                source: self.source,
                primitives: self.primitives,
            };
            free.visit_ts_function_type(function);
            self.aliases
                .insert(symbol, ((**function).clone_in(self.allocator), free.names));
        }
        walk::walk_ts_type_alias_declaration(self, alias);
    }
}

/// Whether an arrow reads `this`, `super` or `arguments`.
struct ReadsThis(bool);

impl<'a> Visit<'a> for ReadsThis {
    fn visit_this_expression(&mut self, _: &ThisExpression) {
        self.0 = true;
    }
    fn visit_super(&mut self, _: &Super) {
        self.0 = true;
    }
    fn visit_identifier_reference(&mut self, identifier: &IdentifierReference<'a>) {
        if identifier.name == Ident::from("arguments") {
            self.0 = true;
        }
    }
}

/// The names read inside an arrow that are not bound inside it.
struct Free<'s> {
    scoping: &'s Scoping,
    scope: Option<ScopeId>,
    names: Vec<(String, Option<SymbolId>)>,
    source: &'s str,
    primitives: &'s primitive_aliases::References,
}

impl<'a> Visit<'a> for Free<'_> {
    fn visit_ts_type(&mut self, ty: &TSType<'a>) {
        // A primitive alias is the keyword; the inlined copy writes that keyword, so the alias
        // name is not a free name of the arrow. Why not keep it: a later type of the same
        // spelling at the call would look like a different binding and refuse the inline.
        if let TSType::TSTypeReference(_) = ty {
            let span = ty.span();
            if primitive_aliases::at(self.primitives, self.source, span.start, span.end).is_some() {
                return;
            }
        }
        walk::walk_ts_type(self, ty);
    }

    fn visit_identifier_reference(&mut self, identifier: &IdentifierReference<'a>) {
        let symbol = identifier
            .reference_id
            .get()
            .and_then(|reference| self.scoping.get_reference(reference).symbol_id());
        if let (Some(symbol), Some(scope)) = (symbol, self.scope)
            && self
                .scoping
                .scope_ancestors(self.scoping.symbol_scope_id(symbol))
                .any(|ancestor| ancestor == scope)
        {
            return;
        }
        let entry = (identifier.name.to_string(), symbol);
        if !self.names.contains(&entry) {
            self.names.push(entry);
        }
    }
}

impl<'a> Visit<'a> for Collect<'a, '_, '_> {
    fn enter_scope(&mut self, flags: ScopeFlags, _: &Cell<Option<ScopeId>>) {
        let function = flags.contains(ScopeFlags::Function);
        self.functions.push(function);
        self.depth += usize::from(function);
    }

    fn leave_scope(&mut self) {
        if self.functions.pop() == Some(true) {
            self.depth -= 1;
        }
    }

    fn visit_switch_statement(&mut self, statement: &SwitchStatement<'a>) {
        self.visit_expression(&statement.discriminant);
        self.switch_depth += 1;
        for case in &statement.cases {
            self.visit_switch_case(case);
        }
        self.switch_depth -= 1;
    }

    fn visit_statements(&mut self, statements: &oxc_allocator::Vec<'a, Statement<'a>>) {
        for statement in statements {
            if let Statement::VariableDeclaration(declaration) = statement {
                self.declaration(declaration);
            }
            self.visit_statement(statement);
        }
    }
}

/// The `const` arrows of the module that a callback position may name, by symbol. A body that
/// reads another such arrow is left out: the clone of it would name a declaration that is gone.
pub(super) fn collect<'a>(
    allocator: &'a Allocator,
    scoping: &Scoping,
    program: &Program<'a>,
    primitives: &primitive_aliases::References,
    undefined: &dyn Fn(&IdentifierReference<'_>) -> bool,
) -> HashMap<SymbolId, ConstArrow<'a>> {
    let source = program.source_text;
    let mut found = HashMap::new();
    let mut aliases = Aliases {
        aliases: HashMap::new(),
        allocator,
        scoping,
        source,
        primitives,
    };
    aliases.visit_program(program);
    let aliases = aliases.aliases;
    let reach = ModuleReach::with_undefined_reads(program, scoping, undefined);
    let mut collect = Collect {
        allocator,
        scoping,
        source,
        primitives,
        found: &mut found,
        aliases: &aliases,
        functions: Vec::new(),
        depth: 0,
        switch_depth: 0,
        reach: &reach,
    };
    collect.visit_program(program);
    let names: HashSet<SymbolId> = found.keys().copied().collect();
    found.retain(|_, arrow| {
        !arrow
            .free
            .iter()
            .any(|(_, symbol)| symbol.is_some_and(|symbol| names.contains(&symbol)))
    });
    found
}

impl<'a> LiteralKeys<'a, '_, '_> {
    /// `xs.map(double)` as `xs.map((x) => x * k)` for a `const double` arrow that stays the same
    /// binding at the call. Why a copy per use is the same program: the receiver is an array, Map
    /// or Set by the checker's fact, and its methods never expose the callback they are given,
    /// so which function object runs cannot be observed. Why these conditions: the use must run
    /// after the declaration (in the same function and after it, or in any function when nothing
    /// the module runs earlier reaches it, see `ModuleReach`); the arrow's free names must mean
    /// the same bindings where it is written now; and its `this` and `arguments` must be those of
    /// the call.
    pub(super) fn const_callback(&mut self, call: &mut CallExpression<'a>) -> bool {
        let Expression::StaticMemberExpression(callee) = &call.callee else {
            return false;
        };
        let Some(method) = self
            .array_callback(callee)
            .map(|fact| fact.method)
            .filter(|method| is_literal_callback_method(*method))
        else {
            return false;
        };
        if callee.optional || call.optional {
            return false;
        }
        let Some(Argument::Identifier(name)) = call.arguments.first() else {
            return false;
        };
        let Some((symbol, call_scope)) = name.reference_id.get().and_then(|reference| {
            let reference = self.scoping.get_reference(reference);
            Some((reference.symbol_id()?, reference.scope_id()))
        }) else {
            return false;
        };
        let Some(declared) = self.const_arrows.get(&symbol) else {
            return false;
        };
        let declared_arrow = declared.arrow.clone_in(self.allocator);
        let declared_span = crate::check::SourceSpan {
            start: declared.arrow.span.start,
            end: declared.arrow.span.end,
        };
        let Some(declared_site) = InstanceSpan::from_oxc(declared.arrow.span) else {
            return false;
        };
        let declared_end = declared.end;
        let declared_depth = declared.depth;
        let declared_module_safe = declared.module_safe;
        let declared_reads_this = declared.reads_this;
        let declared_arity = declared.arity;
        let declared_free = declared.free.clone();
        // The arrow's `this` is not the call's, which it would become in a method.
        let same_function = declared_depth == self.function_depth;
        let in_a_function = declared_module_safe && self.function_depth > 0 && !declared_reads_this;
        if self.switch_depth != 0
            || !(in_a_function || (name.span.start >= declared_end && same_function))
        {
            return false;
        }
        // A second copy would hold the arrow's local functions a second time at the same offsets,
        // which the lift that moves them to the module tells apart by offset.
        if self.scoping.get_resolved_reference_ids(symbol).len() > 1
            && self
                .checked
                .function_tags
                .local_functions
                .keys()
                .any(|local| {
                    local.start.instance == declared_site.start.instance
                        && local.start.offset >= declared_site.start.offset
                        && local.end <= declared_site.end
                        && *local != declared_site
                })
        {
            return false;
        }
        // A name that means another variable here would be captured wrongly by the copy; the arrow
        // then stays the function value it is declared as.
        if declared_free.iter().any(|(free, resolved)| {
            self.scoping
                .find_binding(call_scope, Ident::from(free.as_str()))
                != *resolved
        }) {
            return false;
        }
        // `reduce` gives its callback four arguments, the other methods three.
        let supplied = super::function_callbacks::callback_arguments(method);
        if declared_arity > supplied {
            return false;
        }
        let mut arrow = declared_arrow;
        // The copy sits at the call, not at the declaration the checker keyed its function-value
        // facts by: give it the call argument's span so no such fact claims it is a value.
        arrow.span = call.arguments[0].span();
        // The declaration's body was rewritten where it stood, but the copy is made from the
        // collected original; rewrite what the copy now holds (a computed key, another callback).
        self.visit_arrow_function_expression(&mut arrow);
        call.arguments[0] = Argument::ArrowFunctionExpression(arrow);
        let inlined = self
            .inlined
            .entry(symbol)
            .or_insert((0, declared_span, declared_site));
        inlined.0 += 1;
        true
    }

    /// The declarations every use of which was inlined.
    pub(super) fn remove_inlined(&mut self, program: &mut Program<'a>) -> bool {
        let mut gone = HashSet::new();
        for (&symbol, &(count, declared, site)) in &self.inlined {
            if count != self.scoping.get_resolved_reference_ids(symbol).len() {
                continue;
            }
            gone.insert(symbol);
            // The declaration goes and only direct callbacks remain. Drop the facts keyed by the
            // arrow node it held; the capture cells they describe were for a function value.
            let tags = &mut self.checked.function_tags;
            tags.local_functions.remove(&site);
            tags.closure_functions.remove(&site);
            tags.functions.remove(&declared);
            tags.own_parameters.remove(&declared);
            tags.exact_own_parameters.remove(&site);
            tags.local_values.remove(&site);
        }
        if gone.is_empty() {
            return false;
        }
        Remove { gone: &gone }.visit_program(program);
        true
    }
}

struct Remove<'g> {
    gone: &'g HashSet<SymbolId>,
}

impl<'a> VisitMut<'a> for Remove<'_> {
    fn visit_statements(&mut self, statements: &mut oxc_allocator::Vec<'a, Statement<'a>>) {
        walk_mut::walk_statements(self, statements);
        for statement in statements.iter_mut() {
            if let Statement::VariableDeclaration(declaration) = statement {
                declaration.declarations.retain(|declarator| {
                    !matches!(
                        &declarator.id,
                        BindingPattern::BindingIdentifier(binding)
                            if binding.symbol_id.get().is_some_and(|symbol| self.gone.contains(&symbol))
                    )
                });
            }
        }
        statements.retain(|statement| {
            !matches!(statement, Statement::VariableDeclaration(declaration)
                if declaration.declarations.is_empty())
        });
    }
}
