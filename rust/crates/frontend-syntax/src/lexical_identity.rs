//! Exact identity of a retained value read in the current lexical environment.
use oxc_ast::ast::{
    Argument, BindingPattern, CallExpression, Expression, FormalParameter, Function,
    IdentifierReference, VariableDeclarationKind, VariableDeclarator,
};
use oxc_semantic::{ScopeId, Scoping, SymbolId};
use oxc_span::Span;
use oxc_syntax::{node::NodeId, reference::ReferenceId};

/// A local declaration outside the source region being moved needs explicit
/// lexical environment transport; module declarations and declarations moving
/// with the region do not. The binding identity comes from the actual scoping.
pub fn outside_local(scoping: &Scoping, symbol: SymbolId, region: Span) -> bool {
    scoping.symbol_scope_id(symbol) != scoping.root_scope_id()
        && !region.contains_inclusive(scoping.symbol_span(symbol))
}

#[derive(Clone, Copy)]
pub struct LexicalDeclaration {
    pub symbol: SymbolId,
    pub node: NodeId,
}

impl LexicalDeclaration {
    /// The caller is cataloguing an actual retained top-level FunctionDeclaration.
    pub fn of_function(function: &Function<'_>, scoping: &Scoping) -> Option<Self> {
        Self::of_function_in_scope(function, scoping.root_scope_id(), scoping)
    }

    /// An ordinary function declaration binds its name in the enclosing lexical
    /// scope, not the scope entered to visit its parameters and body. The caller
    /// supplies that actual retained declaration occurrence's lexical home.
    pub fn of_function_in_scope(
        function: &Function<'_>,
        scope: ScopeId,
        scoping: &Scoping,
    ) -> Option<Self> {
        if !function.is_declaration()
            || function.generator
            || function.r#async
            || function.declare
            || function.type_parameters.is_some()
            || function.body.is_none()
        {
            return None;
        }
        let id = function.id.as_ref()?;
        let symbol = id.symbol_id.get()?;
        let declaration = Self::unique_immutable(symbol, function.node_id.get(), scope, scoping)?;
        let body_scope = function.scope_id.get()?;
        if body_scope.index() >= scoping.scopes_len()
            || scoping.scope_parent_id(body_scope) != Some(scope)
            || scoping.find_binding(scope, id.name) != Some(symbol)
        {
            return None;
        }
        Some(declaration)
    }

    /// The declarator is an actual completed statement in this scope.
    pub fn of_const(
        declarator: &VariableDeclarator<'_>,
        kind: VariableDeclarationKind,
        scope: ScopeId,
        scoping: &Scoping,
    ) -> Option<Self> {
        if kind != VariableDeclarationKind::Const || declarator.init.is_none() {
            return None;
        }
        let BindingPattern::BindingIdentifier(binding) = &declarator.id else {
            return None;
        };
        let symbol = binding.symbol_id.get()?;
        let declaration = Self::unique_immutable(symbol, declarator.node_id.get(), scope, scoping)?;
        scoping
            .symbol_flags(symbol)
            .is_const_variable()
            .then_some(declaration)
    }

    /// The sole actual lexical declaration of a plain local variable. Mutable
    /// storage consumers must independently account for every write and use.
    pub fn of_variable(
        declarator: &VariableDeclarator<'_>,
        kind: VariableDeclarationKind,
        scope: ScopeId,
        scoping: &Scoping,
    ) -> Option<Self> {
        if kind != VariableDeclarationKind::Const && kind != VariableDeclarationKind::Let {
            return None;
        }
        let BindingPattern::BindingIdentifier(binding) = &declarator.id else {
            return None;
        };
        Self::unique(
            binding.symbol_id.get()?,
            declarator.node_id.get(),
            scope,
            scoping,
        )
    }

    pub fn of_root_const(
        declarator: &VariableDeclarator<'_>,
        kind: VariableDeclarationKind,
        scoping: &Scoping,
    ) -> Option<Self> {
        Self::of_const(declarator, kind, scoping.root_scope_id(), scoping)
    }

    /// Present only for the actual plain formal binding, not a destructuring pattern or
    /// a parameter decorator. Its value is supplied by the caller's ordered frame.
    pub fn of_parameter(
        parameter: &FormalParameter<'_>,
        scope: ScopeId,
        scoping: &Scoping,
    ) -> Option<Self> {
        let declaration = Self::of_parameter_binding(parameter, scope, scoping)?;
        (!scoping.symbol_is_mutated(declaration.symbol)).then_some(declaration)
    }

    /// The exact plain parameter binding; a mutable-cell consumer must account
    /// for all writes and the placement after evaluated defaults separately.
    pub fn of_parameter_binding(
        parameter: &FormalParameter<'_>,
        scope: ScopeId,
        scoping: &Scoping,
    ) -> Option<Self> {
        if !parameter.decorators.is_empty() {
            return None;
        }
        let BindingPattern::BindingIdentifier(binding) = &parameter.pattern else {
            return None;
        };
        Self::unique(
            binding.symbol_id.get()?,
            parameter.node_id.get(),
            scope,
            scoping,
        )
    }

    fn unique_immutable(
        symbol: SymbolId,
        node: NodeId,
        scope: ScopeId,
        scoping: &Scoping,
    ) -> Option<Self> {
        let declaration = Self::unique(symbol, node, scope, scoping)?;
        (!scoping.symbol_is_mutated(symbol)).then_some(declaration)
    }

    fn unique(symbol: SymbolId, node: NodeId, scope: ScopeId, scoping: &Scoping) -> Option<Self> {
        if node == NodeId::DUMMY
            || symbol.index() >= scoping.symbols_len()
            || scoping.symbol_scope_id(symbol) != scope
        {
            return None;
        }
        let mut declarations = scoping.symbol_declarations(symbol);
        (declarations.next() == Some(node) && declarations.next().is_none())
            .then_some(Self { symbol, node })
    }
}

/// The identifier must be the actual read registered at this reference and scope, resolving
/// to one declaration. Text, copied IDs and a stale semantic table alone cannot authenticate it.
pub fn resolved_read(
    read: &IdentifierReference<'_>,
    id: ReferenceId,
    scope: ScopeId,
    scoping: &Scoping,
) -> Option<LexicalDeclaration> {
    let symbol = resolved_symbol(read, id, scope, scoping)??;
    let reference = scoping.get_reference(id);
    if !reference.is_read() || reference.is_write() {
        return None;
    }
    let mut declarations = scoping.symbol_declarations(symbol);
    let node = declarations.next()?;
    (node != NodeId::DUMMY && declarations.next().is_none())
        .then_some(LexicalDeclaration { symbol, node })
}

/// An actual lexical occurrence can name a local or module symbol, or a truly unresolved global.
/// The outer option distinguishes absence of exact occurrence evidence from an unresolved name.
pub fn resolved_symbol(
    read: &IdentifierReference<'_>,
    id: ReferenceId,
    scope: ScopeId,
    scoping: &Scoping,
) -> Option<Option<SymbolId>> {
    if read.reference_id.get() != Some(id)
        || id.index() >= scoping.references_len()
        || scope.index() >= scoping.scopes_len()
    {
        return None;
    }
    let reference = scoping.get_reference(id);
    let symbol = reference.symbol_id();
    if symbol.is_some_and(|symbol| symbol.index() >= scoping.symbols_len())
        || reference.node_id() == NodeId::DUMMY
        || reference.node_id() != read.node_id.get()
        || reference.scope_id() != scope
        || scoping.find_binding(scope, read.name) != symbol
    {
        return None;
    }
    Some(symbol)
}

/// Exact current direct-call binding: not optional, generic, spread or dynamically dispatched.
pub fn resolved_direct_call(
    call: &CallExpression<'_>,
    id: ReferenceId,
    scope: ScopeId,
    scoping: &Scoping,
) -> Option<LexicalDeclaration> {
    let Expression::Identifier(callee) = &call.callee else {
        return None;
    };
    if call.optional
        || call.type_arguments.is_some()
        || call.arguments.iter().any(Argument::is_spread)
    {
        return None;
    }
    resolved_read(callee, id, scope, scoping)
}
