//! The definitions of this module that the shared checks also read; the rest is in the same module of
//! `typeudon-frontend-registration`.

use super::*;
use super::{host_registry::HostRegistry, project_types::ProjectTypes, source::SourceInventory};
pub mod behaviour_layout;
pub mod callable_arrays;
pub mod calls;
pub mod closed_results;
pub use calls::holds_function;
pub use calls::use_symbol;
pub mod closure_views;
pub mod expressions;
pub use expressions::is_record_string_key;
pub use expressions::source_field;
pub mod function_tags;
pub mod host_methods;
pub(super) use host_methods::early_log_call;
pub mod flow_conditions;
pub use calls::never_a_thenable;
pub use flow_conditions::FlowAuthority;
pub(in crate::check) use flow_conditions::preceding_protected_condition;
#[derive(Default)]
struct Memo {
    symbols: HashMap<P<Node>, Option<P<tsrs_ast::Symbol>>>,
    types: HashMap<P<Node>, P<Type>>,
}

thread_local! {
    // The symbol and the type each node has while `Registration::nodes` runs. The registrations ask
    // again for the member name and the callee of every call, and a lookup costs far more than a
    // map probe. `None` outside a pass: the nodes of the next program may sit at the address of a
    // freed one, so no entry outlives the pass that made it.
    static SYMBOLS: std::cell::RefCell<Option<Memo>> =
        const { std::cell::RefCell::new(None) };
}

/// Holds the symbol memo open for the pass that created it.
pub struct SymbolMemo(());

impl SymbolMemo {
    #[must_use]
    pub fn begin() -> Self {
        SYMBOLS.with(|symbols| *symbols.borrow_mut() = Some(Memo::default()));
        Self(())
    }
}

impl Drop for SymbolMemo {
    fn drop(&mut self) {
        SYMBOLS.with(|symbols| *symbols.borrow_mut() = None);
    }
}

/// `get_symbol_at_location_exported` and `get_type_at_location`, remembered while a registration
/// pass runs.
pub trait SymbolAt {
    fn symbol_at(&mut self, node: P<Node>) -> Option<P<tsrs_ast::Symbol>>;
    fn type_at(&mut self, node: P<Node>) -> P<Type>;
}

impl SymbolAt for Checker {
    fn symbol_at(&mut self, node: P<Node>) -> Option<P<tsrs_ast::Symbol>> {
        let known = SYMBOLS.with(|symbols| {
            symbols
                .borrow()
                .as_ref()
                .and_then(|memo| memo.symbols.get(&node).copied())
        });
        if let Some(known) = known {
            return known;
        }
        let symbol = self.get_symbol_at_location_exported(node);
        SYMBOLS.with(|symbols| {
            if let Some(memo) = symbols.borrow_mut().as_mut() {
                memo.symbols.insert(node, symbol);
            }
        });
        symbol
    }

    fn type_at(&mut self, node: P<Node>) -> P<Type> {
        let known = SYMBOLS.with(|memo| {
            memo.borrow()
                .as_ref()
                .and_then(|memo| memo.types.get(&node).copied())
        });
        if let Some(known) = known {
            return known;
        }
        let overridden = super::element_types::node_type(node);
        let mut ty = overridden.unwrap_or_else(|| self.get_type_at_location(node));
        if node.kind() != Kind::ThisKeyword {
            ty = super::types::without_polymorphic_this(self, ty);
        }
        SYMBOLS.with(|memo| {
            if let Some(memo) = memo.borrow_mut().as_mut() {
                memo.types.insert(node, ty);
            }
        });
        ty
    }
}

/// A member access of either spelling: a property access, or an element access whose key is a
/// constant identifier name. Facts and sites are keyed by `name`, the property name or the key
/// expression, the position the post-check normalization keeps as the static member's name.
#[derive(Clone)]
pub struct MemberAccess {
    receiver: P<Node>,
    name: P<Node>,
    /// The decoded name of a computed key, `None` for a property access.
    computed_name: Option<String>,
}

impl MemberAccess {
    pub fn of(
        node: P<Node>,
        source: &str,
        computed_members: &HashMap<crate::site::Site<crate::site::Expr>, String>,
    ) -> Option<Self> {
        Self::of_with(node, |name| {
            let site = crate::site::Site::of_tsrs_expr(source, name)?;
            computed_members.get(&site).cloned()
        })
    }

    /// When source validation has not registered the normalized sites yet, ask
    /// the same constant-key authority directly.
    pub fn checked(node: P<Node>, checker: &mut Checker) -> Option<Self> {
        Self::of_with(node, |name| {
            super::literal_keys::constant_member_name(checker, name)
        })
    }

    fn of_with(
        node: P<Node>,
        computed_name: impl FnOnce(P<Node>) -> Option<String>,
    ) -> Option<Self> {
        match node.kind() {
            Kind::PropertyAccessExpression => {
                let member = node.as_property_access_expression();
                Some(Self {
                    receiver: member.expression(),
                    name: member.name(),
                    computed_name: None,
                })
            }
            Kind::ElementAccessExpression => {
                let member = node.as_element_access_expression();
                let name = member.argument_expression;
                let computed_name = computed_name(name)?;
                Some(Self {
                    receiver: member.expression(),
                    name,
                    computed_name: Some(computed_name),
                })
            }
            _ => None,
        }
    }
    /// The selected member's present receiver domain, with the same polymorphic
    /// `this` and optional-chain treatment at every checker consumer.
    pub fn receiver_type(&self, checker: &mut Checker, optional: bool) -> P<Type> {
        let mut ty = super::element_types::type_at(checker, self.receiver);
        if optional {
            ty = checker.get_non_nullable_type(ty);
        }
        if self.receiver.kind() != Kind::ThisKeyword {
            ty = super::types::without_polymorphic_this(checker, ty);
        }
        ty
    }
    pub fn expression(&self) -> P<Node> {
        self.receiver
    }
    pub fn name(&self) -> P<Node> {
        self.name
    }
    pub fn name_text(&self) -> String {
        self.computed_name
            .clone()
            .unwrap_or_else(|| self.name.text().to_owned())
    }
    pub fn symbol(&self, checker: &mut Checker) -> Option<P<tsrs_ast::Symbol>> {
        if let Some(name) = &self.computed_name {
            let ty = checker.type_at(self.receiver);
            let ty = checker.get_non_nullable_type(ty);
            return checker.get_property_of_type_exported(ty, name);
        }
        checker.symbol_at(self.name)
    }

    pub fn checked_identifier_receiver(
        &self,
        checker: &mut Checker,
    ) -> Option<P<tsrs_ast::Symbol>> {
        if self.expression().kind() != Kind::Identifier {
            return None;
        }
        checker.symbol_at(self.expression())
    }

    pub fn single_declaration(&self, checker: &mut Checker) -> Option<P<Node>> {
        let [declaration] = self.symbol(checker)?.declarations() else {
            return None;
        };
        Some(*declaration)
    }

    /// The checked member on an actual instance layout, not merely the member
    /// selected by the receiver's annotation. Private names are bound to their
    /// lexical declaration (a subclass cannot override that name); ordinary
    /// members must also resolve to that declaration on the actual class.
    /// This identifies the member, not whether its constructor has installed it.
    pub fn instance_declaration(&self, checker: &mut Checker, class: P<Node>) -> Option<P<Node>> {
        let member = self.single_declaration(checker)?;
        let owner = super::inheritance::member_declaring_owner(member)?;
        if tsrs_ast::has_static_modifier(member)
            || !super::inheritance::is_or_extends(checker, class, owner)
        {
            return None;
        }
        if tsrs_ast::is_private_identifier_class_element_declaration(member) {
            return Some(member);
        }
        let actual = checker.get_declared_type_of_symbol_exported(class.symbol()?);
        let property = checker.get_property_of_type_exported(actual, &self.name_text())?;
        (property.declarations() == [member]).then_some(member)
    }

    /// The one declaration of a member of an exact checked default-library namespace.
    /// This does not authenticate arbitrary aliases or members with merged declarations.
    pub fn authenticated_namespace_member(
        &self,
        checker: &mut Checker,
        expected: Option<P<tsrs_ast::Symbol>>,
    ) -> Option<P<Node>> {
        if self.checked_identifier_receiver(checker)? != expected? {
            return None;
        }
        self.single_declaration(checker)
    }

    /// The authenticated default-library Math member's one declaration.
    /// A direct call must additionally check its selected signature against this declaration;
    /// a named callback has no call-site signature yet and instead checks its operand contract.
    pub fn authenticated_math(
        &self,
        checker: &mut Checker,
        host: &HostRegistry,
    ) -> Option<(P<Node>, MathIntrinsic)> {
        let declaration = self.authenticated_namespace_member(checker, host.core.math_symbol)?;
        host.library
            .math
            .members
            .iter()
            .find_map(|&(member, intrinsic)| {
                (member == declaration).then_some((declaration, intrinsic))
            })
    }
}

/// Whether `expression` is reached through a `?.` link: its own, or one of the members and calls
/// it is read from.
pub fn in_optional_chain(mut expression: P<Node>) -> bool {
    // `question_dot_token` is defined for these kinds only.
    while matches!(
        expression.kind(),
        Kind::PropertyAccessExpression | Kind::ElementAccessExpression | Kind::CallExpression
    ) {
        if expression.question_dot_token().is_some() {
            return true;
        }
        match expression.expression() {
            Some(inner) => expression = inner,
            None => return false,
        }
    }
    false
}
