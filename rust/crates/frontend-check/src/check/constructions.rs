//! Which classes the program builds: the classes its `new` expressions name, where each one
//! builds, and whether no `new` or `extends` can reach a class it does not name.

use super::{
    inheritance::{self, Extends},
    registration::SymbolAt,
    unity_storage::is_host_or_library,
};
use crate::wrappers;
use tsrs_ast::{Kind, Node, SymbolFlags};
use tsrs_checker::Checker;
use tsrs_core::P;
use typeudon_hir::{HashMap, HashSet};

pub struct Constructions {
    sites: HashMap<P<Node>, Vec<P<Node>>>,
    extended: HashSet<P<Node>>,
    /// False when a `new` or an `extends` clause reaches a class it does not name (`new this()`,
    /// `new` of a variable): any class of the program may then be built, by any arguments.
    pub complete: bool,
}

impl Constructions {
    /// Those of `nodes`, which are the whole program a consumer judges.
    pub fn collect(checker: &mut Checker, nodes: &[P<Node>]) -> Self {
        let mut constructions = Self {
            sites: HashMap::default(),
            extended: HashSet::default(),
            complete: true,
        };
        for &node in nodes {
            if node.kind() == Kind::NewExpression {
                let callee = node
                    .expression()
                    .map(|callee| wrappers::skip_outer_expressions(callee, wrappers::ANY));
                let symbol = callee
                    .filter(|callee| callee.kind() != Kind::ThisKeyword)
                    .and_then(|callee| checker.symbol_at(callee))
                    .map(|symbol| {
                        if symbol.flags().intersects(SymbolFlags::Alias) {
                            checker.get_aliased_symbol(symbol)
                        } else {
                            symbol
                        }
                    });
                match symbol.and_then(inheritance::declared_class) {
                    Some(class) => constructions.sites.entry(class).or_default().push(node),
                    None => constructions.complete &= is_library_constructor(symbol),
                }
            } else if node.kind() == Kind::ClassDeclaration || node.kind() == Kind::ClassExpression
            {
                match inheritance::extends(checker, node) {
                    Extends::Nothing => {}
                    Extends::Class(base) => {
                        constructions.extended.insert(base);
                    }
                    Extends::Other(symbol) => {
                        constructions.complete &= is_library_constructor(symbol);
                    }
                }
            }
        }
        constructions
    }

    /// Whether a `new` names `class`.
    pub fn builds(&self, class: P<Node>) -> bool {
        self.sites.contains_key(&class)
    }

    /// The `new` expressions that name `class`.
    pub fn sites(&self, class: P<Node>) -> &[P<Node>] {
        self.sites.get(&class).map_or(&[], Vec::as_slice)
    }

    /// Whether a class extends `class`, whose `super` call then builds it too.
    pub fn is_extended(&self, class: P<Node>) -> bool {
        self.extended.contains(&class)
    }
}

/// Whether `symbol` is a constructor the host or the default library declares. Why not any library
/// declaration: a member of a library type can hold a class of the program.
fn is_library_constructor(symbol: Option<P<tsrs_ast::Symbol>>) -> bool {
    symbol
        .and_then(|symbol| symbol.value_declaration())
        .is_some_and(|declaration| {
            (declaration.kind() == Kind::VariableDeclaration
                || declaration.kind() == Kind::ClassDeclaration)
                && is_host_or_library(declaration)
        })
}
