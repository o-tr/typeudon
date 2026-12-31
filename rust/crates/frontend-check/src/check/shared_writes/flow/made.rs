//! What holds an instance of a class as it is made, for the proof of who holds an object
//! ([`whole`]): the `new` expressions that [`Constructions`] lists, and `this` in the code that runs
//! on it. A class that is also handed out as a value answers nothing.
//!
//! [`Constructions`]: crate::check::constructions::Constructions

use super::*;
use crate::check::inheritance::{self, Extends};

/// The `new` expressions that make an instance of one class itself.
pub type News = Vec<P<Node>>;

impl Flow<'_> {
    /// `class` and the classes below it, where `new` by name is all that makes their instances.
    pub(super) fn made_below(&mut self, class: P<Node>) -> Option<Vec<P<Node>>> {
        if let Some(known) = self.index().below.get(&class) {
            return known.clone();
        }
        let below = self.find_below(class);
        if let Some(index) = &mut self.index {
            index.below.insert(class, below.clone());
        }
        below
    }

    fn find_below(&mut self, class: P<Node>) -> Option<Vec<P<Node>>> {
        let mut classes: Vec<_> = inheritance::below(self.checker, self.nodes, class)
            .into_iter()
            .collect();
        classes.sort_by_key(|class| class.pos());
        classes.insert(0, class);
        for &class in &classes {
            self.news(class)?;
        }
        Some(classes)
    }

    /// Every expression that holds an instance of `class` itself as it is made: the `new`
    /// expressions, and `this` of the code that runs on it.
    pub(super) fn instance_holders(&mut self, class: P<Node>) -> Option<Vec<P<Node>>> {
        let mut holders = self.news(class)?;
        for class in inheritance::chain(self.checker, class) {
            holders.extend(self.index().instance_this.get(&class).into_iter().flatten());
        }
        Some(holders)
    }

    pub(super) fn news(&mut self, class: P<Node>) -> Option<News> {
        if let Some(known) = self.index().news.get(&class) {
            return known.clone();
        }
        let news = self.find_news(class);
        if let Some(index) = &mut self.index {
            index.news.insert(class, news.clone());
        }
        news
    }

    fn find_news(&mut self, class: P<Node>) -> Option<News> {
        // Why: an incomplete list leaves a `new` or an `extends` that can reach this class.
        if !self.index().constructions.as_ref()?.complete {
            return None;
        }
        let chain = inheritance::chain(self.checker, class);
        // Why: a base that no class declaration spells runs code of its own on the instance.
        if chain.iter().any(|&each| !self.is_plain_class(each))
            || chain
                .last()
                .is_some_and(|&last| inheritance::extends(self.checker, last) != Extends::Nothing)
            // Why: `instance.constructor` makes another instance under no name of its class.
            || self.index().members.contains_key("constructor")
        {
            return None;
        }
        // Why: `this` of a static member is the class, and can make an instance of it.
        for &each in &chain {
            let uses = self
                .index()
                .class_this
                .get(&each)
                .cloned()
                .unwrap_or_default();
            if !uses.into_iter().all(|used| self.reads_static(used)) {
                return None;
            }
        }
        let symbol = self.checker.symbol_at(class.name()?)?;
        let uses = self.index().uses.get(&symbol).cloned().unwrap_or_default();
        for used in uses {
            if !tsrs_ast::is_expression_node(used) {
                continue;
            }
            let parent = used.parent()?;
            if parent.kind() == Kind::ExpressionWithTypeArguments {
                let owner = parent.parent().and_then(|clause| clause.parent())?;
                // Why not a class expression: its instances are not listed.
                if owner.kind() != Kind::ClassDeclaration {
                    return None;
                }
                continue;
            }
            match sink(used) {
                Sink::Callee(call) if call.kind() == Kind::NewExpression => {}
                Sink::Member(_) if self.reads_static(used) => {}
                _ if is_instance_tester(used) => {}
                _ => return None,
            }
        }
        Some(self.index().constructions.as_ref()?.sites(class).to_vec())
    }

    /// A class of this program that no decorator hands to other code.
    fn is_plain_class(&self, class: P<Node>) -> bool {
        class.kind() == Kind::ClassDeclaration
            && self.own_code(class)
            && class.decorators().is_empty()
            && class
                .members()
                .iter()
                .all(|member| member.decorators().is_empty())
    }

    /// Whether `holder`, which names a class, only reads a static member that a class of the
    /// program declares. Why not any member: `bind` answers another constructor, and `prototype`
    /// an object with every method.
    fn reads_static(&mut self, holder: P<Node>) -> bool {
        let Sink::Member(access) = sink(holder) else {
            return false;
        };
        let ty = self.checker.get_type_at_location(holder);
        let name = access.as_property_access_expression().name().text();
        let Some(property) = self.checker.get_property_of_type_exported(ty, name) else {
            return false;
        };
        let declarations = property.declarations();
        if declarations.is_empty()
            || !declarations.iter().all(|declaration| {
                self.declared.contains(declaration) && tsrs_ast::has_static_modifier(*declaration)
            })
        {
            return false;
        }
        // Keep even a detached read. A later indirect call has no named call site.
        let Some(index) = &mut self.index else {
            return false;
        };
        for &declaration in declarations {
            index
                .static_reads
                .entry(declaration)
                .or_default()
                .insert(access);
        }
        true
    }
}

/// Whether `node` is the right side of an `instanceof`.
fn is_instance_tester(node: P<Node>) -> bool {
    node.parent().is_some_and(|parent| {
        parent.kind() == Kind::BinaryExpression && {
            let binary = parent.as_binary_expression();
            binary.operator_token().kind() == Kind::InstanceOfKeyword && binary.right() == node
        }
    })
}
