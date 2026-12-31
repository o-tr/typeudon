//! The names a program spells, read from its tree, for choosing names the program does not use.
//!
//! Why not search the text: an identifier written with an escape (`__Obj0` is `__Obj0`) is not
//! found by a substring search, so a text search refused every source holding an escape, even in an
//! unrelated string. The cooked names of the tree are what a generated name can collide with.
use oxc_ast::ast::*;
use oxc_ast_visit::{
    Visit,
    walk::{walk_binary_expression, walk_computed_member_expression, walk_property_key},
};
use std::collections::HashSet;

/// A prefilter that only skips work: whether `source` can spell the identifier `name`. A source that
/// holds a unicode escape (`\\u0053et` is `Set`) passes, because a text search does not see a name
/// written that way; every source a stage would act on therefore passes.
pub fn may_spell(source: &str, name: &str) -> bool {
    source.contains(name) || source.contains("\\u")
}

/// Every identifier of `program` (bindings, references, property names, labels, type names), by its
/// cooked spelling, and every string used as a property key (`{ "__f_a": 1 }`, `o["__f_a"]`, `"__f_a" in o`). String values and
/// template text are kept apart: they matter for choosing fresh names (`"__f_a" in o`) but never for a refusal.
pub struct SpelledNames {
    names: HashSet<String>,
    values: HashSet<String>,
}

impl SpelledNames {
    pub fn of(program: &Program<'_>) -> Self {
        let mut collector = Collector::default();
        collector.visit_program(program);
        Self {
            names: collector.names,
            values: collector.values,
        }
    }

    /// Whether `name` is spelled as an identifier or key, or as any string: a string can reach a
    /// member (`"__f_a" in o`), so a fresh name must avoid it too. For choosing names only.
    pub fn contains(&self, name: &str) -> bool {
        self.names.contains(name) || self.values.contains(name)
    }

    /// Whether some identifier or key (not a string value) starts with `prefix`; this decides a
    /// refusal, which a string value must not.
    pub fn any_identifier_with_prefix(&self, prefix: &str) -> bool {
        self.names.iter().any(|name| name.starts_with(prefix))
    }

    /// Whether an identifier, property name or string key spells one of `names`.
    pub fn spells_any(&self, names: &[&str]) -> bool {
        names.iter().any(|name| self.names.contains(*name))
    }

    /// Whether some name or string starts with `prefix`. For choosing names only.
    pub fn any_with_prefix(&self, prefix: &str) -> bool {
        self.any_identifier_with_prefix(prefix) || self.values.iter().any(|v| v.starts_with(prefix))
    }

    /// A prefix for generated names that no spelled name or string starts with: `stem_` when it
    /// is free, else the stem with a number (`__tu_brand_` then `__tu_brand1_`). Why chosen against
    /// the program and not refused: a generated name of the family must not meet a written one,
    /// and the program is free to spell any name it likes.
    pub fn fresh_prefix(&self, stem: &str) -> String {
        std::iter::once(format!("{stem}_"))
            .chain((1..).map(|n| format!("{stem}{n}_")))
            .find(|candidate| !self.any_with_prefix(candidate))
            .expect("some numbered prefix is unused")
    }
}

#[derive(Default)]
struct Collector {
    names: HashSet<String>,
    values: HashSet<String>,
}

impl<'a> Visit<'a> for Collector {
    fn visit_identifier_name(&mut self, it: &IdentifierName<'a>) {
        self.names.insert(it.name.to_string());
    }
    fn visit_identifier_reference(&mut self, it: &IdentifierReference<'a>) {
        self.names.insert(it.name.to_string());
    }
    fn visit_binding_identifier(&mut self, it: &BindingIdentifier<'a>) {
        self.names.insert(it.name.to_string());
    }
    fn visit_label_identifier(&mut self, it: &LabelIdentifier<'a>) {
        self.names.insert(it.name.to_string());
    }
    fn visit_jsx_identifier(&mut self, it: &JSXIdentifier<'a>) {
        self.names.insert(it.name.to_string());
    }
    fn visit_string_literal(&mut self, it: &StringLiteral<'a>) {
        if let Some(value) = it.value.as_str() {
            self.values.insert(value.to_owned());
        }
    }
    fn visit_template_element(&mut self, it: &TemplateElement<'a>) {
        if let Some(value) = it.value.cooked.as_ref().and_then(|c| c.as_str()) {
            self.values.insert(value.to_owned());
        }
    }
    fn visit_property_key(&mut self, it: &PropertyKey<'a>) {
        if let PropertyKey::StringLiteral(key) = it
            && let Some(value) = key.value.as_str()
        {
            self.names.insert(value.to_owned());
        }
        walk_property_key(self, it);
    }
    fn visit_binary_expression(&mut self, it: &BinaryExpression<'a>) {
        // `"key" in object` names a member as a computed read does.
        if it.operator == BinaryOperator::In
            && let Expression::StringLiteral(key) = &it.left
            && let Some(value) = key.value.as_str()
        {
            self.names.insert(value.to_owned());
        }
        walk_binary_expression(self, it);
    }
    fn visit_computed_member_expression(&mut self, it: &ComputedMemberExpression<'a>) {
        if let Expression::StringLiteral(key) = &it.expression
            && let Some(value) = key.value.as_str()
        {
            self.names.insert(value.to_owned());
        }
        walk_computed_member_expression(self, it);
    }
}
