//! Quoted-member and bracket-callee normalization in the syntax phase.
use crate::shared_parse::Syntax;
use crate::syntax_edits::Edits;
use oxc_ast::ast::*;
use oxc_ast_visit::{Visit, walk};
use oxc_span::GetSpan;
use oxc_syntax::identifier::is_identifier_name;
use std::collections::{HashMap, HashSet};

/// A class member written with a quoted identifier name (`static "f"`, `"g"() {}`) written as the
/// identifier. Why a stage of its own that runs first: the stages that convert function fields
/// and assigned methods look for identifier keys, and a rewrite after them is not seen by them.
/// Why an edit of the key's text and not a reprint: the name is padded with spaces to the width of
/// the quoted key, so every offset in the text stays the author's.
/// Why only a method of kind `Method`: a quoted non-static `"constructor"` is the constructor
/// itself, which the parser marks as such. `__proto__` is an ordinary member of a class body.
/// A space ahead of the name keeps a modifier written against the quote (`static"f"`) a modifier.
pub fn collect_unquoted(syntax: &Syntax<'_>, edits: &mut Edits) {
    let mut unquote = Unquote { keys: Vec::new() };
    unquote.visit_program(&syntax.program);
    for (start, end, name) in unquote.keys {
        edits.replace(
            start..end,
            format!(" {name}{}", " ".repeat(end - start - name.len() - 1)),
        );
    }
}

/// A call of a member spelled with a literal key (`items["map"](f)`) written as the dot call.
/// Why in the syntax phase: the checker's registrations, the rewriting stages and the lowering
/// each match a property access callee, and the two spellings name one member and pass one
/// receiver. Why calls only: the other accesses are rewritten from the checker's constant keys.
/// The brackets and quotes are replaced one by one, so the name and every line stay in place.
pub fn collect_called(syntax: &Syntax<'_>, edits: &mut Edits) {
    let mut hidden = Hidden::default();
    hidden.visit_program(&syntax.program);
    let mut declaring = HashMap::new();
    Declaring(&mut declaring).visit_program(&syntax.program);
    let mut calls = BracketCalls {
        source: syntax.program.source_text,
        comments: &syntax.program.comments,
        edits,
        hidden,
        declaring,
        class: None,
    };
    calls.visit_program(&syntax.program);
}

struct BracketCalls<'s, 'e> {
    source: &'s str,
    comments: &'s [Comment],
    edits: &'e mut Edits,
    /// The members some class declares `private` or `protected`.
    hidden: Hidden<'s>,
    /// How many classes declare each of them.
    declaring: HashMap<&'s str, usize>,
    /// The innermost class around the current position: its name and the hidden members it
    /// declares itself.
    class: Option<(Option<&'s str>, Hidden<'s>)>,
}

/// Counts, for each `private` or `protected` name, the classes that declare it.
struct Declaring<'m, 'a>(&'m mut HashMap<&'a str, usize>);

impl<'a> Visit<'a> for Declaring<'_, 'a> {
    fn visit_class(&mut self, class: &Class<'a>) {
        let mut own = Hidden::default();
        own.visit_class_body(&class.body);
        for name in own.private.union(&own.protected) {
            *self.0.entry(*name).or_default() += 1;
        }
        walk::walk_class(self, class);
    }
}

/// The `private` and `protected` member names of the classes visited.
#[derive(Default)]
struct Hidden<'a> {
    private: HashSet<&'a str>,
    protected: HashSet<&'a str>,
}

impl<'a> Hidden<'a> {
    fn add(&mut self, name: &'a str, accessibility: Option<TSAccessibility>) {
        match accessibility {
            Some(TSAccessibility::Private) => self.private.insert(name),
            Some(TSAccessibility::Protected) => self.protected.insert(name),
            _ => return,
        };
    }

    fn member(&mut self, key: &PropertyKey<'a>, accessibility: Option<TSAccessibility>) {
        let name = match key {
            PropertyKey::StaticIdentifier(name) => Some(name.name.as_str()),
            PropertyKey::StringLiteral(literal) => literal.value.as_str(),
            _ => None,
        };
        if let Some(name) = name {
            self.add(name, accessibility);
        }
    }
}

impl<'a> Visit<'a> for Hidden<'a> {
    fn visit_method_definition(&mut self, method: &MethodDefinition<'a>) {
        self.member(&method.key, method.accessibility);
        walk::walk_method_definition(self, method);
    }

    fn visit_property_definition(&mut self, property: &PropertyDefinition<'a>) {
        self.member(&property.key, property.accessibility);
        walk::walk_property_definition(self, property);
    }

    fn visit_formal_parameter(&mut self, parameter: &FormalParameter<'a>) {
        if let BindingPattern::BindingIdentifier(name) = &parameter.pattern {
            self.add(name.name.as_str(), parameter.accessibility);
        }
        walk::walk_formal_parameter(self, parameter);
    }
}

impl<'s> BracketCalls<'s, '_> {
    /// Whether `object.name` type-checks wherever `object["name"]` does: brackets reach a
    /// `private` or `protected` member that a dot may not.
    fn dot_reaches(&self, object: &Expression<'_>, name: &str) -> bool {
        let private = self.hidden.private.contains(name);
        if !private && !self.hidden.protected.contains(name) {
            return true;
        }
        let Some((class, own)) = &self.class else {
            return false;
        };
        let declared = own.private.contains(name) || own.protected.contains(name);
        match object {
            // A `protected` member is open to `this` in every class that inherits it.
            Expression::ThisExpression(_) | Expression::Super(_) => declared || !private,
            Expression::Identifier(id) if *class == Some(id.name.as_str()) => declared,
            // Where one class alone hides the name, an instance that hides it is one of that
            // class, inside which a dot reaches it.
            _ => declared && self.declaring.get(name) == Some(&1),
        }
    }

    fn rewrite(&mut self, member: &ComputedMemberExpression<'_>) {
        let name = match &member.expression {
            Expression::StringLiteral(literal) => literal.value.as_str(),
            Expression::TemplateLiteral(template) => {
                template.single_quasi().and_then(|quasi| quasi.as_str())
            }
            _ => None,
        };
        // `1.name` would read the dot as the number's own.
        if matches!(member.object, Expression::NumericLiteral(_)) {
            return;
        }
        let key = member.expression.span();
        let (start, end) = (key.start as usize, key.end as usize);
        let Some(name) = name.filter(|name| is_identifier_name(name)) else {
            return;
        };
        // An escaped spelling is written as the name it denotes, padded to the width it had. A
        // line continuation in it would move the lines below.
        let spelled = &self.source[start + 1..end - 1];
        if spelled.len() < name.len() || spelled.contains(['\n', '\r', '\u{2028}', '\u{2029}']) {
            return;
        }
        if !self.dot_reaches(&member.object, name) {
            return;
        }
        let close = member.span.end as usize - 1;
        // Why not the last `[` as text: a comment between the brackets may hold one.
        let comments = self.comments;
        let commented = |at: usize| {
            comments.iter().any(|comment| {
                (comment.span.start as usize..comment.span.end as usize).contains(&at)
            })
        };
        let Some(open) = self.source[..start]
            .rmatch_indices('[')
            .map(|(at, _)| at)
            .find(|at| !commented(*at))
        else {
            return;
        };
        // `?.` already stands before the bracket of an optional access.
        let dot = if member.optional { " " } else { "." };
        self.edits.replace(open..open + 1, dot.to_owned());
        self.edits.blank(close);
        let padding = " ".repeat(end - start - name.len());
        self.edits.replace(start..end, format!("{name}{padding}"));
    }
}

impl<'a: 's, 's> Visit<'a> for BracketCalls<'s, '_> {
    fn visit_class(&mut self, class: &Class<'a>) {
        let mut own = Hidden::default();
        own.visit_class_body(&class.body);
        let name = class.id.as_ref().map(|id| id.name.as_str());
        let outer = self.class.replace((name, own));
        walk::walk_class(self, class);
        self.class = outer;
    }

    fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
        if let Expression::ComputedMemberExpression(member) = call.callee.without_parentheses() {
            self.rewrite(member);
        }
        walk::walk_call_expression(self, call);
    }
}

struct Unquote<'a> {
    /// The span of each quoted key and the identifier name it is.
    keys: Vec<(usize, usize, &'a str)>,
}

impl<'a> Unquote<'a> {
    fn member(&mut self, key: &PropertyKey<'a>, computed: bool) {
        if computed {
            return;
        }
        let PropertyKey::StringLiteral(literal) = key else {
            return;
        };
        // The padding is counted in bytes, as the offsets that stay the author's are, so a name
        // that is not ASCII is written like any other.
        if let Some(name) = literal.value.as_str()
            && is_identifier_name(name)
        {
            self.keys
                .push((literal.span.start as usize, literal.span.end as usize, name));
        }
    }
}

impl<'a> Visit<'a> for Unquote<'a> {
    fn visit_property_definition(&mut self, property: &PropertyDefinition<'a>) {
        self.member(&property.key, property.computed);
        walk::walk_property_definition(self, property);
    }

    fn visit_method_definition(&mut self, method: &MethodDefinition<'a>) {
        if method.kind == MethodDefinitionKind::Method {
            self.member(&method.key, method.computed);
        }
        walk::walk_method_definition(self, method);
    }
}
