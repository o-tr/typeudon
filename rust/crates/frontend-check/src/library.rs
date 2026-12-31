//! The library declarations that the names of a program resolve to, asked of the checker once and
//! only when a pass needs the answer.
use crate::check::WrittenContext;
use crate::check::library_identity::{LibraryName, LibraryResolver};
use oxc_ast::ast::*;
use oxc_ast_visit::{Visit, walk};
use oxc_semantic::Scoping;
use std::cell::{OnceCell, RefCell};
use std::collections::HashMap;

/// The member names and the global references of one text, resolved on the first question.
pub struct Library<'s> {
    source: &'s str,
    /// The name written at each offset, as the program was parsed.
    starts: HashMap<u32, String>,
    resolver: OnceCell<Option<RefCell<LibraryResolver>>>,
    names: RefCell<HashMap<u32, Option<LibraryName>>>,
    /// The checker's libraries beyond the default ones that the text was written against.
    context: WrittenContext,
}

impl<'s> Library<'s> {
    /// The names of `program`, which was parsed from `source`.
    pub fn new(source: &'s str, program: &Program<'_>, scoping: &Scoping) -> Self {
        Self::in_context(source, program, scoping, WrittenContext::Default)
    }

    /// `new` for a text that a pass reads before the library lowerings of `context` have run, so
    /// that the names those lowerings admit resolve to their declarations.
    pub fn in_context(
        source: &'s str,
        program: &Program<'_>,
        scoping: &Scoping,
        context: WrittenContext,
    ) -> Self {
        struct Names<'p> {
            scoping: &'p Scoping,
            starts: Vec<(u32, String)>,
        }
        impl<'a> Visit<'a> for Names<'_> {
            fn visit_static_member_expression(&mut self, member: &StaticMemberExpression<'a>) {
                self.starts
                    .push((member.property.span.start, member.property.name.to_string()));
                walk::walk_static_member_expression(self, member);
            }
            fn visit_identifier_reference(&mut self, id: &IdentifierReference<'a>) {
                if id.reference_id.get().is_some_and(|reference| {
                    self.scoping.get_reference(reference).symbol_id().is_none()
                }) {
                    self.starts.push((id.span.start, id.name.to_string()));
                }
            }
        }
        let mut names = Names {
            scoping,
            starts: Vec::new(),
        };
        names.visit_program(program);
        Self {
            source,
            starts: names.starts.into_iter().collect(),
            resolver: OnceCell::new(),
            names: RefCell::new(HashMap::new()),
            context,
        }
    }

    /// A library that knows no name, for a pass that asks none.
    pub fn none() -> Library<'static> {
        Library {
            source: "",
            starts: HashMap::new(),
            resolver: OnceCell::new(),
            names: RefCell::new(HashMap::new()),
            context: WrittenContext::Default,
        }
    }

    fn at(&self, span: oxc_span::Span, written: &str) -> Option<LibraryName> {
        // A node that a rewrite built carries the offsets of the text it was parsed from, so the
        // name must be the one the program had at the offset.
        if self.starts.get(&span.start).map(String::as_str) != Some(written) {
            return None;
        }
        if let Some(known) = self.names.borrow().get(&span.start) {
            return known.clone();
        }
        let found = self
            .resolver
            .get_or_init(|| {
                LibraryResolver::with_libs(self.source, self.context.libraries()).map(RefCell::new)
            })
            .as_ref()
            .and_then(|resolver| resolver.borrow_mut().resolve(span.start));
        self.names.borrow_mut().insert(span.start, found.clone());
        found
    }

    /// The library declaration of the member name of a member expression.
    pub fn member(&self, member: &IdentifierName<'_>) -> Option<LibraryName> {
        self.at(member.span, member.name.as_str())
    }

    /// The library declaration of a reference that nothing in the program declares.
    pub fn global(&self, id: &IdentifierReference<'_>) -> Option<LibraryName> {
        self.at(id.span, id.name.as_str())
    }

    /// Whether the member name is `name` of `container` in the library.
    pub fn is_member(&self, member: &IdentifierName<'_>, container: &str, name: &str) -> bool {
        self.member(member)
            .is_some_and(|declared| declared.is(Some(container), name))
    }
}
