//! Structural statement-sequence facts for pre-check rewrites.
//!
//! A sibling earlier in the same sequence must complete before a later sibling (or a
//! descendant of it) is reached in the same execution scope. Source offsets alone do not
//! prove that: switch arms have separate entry points, and closures execute later.
//! Callers supply the AST visitor's positions and still prove that the binding initializes
//! in its statement and that the use executes in the appropriate scope.
use oxc_ast::ast::{ForStatementInit, ForStatementLeft, Statement, VariableDeclaration};
use oxc_semantic::{ScopeId, Scoping};
use oxc_syntax::scope::ScopeFlags;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Position(usize);

#[derive(Clone, Copy)]
pub struct List {
    id: usize,
    parent: Option<Position>,
}

struct Step {
    list: List,
    ordinal: usize,
    start: u32,
}

#[derive(Default)]
pub struct StatementOrder {
    steps: Vec<Step>,
    next_list: usize,
    current: Option<Position>,
}

impl StatementOrder {
    pub fn enter_list(&mut self) -> List {
        let id = self.next_list;
        self.next_list += 1;
        List {
            id,
            parent: self.current,
        }
    }

    pub fn enter_statement(&mut self, list: List, ordinal: usize, start: u32) -> Position {
        let position = Position(self.steps.len());
        self.current = Some(position);
        self.steps.push(Step {
            list,
            ordinal,
            start,
        });
        position
    }

    pub fn exit_list(&mut self, list: List) {
        self.current = list.parent;
    }

    pub fn current(&self) -> Option<Position> {
        self.current
    }

    /// The exact list member, not an unbraced child nested below the current statement.
    pub fn at_statement(&self, start: u32) -> Option<Position> {
        self.current.filter(|p| self.steps[p.0].start == start)
    }

    /// Compare a position with a statement in its enclosing sequence.
    pub fn relative_to(
        &self,
        statement: Position,
        mut position: Position,
    ) -> Option<std::cmp::Ordering> {
        let statement = &self.steps[statement.0];
        loop {
            let step = &self.steps[position.0];
            if step.list.id == statement.list.id {
                return Some(step.ordinal.cmp(&statement.ordinal));
            }
            position = step.list.parent?;
        }
    }

    pub fn precedes(&self, earlier: Position, later: Option<Position>) -> bool {
        later.and_then(|later| self.relative_to(earlier, later))
            == Some(std::cmp::Ordering::Greater)
    }

    /// Whether a later position is the same statement or nested in a statement list within it.
    /// A caller must separately prove that the initialization runs on entry to that statement.
    pub fn at_or_below(&self, earlier: Position, later: Position) -> bool {
        let mut current = Some(later);
        while let Some(position) = current {
            if earlier == position {
                return true;
            }
            current = self.steps[position.0].list.parent;
        }
        false
    }

    /// Exact direct siblings in one statement list, not a descendant position.
    pub fn direct_precedes(&self, earlier: Position, later: Position) -> bool {
        let a = &self.steps[earlier.0];
        let b = &self.steps[later.0];
        a.list.id == b.list.id && a.ordinal < b.ordinal
    }

    pub fn adjacent(&self, earlier: Position, later: Position) -> bool {
        let a = &self.steps[earlier.0];
        let b = &self.steps[later.0];
        a.list.id == b.list.id && b.ordinal == a.ordinal + 1
    }
}

/// A declaration evaluated as a statement or before a statement's other parts.
pub enum DeclarationEntry<'b, 'a> {
    Direct(&'b VariableDeclaration<'a>),
    Entry(&'b VariableDeclaration<'a>),
}

impl<'b, 'a> DeclarationEntry<'b, 'a> {
    pub fn declaration(self) -> &'b VariableDeclaration<'a> {
        match self {
            Self::Direct(declaration) | Self::Entry(declaration) => declaration,
        }
    }
}

/// The statement's own declaration, not an arbitrary declaration nested in a child.
/// A classic for-loop's initializer runs before its test, body and update.
pub fn initialized_declaration<'b, 'a>(
    statement: &'b Statement<'a>,
) -> Option<DeclarationEntry<'b, 'a>> {
    match statement {
        Statement::VariableDeclaration(declaration) => Some(DeclarationEntry::Direct(declaration)),
        Statement::ForStatement(statement) => match &statement.init {
            Some(ForStatementInit::VariableDeclaration(declaration)) => {
                Some(DeclarationEntry::Entry(declaration))
            }
            _ => None,
        },
        _ => None,
    }
}

/// A lexical iteration declaration initializes on entry to its body, after
/// evaluating the right-hand side. Assignment targets introduce no binding.
pub fn iteration_declaration<'b, 'a>(
    statement: &'b Statement<'a>,
    scoping: &Scoping,
) -> Option<(
    &'b Statement<'a>,
    crate::lexical_identity::LexicalDeclaration,
)> {
    let (left, body, scope) = match statement {
        Statement::ForInStatement(each) => (&each.left, &each.body, each.scope_id.get()?),
        Statement::ForOfStatement(each) => (&each.left, &each.body, each.scope_id.get()?),
        _ => return None,
    };
    let ForStatementLeft::VariableDeclaration(declaration) = left else {
        return None;
    };
    let [variable] = &declaration.declarations[..] else {
        return None;
    };
    let binding = crate::lexical_identity::LexicalDeclaration::of_variable(
        variable,
        declaration.kind,
        scope,
        scoping,
    )?;
    Some((body, binding))
}

/// The nearest context that executes independently of its lexical parent.
pub fn execution_scope(scoping: &Scoping, scope: ScopeId) -> ScopeId {
    scoping
        .scope_ancestors(scope)
        .find(|ancestor| {
            let flags = scoping.scope_flags(*ancestor);
            flags
                .intersects(ScopeFlags::Function | ScopeFlags::Arrow | ScopeFlags::ClassStaticBlock)
                || scoping.scope_parent_id(*ancestor).is_none()
        })
        .unwrap_or(scope)
}
