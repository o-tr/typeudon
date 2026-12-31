//! Retain the actual source proven direct execution sequence in the current AST.
use super::*;
use typeudon_frontend_registration::statement_order::{List, Position, StatementOrder};

pub(super) struct Inventory<'a> {
    wanted: HashSet<SourceSpan>,
    positions: HashMap<SourceSpan, Option<Position>>,
    order: StatementOrder,
    allocator: &'a Allocator,
    source: &'a str,
    complete: bool,
}

impl<'a> Inventory<'a> {
    pub fn new<'s>(
        allocator: &'a Allocator,
        source: &'a str,
        complete: bool,
        statements: impl Iterator<Item = &'s SourceSpan>,
    ) -> Self {
        Self {
            wanted: statements.copied().collect(),
            positions: HashMap::default(),
            order: StatementOrder::default(),
            allocator,
            source,
            complete,
        }
    }

    pub fn enabled(&self) -> bool {
        !self.wanted.is_empty()
    }

    pub fn enter_list(&mut self) -> List {
        self.order.enter_list()
    }

    pub fn statement(&mut self, list: List, ordinal: usize, statement: &Statement<'a>) {
        let span = statement.span();
        self.order.enter_statement(list, ordinal, span.start);
        let site = source_span(span);
        if self.wanted.contains(&site) {
            let position = super::super::retained_source::statement_matches(
                self.allocator,
                self.source,
                site,
                statement,
                self.complete,
            )
            .then(|| self.order.at_statement(span.start))
            .flatten();
            self.positions
                .entry(site)
                .and_modify(|previous| *previous = None)
                .or_insert(position);
        }
    }

    pub fn exit_list(&mut self, list: List) {
        self.order.exit_list(list);
    }

    pub fn authenticates(&self, statements: &[SourceSpan]) -> bool {
        let mut previous = None;
        for statement in statements {
            let Some(position) = self.positions.get(statement).copied().flatten() else {
                return false;
            };
            if previous.is_some_and(|prior| !self.order.direct_precedes(prior, position)) {
                return false;
            }
            previous = Some(position);
        }
        true
    }
}

/// Visits a statement list and, while an order is wanted, records where each statement stands.
pub fn visit_statements<'a, V: Visit<'a>>(
    visitor: &mut V,
    order: fn(&mut V) -> &mut Inventory<'a>,
    statements: &oxc_allocator::Vec<'a, Statement<'a>>,
) {
    if !order(visitor).enabled() {
        walk::walk_statements(visitor, statements);
        return;
    }
    let list = order(visitor).enter_list();
    for (ordinal, statement) in statements.iter().enumerate() {
        order(visitor).statement(list, ordinal, statement);
        visitor.visit_statement(statement);
    }
    order(visitor).exit_list(list);
}
