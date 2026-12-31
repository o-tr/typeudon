use super::{Index, Repeated, Role, Site, WriteKind};
use crate::{BindingId, ExprId, HashMap, HashSet};

/// The exact original local uses a transformation has proved it will replace.
///
/// The client identifies only expressions and writes it has actually proved rewritable. This
/// joins those sites to the shared immutable index; it neither proves that a rewrite is safe nor
/// treats unknown spans or implicit captures as covered. Never reuse after modifying the program.
pub struct LocalUseCoverage<'i, 'p> {
    index: &'i Index<'p>,
    bindings: HashSet<BindingId>,
    reads: Vec<(u32, ExprId)>,
    covered: HashSet<ExprId>,
    writes: HashMap<BindingId, HashMap<Site, WriteKind>>,
    duplicate_writes: HashSet<BindingId>,
}

impl<'i, 'p> LocalUseCoverage<'i, 'p> {
    pub fn new(index: &'i Index<'p>, bindings: impl IntoIterator<Item = BindingId>) -> Self {
        let bindings: HashSet<_> = bindings.into_iter().collect();
        let mut reads = Vec::new();
        for &binding in &bindings {
            for read in &index.mentions(binding).reads {
                let span = index.expr_span(read.expr);
                if !span.is_unknown() && !matches!(read.role, Role::Captured) {
                    reads.push((span.start(), read.expr));
                }
            }
        }
        reads.sort_unstable_by_key(|entry| entry.0);
        Self {
            index,
            bindings,
            reads,
            covered: HashSet::default(),
            writes: HashMap::default(),
            duplicate_writes: index
                .repeated()
                .iter()
                .filter_map(|site| match site {
                    Repeated::Binding(binding) => Some(*binding),
                    _ => None,
                })
                .collect(),
        }
    }

    fn read_range(&self, expr: ExprId) -> std::ops::Range<usize> {
        let span = self.index.expr_span(expr);
        if span.is_unknown() {
            return 0..0;
        }
        self.reads.partition_point(|entry| entry.0 < span.start())
            ..self.reads.partition_point(|entry| entry.0 < span.end())
    }

    /// Whether the expression may contain a candidate's explicit read. Unknown spans must
    /// not be used to skip the client's evaluation proof.
    pub fn has_read_in(&self, expr: ExprId) -> bool {
        self.index.expr_span(expr).is_unknown() || !self.read_range(expr).is_empty()
    }

    /// Cover explicit reads in a complete expression which the client has proved it replaces.
    pub fn cover_expression(&mut self, expr: ExprId) {
        let range = self.read_range(expr);
        self.covered
            .extend(self.reads[range].iter().map(|entry| entry.1));
    }

    /// Cover one original write of the precise kind established by the rewrite.
    pub fn cover_write(&mut self, binding: BindingId, site: Site, kind: WriteKind) {
        if !self.bindings.contains(&binding) {
            return;
        }
        let known = match site {
            Site::Expr(expr) => !self.index.expr_span(expr).is_unknown(),
            Site::Stmt(stmt) => !self.index.stmt_span(stmt).is_unknown(),
            Site::Binding(_) => false,
        };
        if !known
            || self
                .writes
                .entry(binding)
                .or_default()
                .insert(site, kind)
                .is_some()
        {
            self.duplicate_writes.insert(binding);
        }
    }

    /// Every explicit read and write must be covered, including exactly one declaration write.
    pub fn covers_local(&self, binding: BindingId) -> bool {
        let mentions = self.index.mentions(binding);
        if !self.bindings.contains(&binding)
            || self.duplicate_writes.contains(&binding)
            || mentions.reads.iter().any(|read| {
                matches!(read.role, Role::Captured)
                    || self.index.expr_span(read.expr).is_unknown()
                    || !self.covered.contains(&read.expr)
            })
        {
            return false;
        }
        let Some(writes) = self.writes.get(&binding) else {
            return false;
        };
        writes.len() == mentions.writes.len()
            && mentions
                .writes
                .iter()
                .filter(|write| write.kind == WriteKind::Initialiser)
                .count()
                == 1
            && mentions
                .writes
                .iter()
                .all(|write| writes.get(&write.site) == Some(&write.kind))
    }
}
