//! Rows of an array of array literals that nothing else can reach. For
//! `const grid = [[0, 0], [0, 0]]` that the escape analysis finds private and that nothing
//! replaces a row of, no row is replaced, shrunk or aliased: each keeps the length its literal gave
//! it, and every index below the outer length names a row. A grid that is built by pushing onto an
//! array literal is such a grid too: it has the rows `array_extents` proves wherever it is named,
//! of the length the pushed rows have. An array whose element type admits `null` is no grid. Which
//! arrays are private and what changes them is the escape analysis's question; this module follows
//! only the lengths.
use super::array_extents;
use crate::escape::{ArraySite, Escape, WriteKind};
use crate::hir::{
    visit::{self, Visit},
    *,
};
use std::cell::RefCell;
use typeudon_hir::definitions::Definitions;
use typeudon_hir::{HashMap, HashSet};

/// What a grid promises about the row it yields.
#[derive(Clone, Copy)]
pub struct Rows {
    /// The number of rows.
    pub count: usize,
    /// The length every row has at least.
    pub length: usize,
    /// Whether every row is dense: no cell is an unset presence flag. A row the backend allocates
    /// sparse is still a row of the promised count, but a read that skips the flag would turn an
    /// unset cell into the payload's default, so such a grid promises no length and no density.
    pub dense: bool,
}
#[derive(Default)]
pub struct Analysis {
    reads: HashMap<(ExprId, ExprId), Rows>,
    /// The length every row has at least, by the `grid[i]` expression.
    row_lengths: HashMap<ExprId, usize>,
    /// The `grid[i]` expressions, whose arrays never shrink.
    rows: HashSet<ExprId>,
    /// The mentions of a variable that holds rows, with the length every row has at least.
    row_variables: HashMap<ExprId, usize>,
    /// The mentions of row variables whose rows nothing stores into by index, which could
    /// otherwise leave a hole past the end of a row.
    hole_free_rows: HashSet<ExprId>,
}
impl Analysis {
    /// The rows promised by reading `array[index]`, when `array` is such a grid.
    pub fn rows_of(&self, array: ExprId, index: ExprId) -> Option<Rows> {
        self.reads.get(&(array, index)).copied()
    }
    /// The length the row named by this `grid[i]` expression has at least.
    pub fn row_length_at(&self, read: ExprId) -> Option<usize> {
        self.row_lengths.get(&read).copied()
    }
    /// Whether the expression is a row of such a grid, which keeps its length.
    pub fn is_row(&self, expression: ExprId) -> bool {
        self.rows.contains(&expression) || self.row_variables.contains_key(&expression)
    }
    /// Whether the row named by this mention of a row variable has no hole.
    pub fn row_variable_hole_free(&self, expression: ExprId) -> bool {
        self.hole_free_rows.contains(&expression)
    }
    /// The length the row named by this mention of a row variable has at least.
    pub fn row_variable_length(&self, expression: ExprId) -> Option<usize> {
        self.row_variables.get(&expression).copied()
    }
}

/// The unchanged locals that start as an array literal, and where each is named: the arrays a
/// grid is made of when pushes follow the literal.
#[derive(Default)]
struct Locals {
    literals: HashMap<BindingId, ExprId>,
    mentions: HashMap<BindingId, Vec<ExprId>>,
    /// The receivers of the `push` calls that put only arrays or locals into their array.
    array_pushes: HashSet<ExprId>,
}
impl Visit for Locals {
    fn expr(&mut self, expression: &Expr) {
        match &expression.kind {
            ExprKind::Local(binding) => {
                self.mentions
                    .entry(*binding)
                    .or_default()
                    .push(expression.id);
            }
            ExprKind::Call {
                target: CallTarget::Host(HostCall::ArrayPush),
                receiver: Some(receiver),
                arguments,
            } if arguments.iter().all(|argument| {
                matches!(
                    argument.kind,
                    ExprKind::Array { .. }
                        | ExprKind::Local(_)
                        | ExprKind::Call {
                            target: CallTarget::Host(HostCall::ArraySlice),
                            ..
                        }
                )
            }) =>
            {
                self.array_pushes.insert(receiver.id);
            }
            _ => {}
        }
        visit::walk_expr(self, expression);
    }
}
/// What an array this module can measure holds: how many cells, and whether a cell may be an
/// unset presence flag.
#[derive(Clone, Copy)]
struct Extent {
    count: usize,
    holey: bool,
}
/// An array literal: what is known of its items when it was met.
struct ArrayLiteral {
    /// Whether the element type admits `null`, so that a position below the length may name no row.
    null_rows: bool,
    /// Whether every item is an array literal that is not spread.
    array_items: bool,
    fixed: usize,
    /// An item that is `undefined`, or an array the backend allocates sparse.
    holey: bool,
    /// The arrays each spread copies, `None` for a spread of anything else.
    spreads: Option<Vec<Vec<ArraySite>>>,
}
/// The arrays that are built with a known length, and the questions asked of the escape analysis.
struct Solver<'a> {
    escape: &'a Escape,
    /// The array allocations the backend makes sparse: they may hold an absent cell.
    sparse: &'a HashSet<ExprId>,
    literals: HashMap<ExprId, ArrayLiteral>,
    /// The least length of an array literal that pushes follow, by what the flow of the program
    /// proves at each place the array is named.
    grown: HashMap<ExprId, usize>,
    /// The receivers of the pushes that put only arrays into their array.
    array_pushes: HashSet<ExprId>,
    /// The arrays a hole push is given, by the receiver of the push.
    holes: HashMap<ExprId, Vec<ArraySite>>,
    /// The whole copies of one array, with the arrays each copies.
    copies: HashMap<ExprId, Vec<ArraySite>>,
    extents: RefCell<HashMap<ExprId, Option<Extent>>>,
    /// The sites whose extent is being computed: a literal that spreads itself has none.
    pending: RefCell<HashSet<ExprId>>,
    grids: RefCell<HashMap<ExprId, Option<Rows>>>,
    /// The arrays that the grids this module accepts hold as rows.
    row_sites: HashSet<ExprId>,
}
impl Solver<'_> {
    fn extent(&self, site: ExprId) -> Option<Extent> {
        if let Some(known) = self.extents.borrow().get(&site) {
            return *known;
        }
        if !self.pending.borrow_mut().insert(site) {
            return None;
        }
        let found = self.measure(site);
        self.pending.borrow_mut().remove(&site);
        self.extents.borrow_mut().insert(site, found);
        found
    }
    fn measure(&self, site: ExprId) -> Option<Extent> {
        if let Some(sources) = self.copies.get(&site) {
            return self.copied(sources).map(|copied| Extent {
                count: copied.count,
                holey: copied.holey || self.sparse.contains(&site),
            });
        }
        let literal = self.literals.get(&site)?;
        let mut count = literal.fixed;
        let mut holey = literal.holey;
        for spread in literal.spreads.as_ref()? {
            let copied = self.copied(spread)?;
            holey |= copied.holey;
            count += copied.count;
        }
        count = count.max(self.grown.get(&site).copied().unwrap_or(0));
        Some(Extent { count, holey })
    }
    /// What a copy of the cells of these arrays holds at least: they keep their length, so the
    /// copy is not shorter than the shortest of them.
    fn copied(&self, sources: &[ArraySite]) -> Option<Extent> {
        let mut found = Extent {
            count: usize::MAX,
            holey: false,
        };
        for source in sources {
            if !source.writes.iter().all(Self::keeps_cells) {
                return None;
            }
            let extent = self.extent(source.expr)?;
            found.holey |= extent.holey;
            found.count = found.count.min(extent.count);
        }
        (found.count != usize::MAX).then_some(found)
    }
    /// A write that leaves the cells the array holds where they are: a store, or a push, which
    /// only lengthens it. Why a push is no change to a length bound: every extent is a least
    /// length that holds wherever the array is named, and an array that only grows keeps it.
    fn keeps_cells(write: &(ExprId, WriteKind)) -> bool {
        matches!(write.1, WriteKind::Store | WriteKind::Push)
    }
    /// A row that never shrinks.
    fn row(&self, site: &ArraySite) -> Option<Extent> {
        site.writes
            .iter()
            .all(Self::keeps_cells)
            .then(|| self.extent(site.expr))
            .flatten()
    }
    /// Whether a push puts an array into the grid at `site`: an item that is no array may be
    /// absent, which the held rows do not show.
    fn pushes_arrays(&self, receiver: ExprId) -> bool {
        // Why a hole push is no absent row: it leaves a hole only where the array it is given is
        // shorter than the loop took it to be or has an unset cell, which an array that never shrinks and holds no unset cell has not.
        self.array_pushes.contains(&receiver)
            || self.holes.get(&receiver).is_some_and(|sources| {
                sources.iter().all(|source| {
                    source.writes.iter().all(Self::keeps_cells)
                        && self.extent(source.expr).is_some_and(|extent| !extent.holey)
                })
            })
    }
    /// What the grid built at `site` promises, when it is one.
    fn grid(&self, site: &ArraySite) -> Option<Rows> {
        if let Some(known) = self.grids.borrow().get(&site.expr) {
            return *known;
        }
        // Why an answer before the measurement: a grid copied in a loop can be a copy of itself,
        // which then declines instead of being measured without end.
        self.grids.borrow_mut().insert(site.expr, None);
        let found = self.measure_grid(site);
        self.grids.borrow_mut().insert(site.expr, found);
        found
    }
    fn measure_grid(&self, site: &ArraySite) -> Option<Rows> {
        // A row put into a slot is one the grid holds, so the rows it holds are those the escape
        // analysis lists, whatever slot each is in.
        if !site.writes.iter().all(|write| {
            write.1 == WriteKind::Store || write.1 == WriteKind::Push && self.pushes_arrays(write.0)
        }) {
            return None;
        }
        // Why the type and not the items: a stored, pushed or returned `null` is no array, so the
        // held rows do not show it. A copy has no literal here: its sources are asked below.
        if self
            .literals
            .get(&site.expr)
            .is_some_and(|literal| literal.null_rows)
        {
            return None;
        }
        // Why a shape check besides the rows: an item that is no array literal may be absent,
        // which the held rows do not show.
        let shape = if let Some(sources) = self.copies.get(&site.expr) {
            // A copy of grids has the rows they have.
            sources.iter().all(|source| self.grid(source).is_some())
        } else {
            self.literals
                .get(&site.expr)
                .is_some_and(|literal| literal.array_items || self.grown.contains_key(&site.expr))
        };
        if !shape {
            return None;
        }
        // Why the grid itself has to be free of absent cells: a store past its end leaves a
        // position without a row, which the rows listed below do not show.
        let Extent { count, holey } = self.extent(site.expr)?;
        if holey {
            return None;
        }
        let rows = self.escape.element_arrays(site.expr)?;
        if rows.is_empty() || count == 0 {
            return None;
        }
        let mut length = usize::MAX;
        let mut dense = true;
        for row in &rows {
            let extent = self.row(row)?;
            dense &= !extent.holey;
            length = length.min(if extent.holey { 0 } else { extent.count });
        }
        Some(Rows {
            count,
            length,
            dense,
        })
    }
    /// What every grid `expr` can name promises together, and whether a row it names keeps being
    /// the same array: not when the grid can hold more than one array or a slot is stored into.
    fn grids_of(&self, function: FunctionId, expr: &Expr) -> Option<(Rows, bool)> {
        let sites = self.escape.private_arrays(function, expr)?;
        let fixed = sites.len() == 1
            && sites
                .iter()
                .all(|site| site.writes.iter().all(|write| write.1 != WriteKind::Store));
        let mut all: Option<Rows> = None;
        for site in &sites {
            let rows = self.grid(site)?;
            all = Some(match all {
                None => rows,
                Some(other) => Rows {
                    count: other.count.min(rows.count),
                    length: other.length.min(rows.length),
                    dense: other.dense && rows.dense,
                },
            });
        }
        Some((all?, fixed))
    }
    /// The length and density every row `expr` can name has, and whether something stores into one.
    fn rows_named(&self, function: FunctionId, expr: &Expr) -> Option<(usize, bool, bool)> {
        let sites = self.escape.private_arrays(function, expr)?;
        let mut length = usize::MAX;
        let (mut dense, mut stored) = (true, false);
        for site in &sites {
            let extent = self.row(site)?;
            if !self.row_sites.contains(&site.expr) {
                return None;
            }
            dense &= !extent.holey;
            stored |= site.writes.iter().any(|write| write.1 == WriteKind::Store);
            length = length.min(if extent.holey { 0 } else { extent.count });
        }
        Some((length, dense, stored))
    }
}
/// The array literals, with what is known of their items, and the maps and builders.
struct Collect<'a> {
    holes: HashMap<ExprId, Vec<ArraySite>>,
    escape: &'a Escape,
    sparse: &'a HashSet<ExprId>,
    function: FunctionId,
    literals: HashMap<ExprId, ArrayLiteral>,
    copies: HashMap<ExprId, Vec<ArraySite>>,
}
impl Visit for Collect<'_> {
    fn expr(&mut self, expression: &Expr) {
        if let ExprKind::Call {
            target: CallTarget::Host(HostCall::ArrayPushHole),
            receiver: Some(receiver),
            arguments,
        } = &expression.kind
            && let [source] = arguments.as_slice()
            && let Some(sources) = self.escape.private_arrays(self.function, source)
        {
            self.holes.insert(receiver.id, sources);
        }
        if let ExprKind::Call {
            target: CallTarget::Host(host),
            receiver: Some(receiver),
            arguments,
        } = &expression.kind
            && crate::array_kinds::copies_whole(host, arguments)
            && let Some(sources) = self.escape.private_arrays(self.function, receiver)
        {
            self.copies.insert(expression.id, sources);
        }
        if let ExprKind::Array { element, items } = &expression.kind {
            let mut found = ArrayLiteral {
                null_rows: element.null_payload(),
                array_items: !items.is_empty(),
                fixed: 0,
                holey: self.sparse.contains(&expression.id),
                spreads: Some(Vec::new()),
            };
            for item in items {
                match item {
                    ArrayItem::Element(cell) => {
                        found.fixed += 1;
                        found.holey |= matches!(cell.kind, ExprKind::Literal(Literal::Undefined));
                        found.array_items &= matches!(cell.kind, ExprKind::Array { .. });
                    }
                    ArrayItem::Spread(spread) => {
                        found.array_items = false;
                        match self.escape.private_arrays(self.function, spread) {
                            Some(sources) => {
                                if let Some(spreads) = &mut found.spreads {
                                    spreads.push(sources);
                                }
                            }
                            None => found.spreads = None,
                        }
                    }
                    ArrayItem::Guarded { .. } => {
                        found.array_items = false;
                        found.spreads = None;
                    }
                }
            }
            self.literals.insert(expression.id, found);
        }
        visit::walk_expr(self, expression);
    }
}
/// Every claim the analysis makes, from the expressions that name a grid or one of its rows.
struct Emit<'a> {
    solver: &'a Solver<'a>,
    function: FunctionId,
    analysis: Analysis,
}
impl Visit for Emit<'_> {
    fn expr(&mut self, expression: &Expr) {
        match &expression.kind {
            ExprKind::Index(typeudon_hir::IndexRead { array, index, .. }) => {
                if let Some((rows, fixed)) = self.solver.grids_of(self.function, array) {
                    self.analysis.reads.insert((array.id, index.id), rows);
                    self.analysis.row_lengths.insert(expression.id, rows.length);
                    if fixed {
                        self.analysis.rows.insert(expression.id);
                    }
                }
            }
            ExprKind::Local(_) | ExprKind::Module(_) => {
                if let Some((length, dense, stored)) =
                    self.solver.rows_named(self.function, expression)
                {
                    self.analysis.row_variables.insert(expression.id, length);
                    if dense && !stored {
                        self.analysis.hole_free_rows.insert(expression.id);
                    }
                }
            }
            _ => {}
        }
        visit::walk_expr(self, expression);
    }
}
/// The least length of each array literal bound to an immutable local that nothing else reaches:
/// the least of what the flow of the program proves where the local is named, leaving out the
/// pushes themselves, which run before the array has its length.
fn grown(
    locals: &Locals,
    escape: &Escape,
    extents: &array_extents::Analysis,
) -> HashMap<ExprId, usize> {
    let mut found = HashMap::default();
    for (binding, literal) in &locals.literals {
        let Some(site) = escape.private_array(*literal) else {
            continue;
        };
        let pushes: HashSet<ExprId> = site.writes.iter().map(|write| write.0).collect();
        let mut least: Option<u32> = None;
        let mut known = true;
        for mention in locals.mentions.get(binding).into_iter().flatten() {
            if pushes.contains(mention) {
                continue;
            }
            match extents.minimum(*mention, |_| 0) {
                Some(length) => least = Some(least.map_or(length, |old| old.min(length))),
                None => known = false,
            }
        }
        if let (true, Some(least)) = (known, least) {
            found.insert(*literal, least as usize);
        }
    }
    found
}
/// `sparse` is the set of array literals the backend allocates with room for absent cells.
pub fn analyze(
    program: &Program,
    sparse: &HashSet<ExprId>,
    escape: &Escape,
    extents: &array_extents::Analysis,
) -> Analysis {
    // Code outside any function names no function; only module and field initialisers.
    let outside = FunctionId(u32::MAX);
    let mut locals = Locals {
        literals: Definitions::of(program)
            .iter()
            .filter(|declaration| matches!(declaration.initializer.kind, ExprKind::Array { .. }))
            .map(|declaration| (declaration.binding.id, declaration.initializer.id))
            .collect(),
        ..Locals::default()
    };
    visit::program(&mut locals, program);
    let mut collect = Collect {
        holes: HashMap::default(),
        escape,
        sparse,
        function: outside,
        literals: HashMap::default(),
        copies: HashMap::default(),
    };
    visit::initializers(&mut collect, program);
    for function in program.functions.values() {
        collect.function = function.id;
        visit::function(&mut collect, function);
    }
    let mut solver = Solver {
        escape,
        sparse,
        literals: collect.literals,
        grown: grown(&locals, escape, extents),
        array_pushes: locals.array_pushes,
        holes: collect.holes,
        copies: collect.copies,
        extents: RefCell::default(),
        pending: RefCell::default(),
        grids: RefCell::default(),
        row_sites: HashSet::default(),
    };
    let mut candidates: Vec<ExprId> = solver
        .literals
        .iter()
        .filter(|(_, literal)| literal.array_items)
        .map(|(site, _)| *site)
        .chain(solver.grown.keys().copied())
        .chain(solver.copies.keys().copied())
        .collect();
    candidates.sort_by_key(|site| site.0);
    candidates.dedup();
    let mut rows = HashSet::default();
    for candidate in candidates {
        if let Some(site) = escape.private_array(candidate)
            && solver.grid(&site).is_some()
            && let Some(held) = escape.element_arrays(candidate)
        {
            rows.extend(held.iter().map(|row| row.expr));
        }
    }
    if rows.is_empty() {
        return Analysis::default();
    }
    solver.row_sites = rows;
    let mut emit = Emit {
        solver: &solver,
        function: outside,
        analysis: Analysis::default(),
    };
    visit::initializers(&mut emit, program);
    for function in program.functions.values() {
        emit.function = function.id;
        visit::function(&mut emit, function);
    }
    emit.analysis
}
