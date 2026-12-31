//! The expressions an array element can come from, for the value sets that certify an exhaustive
//! `switch` (`completion_flow`). Which arrays an expression names, and what writes them, is the
//! answer of `escape`.
use crate::array_kinds::{CopySources, Kinds, copy_sources};
use crate::completion_flow::{self, Elements, ValueSources};
use crate::escape::{Escape, WriteKind};
use crate::hir::{visit, *};
use crate::refine;
use std::sync::Arc;
use typeudon_hir::{HashMap, HashSet, flow};

/// `completion_flow::exhaustive_switches` with the stored values of `program`, which are
/// collected only where the values without them leave some `switch` unproved.
pub(crate) fn exhaustive_switches(answers: &flow::Answers<'_>) -> Arc<ExhaustiveSwitches> {
    answers.of(|answers| {
        let program = answers.program();
        let (found, unproved) = completion_flow::exhaustive_switches(program, None);
        if !unproved {
            return ExhaustiveSwitches(found);
        }
        let escape = Escape::whole_program(program);
        let arrays = arrays(answers, &escape);
        ExhaustiveSwitches(completion_flow::exhaustive_switches(program, Some(&arrays)).0)
    })
}

/// The answer of [`exhaustive_switches`].
pub(crate) struct ExhaustiveSwitches(pub(crate) HashSet<StmtId>);

/// The expressions of `program` that only give ASCII text, which its case conversions ask about.
/// Empty without one. `escape` is `Escape::whole_program` of `program`.
pub fn ascii_strings(answers: &flow::Answers<'_>, escape: &Escape) -> HashSet<ExprId> {
    #[derive(Default)]
    struct Converts(bool);
    impl visit::Visit for Converts {
        fn expr(&mut self, expr: &Expr) {
            self.0 |= matches!(
                expr.kind,
                ExprKind::Call {
                    target: CallTarget::Host(HostCall::StringTransform(
                        StringTransform::Lowercase | StringTransform::Uppercase
                    )),
                    ..
                }
            );
            visit::walk_expr(self, expr);
        }
    }
    let program = answers.program();
    let mut converts = Converts::default();
    visit::program(&mut converts, program);
    if !converts.0 {
        return HashSet::default();
    }
    completion_flow::ascii_strings(program, &arrays(answers, escape))
}

/// How `program` builds and fills its arrays.
fn arrays<'p>(answers: &flow::Answers<'p>, escape: &'p Escape) -> Arrays<'p> {
    let program = answers.program();
    let stores = Stores::of(program, false);
    let (not_undefined, not_null) = refine::stored_values(answers).never_absent_values();
    Arrays {
        escape,
        stores,
        not_undefined,
        not_null,
    }
}

/// `completion_flow::certified_ends` with the array elements of `program`.
pub fn certified_ends(
    program: &Program,
    nonreturning: &HashSet<FunctionId>,
    assumed_ends: &HashSet<StmtId>,
) -> HashSet<StmtId> {
    let escape = Escape::whole_program(program);
    let answers = flow::Answers::new(program);
    let arrays = arrays(&answers, &escape);
    completion_flow::certified_ends(program, nonreturning, assumed_ends, &arrays)
}

/// The actual nonempty stored sources of a private indexed read. The
/// allocation/write census is shared by runtime reachability and store-value
/// presence; neither can turn it into a density or read coverage assertion.
pub(crate) struct IndexSources(Vec<(ExprId, Vec<ExprId>)>);

impl IndexSources {
    pub(crate) fn of(program: &Program) -> Self {
        let mut stores = Stores::of(program, true);
        let reads = stores.reads.take().unwrap_or_default();
        if reads.is_empty() {
            return Self(Vec::new());
        }
        let escape = Escape::whole_program(program);
        let arrays = Arrays {
            escape: &escape,
            stores,
            not_undefined: HashSet::default(),
            not_null: HashSet::default(),
        };
        Self(
            reads
                .into_iter()
                .filter_map(|(function, read, array)| {
                    let sources = arrays.elements(function, array)?;
                    // An empty array provides no positive value-origin witness.
                    (!sources.values.is_empty())
                        .then(|| (read, sources.values.iter().map(|value| value.id).collect()))
                })
                .collect(),
        )
    }

    /// An index cannot give null when every possible stored source has an
    /// actual non-null receipt. Undefined (including holes) stays possible.
    pub(crate) fn non_null_indices(&self, settled: &refine::Analysis) -> HashSet<ExprId> {
        self.0
            .iter()
            .filter_map(|(read, sources)| {
                sources
                    .iter()
                    .all(|&value| settled.never_null_value(value))
                    .then_some(*read)
            })
            .collect()
    }
}

/// How the program builds its arrays, and what each operand of a change stores.
struct Stores<'p> {
    function: Option<FunctionId>,
    reads: Option<Vec<(FunctionId, ExprId, &'p Expr)>>,
    kinds: Kinds,
    builds: HashMap<ExprId, Build<'p>>,
    /// By the array operand of `a[i] = v`; `None` for a compound store.
    indexed: HashMap<ExprId, Option<&'p Expr>>,
    /// By the receiver of a host call, every argument.
    arguments: HashMap<ExprId, &'p [Expr]>,
    /// By the receiver of a `map` that leaves a position empty, the array it maps.
    holes: HashMap<ExprId, (Option<FunctionId>, &'p Expr)>,
}

/// What a new array starts with. The copied arrays are read in the function that holds them,
/// which is `None` outside one.
enum Build<'p> {
    Literal(Option<FunctionId>, &'p [ArrayItem]),
    /// A copying call: the arrays and the single elements copied in.
    Copy(Option<FunctionId>, CopySources<'p>),
    /// `new Array(length)`.
    Empty,
}

impl<'p> Stores<'p> {
    fn of(program: &'p Program, collect_reads: bool) -> Self {
        let mut stores = Stores {
            function: None,
            reads: collect_reads.then(Vec::new),
            kinds: Kinds::new(program),
            builds: HashMap::default(),
            indexed: HashMap::default(),
            arguments: HashMap::default(),
            holes: HashMap::default(),
        };
        for value in
            visit::entry_initializers(program).filter_map(visit::EntryInitializer::expression)
        {
            stores.walk(visit::Child::Expr(value));
        }
        for function in program.functions.values() {
            stores.function = Some(function.id);
            for value in visit::function_initializers(function) {
                stores.walk(visit::Child::Expr(value));
            }
            for statement in &function.body.statements {
                stores.walk(visit::Child::Stmt(statement));
            }
        }
        stores
    }

    fn walk(&mut self, child: visit::Child<'p>) {
        match child {
            visit::Child::Stmt(statement) => {
                visit::for_each_stmt_child(statement, |child| self.walk(child));
            }
            visit::Child::Expr(expr) => {
                self.expression(expr);
                visit::for_each_expr_child(expr, |child| self.walk(child));
            }
            visit::Child::Place(place) => {
                visit::for_each_place_child(place, |child| self.walk(child));
            }
        }
    }

    fn expression(&mut self, expr: &'p Expr) {
        match &expr.kind {
            ExprKind::Index(IndexRead { array, .. }) => {
                if let (Some(function), Some(reads)) = (self.function, &mut self.reads) {
                    reads.push((function, expr.id, array));
                }
            }
            ExprKind::Array { items, .. } => {
                self.builds
                    .insert(expr.id, Build::Literal(self.function, items));
            }
            ExprKind::New {
                target: NewTarget::Array(_),
                arguments,
            } if arguments.len() == 1 => {
                self.builds.insert(expr.id, Build::Empty);
            }
            ExprKind::Assign {
                operator,
                target: Place::Index { array, .. },
                value,
            } => {
                let stored = (*operator == AssignmentOperator::Assign).then_some(&**value);
                self.indexed.insert(array.id, stored);
            }
            ExprKind::Update {
                target: Place::Index { array, .. },
                ..
            } => {
                self.indexed.insert(array.id, None);
            }
            ExprKind::Call {
                target: CallTarget::Host(host),
                receiver: Some(receiver),
                arguments,
            } => match host {
                // Its operand is the array that lacks the position, not a stored value.
                HostCall::ArrayPushHole => {
                    if let [source] = &**arguments {
                        self.holes.insert(receiver.id, (self.function, source));
                    }
                    self.arguments.insert(receiver.id, arguments);
                }
                host => {
                    if let Some(sources) = copy_sources(&self.kinds, host, receiver, arguments) {
                        let build = Build::Copy(self.function, sources);
                        self.builds.insert(expr.id, build);
                    }
                    self.arguments.insert(receiver.id, arguments);
                }
            },
            _ => {}
        }
    }
}

struct Arrays<'p> {
    escape: &'p Escape,
    stores: Stores<'p>,
    not_undefined: HashSet<ExprId>,
    not_null: HashSet<ExprId>,
}

impl<'p> Arrays<'p> {
    /// Adds to `elements` what the arrays that `array` names can hold. `built` holds the
    /// allocations already added to `elements`, which a copy of a copy of itself reaches again,
    /// and `mapped` the appends of a `map` whose source is already read.
    fn collect(
        &self,
        function: FunctionId,
        array: &Expr,
        built: &mut HashSet<ExprId>,
        mapped: &mut HashSet<ExprId>,
        elements: &mut Elements<'p>,
    ) -> Option<()> {
        for site in self.escape.private_arrays(function, array)? {
            if !built.insert(site.expr) {
                continue;
            }
            match self.stores.builds.get(&site.expr)? {
                &Build::Literal(function, items) => {
                    for item in items {
                        match item {
                            ArrayItem::Element(value) => elements.values.push(value),
                            ArrayItem::Spread(source) => {
                                self.copy(function?, source, built, mapped, elements)?;
                            }
                            ArrayItem::Guarded { value, .. } => {
                                elements.values.push(value);
                                elements.holes = true;
                            }
                        }
                    }
                }
                Build::Copy(function, sources) => {
                    elements.values.extend(sources.appended());
                    for source in &sources.arrays {
                        self.copy((*function)?, source, built, mapped, elements)?;
                    }
                }
                Build::Empty => elements.holes = true,
            }
            for (operand, kind) in site.writes {
                match kind {
                    // A store past the end leaves the positions before it empty.
                    WriteKind::Store => {
                        elements.holes = true;
                        elements.values.push((*self.stores.indexed.get(&operand)?)?);
                    }
                    // `map` leaves a position empty where its source has no element, or an
                    // `undefined` one.
                    WriteKind::Push if self.stores.holes.contains_key(&operand) => {
                        let (function, source) = self.stores.holes[&operand];
                        if mapped.insert(operand) {
                            // Why its own `built`: what the source holds goes to `lacking`, so
                            // a copy of the same array still has to add it to `elements`.
                            let mut lacked = Elements::default();
                            let mut read = HashSet::default();
                            self.copy(function?, source, &mut read, mapped, &mut lacked)?;
                            elements.holes |= lacked.holes || lacked.shrinks;
                            elements.lacking.extend(lacked.values);
                            elements.lacking.extend(lacked.lacking);
                        }
                    }
                    // Why every argument, positions and counts of `splice` included: a value too
                    // many only widens the set. A call without arguments stores nothing.
                    WriteKind::Push | WriteKind::Shrink => {
                        elements.shrinks |= kind == WriteKind::Shrink;
                        elements
                            .values
                            .extend(*self.stores.arguments.get(&operand)?);
                    }
                    // `fill` stores its first operand; the others are positions.
                    WriteKind::Fill => {
                        elements
                            .values
                            .push(self.stores.arguments.get(&operand)?.first()?);
                    }
                    WriteKind::Unknown => return None,
                }
            }
        }
        Some(())
    }

    /// `collect` for a value that is read or copied. Why it must name an array: a value that
    /// names none, such as the characters of a String, holds elements no write shows.
    fn copy(
        &self,
        function: FunctionId,
        source: &Expr,
        built: &mut HashSet<ExprId>,
        mapped: &mut HashSet<ExprId>,
        elements: &mut Elements<'p>,
    ) -> Option<()> {
        if self.escape.private_arrays(function, source)?.is_empty() {
            return None;
        }
        self.collect(function, source, built, mapped, elements)
    }
}

impl<'p> ValueSources<'p> for Arrays<'p> {
    fn elements(&self, function: FunctionId, array: &Expr) -> Option<Elements<'p>> {
        let mut elements = Elements::default();
        let (mut built, mut mapped) = Default::default();
        self.copy(function, array, &mut built, &mut mapped, &mut elements)?;
        Some(elements)
    }

    fn never_absent(&self) -> (&HashSet<ExprId>, &HashSet<ExprId>) {
        (&self.not_undefined, &self.not_null)
    }
}
