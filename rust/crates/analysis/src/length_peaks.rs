//! The most elements a local array reaches when it is built by `push` and indexed stores. The call
//! summaries carry the bound to the parameters the array is passed to.
//!
//! ```ts
//! const lengths: number[] = [];
//! const total = literalCount + distanceCount;          // at most 316 by the guard before it
//! while (lengths.length < total) {
//!   if (isLiteral) { lengths.push(symbol); continue; }
//!   if (lengths.length + repeat > total) throw new Error();
//!   for (let i = 0; i < repeat; i++) lengths.push(value);
//! }
//! new Table(lengths.slice(0, literalCount));           // the parameter holds at most 316 elements
//! ```
//!
//! The range walk states the length after each `push` (`Analysis::pushed`): the relations of the
//! walk, with the loop hypotheses it verifies at every back edge, bound `len(a)` there. The length
//! only grows, so the greatest bound of the pushes, of the stores past the end and of the
//! allocation holds at every time.
//!
//! Why every mention is accounted for: a closure, a call that receives the array, or any use the
//! walk does not follow could change the length outside the bound. An array may only be read,
//! pushed to, stored to at an index that has a range, or passed to a parameter that only reads it.
use super::array_arguments;
use super::array_lengths;
use super::integer_ranges::Analysis;
use crate::hir::{
    visit::{self, Visit},
    *,
};
use typeudon_hir::definitions::Definitions;
use typeudon_hir::{HashMap, HashSet};

/// What states the length an array has after a write.
#[derive(Clone, Copy)]
enum Write {
    /// The `push` call.
    Push(ExprId),
    /// The index of a store: the array is as long as the index and one more.
    Store(ExprId),
}

#[derive(Default)]
struct Mentions {
    all: HashMap<BindingId, Vec<ExprId>>,
    /// The array operands that only read the array.
    reads: HashSet<ExprId>,
    /// The array operands of a `push` or an indexed store, with what the walk states of it.
    writes: HashMap<ExprId, Write>,
    assigned: HashSet<BindingId>,
}

struct Collect<'a> {
    program: &'a Program,
    read_only: &'a HashSet<BindingId>,
    found: Mentions,
}

impl Collect<'_> {
    fn arguments(&mut self, function: FunctionId, arguments: &[Expr]) {
        let Some(callee) = self.program.functions.get(&function) else {
            return;
        };
        for (parameter, argument) in callee.parameters.iter().zip(arguments) {
            if self.read_only.contains(&parameter.binding) {
                self.found.reads.insert(argument.id);
            }
        }
    }
}

impl Visit for Collect<'_> {
    fn stmt(&mut self, stmt: &Stmt) {
        if let StmtKind::ForOf { iterable, .. } = &stmt.kind {
            self.found.reads.insert(iterable.id);
        }
        visit::walk_stmt(self, stmt);
    }
    fn place(&mut self, place: &Place) {
        match place {
            Place::Local(id) => {
                self.found.assigned.insert(*id);
            }
            Place::Index { array, index } => {
                self.found.writes.insert(array.id, Write::Store(index.id));
            }
            _ => {}
        }
        visit::walk_place(self, place);
    }
    fn expr(&mut self, expr: &Expr) {
        match &expr.kind {
            ExprKind::Local(id) => self.found.all.entry(*id).or_default().push(expr.id),
            ExprKind::Index(typeudon_hir::IndexRead { array, .. })
            | ExprKind::Get {
                target: FieldTarget::ArrayLength,
                receiver: Some(array),
            }
            | ExprKind::Call {
                target: CallTarget::Host(HostCall::ArraySlice),
                receiver: Some(array),
                ..
            } => {
                self.found.reads.insert(array.id);
            }
            ExprKind::Call {
                target: CallTarget::Host(HostCall::ArrayPush),
                receiver: Some(array),
                ..
            } => {
                self.found.writes.insert(array.id, Write::Push(expr.id));
            }
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                arguments,
                ..
            }
            | ExprKind::New {
                target: NewTarget::Constructor { function, .. },
                arguments,
                ..
            } => self.arguments(*function, arguments),
            ExprKind::New {
                target: NewTarget::Ready(shape),
                arguments,
                ..
            } => {
                if let Some(function) = self.program.objects.constructors.get(shape) {
                    self.arguments(*function, arguments);
                }
            }
            _ => {}
        }
        visit::walk_expr(self, expr);
    }
}
/// The write sites of an array operand that every mention of the array accounts for.
fn accounted(id: BindingId, mentions: &Mentions) -> Option<Vec<Write>> {
    let all = mentions.all.get(&id)?;
    let mut writes = Vec::new();
    for mention in all {
        if let Some(write) = mentions.writes.get(mention) {
            writes.push(*write);
        } else if !mentions.reads.contains(mention) {
            return None;
        }
    }
    (!mentions.assigned.contains(&id)).then_some(writes)
}
/// Why the smaller of two bounds: both hold, and the caller repeats until nothing changes.
pub(crate) fn tighten(caps: &mut HashMap<BindingId, u32>, found: HashMap<BindingId, u32>) -> bool {
    let mut changed = false;
    for (id, cap) in found {
        let slot = caps.entry(id).or_insert(u32::MAX);
        if cap < *slot {
            *slot = cap;
            changed = true;
        }
    }
    changed
}

struct Find<'a> {
    ranges: &'a Analysis,
    mentions: &'a Mentions,
    found: HashMap<BindingId, u32>,
}

impl Find<'_> {
    /// A length the solved ranges bound, which is what `new Array(length)` makes at most.
    fn count(&self, length: &Expr) -> Option<u32> {
        let range = self.ranges.get(length.id)?;
        (range.min >= 0).then(|| u32::try_from(range.max).ok())?
    }
    /// The most elements the array holds after a write, where the walk reached the write and
    /// bounded the array there. A write no visit reached never runs.
    fn after(&self, write: Write) -> Option<i64> {
        match write {
            Write::Push(call) => match self.ranges.pushed(call) {
                Ok(range) => Some(range.map_or(0, |range| range.max)),
                Err(()) => None,
            },
            // A store past the end makes the array that long; one before the start, or at a
            // key that is `undefined`, is a property that holds no element.
            Write::Store(index) => self
                .ranges
                .value_when_defined(index)
                .map(|range| range.max.saturating_add(1)),
        }
    }
    fn list(&mut self, statements: &[Stmt]) {
        for statement in statements {
            let StmtKind::Declare(declarations) = &statement.kind else {
                continue;
            };
            for declaration in declarations {
                let id = declaration.binding.id;
                let Some(first) =
                    array_arguments::fresh_length_by(&declaration.initializer, &|length| {
                        self.count(length)
                    })
                else {
                    continue;
                };
                // Why no walk of the writes: a typed array never changes length, so its
                // allocation size bounds it whatever is stored or passed.
                if matches!(
                    declaration.initializer.kind,
                    ExprKind::New {
                        target: NewTarget::TypedArray(_),
                        ..
                    }
                ) || matches!(
                    &declaration.initializer.kind,
                    ExprKind::Call { receiver: Some(receiver), .. }
                        if matches!(receiver.kind, ExprKind::New { target: NewTarget::TypedArray(_), .. })
                ) {
                    if !self.mentions.assigned.contains(&id)
                        && (1..=i32::MAX as u32).contains(&first)
                    {
                        self.found.insert(id, first);
                    }
                    continue;
                }
                let Some(writes) = accounted(id, self.mentions) else {
                    continue;
                };
                let most = writes
                    .into_iter()
                    .try_fold(i64::from(first), |most, write| {
                        Some(most.max(self.after(write)?))
                    });
                if let Some(most) = most
                    && let Ok(most) = u32::try_from(most)
                    && most >= 1
                    // Why below the maximum: the walk answers a push it cannot bound with the largest
                    // length there is, which bounds nothing and would only restart the solve.
                    && most < i32::MAX as u32
                {
                    self.found.insert(id, most);
                }
            }
        }
    }
}

impl Visit for Find<'_> {
    fn stmt(&mut self, stmt: &Stmt) {
        match &stmt.kind {
            StmtKind::Block(block) => self.list(&block.statements),
            StmtKind::Try {
                body,
                catch,
                finalizer,
                ..
            } => {
                for block in std::iter::once(body).chain(catch).chain(finalizer) {
                    self.list(&block.statements);
                }
            }
            _ => {}
        }
        visit::walk_stmt(self, stmt);
    }
}

/// The most elements each local array holds at any time, where the walk can follow every use.
fn locals(
    program: &Program,
    ranges: &Analysis,
    read_only: &HashSet<BindingId>,
) -> HashMap<BindingId, u32> {
    let mut collect = Collect {
        program,
        read_only,
        found: Mentions::default(),
    };
    visit::program(&mut collect, program);
    let mut find = Find {
        ranges,
        mentions: &collect.found,
        found: HashMap::default(),
    };
    for function in program.functions.values() {
        find.list(&function.body.statements);
        for statement in &function.body.statements {
            find.stmt(statement);
        }
    }
    find.found
}

/// How often a bound may be lowered after it is first found. Why a limit: a bound can rest on the
/// bound before it, as where `for (i = 0; i < a.length - 1; i++) a[i] = 0` gives a store index, and
/// so a length, one below each bound assumed, and the solve would start over once for every length
/// down from the largest there is. Every bound found holds, so stopping loses only precision.
const LOWERINGS: u8 = 3;

/// `arrays.caps` with the arrays the solved ranges bound. The parameters they are passed to take the
/// bound through the call summaries, not from here.
pub fn extend(
    program: &Program,
    ranges: &Analysis,
    arrays: &mut array_lengths::Analysis,
    read_only: &HashSet<BindingId>,
) -> HashMap<BindingId, u32> {
    let mut caps = arrays.caps.clone();
    for (id, cap) in locals(program, ranges, read_only) {
        match caps.get(&id) {
            None => {
                caps.insert(id, cap);
            }
            Some(&held) if cap < held => {
                let lowered = arrays.lowered.entry(id).or_default();
                if *lowered < LOWERINGS {
                    *lowered += 1;
                    caps.insert(id, cap);
                }
            }
            Some(_) => {}
        }
    }
    caps
}

/// The local arrays whose length only the pushes and stores written in the function change, and
/// no call: a fresh array every mention of which `accounted` follows. Why a call leaves their
/// length alone: the only calls that receive one take a parameter that only reads it.
pub(crate) fn fixed_by_calls(
    program: &Program,
    read_only: &HashSet<BindingId>,
) -> HashSet<BindingId> {
    let mut collect = Collect {
        program,
        read_only,
        found: Mentions::default(),
    };
    visit::program(&mut collect, program);
    Definitions::of(program)
        .iter()
        .filter(|declaration| {
            matches!(
                declaration.initializer.kind,
                ExprKind::Array { .. }
                    | ExprKind::New {
                        target: NewTarget::Array(_) | NewTarget::TypedArrayLiteral(_),
                        ..
                    }
            )
        })
        .map(|declaration| declaration.binding.id)
        .filter(|id| accounted(*id, &collect.found).is_some())
        .collect()
}
