//! Give each array a project function is called with its own copy of that function.
//!
//! The array analyses treat the parameter of a function as one place that every argument flows
//! into, so a read helper such as `at(arr, i) = arr[i] ?? 0` that the board, an undo stack and a
//! table all pass through puts them in one family: one store whose range is unknown then keeps
//! every one of them out of an Int32 backing. A copy per distinct array argument gives each array
//! a parameter of its own. A copy is the function again, so the pass changes no behaviour; the
//! arguments only decide how many copies there are.
//!
//! An argument names an array when it is a module binding, a field, or a local that is never
//! assigned after it is declared (which includes a parameter of a copy made in an earlier round,
//! so a helper the copy calls is copied for that array in turn). Why a parameter that the callee
//! writes is no candidate: the copy would still be the one place that its caller's array is
//! stored through, which is what the original already was.
//!
//! An array literal names the array it writes out, by its length and by how many of its leading
//! items are plain present values: those are what the analyses can tell two literals apart by, so
//! the calls that pass `[]`, `[null, 2]` and `[5]` get a copy each, and the callee's entry
//! prefix is then each one's own instead of the least of all. Only a parameter that the callee
//! reads an element of is told apart this way: the length and prefix of an array only decide
//! whether such a read finds an element, and a callee that merely iterates gains nothing from a
//! copy.
//!
//! What tells two arrays apart does not say whether telling them apart gains anything, which only
//! the analyses know. The copies are therefore made on trial: the caller names the ones worth
//! keeping (`copy_gains` in the backend), and the calls of every other one go back to the original.
use super::specialise_calls::{Body, drop_uncalled, pinned};
use super::split_entries::{Next, copy_function};
use anyhow::Result;
use typeudon_hir::call_graph::view_functions;
use typeudon_hir::{HashMap, HashSet};
use typeudon_hir::{
    visit::{self, Visit},
    visit_mut::{self, VisitMut},
    *,
};

/// The most nodes (statements and expressions) of a function that is copied.
const MAX_NODES: usize = 400;
/// The most copies of one function.
const MAX_VARIANTS: usize = 32;
/// The most nodes all copies of a program may have together.
const MAX_TOTAL_NODES: usize = 4000;
/// A copy's own calls pass its parameters on, which the next round copies for.
const MAX_ROUNDS: usize = 3;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Array {
    Module(BindingId),
    Field(FieldId),
    ObjectField(ShapeId, FieldId),
    Local(BindingId),
    /// An array written out at the call: its item count and the leading items that are present.
    Literal {
        length: u32,
        prefix: u32,
    },
}

/// What a callee does with a parameter that decides how its arguments are told apart.
#[derive(Clone, Copy)]
struct Param {
    /// An array the callee never reassigns.
    array: bool,
    /// The callee reads an element of it, which a literal's length and prefix can prove present.
    indexed: bool,
}

/// The locals that an element read names as its array.
#[derive(Default)]
struct Indexed(HashSet<BindingId>);

impl Visit for Indexed {
    fn expr(&mut self, expr: &Expr) {
        if let ExprKind::Index(typeudon_hir::IndexRead { array, .. }) = &expr.kind
            && let ExprKind::Local(id) = &array.kind
        {
            self.0.insert(*id);
        }
        visit::walk_expr(self, expr);
    }
}

/// The array an argument names, by parameter; `None` for one that names none.
type Key = Vec<Option<Array>>;

/// The copy to make: the callee, and the arrays of the calls it replaces.
type Plan = (FunctionId, Key);

/// The locals that an assignment or update writes.
fn written(program: &Program) -> HashSet<BindingId> {
    typeudon_hir::flow::Index::build(program)
        .locals_written_after_declaration()
        .collect()
}

fn array_of(expr: &Expr, written: &HashSet<BindingId>, literals: bool) -> Option<Array> {
    match &expr.kind {
        ExprKind::Module(id) => Some(Array::Module(*id)),
        ExprKind::Local(id) if !written.contains(id) => Some(Array::Local(*id)),
        ExprKind::Array { items, .. } if literals => {
            let elements: Option<Vec<&Expr>> = items
                .iter()
                .map(|item| match item {
                    ArrayItem::Element(element) => Some(element),
                    ArrayItem::Spread(_) | ArrayItem::Guarded { .. } => None,
                })
                .collect();
            let elements = elements?;
            let present = |element: &&&Expr| match &element.kind {
                ExprKind::Literal(literal) => {
                    !matches!(literal, Literal::Null | Literal::Undefined)
                }
                ExprKind::Array { .. } => true,
                _ => false,
            };
            Some(Array::Literal {
                length: u32::try_from(elements.len()).ok()?,
                prefix: u32::try_from(elements.iter().take_while(present).count()).ok()?,
            })
        }
        ExprKind::Get { target, .. } => match target {
            FieldTarget::Behavior(field) => Some(Array::Field(*field)),
            FieldTarget::Object { shape, field } => Some(Array::ObjectField(*shape, *field)),
            _ => None,
        },
        _ => None,
    }
}

fn key_of(arguments: &[Expr], params: &[Param], written: &HashSet<BindingId>) -> Key {
    arguments
        .iter()
        .zip(params)
        .map(|(argument, param)| {
            param
                .array
                .then(|| array_of(argument, written, param.indexed))
                .flatten()
        })
        .collect()
}

struct Sites<'a> {
    written: HashSet<BindingId>,
    /// By candidate: what the callee does with each parameter.
    candidates: HashMap<FunctionId, &'a [Param]>,
    calls: HashMap<FunctionId, Vec<Key>>,
}

impl Visit for Sites<'_> {
    fn expr(&mut self, expr: &Expr) {
        if let ExprKind::Call {
            target: CallTarget::Project { function, .. },
            arguments,
            ..
        } = &expr.kind
            && let Some(arrays) = self.candidates.get(function)
        {
            // Why a call with fewer arguments than parameters names nothing: the copy would take
            // the missing ones as given.
            let key = if arguments.len() == arrays.len() {
                key_of(arguments, arrays, &self.written)
            } else {
                vec![None; arrays.len()]
            };
            self.calls.entry(*function).or_default().push(key);
        }
        visit::walk_expr(self, expr);
    }
}

fn plan(
    program: &Program,
    helpers: &HashSet<FunctionId>,
    budget: &mut usize,
) -> (Vec<Plan>, HashMap<FunctionId, Vec<Param>>) {
    let pinned = pinned(program, helpers);
    let mut arrays_of: HashMap<FunctionId, Vec<Param>> = HashMap::default();
    let mut ids: Vec<_> = program.functions.keys().copied().collect();
    ids.sort_by_key(|id| id.0);
    for id in &ids {
        let function = &program.functions[id];
        if !matches!(
            function.kind,
            CallableKind::FreeFunction | CallableKind::InstanceMethod | CallableKind::ObjectMethod
        ) || function.is_async
            || (function.kind == CallableKind::FreeFunction && function.object_shape.is_some())
            || function.object_fields.is_some()
            || pinned.contains(id)
            || function.parameters.is_empty()
            || function
                .parameters
                .iter()
                .any(|parameter| matches!(parameter.initialization, ParameterInit::Default(_)))
        {
            continue;
        }
        let body = Body::of(function, Some(*id));
        if body.nodes > MAX_NODES || body.calls_itself || body.uncopyable {
            continue;
        }
        let mut indexed = Indexed::default();
        visit::function(&mut indexed, function);
        let arrays: Vec<Param> = function
            .parameters
            .iter()
            .map(|parameter| Param {
                array: matches!(parameter.ty.payload, Some(PayloadKind::Array(_)))
                    && !body.written.contains(&parameter.binding),
                indexed: indexed.0.contains(&parameter.binding),
            })
            .collect();
        if arrays.iter().any(|param| param.array) {
            arrays_of.insert(*id, arrays);
        }
    }
    let mut sites = Sites {
        written: written(program),
        candidates: arrays_of
            .iter()
            .map(|(id, arrays)| (*id, arrays.as_slice()))
            .collect(),
        calls: HashMap::default(),
    };
    // First use assigns each specialization its function id. Later passes
    // spend finite budgets in id order, so give direct entry calls priority
    // and keep unrelated changes to hash table layout out of that decision.
    visit::initializers(&mut sites, program);
    let entries: HashSet<_> = program.entry_ids().collect();
    for entry in [true, false] {
        for id in &ids {
            if entries.contains(id) == entry {
                visit::function(&mut sites, &program.functions[id]);
            }
        }
    }
    let mut plans = Vec::new();
    for id in &ids {
        let Some(calls) = sites.calls.get(id) else {
            continue;
        };
        let mut distinct: Vec<&Key> = Vec::new();
        for key in calls {
            if key.iter().any(Option::is_some) && !distinct.contains(&key) {
                distinct.push(key);
            }
        }
        // Why a callee needs two different arguments at one parameter (a call that names no array
        // counts as one): with one, the parameter's family is that array's family already.
        let arity = arrays_of[id].len();
        let split = (0..arity).any(|index| {
            let mut seen: Vec<Option<Array>> = Vec::new();
            for key in calls {
                if !seen.contains(&key[index]) {
                    seen.push(key[index]);
                }
            }
            seen.len() > 1
        });
        if !split || distinct.is_empty() || distinct.len() > MAX_VARIANTS {
            continue;
        }
        let cost = Body::of(&program.functions[id], None).nodes * distinct.len();
        if cost > *budget {
            continue;
        }
        *budget -= cost;
        plans.extend(distinct.into_iter().map(|key| (*id, key.clone())));
    }
    (plans, arrays_of)
}

/// Points each call at the function the closure answers for its target and arguments.
struct Redirect<F>(F);

impl<F: FnMut(FunctionId, &[Expr]) -> FunctionId> VisitMut for Redirect<F> {
    fn expr(&mut self, expr: &mut Expr) {
        visit_mut::walk_expr(self, expr);
        let ExprKind::Call {
            target: CallTarget::Project { function, .. },
            arguments,
            ..
        } = &mut expr.kind
        else {
            return;
        };
        *function = (self.0)(*function, arguments);
    }
}

/// Which copies the caller finds worth keeping: it is given the program before any copy, the
/// program with all of them, and each copy with the function of the first program it was made from.
pub type Gaining<'a> =
    &'a dyn Fn(&Program, &Program, &[(FunctionId, FunctionId)]) -> Result<HashSet<FunctionId>>;

pub fn specialise(
    program: &mut Program,
    helpers: &HashSet<FunctionId>,
    gaining: Gaining<'_>,
) -> Result<()> {
    // Why a replaced original that a view names is kept: the view calls it by that name.
    let viewed = view_functions(program);
    let mut budget = MAX_TOTAL_NODES;
    let mut made = HashSet::default();
    let mut before = None;
    // Why one for all rounds: a function a round drops can be put back, and still names what the
    // program then no longer holds.
    let mut next = None;
    let mut copied = Copied::default();
    for _ in 0..MAX_ROUNDS {
        let (plans, arrays) = plan(program, helpers, &mut budget);
        if plans.is_empty() {
            break;
        }
        before.get_or_insert_with(|| program.clone());
        let next = next.get_or_insert_with(|| Next::after(program));
        let mut copies = HashMap::default();
        let mut callees = HashSet::default();
        for (callee, key) in plans {
            let Ok(copy) = copy_function(program, next, callee) else {
                continue;
            };
            callees.insert(callee);
            copies.insert((callee, key), copy.id);
            copied.origins.insert(copy.id, callee);
            program.functions.insert(copy.id, copy);
        }
        let written = written(program);
        let mut redirect = Redirect(|function, arguments: &[Expr]| {
            arrays
                .get(&function)
                .filter(|arrays| arguments.len() == arrays.len())
                .and_then(|arrays| copies.get(&(function, key_of(arguments, arrays, &written))))
                .copied()
                .unwrap_or(function)
        });
        visit_mut::program(&mut redirect, program);
        made.extend(copies.values());
        made.extend(callees.into_iter().filter(|id| !viewed.contains(id)));
        for function in drop_uncalled(program, &mut made) {
            copied.dropped.insert(function.id, function);
        }
    }
    let Some(before) = before else {
        return Ok(());
    };
    let mut live: Vec<(FunctionId, FunctionId)> = copied
        .origins
        .keys()
        .filter(|copy| program.functions.contains_key(copy))
        .map(|copy| (*copy, copied.root(*copy)))
        .collect();
    live.sort_by_key(|(copy, _)| copy.0);
    copied.kept = gaining(&before, program, &live)?;
    copied.keep_callers(program, &live);
    if live.iter().all(|(copy, _)| copied.kept.contains(copy)) {
        return Ok(());
    }
    let mut fold = Redirect(|function, _: &[Expr]| folded(function, &copied.kept, &copied.origins));
    visit_mut::program(&mut fold, program);
    copied.restore(program);
    let mut unused: HashSet<FunctionId> = copied
        .origins
        .iter()
        .flat_map(|(copy, origin)| [*copy, *origin])
        .filter(|id| !viewed.contains(id))
        .collect();
    drop_uncalled(program, &mut unused);
    Ok(())
}

/// The copies the rounds made, and what they left without a caller.
#[derive(Default)]
struct Copied {
    /// By copy: the function it is a copy of, which may be a copy of an earlier round.
    origins: HashMap<FunctionId, FunctionId>,
    dropped: HashMap<FunctionId, Function>,
    kept: HashSet<FunctionId>,
}

/// The function a call of `id` goes to once the copies outside `kept` are gone.
fn folded(
    mut id: FunctionId,
    kept: &HashSet<FunctionId>,
    origins: &HashMap<FunctionId, FunctionId>,
) -> FunctionId {
    while !kept.contains(&id)
        && let Some(origin) = origins.get(&id)
    {
        id = *origin;
    }
    id
}

impl Copied {
    fn root(&self, id: FunctionId) -> FunctionId {
        folded(id, &HashSet::default(), &self.origins)
    }

    /// The functions `id` calls, in order, once the copies outside `kept` are gone.
    fn callees(&self, program: &Program, id: FunctionId) -> Vec<FunctionId> {
        let mut called: Vec<FunctionId> = Vec::new();
        if let Some(function) = program.functions.get(&id).or_else(|| self.dropped.get(&id)) {
            visit::function(&mut visit::ExplicitProjectCalls(&mut called), function);
        }
        for callee in &mut called {
            *callee = folded(*callee, &self.kept, &self.origins);
        }
        called
    }

    /// Keeps the copies whose body calls a kept copy where the function they would fold to calls another:
    /// the parameter of the caller's copy is what tells that call apart.
    fn keep_callers(&mut self, program: &Program, live: &[(FunctionId, FunctionId)]) {
        loop {
            let differing: Vec<FunctionId> = live
                .iter()
                .map(|(copy, _)| *copy)
                .filter(|copy| !self.kept.contains(copy))
                .filter(|copy| {
                    let target = folded(*copy, &self.kept, &self.origins);
                    self.callees(program, *copy) != self.callees(program, target)
                })
                .collect();
            if differing.is_empty() {
                return;
            }
            self.kept.extend(differing);
        }
    }

    /// Puts back the originals that calls go to again.
    fn restore(&mut self, program: &mut Program) {
        loop {
            let mut called: HashSet<FunctionId> = HashSet::default();
            visit::program(&mut visit::ExplicitProjectCalls(&mut called), program);
            let missing: Vec<Function> = called
                .iter()
                .filter(|id| !program.functions.contains_key(id))
                .filter_map(|id| self.dropped.remove(id))
                .collect();
            if missing.is_empty() {
                return;
            }
            let mut fold =
                Redirect(|function, _: &[Expr]| folded(function, &self.kept, &self.origins));
            for mut function in missing {
                fold.function(&mut function);
                program.functions.insert(function.id, function);
            }
        }
    }
}
