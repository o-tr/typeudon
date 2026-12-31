//! Which copies of a class or a function are worth having.
//!
//! The passes that copy know what tells two copies apart, not whether that gains anything. So the
//! copies are made on a trial program, and the solves that emission reads answer for the program
//! with and without them: a copy stays only where one of its answers is better than the
//! original's. Why a solve and not a rule on what the copies differ in: whether a difference
//! reaches a fact follows from everything the bodies do with it, which the solve alone knows.
//!
//! Classes are copied for the constants their construction sites pass (`split`); the answer read
//! is the cell of each field. The variants that gain nothing stay in the original class. Why the
//! tuples that gain do not share one copy, although their cells would be the same: each has
//! tighter ranges of its own, which the cells do not show.
//!
//! Functions are copied for the arrays their calls pass (`functions`); the answers read are those
//! of every expression of the body.
use crate::{ArrayDensity, EmitOptions, Result, facts};
use typeudon_analysis::{
    element_presence::ElementPresence, integer_range::Range, integer_ranges,
    numeric_storage::Carrier, numeric_storage::Storage,
};
use typeudon_hir::visit::{self, Visit};
use typeudon_hir::{
    Expr, FieldId, FunctionId, HashMap, HashSet, Place, Program, ShapeId, ValueType,
    budget::CompilationBudget,
};
use typeudon_hir_passes::split_instances::{self, Class, Copied};

/// What emission reads of one expression.
#[derive(PartialEq, Eq)]
struct Known {
    ty: Option<ValueType>,
    literal: Option<ArrayDensity>,
    /// The array it names keeps no presence flags.
    dense: bool,
    /// The integer cells a Number read may take: Int32, UInt32, wrapped bits, clamped.
    cells: Option<[bool; 4]>,
    /// Why the interval itself and not only what it decides here: the passes that follow inline and
    /// copy the body again, and a tighter interval can then decide a test that it does not yet.
    interval: Option<Range>,
    unreached: bool,
    access: Option<Access>,
}

/// What is proved of an element access.
#[derive(PartialEq, Eq)]
struct Access {
    inside: bool,
    present: bool,
}

/// What emission reads of the expressions of a function, in the order of its text. A copy has the
/// same expressions in the same order under other identities.
struct Reading<'a, 'p> {
    facts: &'a facts::ProgramFacts<'p>,
    presence: ElementPresence<'a>,
    function: FunctionId,
    known: Vec<Known>,
}

impl Reading<'_, '_> {
    fn note(&mut self, expr: &Expr, access: Option<(&Expr, &Expr)>) {
        let ranges = &self.facts.integer_ranges;
        let fact = self.facts.expr_types().fact(expr.id);
        let access = access.map(|(array, index)| {
            let function = Some(self.function);
            Access {
                inside: self.presence.index_inside_within(
                    function,
                    array,
                    index,
                    ranges.get(index.id),
                ) || self.presence.typed_index_read(function, array, index),
                present: self.presence.index_read(function, array, index),
            }
        });
        self.known.push(Known {
            ty: fact.and_then(|fact| fact.semantic),
            literal: fact.and_then(|fact| fact.array_density),
            dense: self.facts.array_layout.dense_at(expr),
            cells: fact
                .and_then(|fact| fact.numeric_carriers)
                .map(|legal| [legal.int32, legal.uint32, legal.bits, legal.clamped]),
            interval: ranges.get(expr.id),
            unreached: ranges.expression_unreached(expr.id),
            access,
        });
    }
}

impl Visit for Reading<'_, '_> {
    fn expr(&mut self, expr: &Expr) {
        self.note(expr, expr.index_operands());
        visit::walk_expr(self, expr);
    }
    fn place(&mut self, place: &Place) {
        if let Some((array, index)) = place.index_operands() {
            self.note(array, Some((array, index)));
        }
        visit::walk_place(self, place);
    }
}

/// What emission would read of `functions` if it emitted `program` as it stands.
fn known(
    program: &Program,
    options: &EmitOptions<'_>,
    functions: &[FunctionId],
) -> Result<HashMap<FunctionId, Vec<Known>>> {
    crate::attempts(program, options, &None, &mut |attempt| {
        let crate::SolvedProgram {
            program,
            options,
            solved,
            mut clock,
            kept: _,
        } = attempt;
        let analysed = crate::analyze_program(program, options, solved, &mut clock, &None, false)?;
        Ok(functions
            .iter()
            .map(|id| {
                let mut reading = Reading {
                    facts: &analysed.facts,
                    presence: analysed.facts.element_presence(program.arrays_may_shrink),
                    function: *id,
                    known: Vec::new(),
                };
                visit::function(&mut reading, &program.functions[id]);
                (*id, reading.known)
            })
            .collect())
    })
}

/// Which copies of `trial` emission would read something else of than of the function of
/// `program` they were made from. Why any difference counts as better: a copy takes a part of the
/// arguments its original takes, so nothing proved for all of them is lost for the part.
///
/// No copy gains where either program cannot be judged: the program without copies is then the
/// one whose refusal is reported.
pub(crate) fn functions(
    program: &Program,
    trial: &Program,
    copies: &[(FunctionId, FunctionId)],
    options: &EmitOptions<'_>,
) -> Result<HashSet<FunctionId>> {
    options.budget.check_cancelled()?;
    let originals: Vec<FunctionId> = copies.iter().map(|(_, original)| *original).collect();
    let made: Vec<FunctionId> = copies.iter().map(|(copy, _)| *copy).collect();
    let judged = known(program, options, &originals)
        .and_then(|before| Ok((before, known(trial, options, &made)?)));
    options.budget.check_cancelled()?;
    let Ok((before, after)) = judged else {
        return Ok(HashSet::default());
    };
    Ok(copies
        .iter()
        .filter(|(copy, original)| before[original] != after[copy])
        .map(|(copy, _)| *copy)
        .collect())
}

/// An error once the compilation is cancelled: the solve then gives up its facts without saying so.
fn storage(program: &Program, budget: &CompilationBudget) -> Result<std::sync::Arc<Storage>> {
    budget.check_cancelled()?;
    let solved = facts::Solved::new(
        program,
        typeudon_hir::diagnostics::Diagnostics::disabled(),
        budget,
        &integer_ranges::Effort::default(),
        None,
        // Why ignored: this solve is at the default effort whatever the emission's is.
        &mut false,
    );
    budget.check_cancelled()?;
    Ok(std::sync::Arc::clone(solved.storage()))
}

/// For each variant of `class`, whether a field that is a Double in the unsplit program is held in
/// an integer cell in that variant's class of the trial.
fn gains(
    program: &Program,
    before: &Storage,
    after: &Storage,
    class: &Class,
    copied: &Copied,
) -> Vec<bool> {
    let shape: ShapeId = class.shape;
    let doubles: Vec<FieldId> = program.objects.shapes[&shape]
        .iter()
        .map(|field| field.identity())
        .filter(|field| before.field(shape, *field) == Carrier::Double)
        .collect();
    let gains = |shape: ShapeId, rename: &dyn Fn(FieldId) -> FieldId| {
        doubles
            .iter()
            .any(|field| after.field(shape, rename(*field)) != Carrier::Double)
    };
    std::iter::once(gains(shape, &|field| field))
        .chain(
            copied
                .classes
                .iter()
                .map(|(copy, fields)| gains(*copy, &|field| fields[&field])),
        )
        .collect()
}

/// Puts the variants that gain nothing into one class. `None` when that leaves one class.
fn keep(mut class: Class, gains: &[bool]) -> Option<Class> {
    let mut next = usize::from(gains.contains(&false));
    let renumbered: Vec<usize> = gains
        .iter()
        .map(|gained| {
            if *gained {
                next += 1;
                next - 1
            } else {
                0
            }
        })
        .collect();
    for variant in &mut class.variants {
        *variant = renumbered[*variant];
    }
    (gains.contains(&true) && next > 1).then_some(class)
}

/// Splits the classes of `candidates`, whose variants are one per distinct tuple of constants,
/// as far as the solve finds a gain.
pub(crate) fn split(
    program: &mut Program,
    candidates: Vec<Class>,
    budget: &CompilationBudget,
) -> Result<()> {
    if candidates.is_empty() {
        return Ok(());
    }
    let mut trial = program.clone();
    let copied = split_instances::split(&mut trial, &candidates)?;
    if copied.is_empty() {
        return Ok(());
    }
    let before = storage(program, budget)?;
    let after = storage(&trial, budget)?;
    let classes: Vec<Class> = candidates
        .into_iter()
        .filter_map(|class| {
            let copied = copied.iter().find(|copied| copied.shape == class.shape)?;
            let gains = gains(program, &before, &after, &class, copied);
            keep(class, &gains)
        })
        .collect();
    split_instances::split(program, &classes)?;
    Ok(())
}
