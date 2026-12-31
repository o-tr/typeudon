//! Actual selected read domains over the shared occurrence, escape and
//! reaching-value authorities. A declared or tested type is not a value receipt.
use crate::effects::{ActualValues, Analysis as Writes, Kinds};
use crate::{escape::Escape, hir::*, refine};
use typeudon_hir::flow::{FieldKey, Index, LocalValues, UnitKind};

pub(crate) struct Domain {
    pub origin: (u32, u32),
    pub kinds: Kinds,
}

/// Only actual indexed reads whose origins and reaching values are positively
/// known contribute a domain. Callers decide which domains are sufficient.
pub(crate) fn selected(
    index: &Index<'_>,
    escape: &Escape,
    writes: &Writes,
    refined: &refine::Analysis,
    demanded: &HashSet<ExprId>,
    relevant: impl Fn(ExprId, Origin) -> bool,
) -> HashMap<ExprId, Domain> {
    let mut domains = HashMap::default();
    if demanded.is_empty() || !index.repeated().is_empty() {
        return domains;
    }
    let locals = LocalValues::new(index);
    let mut query = Query {
        index,
        escape,
        refined,
        values: writes.actual_values(&locals),
        locals: &locals,
        untracked: None,
    };
    for (key, sites) in index.fields() {
        for read in &sites.reads {
            if demanded.contains(&read.expr)
                && relevant(read.expr, read.expression.origin)
                && let UnitKind::Function(function) = index.unit(read.unit).kind
                && let Some(kinds) = query.read(function, key, read.expression)
            {
                let origin = read.expression.origin;
                domains.insert(
                    read.expr,
                    Domain {
                        origin: (origin.start, origin.end),
                        kinds,
                    },
                );
            }
        }
    }
    domains
}

struct Query<'a, 'i, 'p> {
    index: &'i Index<'p>,
    escape: &'a Escape,
    refined: &'a refine::Analysis,
    locals: &'a LocalValues<'i, 'p>,
    values: ActualValues<'a, 'i, 'p>,
    untracked: Option<HashSet<crate::escape::Site>>,
}

impl Query<'_, '_, '_> {
    /// The index authenticates the exact read and physical field key. Its
    /// reaching values share the ordinary selected-local domain resolver.
    fn read(&mut self, function: FunctionId, key: FieldKey, expr: &Expr) -> Option<Kinds> {
        let FieldKey::Object(shape, field) = key else {
            return None;
        };
        let (_, receiver) = expr.direct_field_get()?;
        self.field(function, receiver?, shape, field)
    }

    fn field(
        &mut self,
        function: FunctionId,
        receiver: &Expr,
        shape: ShapeId,
        field: FieldId,
    ) -> Option<Kinds> {
        let program = self.index.program();
        // An unplaced write may name the object through an unknown alias.
        // Escape also checks mutation through other layouts and host publication.
        if !self
            .index
            .field(FieldKey::Object(shape, field))
            .writes
            .is_empty()
            || program.objects.optional_fields.contains(&(shape, field))
            || !self.refined.present_value(receiver.id)
            || !selected_receiver(self.locals, self.refined, function, receiver)
        {
            return None;
        }
        let origins = self.escape.selected_unmodified_objects(
            function,
            receiver,
            self.untracked
                .get_or_insert_with(|| self.escape.untracked_storage()),
        )?;
        let mut slots = program
            .objects
            .shapes
            .get(&shape)?
            .iter()
            .filter(|slot| slot.identity() == field);
        let ReadyField::ConstructedValue { ty, .. } = slots.next()? else {
            return None;
        };
        if slots.next().is_some() {
            return None;
        }
        // The exact physical slot has one plain scalar domain. Do not infer
        // a carrier from the narrower source/read claim or strip presence.
        let carrier = Kinds::of_type(*ty);
        if !carrier.is_single_primitive() {
            return None;
        }
        let mut domain = Kinds::NONE;
        for site in origins {
            let (actual, fields) = self.index.record(site)?;
            if actual != shape {
                return None;
            }
            let mut value = None;
            for item in fields {
                let RecordItem::Field(slot, source) = item else {
                    return None;
                };
                if *slot == field && value.replace(source).is_some() {
                    return None;
                }
            }
            let actual = self.values.domain(value?);
            if actual == Kinds::NONE || !actual.within(carrier) {
                return None;
            }
            domain = domain.or(actual);
        }
        (domain != Kinds::NONE).then_some(domain)
    }
}

/// A present child says nothing about a downcast used to obtain it.
/// Follow exact copies to their evaluation, never a binding's declared type.
fn selected_receiver<'p>(
    locals: &LocalValues<'_, 'p>,
    refined: &refine::Analysis,
    function: FunctionId,
    mut value: &'p Expr,
) -> bool {
    let mut seen = HashSet::default();
    loop {
        if !seen.insert(value.id) {
            return false;
        }
        value = match &value.kind {
            ExprKind::Local(_) => {
                let Some(source) = locals.at_read(function, value) else {
                    return false;
                };
                source
            }
            ExprKind::ViewDowncast { value: inner, .. } => {
                if !refined.permits_projection(value.id) {
                    return false;
                }
                inner
            }
            ExprKind::ViewUpcast { value: inner, .. } => inner,
            ExprKind::Get {
                receiver: Some(inner),
                target: FieldTarget::Object { .. },
            } => inner,
            ExprKind::Record { .. } => return true,
            ExprKind::Call { .. } => {
                return typeudon_hir::actions::explicit_project_call(value).is_some();
            }
            ExprKind::Get { .. }
            | ExprKind::Await(_)
            | ExprKind::PromiseThen { .. }
            | ExprKind::Caught(_)
            | ExprKind::CaughtIsError(_)
            | ExprKind::SetCaughtScalar { .. }
            | ExprKind::ViewIs { .. }
            | ExprKind::MixedNarrow { .. }
            | ExprKind::NumberText { .. }
            | ExprKind::Literal(_)
            | ExprKind::Module(_)
            | ExprKind::This
            | ExprKind::Unary { .. }
            | ExprKind::Binary { .. }
            | ExprKind::Logical { .. }
            | ExprKind::Conditional { .. }
            | ExprKind::Assign { .. }
            | ExprKind::Update { .. }
            | ExprKind::New { .. }
            | ExprKind::Index(_)
            | ExprKind::Array { .. }
            | ExprKind::Template { .. } => return false,
        };
    }
}
