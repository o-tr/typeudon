//! Carry a proved enum observation through direct local-function calls. The planner owns
//! invocation reachability and the enum inventory owns values; this phase only prepares and
//! consumes their exact read and call receipts, with the ordinary lifted signature.
use super::super::enums::{DeferredEnumRead, ObservedValue};
use super::*;
use typeudon_frontend_registration::check::primitive_aliases::Primitive;
use typeudon_hir::ValueType;

enum ArgumentValue {
    AtHome(ObservedValue),
    Forward,
}

struct Observation {
    name: String,
    ty: ValueType,
    primitive: Primitive,
    span: Span,
    arguments: HashMap<ReferenceId, ArgumentValue>,
}

#[derive(Default)]
pub(super) struct Prepared {
    observations: std::vec::Vec<Observation>,
    functions: HashMap<SymbolId, std::vec::Vec<usize>>,
    reads: HashMap<ReferenceId, (usize, DeferredEnumRead)>,
}

/// Every helper on the actual selected route must have the complete minted
/// ordinary capture prefix. The same annotations will be consumed by emission.
pub(super) fn ordinary_parameters_projected(
    prefixes: &PrefixProjections<'_>,
    routes: &[lift_plan::ObservationRoute],
    additional: &HashSet<SymbolId>,
) -> bool {
    let projected = |symbol: &SymbolId| {
        prefixes
            .get(symbol)
            .is_some_and(|annotations| annotations.iter().all(Option::is_some))
    };
    additional.iter().all(projected)
        && routes
            .iter()
            .all(|route| route.functions.iter().all(projected))
}

impl Prepared {
    pub(super) fn collect(
        finder: &mut Finder<'_, '_>,
        routes: std::vec::Vec<lift_plan::ObservationRoute>,
    ) -> Option<Self> {
        let mut result = Self::default();
        for route in routes {
            let (_, representative) = finder.deferred_reads.get(route.reads.first()?)?;
            let symbol = representative.symbol();
            let name = representative.member().to_owned();
            let span = representative.span();
            let starts: std::vec::Vec<_> = finder
                .enum_fragments
                .get(&symbol)?
                .iter()
                .map(|fragment| fragment.span.start)
                .collect();
            let inventory = finder.enum_inventory.as_ref()?;
            let mut ty: Option<ValueType> = None;
            let mut primitive = None;
            let mut arguments = HashMap::default();
            for (reference, argument) in route.arguments {
                let value = match argument {
                    lift_plan::ObservationArgument::Prefix(prefix) => {
                        let value = representative.observed_value(inventory, &starts, prefix)?;
                        if let Some(domain) = value.primitive() {
                            if primitive.is_some_and(|prior| prior != domain) {
                                return None;
                            }
                            primitive = Some(domain);
                        }
                        ty = Some(match ty {
                            Some(prior) => prior.join(value.ty()).ok()?,
                            None => value.ty(),
                        });
                        ArgumentValue::AtHome(value)
                    }
                    lift_plan::ObservationArgument::Forward => ArgumentValue::Forward,
                };
                arguments.insert(reference, value);
            }
            let ty = ty?;
            let primitive = primitive?;
            let index = result.observations.len();
            for symbol in route.functions {
                result.functions.entry(symbol).or_default().push(index);
            }
            for reference in route.reads {
                let (_, proof) = finder.deferred_reads.remove(&reference)?;
                if proof.symbol() != symbol || proof.member() != name {
                    return None;
                }
                if result.reads.insert(reference, (index, proof)).is_some() {
                    return None;
                }
            }
            result.observations.push(Observation {
                name: String::new(),
                ty,
                primitive,
                span,
                arguments,
            });
        }
        Some(result)
    }

    pub(super) fn take_parameters(&mut self, symbol: SymbolId) -> std::vec::Vec<usize> {
        self.functions.remove(&symbol).unwrap_or_default()
    }

    pub(super) fn parameters_complete(&self) -> bool {
        self.functions.is_empty()
    }

    pub(super) fn parameter(&self, index: usize) -> ParameterSignature {
        ParameterSignature {
            ty: self.observations[index].ty,
            stable_reference: false,
            never: false,
        }
    }

    pub(super) fn header(&self, index: usize) -> String {
        let observation = &self.observations[index];
        let absence = if observation.ty.undefined {
            " | undefined"
        } else {
            ""
        };
        format!(
            "{}: {}{absence}",
            observation.name,
            observation.primitive.keyword()
        )
    }

    pub(super) fn name_all<'a>(&mut self, ctx: &mut TraverseCtx<'a, ()>) {
        for observation in &mut self.observations {
            observation.name = ctx
                .generate_uid_in_root_scope("enum_member", SymbolFlags::BlockScopedVariable)
                .name
                .to_string();
        }
    }

    pub(super) fn read<'a>(
        &mut self,
        reference: ReferenceId,
        member: &StaticMemberExpression<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
        next: &mut u32,
    ) -> Option<Result<Expression<'a>, Span>> {
        let (index, proof) = self.reads.remove(&reference)?;
        if !proof.authenticates(ctx.scoping(), member) {
            return Some(Err(member.span));
        }
        Some(Ok(parameter_read(&self.observations[index], ctx, next)))
    }

    pub(super) fn argument<'a>(
        &mut self,
        index: usize,
        reference: ReferenceId,
        ctx: &mut TraverseCtx<'a, ()>,
        next: &mut u32,
    ) -> Option<Expression<'a>> {
        let observation = &mut self.observations[index];
        Some(match observation.arguments.remove(&reference)? {
            ArgumentValue::AtHome(value) => {
                let at = *next;
                *next += 1;
                value.expression(ctx.allocator(), Span::new(at, at))
            }
            ArgumentValue::Forward => parameter_read(observation, ctx, next),
        })
    }

    pub(super) fn pending_span(&self) -> Option<Span> {
        self.reads
            .values()
            .map(|(_, proof)| proof.span())
            .chain(
                self.observations
                    .iter()
                    .filter(|observation| !observation.arguments.is_empty())
                    .map(|observation| observation.span),
            )
            .min_by_key(|span| span.start)
    }
}

fn parameter_read<'a>(
    observation: &Observation,
    ctx: &mut TraverseCtx<'a, ()>,
    next: &mut u32,
) -> Expression<'a> {
    let name: &'a str = ctx.allocator().alloc_str(&observation.name);
    let at = *next;
    *next += 1;
    Expression::new_identifier(Span::new(at, at), name, ctx)
}
