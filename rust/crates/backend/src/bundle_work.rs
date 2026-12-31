//! Keep only the diagnostic graph needed when a batch links Behaviour sections.
//! Function and expression ids are local to this section.
use super::*;
use hir::flow::{UnitId, UnitKind};

#[derive(Debug)]
pub struct BundleWork {
    pub edges: Vec<Vec<UnitId>>,
    pub jobs: HashSet<UnitId>,
    pub loops: HashSet<UnitId>,
    pub atomic: Vec<bool>,
    pub functions: HashMap<FunctionId, UnitId>,
    pub sites: HashMap<(ExprId, FunctionId), UnitId>,
}

impl BundleWork {
    pub(super) fn collect(
        facts: &ProgramFacts<'_>,
        implicit: &HashSet<(UnitId, FunctionId)>,
        atomic: impl Fn(UnitId) -> bool,
        loops: HashSet<UnitId>,
        jobs: HashSet<UnitId>,
    ) -> Option<Box<Self>> {
        let index = &facts.index;
        let program = index.program();
        if !index.repeated().is_empty()
            || !(program.sub_behaviour || program.fields.iter().any(|f| f.sub_behaviour.is_some()))
        {
            return None;
        }
        let dead = |expr| facts.exceptions.unreachable_expression(expr);
        let sites = index
            .project_calls()
            .filter_map(|site| {
                if dead(site.expr) || !program.behaviour_call_abis.contains_key(&site.callee) {
                    return None;
                }
                Some(((site.expr, site.callee), site.unit))
            })
            .collect();
        let functions = index
            .units()
            .iter()
            .enumerate()
            .filter_map(|(i, unit)| match unit.kind {
                UnitKind::Function(id) => Some((id, UnitId(i as u32))),
                _ => None,
            })
            .collect();
        Some(Box::new(Self {
            edges: index.synchronous_work_edges(dead, implicit),
            atomic: (0..index.units().len())
                .map(|i| atomic(UnitId(i as u32)))
                .collect(),
            functions,
            sites,
            loops,
            jobs,
        }))
    }
}
