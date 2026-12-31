//! Allocation identities that outside a queued turn can observe, and the
//! private persistent storage trees whose contents those identities cannot reach.
use super::*;

/// A concrete allocation read by code the cut walk visits. An unknown
/// expression establishes no disjointness: admission still requires a closed,
/// unescaped tree. Passing a known allocation into an untracked flow already
/// escapes it in the common points-to analysis.
#[derive(Default)]
pub(crate) struct CutObservations(HashSet<Site>);

impl Escape {
    pub(crate) fn observe_cut(
        &self,
        observed: &mut CutObservations,
        function: FunctionId,
        expr: &Expr,
    ) {
        observed.0.extend(self.points(function, expr).sites);
    }
}

/// A stable reference binding can share its object with other stable bindings
/// and with locals inside the turn, not with an outside observation.
pub(crate) struct CutIsolation {
    escape: Escape,
    fields: HashSet<FieldId>,
    modules: HashSet<BindingId>,
    sites: HashSet<Site>,
}

impl CutIsolation {
    pub(crate) fn new(
        escape: Escape,
        observed: &CutObservations,
        fields: impl Iterator<Item = (FieldId, ValueType)>,
        modules: impl Iterator<Item = (BindingId, ValueType)>,
    ) -> Self {
        let mut answer = Self {
            escape,
            fields: HashSet::default(),
            modules: HashSet::default(),
            sites: HashSet::default(),
        };
        for (field, ty) in fields {
            if answer.add_root(Static::Field(field), ty, observed) {
                answer.fields.insert(field);
            }
        }
        for (module, ty) in modules {
            if answer.add_root(Static::Module(module), ty, observed) {
                answer.modules.insert(module);
            }
        }
        answer
    }

    fn add_root(&mut self, place: Static, ty: ValueType, observed: &CutObservations) -> bool {
        // The canonical bootstrap flow already distinguishes kept ordinary
        // fields and constructed persistent receivers from host storage.
        let Some(tree) = self
            .escape
            .private_tree(&self.escape.read_static(place), ty)
        else {
            return false;
        };
        if !tree.is_disjoint(&observed.0) {
            return false;
        }
        self.sites.extend(tree);
        true
    }

    // An unrelated reference uses its ordinary invocation-local proof.
    // A mixed candidate that can name a cut root must not fall back to
    // that narrower proof after losing other possible allocation origins.
    fn access(&self, points: &Points) -> Option<bool> {
        (!points.sites.is_disjoint(&self.sites))
            .then(|| self.escape.private_points(points) && points.sites.is_subset(&self.sites))
    }

    pub(crate) fn field(&self, id: FieldId) -> bool {
        self.fields.contains(&id)
    }

    pub(crate) fn module(&self, id: BindingId) -> bool {
        self.modules.contains(&id)
    }

    pub(crate) fn expr(&self, function: FunctionId, value: &Expr) -> Option<bool> {
        self.access(&self.escape.points(function, value))
    }

    pub(crate) fn receiver(&self, function: FunctionId) -> Option<bool> {
        self.access(&self.escape.this_points(function))
    }
}
