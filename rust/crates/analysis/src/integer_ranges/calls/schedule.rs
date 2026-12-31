use super::*;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Owner {
    Bootstrap,
    Function(FunctionId),
}

#[derive(Clone)]
pub(super) struct Schedule {
    pending: HashSet<Owner>,
    rank: HashMap<FunctionId, usize>,
    calls: HashMap<Owner, HashMap<ExprId, Site>>,
    /// The callees whose contracts an owner's walk read without calling them from its own body,
    /// to find the result of a call of another function under the arguments of that call.
    reads: HashMap<Owner, HashSet<FunctionId>>,
    owners: HashMap<ExprId, HashSet<Owner>>,
    readers: HashMap<FunctionId, HashSet<Owner>>,
    touched: HashSet<ExprId>,
}
impl Schedule {
    pub(super) fn new(ids: &[FunctionId], entries: impl Iterator<Item = FunctionId>) -> Self {
        Self {
            pending: std::iter::once(Owner::Bootstrap)
                .chain(entries.map(Owner::Function))
                .collect(),
            rank: ids
                .iter()
                .enumerate()
                .map(|(rank, id)| (*id, rank))
                .collect(),
            calls: HashMap::default(),
            reads: HashMap::default(),
            owners: HashMap::default(),
            readers: HashMap::default(),
            touched: HashSet::default(),
        }
    }
    /// Walks the bootstrap and the functions again, whatever the solve before ended with.
    pub(super) fn restart(&mut self, dirty: HashSet<FunctionId>) {
        self.pending.insert(Owner::Bootstrap);
        self.pending.extend(dirty.into_iter().map(Owner::Function));
    }
    /// The call sites of the latest walk of the owner.
    pub(super) fn sites(&self, owner: Owner) -> impl Iterator<Item = ExprId> + '_ {
        self.calls
            .get(&owner)
            .into_iter()
            .flatten()
            .map(|(site, _)| *site)
    }
    pub(super) fn input_changed(&mut self, id: FunctionId) {
        self.pending.insert(Owner::Function(id));
    }
    pub(super) fn result_changed(&mut self, id: FunctionId) {
        self.pending
            .extend(self.readers.get(&id).into_iter().flatten().copied());
    }
    pub(super) fn round(&mut self) -> (bool, Vec<FunctionId>) {
        let bootstrap = self.pending.remove(&Owner::Bootstrap);
        let mut functions: Vec<_> = self
            .pending
            .drain()
            .filter_map(|owner| match owner {
                Owner::Function(id) => Some(id),
                Owner::Bootstrap => None,
            })
            .collect();
        functions.sort_unstable_by_key(|id| self.rank[id]);
        (bootstrap, functions)
    }
    pub(super) fn replace(
        &mut self,
        owner: Owner,
        calls: HashMap<ExprId, Site>,
        reads: HashSet<FunctionId>,
    ) {
        if let Some(old) = self.calls.remove(&owner) {
            for (site, call) in old {
                self.owners.get_mut(&site).unwrap().remove(&owner);
                self.readers.get_mut(&call.function).unwrap().remove(&owner);
                self.touched.insert(site);
            }
        }
        for function in self.reads.remove(&owner).into_iter().flatten() {
            self.readers.get_mut(&function).unwrap().remove(&owner);
        }
        for (&site, call) in &calls {
            self.owners.entry(site).or_default().insert(owner);
            self.readers.entry(call.function).or_default().insert(owner);
            self.touched.insert(site);
        }
        for &function in &reads {
            self.readers.entry(function).or_default().insert(owner);
        }
        self.calls.insert(owner, calls);
        self.reads.insert(owner, reads);
    }
    pub(super) fn incoming(&mut self) -> Vec<(ExprId, Site)> {
        let mut sites: Vec<_> = self.touched.drain().collect();
        sites.sort_unstable();
        sites
            .into_iter()
            .filter_map(|site| {
                let mut calls = self.owners[&site]
                    .iter()
                    .map(|owner| &self.calls[owner][&site]);
                let mut merged = calls.next()?.clone();
                for call in calls {
                    merged.merge(call);
                }
                Some((site, merged))
            })
            .collect()
    }
}
