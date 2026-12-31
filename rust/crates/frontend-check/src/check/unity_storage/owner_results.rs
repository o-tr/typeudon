//! An ordinary returned value holds the running program only where the
//! actual selected local body and all of its normal result sites prove it.
use super::*;

pub(super) struct OwnerResults {
    sites: HashMap<P<Node>, Vec<Option<P<Node>>>>,
    calls: super::super::called_body::CalledBodies,
}

impl OwnerResults {
    fn new(nodes: &[P<Node>]) -> Self {
        let mut sites: HashMap<_, Vec<_>> = HashMap::default();
        for &node in nodes {
            if let Some((body, value)) = value_flow::returned_expression(node) {
                sites.entry(body).or_default().push(value);
            }
        }
        Self {
            sites,
            calls: super::super::called_body::CalledBodies::for_invocation_proof(),
        }
    }
}

impl UseSites {
    pub(super) fn running_result(
        &mut self,
        checker: &mut Checker,
        call: P<Node>,
    ) -> Option<P<Node>> {
        let key = OwnerValue::Result(call);
        if let Some(known) = self
            .owner_proofs
            .as_ref()
            .and_then(|proof| proof.memo.get(&key))
        {
            return *known;
        }
        let ty = element_types::type_at(checker, call);
        let ty = super::super::types::without_polymorphic_this(checker, ty);
        let symbol = ty.symbol()?;
        let [target] = symbol.declarations() else {
            return None;
        };
        if !super::super::nominal_behaviours::body_class(checker, *target) {
            return None;
        }
        let nodes = self.nodes.clone();
        let proof = self.owner_proofs();
        proof
            .results
            .get_or_insert_with(|| OwnerResults::new(&nodes));
        // A result cycle is not a proof of a value, even if all its signatures agree.
        proof.memo.insert(key, None);
        let result = self.prove_running_result(checker, call);
        self.owner_proofs().memo.insert(key, result);
        result
    }

    fn prove_running_result(&mut self, checker: &mut Checker, call: P<Node>) -> Option<P<Node>> {
        let access =
            super::super::registration::MemberAccess::checked(call.expression()?, checker)?;
        let receiver = access.expression();
        let class =
            super::super::called_body::current_class(checker, receiver, |checker, node| {
                self.running_behaviour(checker, node)
            })?;
        let ty = element_types::type_at(checker, call);
        if super::super::nullability::may_be_null(ty)
            || super::super::nullability::may_be_undefined(ty)
        {
            return None;
        }
        let nodes = self.nodes.clone();
        let proof = self.owner_proofs.as_mut()?.results.as_mut()?;
        let body = proof
            .calls
            .instance_method(checker, &nodes, call, &[class])?;
        if super::super::function_timing::suspends(body)
            || checker.function_has_implicit_return(body)
        {
            return None;
        }
        let returned = proof.sites.get(&body)?.clone();
        (!returned.is_empty()
            && returned.into_iter().all(|value| {
                value.is_some_and(|value| self.is_current_result_value(checker, value, class))
            }))
        .then_some(class)
    }

    fn is_current_result_value(
        &mut self,
        checker: &mut Checker,
        value: P<Node>,
        class: P<Node>,
    ) -> bool {
        if let Some(parts) = value_flow::answered_operands(value) {
            return parts
                .into_iter()
                .all(|(part, _)| self.is_current_result_value(checker, part, class));
        }
        super::super::called_body::current_class(checker, value, |checker, node| {
            self.running_behaviour(checker, node)
        })
        .is_some_and(|owner| inheritance::is_or_extends(checker, class, owner))
    }
}
