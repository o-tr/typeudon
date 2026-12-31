//! The instances of generic functions that a call inside another generic function's body makes.
//! Why a closure over text: the planner reads the body once, where the outer function's type
//! parameters have no type, so the types a call inside it gives its callee are written in terms of
//! those parameters and become concrete per instance of the outer function.
use super::check::Plan;
use super::*;

/// An instance of a generic function that only calls inside other instances' bodies make.
pub(super) struct Reached {
    pub template: SourceOffset,
    pub arguments: Vec<String>,
    /// The instance whose body holds the call, and the call, that first reached this instance.
    pub via: (usize, SourceOffset),
}

/// A call inside the body of instance `outer`, answered by instance `callee`.
pub(super) struct Edge {
    pub outer: usize,
    pub call: SourceOffset,
    pub callee: usize,
}

/// Instances are numbered as the plan's (`Plan::instances`) and then as `reached`.
pub(super) struct Closure {
    pub reached: Vec<Reached>,
    pub edges: Vec<Edge>,
}

/// The instances of the functions of `retained` that follow from the instances the plan lists, or
/// `None` when a type cannot be written, there are too many, or the instances do not end (a
/// function that calls itself with a type built from its own).
pub(super) fn closure(
    source: &str,
    plan: &Plan,
    retained: &HashSet<SourceOffset>,
) -> Option<Closure> {
    let top = plan.instances.len();
    let mut keys: HashMap<(SourceOffset, Vec<String>), usize> = HashMap::default();
    let mut arguments: Vec<Option<Vec<(String, bool)>>> = Vec::new();
    for (id, instance) in plan.instances.iter().enumerate() {
        if !retained.contains(&instance.template) {
            arguments.push(None);
            continue;
        }
        let Some(written) = instance
            .arguments
            .iter()
            .map(|argument| plain_argument(source, argument))
            .collect::<Option<Vec<_>>>()
        else {
            arguments.push(None);
            continue;
        };
        keys.entry((instance.template, written.clone()))
            .or_insert(id);
        arguments.push(Some(
            written
                .into_iter()
                .map(|text| {
                    let union = plain_shape(&text) == Some(true);
                    (text, union)
                })
                .collect(),
        ));
    }
    let mut closure = Closure {
        reached: Vec::new(),
        edges: Vec::new(),
    };
    let mut next = 0;
    while next < arguments.len() {
        let Some(given) = arguments[next].clone() else {
            next += 1;
            continue;
        };
        let template = match next.checked_sub(top) {
            None => plan.instances[next].template,
            Some(reached) => closure.reached[reached].template,
        };
        for call in plan
            .nested_calls
            .iter()
            .filter(|call| call.outer == template)
        {
            let types = call.arguments.as_ref()?;
            let shapes: Vec<(String, bool)> = types.iter().map(|ty| ty.write(&given)).collect();
            let written: Vec<String> = shapes.iter().map(|(text, _)| text.clone()).collect();
            if !retained.contains(&call.callee)
                || !written.iter().all(|text| plain_shape(text).is_some())
            {
                return None;
            }
            let key = (call.callee, written.clone());
            let callee = if let Some(&known) = keys.get(&key) {
                known
            } else {
                if arguments.len() >= typeudon_frontend_registration::site::MAX_INSTANCES as usize {
                    return None;
                }
                let id = arguments.len();
                keys.insert(key, id);
                arguments.push(Some(shapes));
                closure.reached.push(Reached {
                    template: call.callee,
                    arguments: written,
                    via: (next, call.call),
                });
                id
            };
            closure.edges.push(Edge {
                outer: next,
                call: call.call,
                callee,
            });
        }
        next += 1;
    }
    Some(closure)
}
