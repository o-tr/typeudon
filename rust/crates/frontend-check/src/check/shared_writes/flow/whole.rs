//! The walk as a proof that an object is unshared: every use of it is followed, and what its
//! holders write is recorded, whatever type they write it through. A use that is not followed here
//! answers "shared", so a form that nothing here names costs a refusal and no wrong result.
//!
//! An object put into an array or object literal, written or stored there later, is followed with
//! the [`Value::path`] that reads it back, through every holder of that container.
//!
//! Why apart from the rules that judge a widened value: those stop at a holder whose type cannot
//! write more than the value's own does, which says nothing of who else holds the object.

use super::library::{CallbackResultHolders, CallbackReturn};
use super::*;
use crate::check::called_body::function_of_name;
use crate::check::member_writes::plain_properties;
use crate::check::method_values::read_symbol;
use crate::check::value_flow::{
    HeldObjects, Object, Origin, Write, accessed_part, bound_part, called_by, is_generator, named,
    origin, write_of,
};
use crate::check::{element_types, method_fields};
use tsrs_ast::{ModifierFlags, NodeFlags};

/// A stored value and its exact target when it comes from a direct access.
#[derive(Clone)]
pub struct StoredWrite {
    pub part: Step,
    pub value: P<Node>,
    pub target: Option<P<Node>>,
}

/// All observed calls of a member must agree on the effect stratum. Mixed
/// library and ordinary receipts cannot authorize a second interpretation.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum MemberCalls {
    Library,
    Unresolved,
    Mixed,
}

/// The writes that the holders of unshared objects make to their members.
#[derive(Clone, Default)]
pub struct Writes {
    pub(in crate::check) names: HashSet<String>,
    /// A key that the source does not spell, which may name any member.
    pub(in crate::check) any: bool,
    /// Each called member's observed effect stratum. An own producer can
    /// only be certified after all writes are known.
    called: HashMap<String, MemberCalls>,
    /// What the holders put into the object, each under the part it goes to.
    pub stored: Vec<StoredWrite>,
    /// Whether a holder can put in a value that `stored` does not list.
    pub(in crate::check) unlisted: bool,
    /// A delete may remove this named member.
    pub(in crate::check) deleted: HashSet<String>,
    /// A delete whose key is not a single named member may remove any member.
    pub(in crate::check) deleted_any: bool,
    // A delete or update may change the covered positions even though
    // it cannot introduce another object into the allocation.
    updates: Vec<P<Node>>,
}

impl Writes {
    /// Every change is a direct store with a listed target.
    pub(in crate::check) fn direct_stores(&self) -> Option<&[StoredWrite]> {
        (!self.unlisted && self.updates.is_empty() && self.called.is_empty())
            .then_some(&self.stored)
    }
}

pub(in crate::check) struct FieldAccesses {
    pub(in crate::check) members: Vec<P<Node>>,
    /// Every concrete receiver expression and the unassigned name it reads.
    /// The roots from instance_holders have no binding.
    pub(in crate::check) receivers: HashMap<P<Node>, Option<P<Node>>>,
}

/// What the program names, read once for all the objects asked about.
#[derive(Default)]
pub struct Names {
    declared: super::super::Declared,
    stable: HashMap<P<Node>, Option<HashSet<P<Node>>>>,
    index: Option<Index>,
    /// Which containers a store goes into, from what the program spells.
    spelled: Option<Box<HeldObjects>>,
    spelled_destinations_only: bool,
    /// A lower proof stratum must not assume the invocation census it is establishing.
    invocation_receivers_only: bool,
}

/// A module alias must have no observers outside the checked program.
pub(in crate::check) fn private_binding(
    checker: &mut Checker,
    nodes: &[P<Node>],
    names: &mut Names,
    symbol: P<Symbol>,
) -> bool {
    names.module_uses(checker, nodes, symbol).is_some()
}

/// A private lexical receiver keeps the same object identity throughout this
/// execution. Reuse the indexed unassigned binding and initialization proof;
/// a capture, `arguments`, external name, or early read cannot claim this.
pub fn stable_read_binding(
    checker: &mut Checker,
    nodes: &[P<Node>],
    names: &mut Names,
    read: P<Node>,
) -> Option<P<Symbol>> {
    stable_read_with_returns(checker, nodes, names, read, &HashSet::default())
}

/// A closed allocation can also supply the exact returned value reads
/// it followed across executions. The alias read itself must still be local.
pub(in crate::check) fn stable_read_with_returns(
    checker: &mut Checker,
    nodes: &[P<Node>],
    names: &mut Names,
    read: P<Node>,
    return_reads: &HashSet<P<Node>>,
) -> Option<P<Symbol>> {
    let (mut flow, index, spelled) = names.walk(checker, nodes);
    let result = flow.stable_read_binding(read, return_reads);
    *index = flow.index;
    *spelled = flow.spelled;
    result
}

/// Private methods can belong to an exported behaviour. Unlike a claim
/// about every instance of the class, a closed argument proof only needs
/// every access to this member to resolve to the same implementation.
fn private_method_arguments_with(
    checker: &mut Checker,
    nodes: &[P<Node>],
    names: &mut Names,
    parameter: P<Node>,
    unassigned: bool,
) -> Option<(usize, Vec<P<Node>>)> {
    let (mut flow, index, spelled) = names.walk(checker, nodes);
    let result = flow.private_arguments(parameter, unassigned);
    *index = flow.index;
    *spelled = flow.spelled;
    result
}

/// An actual closed ordinary formal: the named function's complete
/// invocation proof or the private method's exact implementation census.
/// Both return the same argument ordinal and all its supplied expressions.
pub(in crate::check) fn closed_callable_arguments(
    checker: &mut Checker,
    nodes: &[P<Node>],
    names: &mut Names,
    parameter: P<Node>,
) -> Option<(usize, Vec<P<Node>>)> {
    let (position, mut arguments) = closed_callable_incoming(checker, nodes, names, parameter)?;
    // The normalized annotation also owns the retained initializer. Even
    // when all proved calls supply the argument, changing its carrier cannot
    // leave that initializer with an unrelated callable representation.
    // Many omitted calls reach the same single source default expression.
    if let Some(default) = parameter.initializer() {
        arguments.retain(|argument| *argument != default);
        arguments.push(default);
    }
    Some((position, arguments))
}

fn closed_callable_incoming(
    checker: &mut Checker,
    nodes: &[P<Node>],
    names: &mut Names,
    parameter: P<Node>,
) -> Option<(usize, Vec<P<Node>>)> {
    let function = parameter.parent()?;
    if function.kind() == Kind::MethodDeclaration {
        return private_method_arguments_with(checker, nodes, names, parameter, false);
    }
    let binding = if function.kind() == Kind::FunctionDeclaration {
        function
    } else {
        function
            .parent()
            .filter(|parent| parent.kind() == Kind::VariableDeclaration)?
    };
    let symbol = checker.symbol_at(binding.name()?)?;
    if symbol.declarations() != [binding]
        || function_of_name(symbol) != Some(function)
        || !function.type_parameters().is_empty()
        || function.body().is_none()
        || !parameter.decorators().is_empty()
    {
        return None;
    }
    let position = function.parameters().iter().position(|&p| p == parameter)?;
    let (mut flow, index, spelled) = names.walk(checker, nodes);
    let result = (|| {
        flow.parameter_binding(parameter)?;
        if parameter.initializer().is_none()
            && let Some(arguments) = flow
                .arguments_for(parameter, true)
                .filter(|arguments| !arguments.is_empty())
        {
            return Some((position, arguments));
        }
        flow.tag_parameter_arguments_with(
            parameter,
            Flow::closed_ordinary_caller_invocations,
            false,
        )
    })();
    *index = flow.index;
    *spelled = flow.spelled;
    result
}

struct PrivateAccesses<'a> {
    symbol: P<Symbol>,
    uses: Vec<P<Node>>,
    index: &'a mut Index,
    receiver_observed: bool,
}

impl Names {
    pub(in crate::check) fn overload_result_calls(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        function: P<Node>,
    ) -> Option<Vec<P<Node>>> {
        let (mut flow, index, spelled) = self.walk(checker, nodes);
        let calls = if function.kind() == Kind::FunctionDeclaration {
            flow.closed_direct_caller_invocations(function)
        } else if tsrs_ast::has_static_modifier(function) {
            flow.static_invocations(function)
        } else {
            None
        };
        *index = flow.index;
        *spelled = flow.spelled;
        let mut calls = calls?;
        if calls.is_empty()
            || calls.iter().any(|&call| {
                !Flow::fixed_call(function, call)
                    || crate::check::registration::in_optional_chain(call)
            })
        {
            return None;
        }
        calls.sort_by_key(|call| call.global_pos());
        Some(calls)
    }

    /// Complete direct entrances of a module function whose result changes
    /// representation. An alias could retain the original return annotation.
    pub(in crate::check) fn direct_result_calls(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        function: P<Node>,
    ) -> Option<Vec<P<Node>>> {
        let (mut flow, index, spelled) = self.walk(checker, nodes);
        let calls = flow.closed_direct_caller_invocations(function);
        *index = flow.index;
        *spelled = flow.spelled;
        let mut calls = calls?;
        if calls.is_empty()
            || calls.iter().any(|&call| {
                !Flow::fixed_call(function, call)
                    || call.arguments().len() != function.parameters().len()
                    || crate::check::registration::in_optional_chain(call)
                    || checker.get_resolved_signature_exported(call).declaration() != Some(function)
            })
        {
            return None;
        }
        calls.sort_by_key(|call| call.global_pos());
        Some(calls)
    }

    /// Build an independent certificate using only spelled store destinations.
    /// This is a proof stratum, not a tentative answer in the enclosing walk.
    pub(in crate::check) fn for_destination_proof() -> Self {
        Self {
            spelled_destinations_only: true,
            ..Self::for_invocation_proof()
        }
    }

    /// Keep the incoming proof of an invocation receiver independent of the
    /// closed invocation census. Its ordinary named function and callback
    /// origins are still available, but method-parameter origins are not.
    pub(in crate::check) fn for_invocation_proof() -> Self {
        Self {
            invocation_receivers_only: true,
            ..Self::default()
        }
    }

    /// A property symbol misses writes through a structural view. Follow each
    /// actual instance through private, unassigned aliases, then require the
    /// field inventory to account for exactly the same accesses.
    pub(in crate::check) fn closed_field_accesses(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        field: P<Node>,
        references: &[P<Node>],
    ) -> Option<FieldAccesses> {
        let class = field.parent()?;
        if class.kind() != Kind::ClassDeclaration
            || !class.type_parameters().is_empty()
            || !class.decorators().is_empty()
            || field.question_token().is_some()
            || !field.decorators().is_empty()
            || field.modifier_flags().intersects(
                ModifierFlags::Static | ModifierFlags::Accessor | ModifierFlags::Ambient,
            )
            || checker.symbol_at(field.name()?)?.declarations() != [field]
        {
            return None;
        }
        let (mut flow, index, spelled) = self.walk(checker, nodes);
        let result = (|| {
            flow.closed_class(class)?;
            let mut pending: Vec<_> = flow
                .instance_holders(class)?
                .into_iter()
                .map(|node| (node, None))
                .collect();
            let mut receivers = HashMap::default();
            let mut accesses = HashSet::default();
            while let Some((holder, binding)) = pending.pop() {
                if receivers.insert(holder, binding).is_some() {
                    return None;
                }
                match sink(wrappers::outer(holder, wrappers::PARENTHESES)) {
                    Sink::Initializes(alias) if alias.kind() == Kind::VariableDeclaration => {
                        let symbol = flow.unassigned(alias.name()?)?;
                        pending.extend(
                            flow.private_uses(symbol)
                                .ok()?
                                .into_iter()
                                .map(|node| (node, Some(alias))),
                        );
                    }
                    Sink::Member(access) if access.question_dot_token().is_none() => {
                        let name = access.as_property_access_expression().name();
                        let actual = flow.checker.symbol_at(name)?.value_declaration()?;
                        if actual.parent()? != class || actual.kind() != Kind::PropertyDeclaration {
                            return None;
                        }
                        if actual == field {
                            accesses.insert(name);
                        }
                    }
                    _ => return None,
                }
            }
            if accesses.len() != references.len() || references.is_empty() {
                return None;
            }
            let members = references
                .iter()
                .map(|name| {
                    if !accesses.remove(name) {
                        return None;
                    }
                    name.parent()
                })
                .collect::<Option<_>>()?;
            Some(FieldAccesses { members, receivers })
        })();
        *index = flow.index;
        *spelled = flow.spelled;
        result
    }

    /// A private instance field whose accesses can all be attributed to the host
    /// instance. Its declaration and every store name the same binding, even
    /// when the field is never read.
    pub(in crate::check) fn bind_field(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        declaration: P<Node>,
    ) -> Option<P<Symbol>> {
        if declaration.kind() != Kind::PropertyDeclaration || declaration.initializer().is_none() {
            return None;
        }
        let PrivateAccesses {
            symbol,
            uses,
            index,
            receiver_observed,
        } = self.private_accesses(checker, nodes, declaration)?;
        // This projection registers a binding of an observed receiver. A negative
        // member census, unlike a field binding, does not require such an observation.
        if !receiver_observed
            || uses.iter().any(|&access| {
                write_of(access)
                    .is_some_and(|write| !write.is_direct() || write.reads || write.value.is_none())
            })
        {
            return None;
        }
        index.behaviour_fields.insert(declaration, symbol);
        index
            .behaviour_fields
            .extend(uses.iter().map(|&node| (node, symbol)));
        index.field_uses.insert(symbol, uses);
        Some(symbol)
    }

    /// Record both directions together. A signature at one call cannot rule out
    /// an escaped method, or a second call observing the same returned object.
    pub(in crate::check) fn bind_method(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        method: P<Node>,
        mut reaches: impl FnMut(P<Node>) -> bool,
    ) -> Option<()> {
        if method.body().is_none()
            || !method.type_parameters().is_empty()
            || !method.parent()?.type_parameters().is_empty()
            || method.modifier_flags().contains(ModifierFlags::Async)
            || is_generator(method)
            || method.parameters().iter().any(|&p| {
                tsrs_ast::is_this_parameter(p)
                    || !p.decorators().is_empty()
                    || p.as_parameter_declaration().dot_dot_dot_token().is_some()
            })
        {
            return None;
        }
        let PrivateAccesses { uses, index, .. } = self.private_accesses(checker, nodes, method)?;
        if uses.is_empty() || index.with_arguments.contains(&method) {
            return None;
        }
        let mut calls = Vec::new();
        for access in uses {
            let Sink::Callee(call) = sink(access) else {
                return None;
            };
            if call.kind() != Kind::CallExpression
                || checker.get_resolved_signature_exported(call).declaration() != Some(method)
                || !reaches(call)
                || !Flow::fixed_call(method, call)
                || call.arguments().len() != method.parameters().len()
            {
                return None;
            }
            calls.push(call);
        }
        index
            .behaviour_targets
            .extend(calls.iter().map(|&call| (call, method)));
        index.behaviour_calls.insert(method, calls);
        Some(())
    }

    /// No authored occurrence can name this private method. The same complete private
    /// member census used to bind ordinary fields and calls authorizes the negative fact.
    pub fn unreferenced_private_method(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        method: P<Node>,
    ) -> bool {
        method.kind() == Kind::MethodDeclaration
            && method.body().is_some()
            && method.type_parameters().is_empty()
            && method
                .parameters()
                .iter()
                .all(|parameter| parameter.decorators().is_empty())
            && method.parent().is_some_and(|class| {
                class.kind() == Kind::ClassDeclaration && class.type_parameters().is_empty()
            })
            && self
                .private_accesses(checker, nodes, method)
                .is_some_and(|accesses| accesses.uses.is_empty())
    }

    pub(in crate::check) fn method_target(&self, call: P<Node>) -> Option<P<Node>> {
        self.index.as_ref()?.behaviour_targets.get(&call).copied()
    }

    /// A pruned program cannot speak for sibling behaviours. Ask the same
    /// private-use and call index on the complete written inventory.
    pub(in crate::check) fn module_uses(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        symbol: P<Symbol>,
    ) -> Option<Vec<P<Node>>> {
        let (mut flow, index, spelled) = self.walk(checker, nodes);
        let result = flow.private_uses(symbol).ok();
        *index = flow.index;
        *spelled = flow.spelled;
        result
    }

    pub(in crate::check) fn module_calls(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        function: P<Node>,
    ) -> Option<Vec<P<Node>>> {
        let (mut flow, index, spelled) = self.walk(checker, nodes);
        let result = flow.closed_direct_caller_invocations(function);
        *index = flow.index;
        *spelled = flow.spelled;
        result
    }

    /// Actual entrances from the same complete private member census.
    pub(in crate::check) fn bound_method_calls(&self, method: P<Node>) -> Option<&[P<Node>]> {
        Some(
            self.index
                .as_ref()?
                .behaviour_calls
                .get(&method)?
                .as_slice(),
        )
    }

    fn private_accesses(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        declaration: P<Node>,
    ) -> Option<PrivateAccesses<'_>> {
        let class = declaration.parent()?;
        let name = declaration.name()?;
        if name.kind() != Kind::Identifier
            || !declaration
                .modifier_flags()
                .contains(ModifierFlags::Private)
            || declaration.modifier_flags().intersects(
                ModifierFlags::Static | ModifierFlags::Accessor | ModifierFlags::Ambient,
            )
            || !declaration.decorators().is_empty()
            || declaration.question_token().is_some()
        {
            return None;
        }
        let symbol = checker.symbol_at(name)?;
        if symbol.declarations() != [declaration] {
            return None;
        }
        // Absence of `this` observations can prove zero only for a declaration
        // actually included in this exact source census, not missing metadata.
        if self.declared.nodes.is_empty() {
            self.declared = super::super::Declared::of(nodes);
        }
        if !self.declared.contains(&class) || !self.declared.contains(&declaration) {
            return None;
        }
        let index = self
            .index
            .get_or_insert_with(|| Index::build(checker, nodes));
        // An escaped receiver could expose this private property through another
        // type, beyond the symbol reads. A computed key could do the same.
        let receivers = index.instance_this.get(&class);
        if receivers
            .into_iter()
            .flatten()
            .any(|&node| !matches!(sink(node), Sink::Member(_)))
        {
            return None;
        }
        let uses = crate::check::value_flow::constant_reads(checker, nodes, declaration)?;
        for &access in &uses {
            let receiver = access.expression()?;
            if access.kind() != Kind::PropertyAccessExpression
                || receiver.kind() != Kind::ThisKeyword
                || !matches!(this_binding::this_at(receiver), This::Instance {class: owner, ..} if owner == class)
            {
                return None;
            }
        }
        Some(PrivateAccesses {
            symbol,
            uses,
            receiver_observed: receivers.is_some(),
            index,
        })
    }

    pub(in crate::check) fn field_binding(&self, node: P<Node>) -> Option<P<Symbol>> {
        self.index.as_ref()?.behaviour_fields.get(&node).copied()
    }

    pub(in crate::check) fn field_uses(&self, binding: P<Symbol>) -> Option<&[P<Node>]> {
        Some(self.index.as_ref()?.field_uses.get(&binding)?.as_slice())
    }

    /// The intrinsic apply operation reads its scalar tuple argument itself,
    /// and forwards scalar positions rather than the array identity. The
    /// receiver, target and all other actual array uses still have their own
    /// effects in the ordinary allocation walk.
    pub(in crate::check) fn bind_scalar_tuple_reads(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        library: &crate::check::host_registry::LibraryDeclarations,
    ) {
        if self
            .index
            .as_ref()
            .is_some_and(|index| index.scalar_tuple_reads.is_some())
        {
            return;
        }
        let mut reads = HashSet::default();
        for &call in nodes {
            if call.kind() != Kind::CallExpression || call.question_dot_token().is_some() {
                continue;
            }
            let Some(member) = call.expression() else {
                continue;
            };
            if member.kind() != Kind::PropertyAccessExpression
                || member.question_dot_token().is_some()
                || library.function_operation(checker, member)
                    != Some(crate::check::FunctionOperation::Apply)
            {
                continue;
            }
            let Some(target) = member.expression() else {
                continue;
            };
            let target_type = element_types::type_at(checker, target);
            if !crate::check::function_tags::is_function_value_type(checker, target_type) {
                continue;
            }
            let [receiver, argument] = call.arguments() else {
                continue;
            };
            if receiver.kind() == Kind::SpreadElement || argument.kind() != Kind::Identifier {
                continue;
            }
            let ty = element_types::type_at(checker, *argument);
            if crate::check::tuple_rows::fixed_length(checker, ty).is_some()
                && crate::check::arrays::fixed_tuple_element(checker, ty)
                    .is_some_and(widening::is_primitive)
            {
                reads.insert(*argument);
            }
        }
        self.index
            .get_or_insert_with(|| Index::build(checker, nodes))
            .scalar_tuple_reads = Some(reads);
    }

    /// A walk of `nodes` with what was read of them, and where to put its index back.
    fn walk<'a>(
        &'a mut self,
        checker: &'a mut Checker,
        nodes: &'a [P<Node>],
    ) -> (
        Flow<'a>,
        &'a mut Option<Index>,
        &'a mut Option<Box<HeldObjects>>,
    ) {
        if self.declared.nodes.is_empty() {
            self.declared = super::super::Declared::of(nodes);
        }
        let mut flow = Flow::new(checker, nodes, &self.declared, None);
        flow.index = self.index.take();
        flow.spelled = self.spelled.take();
        flow.spelled_destinations_only = self.spelled_destinations_only;
        (flow, &mut self.index, &mut self.spelled)
    }

    /// Absence from the call table is evidence only after every receiver has been accounted for.
    pub fn unreferenced_method(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        member: P<Node>,
    ) -> bool {
        let (mut flow, index, spelled) = self.walk(checker, nodes);
        let result = flow.unreferenced_method(member);
        *index = flow.index;
        *spelled = flow.spelled;
        result == Some(true)
    }
}

/// The complete source entrances whose fixed parameters have no other origin.
/// Retain the call identities as well as the values: lowering must authenticate
/// the same invocation, even if another call passes an identical literal.
pub fn stable_invocations(
    checker: &mut Checker,
    nodes: &[P<Node>],
    names: &mut Names,
    member: P<Node>,
    call: P<Node>,
) -> Option<usize> {
    let calls = stable_invocation_set(checker, nodes, names, member)?;
    calls.contains(&call).then_some(calls.len())
}

/// The same complete fixed invocation proof, when every entrance is needed.
pub(in crate::check) fn stable_invocation_set<'a>(
    checker: &mut Checker,
    nodes: &[P<Node>],
    names: &'a mut Names,
    member: P<Node>,
) -> Option<&'a HashSet<P<Node>>> {
    let function = method_fields::method_body(member)?;
    if !names.stable.contains_key(&function) {
        let (mut flow, index, spelled) = names.walk(checker, nodes);
        let result = flow.stable_calls(function);
        *index = flow.index;
        *spelled = flow.spelled;
        names
            .stable
            .insert(function, result.map(|calls| calls.into_iter().collect()));
    }
    names.stable.get(&function)?.as_ref()
}

/// Whether `parameter` is a parameter of a direct constructor, whose incoming values are the
/// arguments of the constructed class's actual `new` expressions.
pub(in crate::check) fn constructor_parameter(parameter: P<Node>) -> bool {
    parameter.kind() == Kind::Parameter
        && parameter
            .parent()
            .is_some_and(|function| function.kind() == Kind::Constructor)
}

/// The ordinary instance method parameter whose complete invocation census can
/// establish its incoming objects, rather than a constructor or a detached function.
pub(in crate::check) fn ordinary_instance_parameter(parameter: P<Node>) -> bool {
    parameter.kind() == Kind::Parameter
        && parameter.parent().is_some_and(|function| {
            let member = method_fields::declaring_member(function);
            method_fields::method_body(member) == Some(function)
                && !tsrs_ast::has_static_modifier(member)
                && member
                    .parent()
                    .is_some_and(|class| class.kind() == Kind::ClassDeclaration)
        })
}

/// What the calls of its function pass to a parameter. A named free function
/// and registered behaviour keep their existing incoming contract. For an
/// ordinary instance method, only the complete, stable invocation census
/// can supply incoming objects; a type's signature cannot authenticate them.
pub(in crate::check) fn passed_to(
    checker: &mut Checker,
    nodes: &[P<Node>],
    names: &mut Names,
    parameter: P<Node>,
) -> Option<Vec<P<Node>>> {
    let closed = !names.invocation_receivers_only && ordinary_instance_parameter(parameter);
    let (mut flow, index, spelled) = names.walk(checker, nodes);
    let passed = if closed
        && parameter
            .parent()
            .is_some_and(|function| !flow.index().behaviour_calls.contains_key(&function))
    {
        flow.stable_arguments_for(parameter)
    } else {
        flow.arguments_for(parameter, false)
    };
    *index = flow.index;
    *spelled = flow.spelled;
    passed
}

/// All explicit arguments of a stable parameter with closed invocations.
/// Unlike `passed_to`, an omitted argument cannot be left out of this answer.
pub fn stable_parameter_arguments(
    checker: &mut Checker,
    nodes: &[P<Node>],
    names: &mut Names,
    parameter: P<Node>,
) -> Option<Vec<P<Node>>> {
    let (mut flow, index, spelled) = names.walk(checker, nodes);
    let passed = flow.stable_arguments_for(parameter);
    *index = flow.index;
    *spelled = flow.spelled;
    passed
}

/// The call that hands the elements of its array to `parameter`, the first one of the callback it
/// spells, without handing the array itself to the callback. This answers backward element origin,
/// not whether the element escapes through the callback or the call's result.
pub fn visited_by(
    checker: &mut Checker,
    nodes: &[P<Node>],
    names: &mut Names,
    parameter: P<Node>,
) -> Option<P<Node>> {
    let call = parameter
        .parent()?
        .parent()
        .filter(|call| call.kind() == Kind::CallExpression)?;
    let found = CollectionCall::of(checker, call)?;
    let (mut flow, index, spelled) = names.walk(checker, nodes);
    let taker = flow.element_callback_parameter(&found);
    *index = flow.index;
    *spelled = flow.spelled;
    (taker == Some(Some(parameter))).then_some(call)
}

/// An exact synchronous inline element callback, without an implicit
/// transfer of its receiver. Its result role is a separate question.
pub fn ordinary_element_callback(
    checker: &mut Checker,
    nodes: &[P<Node>],
    names: &mut Names,
    found: &CollectionCall,
) -> Option<P<Node>> {
    let (mut flow, index, spelled) = names.walk(checker, nodes);
    let callback = flow
        .ordinary_callback_parameter(found)
        .and_then(|_| found.call.arguments().first().copied());
    *index = flow.index;
    *spelled = flow.spelled;
    callback
}

/// What an exact inline ordinary callback puts into its collection call's result.
pub fn callback_result(
    checker: &mut Checker,
    nodes: &[P<Node>],
    names: &mut Names,
    found: &CollectionCall,
) -> Option<CallbackResultHolders> {
    let (mut flow, index, spelled) = names.walk(checker, nodes);
    let result = flow.result_callback(found).map(|(holders, _)| holders);
    *index = flow.index;
    *spelled = flow.spelled;
    result
}

/// `class` and the classes below it, where `new` by name is all that makes their instances. Why
/// here: it is what [`Flow::instance_holders`] is asked under.
pub(in crate::check) fn made_below(
    checker: &mut Checker,
    nodes: &[P<Node>],
    names: &mut Names,
    class: P<Node>,
) -> Option<Vec<P<Node>>> {
    let (mut flow, index, spelled) = names.walk(checker, nodes);
    let below = flow.made_below(class);
    *index = flow.index;
    *spelled = flow.spelled;
    below
}

/// Check every typed holder of an actual allocation, and its known direct
/// stores, before introducing an optional primitive member absent at birth.
/// A declared type of the receiving view alone says nothing about another
/// alias that reads that member with a different type.
pub(in crate::check) fn accepts_new_member(
    checker: &mut Checker,
    nodes: &[P<Node>],
    names: &mut Names,
    holders: &[(Holder, Vec<Step>)],
    stores: &[StoredWrite],
    name: &str,
    given: P<Type>,
) -> bool {
    let (mut flow, index, spelled) = names.walk(checker, nodes);
    let accepts = flow
        .added_member_places(holders, name, given)
        .is_some_and(|places| {
            stores.iter().all(|store| {
                is_primitive_at(flow.checker, store.value)
                    && places.iter().all(|&place| {
                        flow.store_exclusion(store.value, store.target, place)
                            .is_none()
                    })
            })
        });
    *index = flow.index;
    *spelled = flow.spelled;
    accepts
}

/// The checked type at the value end of each actual holder's path. A
/// physical component and its source write judgement use the same projection.
pub(in crate::check) fn holder_views(
    checker: &mut Checker,
    nodes: &[P<Node>],
    names: &mut Names,
    holders: &[(Holder, Vec<Step>)],
) -> Option<Vec<P<Type>>> {
    let (mut flow, index, spelled) = names.walk(checker, nodes);
    let views = holders
        .iter()
        .map(|(holder, path)| flow.holder_view(*holder, path))
        .collect();
    *index = flow.index;
    *spelled = flow.spelled;
    views
}

/// A view that depends on an unknown or symbolic type is not a receipt for
/// the member it reads, including when that type appears inside a union.
fn exact_view_type(ty: P<Type>) -> bool {
    !ty.flags()
        .intersects(TypeFlags::AnyOrUnknown | TypeFlags::Instantiable)
        && (!ty.flags().intersects(TypeFlags::UnionOrIntersection)
            || ty.types().iter().all(|&part| exact_view_type(part)))
}

/// The execution which owns an actual holder, rather than its element.
pub fn holder_execution(holder: Holder) -> Option<P<Node>> {
    let declaration = match holder {
        Holder::Expression(node) => Some(node),
        Holder::Binding(symbol) => symbol.value_declaration(),
    };
    declaration.and_then(crate::check::value_flow::running_code)
}

/// The forward reach of one allocation site. A holder can have other incoming objects:
/// this alone says nothing about which other layouts its storage must accept.
pub struct Allocation {
    seen: HashSet<(Holder, Value)>,
    pub observations: HashSet<P<Node>>,
    pub completions: HashMap<P<Node>, P<Node>>,
    pub writes: Writes,
    // An unresolved call may name a genuinely absent property. Keep that
    // reason separate from stores or escapes that no presence proof can close.
    unresolved_calls: Vec<String>,
}

impl Allocation {
    pub(in crate::check) fn unchanged_except_omitted_calls(
        &self,
        omitted: impl Fn(&str) -> bool,
    ) -> bool {
        let writes = &self.writes;
        !writes.any
            && writes.names.is_empty()
            && writes.stored.is_empty()
            && (!writes.unlisted
                || !self.unresolved_calls.is_empty()
                    && self.unresolved_calls.iter().all(|name| omitted(name)))
    }

    /// Every change to the allocation is a direct store with a known target.
    pub(in crate::check) fn direct_stores(&self) -> Option<&[StoredWrite]> {
        self.writes.direct_stores()
    }

    /// No write of the allocation can remove one of `members` from the object.
    pub(in crate::check) fn keeps_members_present(&self, members: &[String]) -> bool {
        !self.writes.deleted_any
            && members
                .iter()
                .all(|name| !self.writes.deleted.contains(name))
    }

    /// Every holder leaves the allocation untouched except at this access.
    /// The caller must still prove how many times the access can run.
    pub fn only_update(&self, access: P<Node>) -> bool {
        let writes = &self.writes;
        !writes.unlisted
            && writes.stored.is_empty()
            && writes.called.is_empty()
            && writes.updates.as_slice() == [access]
    }

    pub(in crate::check) fn within_execution(&self, owner: P<Node>) -> bool {
        self.holders()
            .all(|(holder, _)| holder_execution(holder) == Some(owner))
            && self
                .observations
                .iter()
                .all(|&site| crate::check::value_flow::running_code(site) == Some(owner))
    }

    pub(in crate::check) fn holders(&self) -> impl Iterator<Item = (Holder, &[Step])> {
        self.seen
            .iter()
            .map(|(holder, value)| (*holder, value.path.as_slice()))
    }
}

/// All holders and writes of `literal`, or none if a use escaped the walk. A transfer
/// question ends at the expression taking ownership. Its later uses belong to the
/// destination, so a bounded answer must never enter the whole-object writes cache.
pub fn follow(
    checker: &mut Checker,
    nodes: &[P<Node>],
    names: &mut Names,
    literal: P<Node>,
    end: Option<P<Node>>,
) -> Option<Allocation> {
    follow_with_mode(checker, nodes, names, literal, end, None, false)
}

/// The allocation walk used to ask whether a record's own members stay present. Direct member
/// writes record removals but are not judged as escaping values; every holder alias and caller
/// is still followed.
pub(in crate::check) fn follow_presence(
    checker: &mut Checker,
    nodes: &[P<Node>],
    names: &mut Names,
    literal: P<Node>,
) -> Option<Allocation> {
    follow_with_mode(checker, nodes, names, literal, None, None, true)
}

/// The ordinary walk must keep refusing a changed callee. Only a
/// consumer accounting for each store can use this extended effect proof.
pub(in crate::check) fn follow_ordered_record(
    checker: &mut Checker,
    nodes: &[P<Node>],
    names: &mut Names,
    literal: P<Node>,
    field: &str,
) -> Option<Allocation> {
    let allocation = follow_with_mode(checker, nodes, names, literal, None, Some(field), false)?;
    let writes = &allocation.writes;
    (!writes.any
        && !writes.unlisted
        && writes.updates.is_empty()
        && writes.names.iter().all(|name| name == field)
        && is_plain_container(checker, literal))
    .then_some(allocation)
}

fn follow_with_mode(
    checker: &mut Checker,
    nodes: &[P<Node>],
    names: &mut Names,
    literal: P<Node>,
    end: Option<P<Node>>,
    ordered_member: Option<&str>,
    presence_only: bool,
) -> Option<Allocation> {
    let (mut allocation, array) =
        walk_allocation(checker, nodes, names, literal, end, false, presence_only)?;
    let narrow = checker.get_type_at_location(literal);
    let writes = &mut allocation.writes;
    let receiverless =
        receiverless_own_calls(checker, nodes, names, literal, writes, ordered_member);
    if !writes.unlisted {
        allocation.unresolved_calls.extend(
            writes
                .called
                .iter()
                .filter(|(name, calls)| {
                    **calls != MemberCalls::Library && !receiverless.contains(*name)
                })
                .map(|(name, _)| name.clone()),
        );
        writes.unlisted = !allocation.unresolved_calls.is_empty();
    }
    let runs_nothing = writes.called.keys().all(|name| {
        if writes.names.contains(name) && !receiverless.contains(name) {
            return false;
        }
        if literal.kind() == Kind::ObjectLiteralExpression {
            // Why the lookup: it also finds what every object has from `Object`.
            return !writes.any
                && (receiverless.contains(name)
                    || checker
                        .get_property_of_type_exported(narrow, name)
                        .is_none());
        }
        if writes.unlisted {
            return false;
        }
        Method::of(name).is_some_and(|method| {
            // Of an array, only the methods that take elements in or out, none of which hands
            // the array on. A `new` here makes a `Map`, the one kind [`HeldObjects`] names.
            if array {
                // A callback that could be handed the array marks the writes unlisted.
                method.moves_elements() || method.passes_receiver_element()
            } else {
                literal.kind() == Kind::NewExpression && method.uses_entries()
            }
        })
    });
    runs_nothing.then_some(allocation)
}

/// The one complete forward walk. A member-identity consumer may also follow
/// this actual literal's receiver uses; the general allocation proof still
/// applies its original no-unproved-member-effect contract.
fn walk_allocation(
    checker: &mut Checker,
    nodes: &[P<Node>],
    names: &mut Names,
    literal: P<Node>,
    end: Option<P<Node>>,
    follows_receiver: bool,
    presence_only: bool,
) -> Option<(Allocation, bool)> {
    let narrow = checker.get_type_at_location(literal);
    let (mut flow, index, spelled) = names.walk(checker, nodes);
    flow.presence_only = presence_only;
    let array = literal.kind() == Kind::ArrayLiteralExpression
        || CollectionCall::of(flow.checker, literal).is_some_and(|found| {
            matches!(
                flow.result_callback(&found),
                Some((
                    CallbackResultHolders::ReceiverElements
                        | CallbackResultHolders::CallbackElements
                        | CallbackResultHolders::FlattenedCallbackElements,
                    _
                ))
            )
        });
    flow.whole = Some(Writes::default());
    let value = Value::of(narrow);
    if follows_receiver {
        flow.completions = Some(HashMap::default());
        flow.held_by_this(literal, &value);
    }
    flow.push(Holder::Expression(literal), value);
    let followed = flow.drain_until(literal, end);
    let seen = flow.seen;
    let observations = flow.observations;
    *index = flow.index;
    *spelled = flow.spelled;
    let writes = followed.ok().and(flow.whole)?;
    Some((
        Allocation {
            seen,
            completions: flow.completions.unwrap_or_default(),
            writes,
            unresolved_calls: Vec::new(),
            observations,
        },
        array,
    ))
}

/// Exact actual own method identity, not a general allocation no-effect fact.
pub struct RetainedMethods {
    methods: HashMap<String, P<Node>>,
    observations: HashSet<P<Node>>,
    storage_bindings: HashSet<P<Symbol>>,
}

impl RetainedMethods {
    /// Whole holder identity is available only when every own method
    /// remains its actual ordinary declaration. Data writes still occur.
    pub(in crate::check) fn owns_storage_binding(&self, symbol: P<Symbol>) -> bool {
        self.storage_bindings.contains(&symbol)
    }

    pub(in crate::check) fn at(&self, access: P<Node>, name: &str) -> Option<P<Node>> {
        self.observations
            .contains(&access)
            .then(|| self.methods.get(name).copied())
            .flatten()
    }
}

/// Close the same holder graph over the actual receiver and all its uses.
/// A call of another own ordinary method is followed through its actual
/// receiver occurrences, not treated as a receiverless effect.
pub(in crate::check) fn retained_methods(
    checker: &mut Checker,
    nodes: &[P<Node>],
    names: &mut Names,
    literal: P<Node>,
) -> Option<RetainedMethods> {
    let RetainedWalk {
        methods,
        walk,
        all_methods,
    } = retained_walk(checker, nodes, names, literal)?;
    let storage_bindings = if all_methods {
        walk.holders()
            .filter_map(|(holder, path)| match holder {
                Holder::Binding(symbol) if path.is_empty() => Some(symbol),
                _ => None,
            })
            .collect()
    } else {
        HashSet::default()
    };
    Some(RetainedMethods {
        methods,
        observations: walk.observations,
        storage_bindings,
    })
}

struct RetainedWalk {
    methods: HashMap<String, P<Node>>,
    walk: Allocation,
    all_methods: bool,
}

/// A completion slot holds the entire record, so every own method must
/// retain its declaration, just as for an ordinary storage binding.
pub fn retained_allocation(
    checker: &mut Checker,
    nodes: &[P<Node>],
    names: &mut Names,
    literal: P<Node>,
) -> Option<(HashMap<String, P<Node>>, Allocation)> {
    let proof = retained_walk(checker, nodes, names, literal)?;
    proof.all_methods.then_some((proof.methods, proof.walk))
}

fn retained_walk(
    checker: &mut Checker,
    nodes: &[P<Node>],
    names: &mut Names,
    literal: P<Node>,
) -> Option<RetainedWalk> {
    let own: HashMap<_, _> = ordinary_container_properties(checker, literal)?
        .into_iter()
        .collect();
    let actual = checker.get_type_at_location(literal);
    let mut methods = HashMap::default();
    for (name, &property) in &own {
        if crate::check::value_methods::receiver_method(literal, property)
            && checker
                .get_property_of_type_exported(actual, name)
                .is_some_and(|symbol| symbol.declarations() == [property])
        {
            methods.insert(name.clone(), property);
        }
    }
    if methods.is_empty() {
        return None;
    }
    let (walk, _) = walk_allocation(checker, nodes, names, literal, None, true, false)?;
    let writes = &walk.writes;
    if writes.any
        || writes.called.iter().any(|(name, calls)| {
            *calls != MemberCalls::Unresolved
                || writes.names.contains(name)
                || !(methods.contains_key(name)
                    || own.get(name).is_some_and(|&value| {
                        wrappers::skip_outer_expressions(value, wrappers::PARENTHESES).kind()
                            == Kind::ArrowFunction
                    }))
        })
    {
        return None;
    }
    methods.retain(|name, _| !writes.names.contains(name));
    let all_methods = own.iter().all(|(name, &property)| {
        property.kind() != Kind::MethodDeclaration || methods.contains_key(name)
    });
    Some(RetainedWalk {
        methods,
        walk,
        all_methods,
    })
}

/// An actual arrow origin does not acquire the record as its receiver. Only
/// the actual last own property of a plain allocation, unchanged by the
/// complete holder walk, can supply this fact. Captured or explicitly passed
/// holders still travel through the ordinary walk, including every write and
/// escape. The backward spelled-origin stratum cannot assume this allocation.
fn receiverless_own_calls(
    checker: &mut Checker,
    nodes: &[P<Node>],
    names: &mut Names,
    literal: P<Node>,
    writes: &Writes,
    ordered_member: Option<&str>,
) -> HashSet<String> {
    if !writes
        .called
        .values()
        .any(|calls| *calls == MemberCalls::Unresolved)
        || writes.any
        || literal.kind() != Kind::ObjectLiteralExpression
    {
        return HashSet::default();
    }
    let Some(properties) = plain_container_properties(checker, literal) else {
        return HashSet::default();
    };
    let own: HashMap<_, _> = properties.into_iter().collect();
    writes
        .called
        .iter()
        .filter(|(name, calls)| {
            **calls == MemberCalls::Unresolved
                && (!writes.names.contains(*name) || {
                    // A replaced own function can be called before or after
                    // any store. Prove every actual input without assuming
                    // which one reaches the call.
                    let field = Step::Member((*name).clone());
                    let mut stores = writes.stored.iter().filter(|w| w.part == field).peekable();
                    ordered_member == Some(name.as_str())
                        && !writes.unlisted
                        && writes.updates.is_empty()
                        && stores.peek().is_some()
                        && stores.all(|w| {
                            w.target.is_some() && receiverless_value(checker, nodes, names, w.value)
                        })
                })
                && own
                    .get(*name)
                    .is_some_and(|&value| receiverless_value(checker, nodes, names, value))
        })
        .map(|(name, _)| name.clone())
        .collect()
}

/// Complete actual function origins from the existing spelled-value census.
/// A literal-container read is unknown here, so this never relies on the
/// allocation whose receiver effect is being established.
pub fn receiverless_value(
    checker: &mut Checker,
    nodes: &[P<Node>],
    names: &mut Names,
    value: P<Node>,
) -> bool {
    let value = wrappers::skip_outer_expressions(value, wrappers::PARENTHESES);
    if value.kind() == Kind::ArrowFunction {
        return true;
    }
    spelled_functions(checker, nodes, names, value).is_some_and(|mut origins| {
        origins.all(|function| {
            function.kind() == Kind::ArrowFunction
                || receiverless_declared_function(checker, nodes, names, function)
        })
    })
}

/// The complete, nonempty actual function origins of a value from the
/// existing lower spelled census. It never assumes a literal-container proof.
pub fn spelled_functions(
    checker: &mut Checker,
    nodes: &[P<Node>],
    names: &mut Names,
    value: P<Node>,
) -> Option<impl Iterator<Item = P<Node>> + use<>> {
    let spelled = names
        .spelled
        .get_or_insert_with(HeldObjects::boxed_invocation_proof);
    std::mem::swap(&mut spelled.names.index, &mut names.index);
    let origins = spelled.spelled(checker, nodes, value);
    std::mem::swap(&mut spelled.names.index, &mut names.index);
    let origins = origins?;
    if origins.is_empty()
        || origins
            .iter()
            .any(|origin| !matches!(origin, Object::Function(_)))
    {
        return None;
    }
    Some(origins.into_iter().filter_map(|origin| match origin {
        Object::Function(function) => Some(function),
        _ => None,
    }))
}

pub fn receiverless_declared_function(
    checker: &mut Checker,
    nodes: &[P<Node>],
    names: &mut Names,
    function: P<Node>,
) -> bool {
    if function.kind() != Kind::FunctionDeclaration
        || !function.modifier_flags().is_empty()
        || !crate::check::registration::function_tags::plain_function(function)
        || crate::check::method_values::reads_receiver(function)
        || function
            .parameters()
            .iter()
            .any(|&parameter| tsrs_ast::is_this_parameter(parameter))
    {
        return false;
    }
    let Some(name) = function.name() else {
        return false;
    };
    let (mut flow, index, spelled) = names.walk(checker, nodes);
    let exact = flow.unassigned(name).is_some_and(|symbol| {
        symbol.declarations() == [function] && function_of_name(symbol) == Some(function)
    });
    *index = flow.index;
    *spelled = flow.spelled;
    exact
}

impl Flow<'_> {
    fn holder_view(&mut self, holder: Holder, path: &[Step]) -> Option<P<Type>> {
        let ty = match holder {
            Holder::Expression(node) => element_types::type_at(self.checker, node),
            Holder::Binding(symbol) => element_types::symbol_type(self.checker, symbol),
        };
        let mut value = Value::of(ty);
        for step in path {
            if !exact_view_type(value.narrow) {
                return None;
            }
            value = self.part(&value, step).ok()??;
        }
        exact_view_type(value.narrow).then_some(value.narrow)
    }

    /// Project the same holder paths that the whole walk followed using the
    /// ordinary type-part authority. Check each possible member's own type,
    /// not a union of the types that separate holders accept.
    fn added_member_places(
        &mut self,
        holders: &[(Holder, Vec<Step>)],
        name: &str,
        given: P<Type>,
    ) -> Option<HashSet<P<Type>>> {
        if !widening::is_primitive(given) {
            return None;
        }
        let mut places = HashSet::default();
        places.insert(given);
        for (holder, path) in holders {
            let ty = self.holder_view(*holder, path)?;
            for arm in self.arms(ty) {
                if !exact_view_type(arm) {
                    return None;
                }
                let property = self.checker.get_property_of_type_exported(arm, name);
                let Some(property) = property else {
                    if !self
                        .checker
                        .get_index_infos_of_type_exported(arm)
                        .is_empty()
                    {
                        return None;
                    }
                    continue;
                };
                // The member is absent when the allocation is made. No
                // required or non-primitive view of it is proved here.
                let place = element_types::symbol_type(self.checker, property);
                if !property.flags().intersects(tsrs_ast::SymbolFlags::Optional)
                    || !widening::is_primitive(place)
                {
                    return None;
                }
                places.insert(place);
            }
        }
        Some(places)
    }

    /// Takes what the node around `node`, whose value can be the object, does with it.
    pub(super) fn whole_expression(&mut self, node: P<Node>, value: &Value) -> Result<(), Refusal> {
        match sink(node) {
            Sink::Through(parent) => self.through(parent, value),
            // `instanceof` hands its left operand to the right one's `Symbol.hasInstance`.
            Sink::Unused if is_instance_tested(node) => return Err(unfollowed(node)),
            Sink::Unused | Sink::Compared => {}
            // The copy has the values of the object's members and is not the object. Why not of
            // a container: the copy would hold what the container holds.
            Sink::ObjectSpread(_) if value.path.is_empty() => {}
            Sink::Member(access) | Sink::Element(access) => {
                return self.whole_access(access, value);
            }
            Sink::ArrayElement(literal) => {
                self.push(Holder::Expression(literal), value.within(Step::Element));
            }
            Sink::Property { literal, name } if is_plain_container(self.checker, literal) => {
                let member = member_name(name).ok_or_else(|| unfollowed(node))?;
                self.push(
                    Holder::Expression(literal),
                    value.within(Step::Member(member)),
                );
            }
            Sink::Iterated(statement) => return self.whole_loop(statement, value),
            Sink::Assigned { binary, target } => {
                let target = tsrs_ast::skip_parentheses(target);
                if target.kind() == Kind::Identifier {
                    let symbol = named(self.checker, target).ok_or_else(|| unfollowed(binary))?;
                    self.push(Holder::Binding(symbol), value.clone());
                } else {
                    self.whole_stored(target, value)?;
                }
                self.through(binary, value);
            }
            Sink::Initializes(declaration) if declaration.kind() == Kind::PropertyDeclaration => {
                return self.whole_field(declaration, value);
            }
            Sink::Initializes(declaration)
                if declaration.kind() == Kind::VariableDeclaration
                    && declaration.name().is_some_and(tsrs_ast::is_binding_pattern) =>
            {
                let pattern = declaration.name().ok_or_else(|| unfollowed(declaration))?;
                return self.whole_pattern(pattern, value);
            }
            Sink::Initializes(declaration) => {
                let symbol = declaration
                    .name()
                    .filter(|_| declaration.kind() == Kind::VariableDeclaration)
                    .and_then(|name| self.checker.symbol_at(name))
                    .ok_or_else(|| unfollowed(declaration))?;
                self.push(Holder::Binding(symbol), value.clone());
            }
            Sink::Argument(call) => return self.whole_argument(call, node, value),
            Sink::Returned(Some(function)) => return self.whole_returned(function, node, value),
            Sink::Returned(None)
            | Sink::Callee(_)
            | Sink::Tag(_)
            | Sink::Thrown
            | Sink::Property { .. }
            | Sink::Spread(_)
            | Sink::ObjectSpread(_)
            | Sink::Awaited(_)
            | Sink::Yielded { .. }
            | Sink::Declares(_)
            | Sink::Default(_)
            | Sink::Unknown(_) => return Err(unfollowed(node)),
        }
        Ok(())
    }

    /// A member or element of what is followed: the object, or a container of it. A call of it is
    /// handed the holder. Of the object, a write is recorded, and a read answers a primitive or
    /// what every object has from `Object`, which is not the object. Of a container, a read that
    /// may answer the object is followed.
    fn whole_access(&mut self, access: P<Node>, value: &Value) -> Result<(), Refusal> {
        if self.presence_only
            && let Some(Step::Member(target)) = value.path.first()
            && let Some(Step::Member(other)) = accessed_part(self.checker, access)
            && other != *target
        {
            return Ok(());
        }
        let written = write_of(access);
        if value.path.is_empty() && written.as_ref().is_none_or(|write| write.reads) {
            self.observations.insert(access);
        }
        if let Some(write) = &written
            && !self.presence_only
            && (!write.is_direct() || !self.stores_harmlessly(access, write, value))
        {
            return Err(unfollowed(access));
        }
        match sink(unwrapped(access)) {
            // Of the object itself, a member it does not have is no function to hand it to.
            Sink::Callee(_) if value.path.is_empty() => {
                let Some(Step::Member(name)) = accessed_part(self.checker, access) else {
                    return Err(unfollowed(access));
                };
                self.called_on_object(access, name, value);
                return Ok(());
            }
            Sink::Callee(_) => return self.whole_method(access, value),
            Sink::Tag(_) => return Err(unfollowed(access)),
            _ => {}
        }
        let Some((step, rest)) = value.path.split_first() else {
            if let Some(write) = written {
                self.written_to_object(access, &write);
            }
            return Ok(());
        };
        // A direct write replaces what the container holds, and reads none of it. Why not `||=`
        // and the like: they answer what it held, which would then have a holder not followed.
        if let Some(write) = written {
            return (!write.reads)
                .then_some(())
                .ok_or_else(|| unfollowed(access));
        }
        // A key that is not named may name a method, which answers elements to whoever calls it.
        let part = accessed_part(self.checker, access).ok_or_else(|| unfollowed(access))?;
        let answers = match (step, part) {
            (Step::Element, Step::Element) => true,
            (Step::Member(held), Step::Member(read)) => *held == read,
            // Why a number: the one member of an array that is not a method is `length`, and of
            // a `Map` is `size`.
            (Step::Element | Step::MapValue, Step::Member(_))
                if access.kind() == Kind::PropertyAccessExpression
                    && element_types::type_at(self.checker, access)
                        .flags()
                        .intersects(TypeFlags::NumberLike) =>
            {
                false
            }
            _ => return Err(unfollowed(access)),
        };
        if answers {
            let mut taken = value.clone();
            taken.path = rest.to_vec();
            self.push(Holder::Expression(access), taken);
        }
        Ok(())
    }

    /// What is followed is destructured by `pattern`: follows each name that takes the object,
    /// or a container of it, as [`Self::whole_access`] does a read.
    fn whole_pattern(&mut self, pattern: P<Node>, value: &Value) -> Result<(), Refusal> {
        let refused = || unfollowed(pattern);
        // A pattern observes the object even when none of its bindings holds the object.
        let Some((step, rest)) = value.path.split_first() else {
            self.observations.insert(pattern);
            return Ok(());
        };
        for &element in pattern.elements() {
            let Some(name) = element.name() else {
                continue;
            };
            let part = bound_part(element).ok_or_else(refused)?;
            let answers = match (step, &part) {
                (Step::Element, Step::Element) => true,
                (Step::Member(held), Step::Member(read)) => held == read,
                _ => return Err(refused()),
            };
            if !answers {
                continue;
            }
            let mut taken = value.clone();
            taken.path = rest.to_vec();
            if tsrs_ast::is_binding_pattern(name) {
                self.whole_pattern(name, &taken)?;
            } else {
                let symbol = self.checker.symbol_at(name).ok_or_else(refused)?;
                self.push(Holder::Binding(symbol), taken);
            }
        }
        Ok(())
    }

    /// Forward containment only follows a pure visitor: the other element callbacks may
    /// answer an element or a collection, which needs its own holder proof.
    fn visitor_parameter(&mut self, found: &CollectionCall) -> Option<Option<P<Node>>> {
        if found.method != Method::Visits {
            return None;
        }
        self.element_callback_parameter(found)
    }

    /// The actual spelled callback receives the element without being handed the receiver.
    /// Neither this binding nor the receiver-origin proof says where the callback result goes.
    fn element_callback_parameter(&mut self, found: &CollectionCall) -> Option<Option<P<Node>>> {
        let [callback] = found.call.arguments()[..] else {
            return None;
        };
        let parameters = tsrs_ast::is_function_expression_or_arrow_function(callback)
            .then(|| callback.parameters())?;
        // Why two: the third is the array. Why `arguments`: it names the array without a third.
        // Why no name of its own: the callback can call itself by it, or hand itself on.
        if !found.method.passes_receiver_element()
            || callback.name().is_some()
            || parameters.len() > 2
            || self.index().with_arguments.contains(&callback)
            || parameters.iter().any(|&parameter| {
                tsrs_ast::is_this_parameter(parameter)
                    || parameter
                        .as_parameter_declaration()
                        .dot_dot_dot_token()
                        .is_some()
            })
        {
            return None;
        }
        Some(parameters.first().copied())
    }

    /// An exact inline ordinary callback whose returned value/receiver subset
    /// introduces the result holders we follow. Async and generator returns do
    /// not directly put their returned object into an array element.
    fn result_callback(
        &mut self,
        found: &CollectionCall,
    ) -> Option<(CallbackResultHolders, Option<P<Node>>)> {
        let holders = found.callback_result_holders(self.checker)?;
        Some((holders, self.ordinary_callback_parameter(found)?))
    }

    fn ordinary_callback_parameter(&mut self, found: &CollectionCall) -> Option<Option<P<Node>>> {
        let parameter = self.element_callback_parameter(found)?;
        let callback = *found.call.arguments().first()?;
        (!callback.modifier_flags().contains(ModifierFlags::Async) && !is_generator(callback))
            .then_some(parameter)
    }

    /// A direct write into a part of the object: records the name, and what it puts there.
    fn written_to_object(&mut self, access: P<Node>, write: &Write) {
        let part = accessed_part(self.checker, access);
        let Some(writes) = &mut self.whole else {
            return;
        };
        if write.deletes {
            match &part {
                Some(Step::Member(name)) => {
                    writes.deleted.insert(name.clone());
                }
                _ => writes.deleted_any = true,
            }
        }
        if self.presence_only {
            return;
        }
        match &part {
            Some(Step::Member(name)) => {
                writes.names.insert(name.clone());
            }
            Some(Step::Element | Step::Result | Step::MapValue) | None => writes.any = true,
        }
        match (part, write.value) {
            (Some(part), Some(stored)) if !write.reads => writes.stored.push(StoredWrite {
                part,
                value: stored,
                target: Some(access),
            }),
            // `delete`, `++` and the like put in no object. Why not `??=` and the like, which
            // name a value: whether they store it hangs on what the part holds.
            (Some(_), None) if write.deletes || write.reads => writes.updates.push(access),
            _ => writes.unlisted = true,
        }
    }

    /// The member `name` of the object is called: records the elements and map values that the
    /// call puts in, and follows the map that `set` answers.
    fn called_on_object(&mut self, access: P<Node>, name: String, value: &Value) {
        let found = CollectionCall::of_access(self.checker, access);
        // Whether it hands the callback the array, which an array alone is asked.
        let hands_on = found.as_ref().is_some_and(|found| {
            found.method.passes_receiver_element()
                && self.element_callback_parameter(found).is_none()
        });
        if let Some(found) = &found
            && found.method.sets_entry()
        {
            self.push(Holder::Expression(found.call), value.clone());
        }
        let Some(writes) = &mut self.whole else {
            return;
        };
        let calls = if found.is_some() {
            MemberCalls::Library
        } else {
            MemberCalls::Unresolved
        };
        match found {
            Some(found) if found.method.moves_elements() || found.method.sets_entry() => {
                // A spread puts in values that no argument spells.
                let spread = found
                    .call
                    .arguments()
                    .iter()
                    .any(|argument| argument.kind() == Kind::SpreadElement);
                if spread {
                    writes.unlisted = true;
                } else {
                    writes.stored.extend(
                        found
                            .stored()
                            .into_iter()
                            // Why not a key: nothing here reads one back.
                            .filter(|&(_, slot)| slot == StoredAs::Element)
                            .map(|(argument, _)| StoredWrite {
                                part: element_step(found.method),
                                value: argument,
                                target: None,
                            }),
                    );
                }
            }
            Some(_) => writes.unlisted |= hands_on,
            // The actual producer is checked against all writes once the walk ends.
            None => {}
        }
        writes
            .called
            .entry(name)
            .and_modify(|seen| {
                if *seen != calls {
                    *seen = MemberCalls::Mixed;
                }
            })
            .or_insert(calls);
    }

    /// The step that reads back what a store into `access` puts there: a part that
    /// [`accessed_part`] names and `Object` does not, whose value nothing runs unless called.
    fn slot(&mut self, access: P<Node>) -> Option<Step> {
        let step = accessed_part(self.checker, access)?;
        if let Step::Member(name) = &step
            && self.is_object_member(name)
        {
            return None;
        }
        Some(step)
    }

    /// Whether every object has a member `name` from `Object`; `true` where that cannot be read.
    fn is_object_member(&mut self, name: &str) -> bool {
        object_type(self.checker).is_none_or(|object| {
            self.checker
                .get_property_of_type_exported(object, name)
                .is_some()
        })
    }

    /// Whether the direct write `write` into `access`, a part of what `value` follows, can be let
    /// by whatever it stores. Of a container, only where it stores a part of the kind that holds
    /// the object. Why not every name of an array: a function stored as `join` would be run with
    /// the array by a conversion to text. Of anything else, only a value that the source shows to
    /// be a primitive. Why not by its type: a narrowed type can be out of date.
    fn stores_harmlessly(&mut self, access: P<Node>, write: &Write, value: &Value) -> bool {
        let Some(stored) = write.value else {
            // `delete`, `++` and the like put in no object; an `=` whose value is not told
            // apart, as through a cast, can put in any.
            return write.deletes || write.reads;
        };
        if matches!(origin(stored), Origin::Primitive) {
            return true;
        }
        let slot = self.slot(access);
        match value.path.first() {
            None => slot.is_some(),
            Some(Step::Element) => {
                slot == Some(Step::Element)
                    // An array takes nothing but a number as its length.
                    || slot == Some(Step::Member("length".to_string()))
            }
            Some(Step::Member(_)) => matches!(slot, Some(Step::Member(_))),
            Some(Step::Result | Step::MapValue) => false,
        }
    }

    /// The object is stored into `access`: follows every container that it can be a slot of.
    fn whole_stored(&mut self, access: P<Node>, value: &Value) -> Result<(), Refusal> {
        if let Some(&binding) = self
            .index
            .as_ref()
            .and_then(|index| index.behaviour_fields.get(&access))
        {
            self.push(Holder::Binding(binding), value.clone());
            return Ok(());
        }
        let step = self.slot(access).ok_or_else(|| unfollowed(access))?;
        let receiver = access.expression().ok_or_else(|| unfollowed(access))?;
        self.whole_contained(receiver, step, value)
    }

    /// The object is put one `step` into what `receiver` holds.
    fn whole_contained(
        &mut self,
        receiver: P<Node>,
        step: Step,
        value: &Value,
    ) -> Result<(), Refusal> {
        let spelled = self
            .spelled
            .get_or_insert_with(HeldObjects::boxed_invocation_proof);
        // The store receiver may be a registered call result. A fresh index
        // would lose its exact target and the arguments reaching each return.
        std::mem::swap(&mut spelled.names.index, &mut self.index);
        let containers = spelled.spelled(self.checker, self.nodes, receiver);
        std::mem::swap(&mut spelled.names.index, &mut self.index);
        let containers = containers
            .or_else(|| {
                if self.spelled_destinations_only || step != Step::Element {
                    return None;
                }
                spelled.callback_destinations(self.checker, self.nodes, receiver)
            })
            .ok_or_else(|| unfollowed(receiver))?;
        for container in containers {
            let literal = match (container, &step) {
                (Object::Array(literal) | Object::CallbackArray(literal), Step::Element)
                | (Object::Map(literal), Step::MapValue) => literal,
                (Object::Instance(class), Step::Member(name)) => {
                    self.whole_instances(receiver, class, name, value)?;
                    continue;
                }
                (Object::Literal(literal), Step::Member(_))
                    if is_plain_container(self.checker, literal) =>
                {
                    literal
                }
                _ => return Err(unfollowed(receiver)),
            };
            self.push(Holder::Expression(literal), value.within(step.clone()));
        }
        Ok(())
    }

    /// The object is the first value of a field: every instance that runs the initializer has it.
    fn whole_field(&mut self, declaration: P<Node>, value: &Value) -> Result<(), Refusal> {
        if let Some(&binding) = self
            .index
            .as_ref()
            .and_then(|index| index.behaviour_fields.get(&declaration))
        {
            self.push(Holder::Binding(binding), value.clone());
            return Ok(());
        }
        let refused = || unfollowed(declaration);
        let class = declaration.parent().ok_or_else(refused)?;
        let name = declaration
            .name()
            .filter(|name| name.kind() == Kind::Identifier)
            .ok_or_else(refused)?
            .text()
            .to_string();
        // Why not a static field: the class holds it, which is not followed.
        if tsrs_ast::has_static_modifier(declaration) || self.is_object_member(&name) {
            return Err(refused());
        }
        if self.presence_only {
            let mut classes: Vec<_> =
                crate::check::inheritance::below(self.checker, self.nodes, class)
                    .into_iter()
                    .collect();
            classes.push(class);
            classes.sort_by_key(|class| class.pos());
            classes.dedup();
            for each in classes {
                if each != class {
                    let held = self
                        .index()
                        .declarations
                        .get(&name)
                        .is_some_and(|declarations| {
                            declarations.iter().any(|&candidate| {
                                candidate != declaration
                                    && candidate.kind() == Kind::PropertyDeclaration
                                    && candidate.parent() == Some(each)
                            })
                        });
                    if held {
                        return Err(refused());
                    }
                }
                if each.decorators().is_empty() {
                    self.whole_instances(declaration, each, &name, value)?;
                    continue;
                }
                // A decorated behaviour is instantiated by the host, so its own `this`
                // occurrences are the complete holders inside this program. An unknown
                // construction could still build another instance.
                if !self
                    .index()
                    .constructions
                    .as_ref()
                    .is_some_and(|constructions| constructions.complete)
                {
                    return Err(refused());
                }
                let chain = crate::check::inheritance::chain(self.checker, each);
                let instances: Vec<_> = {
                    let index = self.index();
                    chain
                        .into_iter()
                        .filter_map(|owner| index.instance_this.get(&owner))
                        .flat_map(|nodes| nodes.iter().copied())
                        .collect()
                };
                for node in instances {
                    self.push(
                        Holder::Expression(node),
                        value.within(Step::Member(name.clone())),
                    );
                }
            }
            return Ok(());
        }
        for class in self.made_below(class).ok_or_else(refused)? {
            self.whole_instances(declaration, class, &name, value)?;
        }
        Ok(())
    }

    /// The object is in the field `name` of the instances of `class` itself: follows every
    /// expression that holds one as it is made.
    fn whole_instances(
        &mut self,
        at: P<Node>,
        class: P<Node>,
        name: &str,
        value: &Value,
    ) -> Result<(), Refusal> {
        let spelled = self
            .spelled
            .get_or_insert_with(HeldObjects::boxed_invocation_proof);
        // Why a field alone: an accessor hands the object to its code.
        if !spelled.plain_field(self.checker, self.nodes, class, name) {
            return Err(unfollowed(at));
        }
        let holders = self.instance_holders(class).ok_or_else(|| unfollowed(at))?;
        for holder in holders {
            self.push(
                Holder::Expression(holder),
                value.within(Step::Member(name.to_string())),
            );
        }
        Ok(())
    }

    /// A member of what is followed is called: a method of an instance that holds the object, or
    /// of an array or `Map` that holds it one that takes it in or out, or asks about an entry.
    fn whole_method(&mut self, access: P<Node>, value: &Value) -> Result<(), Refusal> {
        let refused = || unfollowed(access);
        let call = called_by(access).ok_or_else(refused)?;
        // Why let by: the method is a class's, and `this` in the classes of such a holder is
        // followed already.
        if let Some((Step::Member(_), _)) = value.path.split_first() {
            let spelled = self
                .spelled
                .get_or_insert_with(HeldObjects::boxed_invocation_proof);
            return spelled
                .spelled_methods(self.checker, self.nodes, access)
                .filter(|methods| !methods.is_empty())
                .map(drop)
                .ok_or_else(refused);
        }
        let Some((step @ (Step::Element | Step::MapValue), rest)) = value.path.split_first() else {
            return Err(refused());
        };
        if access.kind() != Kind::PropertyAccessExpression {
            return Err(refused());
        }
        let found = CollectionCall::of_access(self.checker, access).ok_or_else(refused)?;
        if *step == Step::MapValue {
            if !found.method.uses_entries() {
                return Err(refused());
            }
            if found.method.sets_entry() {
                self.push(Holder::Expression(call), value.clone());
            } else if found.method == Method::Answers {
                let mut taken = value.clone();
                taken.path = rest.to_vec();
                self.push(Holder::Expression(call), taken);
            }
            return Ok(());
        }
        let callback = if found.method == Method::Visits {
            Some((self.visitor_parameter(&found).ok_or_else(refused)?, None))
        } else if found.method.callback_result_holders().is_some() {
            let (result, parameter) = self.result_callback(&found).ok_or_else(refused)?;
            Some((parameter, Some(result)))
        } else {
            None
        };
        if let Some((taker, result)) = callback {
            if let Some(parameter) = taker {
                let name = parameter.name().ok_or_else(refused)?;
                let symbol = self.checker.symbol_at(name).ok_or_else(refused)?;
                let mut taken = value.clone();
                taken.path = rest.to_vec();
                self.push(Holder::Binding(symbol), taken);
            }
            match result {
                // A found element is the result itself, not an element of a
                // new container. This is a possible holder, not a presence proof.
                Some(CallbackResultHolders::ReceiverElement) => {
                    let mut taken = value.clone();
                    taken.path = rest.to_vec();
                    self.push(Holder::Expression(call), taken);
                }
                Some(CallbackResultHolders::ReceiverElements) => {
                    self.push(Holder::Expression(call), value.clone());
                }
                // The actual callback return is followed by whole_returned.
                Some(
                    CallbackResultHolders::CallbackElements
                    | CallbackResultHolders::FlattenedCallbackElements,
                )
                | None => {}
            }
            return Ok(());
        }
        if !found.method.moves_elements() {
            return Err(refused());
        }
        // Of those, `push` and `unshift` answer the new length, and what they store is followed
        // from the argument.
        if found.method == Method::Takes {
            let mut taken = value.clone();
            taken.path = rest.to_vec();
            self.push(Holder::Expression(call), taken);
        } else if found.method == Method::Splice {
            // Answers a new array of what it takes out.
            self.push(Holder::Expression(call), value.clone());
        }
        Ok(())
    }

    /// The object is an argument of a method that stores it: follows the arrays and maps it goes
    /// into. Which methods they are is judged where the walk of the container meets the call.
    fn whole_stored_argument(
        &mut self,
        call: P<Node>,
        argument: P<Node>,
        value: &Value,
    ) -> Option<Result<(), Refusal>> {
        let found = CollectionCall::of(self.checker, call)?;
        (found.slot_of(argument) == Some(StoredAs::Element))
            .then(|| self.whole_contained(found.receiver, element_step(found.method), value))
    }

    /// `for`-`of` over what is followed. Over the object itself it takes out what the object
    /// holds, which is not the object. Over a container, the name that each turn declares holds
    /// what it takes out.
    fn whole_loop(&mut self, statement: P<Node>, value: &Value) -> Result<(), Refusal> {
        let refused = || unfollowed(statement);
        let parts = statement.as_for_in_or_of_statement();
        let initializer = parts.initializer();
        if statement.kind() != Kind::ForOfStatement {
            return Err(refused());
        }
        let Some((step, rest)) = value.path.split_first() else {
            // The actual Array itself is observed by the iterator. Adoption
            // can run code with a contained element, not the array value.
            // Keep following every alias and write of the array.
            return (parts.await_modifier().is_none()
                || self.checker.is_array_type_exported(value.narrow))
            .then_some(())
            .ok_or_else(refused);
        };
        if parts.await_modifier().is_some()
            || *step != Step::Element
            || initializer.kind() != Kind::VariableDeclarationList
        {
            return Err(refused());
        }
        let mut taken = value.clone();
        taken.path = rest.to_vec();
        for &declaration in initializer
            .as_variable_declaration_list()
            .declarations()
            .nodes()
        {
            let symbol = declaration
                .name()
                .filter(|name| name.kind() == Kind::Identifier)
                .and_then(|name| self.checker.symbol_at(name))
                .ok_or_else(refused)?;
            self.push(Holder::Binding(symbol), taken.clone());
        }
        Ok(())
    }

    /// The object is held by the name `symbol`: follows every use of it.
    pub(super) fn whole_binding(
        &mut self,
        symbol: P<Symbol>,
        value: &Value,
    ) -> Result<(), Refusal> {
        for used in self.private_uses(symbol)? {
            match write_of(used) {
                // A new value of the name leaves the object where it was.
                Some(write) if !write.reads && !write.deletes => {}
                // `a ||= b` answers what `a` holds, which its sink says; `++` and the like make
                // a primitive of it, through `valueOf`, which no holder can have replaced.
                Some(_) | None => self.push(Holder::Expression(used), value.clone()),
            }
        }
        Ok(())
    }

    fn private_uses(&mut self, symbol: P<Symbol>) -> Result<Vec<P<Node>>, Refusal> {
        if let Some(uses) = self
            .index
            .as_ref()
            .and_then(|index| index.field_uses.get(&symbol))
        {
            return Ok(uses.clone());
        }
        let shared = || "a name that others can reach holds it".to_string();
        let [declaration] = symbol.declarations()[..] else {
            return Err(shared());
        };
        // Why `let` and `const`: a `var` of a script is also a property of `globalThis`.
        // A binding element is declared as its outermost pattern is.
        let root = tsrs_ast::get_root_declaration(declaration);
        let held = match root.kind() {
            Kind::VariableDeclaration => root.parent().is_some_and(|list| {
                list.kind() == Kind::VariableDeclarationList
                    && list.flags().intersects(NodeFlags::Let | NodeFlags::Const)
                    && list.parent().is_some_and(|statement| {
                        !statement.modifier_flags().contains(ModifierFlags::Export)
                    })
            }),
            Kind::Parameter => true,
            _ => false,
        };
        if !held
            || declaration
                .name()
                .is_none_or(|name| name.kind() != Kind::Identifier)
            || self.index().exported.contains(&symbol)
            || !self.own_code(declaration)
        {
            return Err(shared());
        }
        self.index().uses.get(&symbol).cloned().ok_or_else(shared)
    }

    pub(super) fn own_code(&self, declaration: P<Node>) -> bool {
        self.declared.contains(&declaration)
            && !std::iter::successors(Some(declaration), |node| node.parent()).any(|node| {
                node.flags().intersects(NodeFlags::Ambient)
                    || node.kind() == Kind::ModuleDeclaration
            })
    }

    /// The function that a call of the name `symbol` runs, where nothing but that name reaches
    /// it: it is not exported, not in a namespace, and has no name of its own beside it.
    pub(super) fn only_named(&mut self, symbol: P<Symbol>) -> Option<P<Node>> {
        let function = function_of_name(symbol)?;
        let declaration = match function.kind() {
            Kind::FunctionDeclaration => function,
            _ => symbol.value_declaration()?,
        };
        let second_name = function.kind() == Kind::FunctionExpression && function.name().is_some();
        let exported = self.index().exported.contains(&symbol)
            || std::iter::successors(Some(declaration), |node| node.parent())
                .take(3)
                .any(|node| node.modifier_flags().contains(ModifierFlags::Export));
        (!second_name && !exported && self.own_code(declaration)).then_some(function)
    }

    /// The object is an argument of `call`: follows the parameter that takes it.
    fn whole_argument(
        &mut self,
        call: P<Node>,
        argument: P<Node>,
        value: &Value,
    ) -> Result<(), Refusal> {
        if value.path.is_empty()
            && self
                .index()
                .scalar_tuple_reads
                .as_ref()
                .is_some_and(|reads| reads.contains(&argument))
        {
            return Ok(());
        }
        if let Some(stored) = self.whole_stored_argument(call, argument, value) {
            return stored;
        }
        let parameters = self
            .only_parameters(call, argument)
            .ok_or_else(|| unfollowed(call))?;
        for parameter in parameters {
            self.push(Holder::Binding(parameter), value.clone());
        }
        Ok(())
    }

    /// The parameters that can take `argument`: of the one function a call by name runs, of each
    /// method that a call on known instances runs, or of the one direct constructor that `new`
    /// builds in a closed ordinary class.
    fn only_parameters(&mut self, call: P<Node>, argument: P<Node>) -> Option<Vec<P<Symbol>>> {
        if call.kind() == Kind::NewExpression {
            let constructor = self.calls.of(self.checker, self.nodes, call)?;
            let calls = self.constructor_invocations(constructor)?;
            if !calls.contains(&call) {
                return None;
            }
            let position = position_of(call, argument)?;
            let parameter = *constructor.parameters().get(position)?;
            self.stable_parameter(parameter)?;
            return Some(vec![self.checker.symbol_at(parameter.name()?)?]);
        }
        if call.kind() != Kind::CallExpression {
            return None;
        }
        let callee = tsrs_ast::skip_parentheses(call.expression()?);
        let functions = if callee.kind() == Kind::Identifier {
            let symbol = named(self.checker, callee)?;
            vec![self.only_named(symbol)?]
        } else if let Some(&method) = self.index().behaviour_targets.get(&call) {
            vec![method]
        } else {
            // Why not by the receiver's type: it can hold an object with another method.
            let spelled = self
                .spelled
                .get_or_insert_with(HeldObjects::boxed_invocation_proof);
            let methods = spelled.spelled_methods(self.checker, self.nodes, callee)?;
            // Why: with none, nothing says where the argument goes.
            (!methods.is_empty()).then_some(methods)?
        };
        let position = position_of(call, argument)?;
        functions
            .into_iter()
            .map(|function| self.parameter_at(function, position))
            .collect()
    }

    /// The one direct constructor implementation of a closed ordinary class. A plain required
    /// parameter is checked by [`Self::stable_parameter`]; another parameter may have a default,
    /// whose reads are guarded by their position. `None` where the class is exported, extended or
    /// extending, its constructor can be reached as a value, the construction inventory is
    /// incomplete, or a parameter property, rest or binding pattern is present.
    fn closed_constructor(&mut self, constructor: P<Node>) -> Option<P<Node>> {
        if constructor.kind() != Kind::Constructor || constructor.body().is_none() {
            return None;
        }
        let class = constructor
            .parent()
            .filter(|class| class.kind() == Kind::ClassDeclaration)?;
        let constructors: Vec<_> = class
            .members()
            .iter()
            .copied()
            .filter(|member| member.kind() == Kind::Constructor)
            .collect();
        let bad_parameter = constructor.parameters().iter().any(|&parameter| {
            parameter.kind() != Kind::Parameter
                || tsrs_ast::is_this_parameter(parameter)
                || !parameter.modifier_flags().is_empty()
                || !parameter.decorators().is_empty()
                || parameter
                    .as_parameter_declaration()
                    .dot_dot_dot_token()
                    .is_some()
                || parameter
                    .name()
                    .is_none_or(|name| name.kind() != Kind::Identifier)
        });
        if constructors != [constructor] || bad_parameter {
            return None;
        }
        self.closed_class(class)?;
        if self.index().with_arguments.contains(&constructor) {
            return None;
        }
        Some(class)
    }

    /// Every actual construction of the closed constructor's class, each authenticated through
    /// [`CalledBodies::of`] as the direct target of this constructor.
    fn constructor_invocations(&mut self, constructor: P<Node>) -> Option<Vec<P<Node>>> {
        let class = self.closed_constructor(constructor)?;
        let calls = self.news(class)?;
        if calls.is_empty()
            || calls
                .iter()
                .any(|&call| !Self::fixed_call(constructor, call))
        {
            return None;
        }
        for &call in &calls {
            if self.calls.of(self.checker, self.nodes, call) != Some(constructor) {
                return None;
            }
        }
        Some(calls)
    }

    fn parameter_at(&mut self, function: P<Node>, position: usize) -> Option<P<Symbol>> {
        // Why: `arguments` is a second name for every parameter, and names one that is not there.
        if self.index().with_arguments.contains(&function) {
            return None;
        }
        let parameters = function.parameters();
        // A `this` parameter takes no argument.
        if parameters
            .first()
            .is_some_and(|&first| tsrs_ast::is_this_parameter(first))
        {
            return None;
        }
        let parameter = *parameters.get(position)?;
        if parameter
            .as_parameter_declaration()
            .dot_dot_dot_token()
            .is_some()
            || !parameter.modifier_flags().is_empty()
        {
            return None;
        }
        self.checker.symbol_at(parameter.name()?)
    }

    fn static_invocations(&mut self, function: P<Node>) -> Option<Vec<P<Node>>> {
        self.closed_class(function.parent()?)?;
        self.index()
            .static_reads
            .get(&function)?
            .iter()
            .map(|&access| match sink(access) {
                Sink::Callee(call) if call.kind() == Kind::CallExpression => Some(call),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()
    }

    fn stable_calls(&mut self, function: P<Node>) -> Option<Vec<P<Node>>> {
        let parameters = function.parameters();
        for &parameter in parameters {
            self.unassigned_parameter(parameter)?;
        }
        let defaults = parameters.iter().any(|p| p.initializer().is_some());
        if defaults && function.modifier_flags().contains(ModifierFlags::Public) {
            return None;
        }
        let calls = if tsrs_ast::has_static_modifier(function) {
            self.static_invocations(function)?
        } else {
            self.invocations(function)?
        };
        if calls.is_empty()
            || self.index().with_arguments.contains(&function)
            || parameters
                .first()
                .is_some_and(|&first| tsrs_ast::is_this_parameter(first))
            || calls.iter().any(|&call| {
                let given = call.arguments().len();
                given > parameters.len()
                    || parameters[given..]
                        .iter()
                        .any(|p| p.initializer().is_none())
                    || !Self::fixed_call(function, call)
            })
        {
            return None;
        }
        Some(calls)
    }

    /// The exact private implementation and complete supplied argument census.
    /// Stable-value and callable-component consumers share this one provider;
    /// the latter may independently prove defaults and subsequent stores.
    fn private_arguments(
        &mut self,
        parameter: P<Node>,
        unassigned: bool,
    ) -> Option<(usize, Vec<P<Node>>)> {
        let method = parameter.parent()?;
        if method.kind() != Kind::MethodDeclaration
            || !parameter.decorators().is_empty()
            || !method.modifier_flags().contains(ModifierFlags::Private)
            || !method.decorators().is_empty()
            || !method.type_parameters().is_empty()
            || method.parent()?.kind() != Kind::ClassDeclaration
            || !method.parent()?.type_parameters().is_empty()
            || !matches!(self.checker.symbol_at(method.name()?)?.declarations(), [only] if *only == method)
            || method
                .parameters()
                .iter()
                .any(|&p| tsrs_ast::is_this_parameter(p))
        {
            return None;
        }
        let at = method.parameters().iter().position(|&p| p == parameter)?;
        if parameter.initializer().is_some() {
            // A stable supplied-value proof cannot cover a default. The
            // closed callable component proves the default producer separately.
            if unassigned {
                return None;
            }
            return self.tag_parameter_arguments_with(
                parameter,
                Self::private_method_invocations,
                false,
            );
        }
        self.parameter_binding(parameter)?;
        if unassigned {
            self.unassigned_parameter(parameter)?;
        }
        let calls = self.private_method_invocations(method)?;
        let arguments = calls
            .into_iter()
            .map(|call| {
                if !Self::fixed_call(method, call) {
                    return None;
                }
                call.arguments().get(at).copied()
            })
            .collect::<Option<Vec<_>>>()?;
        Some((at, arguments))
    }

    fn private_method_invocations(&mut self, method: P<Node>) -> Option<Vec<P<Node>>> {
        let calls = self.calls_of(method)?;
        if calls.is_empty() || self.index().with_arguments.contains(&method) {
            return None;
        }
        Some(calls)
    }

    fn fixed_call(function: P<Node>, call: P<Node>) -> bool {
        !call
            .arguments()
            .iter()
            .any(|arg| arg.kind() == Kind::SpreadElement)
            && !std::iter::successors(call.parent(), |node| node.parent())
                .any(|body| body == function)
    }

    fn stable_arguments_for(&mut self, parameter: P<Node>) -> Option<Vec<P<Node>>> {
        self.stable_parameter(parameter)?;
        self.arguments_for(parameter, true)
            .filter(|arguments| !arguments.is_empty())
            .or_else(|| {
                self.private_arguments(parameter, true)
                    .map(|(_, arguments)| arguments)
            })
    }

    /// A parameter with no other source or write: all its known calls supply its argument.
    fn stable_parameter(&mut self, parameter: P<Node>) -> Option<()> {
        if parameter.initializer().is_some() {
            return None;
        }
        self.unassigned_parameter(parameter)
    }

    fn unassigned_parameter(&mut self, parameter: P<Node>) -> Option<()> {
        let symbol = self.parameter_binding(parameter)?;
        (self.unassigned(parameter.name()?) == Some(symbol)).then_some(())
    }

    /// The same checked ordinary binding may have later stores. A representation
    /// component proves those stores separately; a stable value proof cannot.
    fn parameter_binding(&mut self, parameter: P<Node>) -> Option<P<Symbol>> {
        if parameter.kind() != Kind::Parameter || parameter.question_token().is_some() {
            return None;
        }
        let name = parameter
            .name()
            .filter(|name| name.kind() == Kind::Identifier)?;
        let symbol = self.checker.symbol_at(name)?;
        if symbol.value_declaration() != Some(parameter)
            || !matches!(symbol.declarations(), [declaration] if *declaration == parameter)
            || !self.index().uses.contains_key(&symbol)
        {
            return None;
        }
        if !parameter.modifier_flags().is_empty()
            || parameter
                .as_parameter_declaration()
                .dot_dot_dot_token()
                .is_some()
        {
            return None;
        }
        Some(symbol)
    }

    fn const_binding_is_closed_argument(&mut self, symbol: P<Symbol>) -> bool {
        use crate::check::value_flow::{ObjectUse, Sink, object_use};
        let uses = match self.private_uses(symbol) {
            Ok(uses) => uses,
            Err(_) => return false,
        };
        for use_site in uses {
            if let Some(declaration) = symbol.value_declaration()
                && declaration.name() == Some(use_site)
            {
                continue;
            }
            match object_use(use_site) {
                ObjectUse::Dropped | ObjectUse::Reads(_) => {}
                ObjectUse::Invokes => {}
                ObjectUse::Writes => return false,
                ObjectUse::Kept(kept) => match kept {
                    Sink::Argument(_) => {}
                    _ => return false,
                },
            }
        }
        true
    }

    fn parameter_closed_for_record_projection(
        &mut self,
        parameter: P<Node>,
        returns_input: bool,
    ) -> bool {
        use crate::check::value_flow::{ObjectUse, object_use};
        if self.unassigned_parameter(parameter).is_none() {
            return false;
        }
        let function = match parameter.parent() {
            Some(function) => function,
            None => return false,
        };
        let name = match parameter.name() {
            Some(name) => name,
            None => return false,
        };
        let Some(symbol) = self.checker.symbol_at(name) else {
            return false;
        };
        let uses = match self.private_uses(symbol) {
            Ok(uses) => uses,
            Err(_) => return false,
        };
        for use_site in uses {
            if Some(use_site) == Some(name) {
                continue;
            }
            if crate::check::value_flow::running_code(use_site) != Some(function) {
                return false;
            }
            match object_use(use_site) {
                ObjectUse::Invokes | ObjectUse::Reads(_) | ObjectUse::Dropped => {}
                ObjectUse::Kept(crate::check::value_flow::Sink::Returned(Some(owner)))
                    if returns_input && owner == function => {}
                ObjectUse::Writes | ObjectUse::Kept(_) => return false,
            }
        }
        true
    }

    fn stable_read_binding(
        &mut self,
        read: P<Node>,
        return_reads: &HashSet<P<Node>>,
    ) -> Option<P<Symbol>> {
        let symbol = self.unassigned(read)?;
        let declaration = symbol.value_declaration()?;
        let owner = crate::check::value_flow::running_code(read)?;
        if crate::check::value_flow::running_code(declaration) != Some(owner) {
            return None;
        }
        let uses = self.private_uses(symbol).ok()?;
        if !uses.contains(&read)
            || uses.iter().any(|&use_| {
                crate::check::value_flow::running_code(use_) != Some(owner)
                    && !return_reads.contains(&use_)
            })
        {
            return None;
        }
        let initialized = if declaration.kind() == Kind::Parameter {
            self.stable_parameter(declaration)?;
            !self.index().with_arguments.contains(&owner)
                && crate::check::initialized::parameter_initialized_before(declaration, read)
        } else {
            crate::check::initialized::initialized_before(declaration, read)
        };
        initialized.then_some(symbol)
    }

    /// The arguments that fill `parameter`, one for each call that passes one.
    /// `complete` requires every exact call to supply the position and refuses recursive calls.
    fn arguments_for(&mut self, parameter: P<Node>, complete: bool) -> Option<Vec<P<Node>>> {
        let function = parameter.parent()?;
        let parameters = function.parameters();
        let position = parameters.iter().position(|&each| each == parameter)?;
        // A `this` parameter takes no argument.
        if parameters
            .first()
            .is_some_and(|&first| tsrs_ast::is_this_parameter(first))
            || parameter
                .as_parameter_declaration()
                .dot_dot_dot_token()
                .is_some()
            || !parameter.modifier_flags().is_empty()
        {
            return None;
        }
        let constructor = function.kind() == Kind::Constructor;
        if constructor {
            self.stable_parameter(parameter)?;
        }
        let calls = if let Some(calls) = self.index().behaviour_calls.get(&function) {
            calls.clone()
        } else if constructor {
            self.constructor_invocations(function)?
        } else if complete {
            self.invocations(function)?
        } else {
            self.calls_by_name(function)?
        };
        // Why: `arguments` is a second name for every parameter, and can store into it.
        if self.index().with_arguments.contains(&function) {
            return None;
        }
        let mut passed = Vec::new();
        for call in calls {
            if (complete || constructor)
                && (call.arguments().len() <= position || !Self::fixed_call(function, call))
            {
                return None;
            }
            for (at, &given) in call.arguments().iter().enumerate().take(position + 1) {
                if given.kind() == Kind::SpreadElement {
                    return None;
                }
                if at == position {
                    passed.push(given);
                }
            }
        }
        Some(passed)
    }

    fn invocations(&mut self, function: P<Node>) -> Option<Vec<P<Node>>> {
        let member = method_fields::declaring_member(function);
        if method_fields::method_body(member) != Some(function) {
            return self.calls_by_name(function);
        }
        self.class_invocations(member.parent()?)?
            .get(&function)
            .cloned()
    }

    fn unreferenced_method(&mut self, member: P<Node>) -> Option<bool> {
        let class = member.parent()?;
        if member.kind() != Kind::MethodDeclaration
            || member.modifier_flags().contains(ModifierFlags::Public)
            || !member.type_parameters().is_empty()
            || class.kind() != Kind::ClassDeclaration
            || !class.type_parameters().is_empty()
            || !self.declared.contains(&member)
        {
            return None;
        }
        let symbol = self.checker.symbol_at(class.name()?)?;
        if !self.index().uses.contains_key(&symbol) {
            return None;
        }
        if tsrs_ast::has_static_modifier(member) {
            self.closed_class(class)?;
            return Some(!self.index().static_reads.contains_key(&member));
        }
        self.closed_class(class)?;
        Some(!self.class_invocations(class)?.contains_key(&member))
    }

    fn class_invocations(&mut self, class: P<Node>) -> Option<&index::InstanceCalls> {
        let root = *crate::check::inheritance::chain(self.checker, class).last()?;
        if !self.index().invocations.contains_key(&root) {
            let calls = self.instance_calls(root);
            self.index.as_mut()?.invocations.insert(root, calls);
        }
        self.index().invocations.get(&root)?.as_ref()
    }

    // Resolving one signature cannot rule out a second entrance through
    // a detached method or an escaped receiver. Account for every holder,
    // including this in the class itself, before using any one call.
    fn closed_class(&mut self, class: P<Node>) -> Option<()> {
        use crate::check::inheritance::{Extends, extends};
        if class.kind() != Kind::ClassDeclaration
            || class.modifier_flags().contains(ModifierFlags::Export)
            || extends(self.checker, class) != Extends::Nothing
            || self.made_below(class)? != [class]
        {
            return None;
        }
        let symbol = self.checker.symbol_at(class.name()?)?;
        if self.index().exported.contains(&symbol) {
            return None;
        }
        Some(())
    }

    /// Every class in a completely named, non-escaping ordinary family.
    /// The stronger single-class proof above still owns dead-method erasure.
    fn closed_family(&mut self, root: P<Node>) -> Option<Vec<P<Node>>> {
        let classes = self.made_below(root)?;
        for &class in &classes {
            let symbol = self.checker.symbol_at(class.name()?)?;
            if class.modifier_flags().contains(ModifierFlags::Export)
                || self.index().exported.contains(&symbol)
                // The virtual call census cannot omit a lexical super entry.
                || self.index().instance_super_members.contains(&class)
            {
                return None;
            }
        }
        Some(classes)
    }

    fn instance_calls(&mut self, root: P<Node>) -> Option<index::InstanceCalls> {
        let classes = self.closed_family(root)?;
        let family: HashSet<_> = classes.iter().copied().collect();
        let mut pending = Vec::new();
        for &class in &classes {
            if !self.news(class)?.is_empty() {
                pending.extend(
                    self.instance_holders(class)?
                        .into_iter()
                        .map(|holder| (holder, class)),
                );
            }
        }
        let mut seen = HashSet::default();
        let mut seen_calls = HashSet::default();
        let mut calls = index::InstanceCalls::default();
        while let Some((holder, class)) = pending.pop() {
            if !seen.insert((holder, class)) {
                continue;
            }
            let uses = match sink(holder) {
                Sink::Initializes(declaration)
                    if declaration.kind() == Kind::VariableDeclaration =>
                {
                    let binding = self.unassigned(declaration.name()?)?;
                    self.private_uses(binding).ok()?
                }
                Sink::Argument(call) => self.instance_argument_uses(call, holder)?,
                Sink::Member(access) => {
                    if let Sink::Callee(call) = sink(access) {
                        let body = self.instance_call_body(call, access, class, &family)?;
                        if seen_calls.insert((body, call)) {
                            calls.entry(body).or_default().push(call);
                        }
                    } else {
                        self.calls.instance_scalar_access(
                            self.checker,
                            self.nodes,
                            access,
                            class,
                        )?;
                    }
                    continue;
                }
                _ => return None,
            };
            pending.extend(uses.into_iter().map(|used| (used, class)));
        }
        Some(calls)
    }

    fn instance_argument_uses(&mut self, call: P<Node>, argument: P<Node>) -> Option<Vec<P<Node>>> {
        let mut uses = Vec::new();
        for symbol in self.only_parameters(call, argument)? {
            let parameter = symbol.value_declaration()?;
            self.stable_parameter(parameter)?;
            let function = parameter.parent()?;
            let member = method_fields::declaring_member(function);
            if method_fields::method_body(member) != Some(function)
                && !self.calls_by_name(function)?.contains(&call)
            {
                return None;
            }
            uses.extend(self.private_uses(symbol).ok()?);
        }
        Some(uses)
    }

    fn instance_call_body(
        &mut self,
        call: P<Node>,
        access: P<Node>,
        class: P<Node>,
        family: &HashSet<P<Node>>,
    ) -> Option<P<Node>> {
        if call.kind() != Kind::CallExpression {
            return None;
        }
        let objects = self
            .spelled
            .get_or_insert_with(HeldObjects::boxed_invocation_proof)
            .of(self.checker, self.nodes, access.expression()?)?;
        if !objects.contains(&Object::Instance(class)) {
            return None;
        }
        let classes = objects
            .into_iter()
            .map(|object| match object {
                Object::Instance(actual) if family.contains(&actual) => Some(actual),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()?;
        self.calls
            .instance_method(self.checker, self.nodes, call, &classes)
    }

    /// The object is what `function` returns: follows every call of it.
    fn whole_returned(
        &mut self,
        function: P<Node>,
        returned: P<Node>,
        value: &Value,
    ) -> Result<(), Refusal> {
        if let Sink::Argument(call) = sink(function)
            && let Some(found) = CollectionCall::of(self.checker, call)
            && found.call.arguments() == [function]
            && let Some(role) = found.callback_return(self.checker)
            && self.ordinary_callback_parameter(&found).is_some()
        {
            match role {
                // ToBoolean on an object cannot call a conversion hook or keep
                // the object. The selected receiver elements have their own path.
                CallbackReturn::ToBoolean => {}
                CallbackReturn::Element => {
                    self.push(Holder::Expression(call), value.within(Step::Element));
                }
                CallbackReturn::FlattenedElements => {
                    if !self
                        .spelled
                        .get_or_insert_with(HeldObjects::boxed_invocation_proof)
                        .spelled_owned_array(self.checker, self.nodes, returned, function)
                    {
                        return Err(unfollowed(returned));
                    }
                    match value.path.first() {
                        // One array container is removed and a new one created:
                        // the element and every member within it keep their path.
                        Some(Step::Element) => {
                            self.push(Holder::Expression(call), value.clone());
                        }
                        // The returned array itself is not retained in the result.
                        None if value.narrow.flags() == TypeFlags::Object
                            && self.checker.is_array_type_exported(value.narrow) => {}
                        _ => return Err(unfollowed(function)),
                    }
                }
            }
            return Ok(());
        }
        if self.completions.is_some() && is_generator(function) {
            for call in self
                .calls_by_name(function)
                .ok_or_else(|| unfollowed(function))?
            {
                let Sink::Yielded {
                    expression,
                    delegated: true,
                } = sink(crate::check::value_flow::unwrapped(call))
                else {
                    return Err(unfollowed(call));
                };
                if function.modifier_flags().contains(ModifierFlags::Async)
                    || crate::check::held_generators::ordinary_direct_generator(
                        self.checker,
                        self.nodes,
                        &mut self.calls,
                        call,
                    ) != Some(function)
                {
                    return Err(unfollowed(call));
                }
                self.completions
                    .as_mut()
                    .unwrap()
                    .insert(expression, function);
                self.push(Holder::Expression(expression), value.clone());
            }
            return Ok(());
        }
        if value.path.is_empty()
            && returned.kind() == Kind::ObjectLiteralExpression
            && crate::check::nominal_behaviours::public_instance_method(self.checker, function)
        {
            let calls = self
                .public_behaviour_method_calls(function)
                .ok_or_else(|| unfollowed(function))?;
            for call in calls {
                self.push(Holder::Expression(call), value.clone());
            }
            return Ok(());
        }
        let calls = self
            .index()
            .behaviour_calls
            .get(&function)
            .cloned()
            .or_else(|| self.only_calls(function))
            .ok_or_else(|| unfollowed(function))?;
        for call in calls {
            self.push(Holder::Expression(call), value.clone());
        }
        Ok(())
    }

    /// The internal direct calls of a public behaviour method whose fresh
    /// literal return is followed. External callers of an exported method
    /// cannot observe an internal allocation until it is returned.
    fn public_behaviour_method_calls(&mut self, function: P<Node>) -> Option<Vec<P<Node>>> {
        let name = function.name()?;
        let symbol = self.checker.symbol_at(name)?;
        if symbol.declarations() != [function] {
            return None;
        }
        let mut calls = Vec::new();
        for &node in self.nodes {
            if node.kind() != Kind::CallExpression {
                continue;
            }
            let Some(callee) = node.expression().map(tsrs_ast::skip_parentheses) else {
                continue;
            };
            if callee.kind() != Kind::PropertyAccessExpression {
                continue;
            }
            let access = callee.as_property_access_expression();
            if access.name().text() != name.text()
                || self
                    .checker
                    .get_resolved_signature_exported(node)
                    .declaration()
                    != Some(function)
            {
                continue;
            }
            if crate::check::nominal_behaviours::resolved_public_method_call(self.checker, node)
                != Some(function)
            {
                return None;
            }
            calls.push(node);
        }
        Some(calls)
    }

    /// The calls of `function`, where calling it is all that the program does with it.
    pub(super) fn only_calls(&mut self, function: P<Node>) -> Option<Vec<P<Node>>> {
        if function.modifier_flags().contains(ModifierFlags::Async) || is_generator(function) {
            return None;
        }
        self.calls_by_name(function)
    }

    /// [`Self::only_calls`], whatever a call answers.
    fn calls_by_name(&mut self, function: P<Node>) -> Option<Vec<P<Node>>> {
        let name = match function.kind() {
            Kind::FunctionDeclaration => function.name()?,
            Kind::ArrowFunction | Kind::FunctionExpression => {
                std::iter::successors(function.parent(), |node| node.parent())
                    .find(|node| node.kind() != Kind::ParenthesizedExpression)
                    .filter(|node| node.kind() == Kind::VariableDeclaration)?
                    .name()?
            }
            _ => return None,
        };
        let symbol = self.checker.symbol_at(name)?;
        if self.only_named(symbol)? != function {
            return None;
        }
        let uses = self.index().uses.get(&symbol)?;
        uses.iter()
            .map(|&used| match sink(used) {
                Sink::Callee(call) if call.kind() == Kind::CallExpression => Some(call),
                _ => None,
            })
            .collect()
    }

    /// Immutable bindings initialized from `function` and used only as callees.
    fn held_caller_aliases(&mut self, function: P<Node>) -> Option<Vec<P<Node>>> {
        let name = function.name()?;
        let target = self.checker.symbol_at(name)?;
        let mut aliases = Vec::new();
        for &node in self.nodes {
            if node.kind() != Kind::VariableDeclaration
                || !tsrs_ast::is_var_const(node)
                || node.initializer().is_none()
            {
                continue;
            }
            let init = crate::wrappers::skip_outer_expressions(
                node.initializer()?,
                crate::wrappers::PARENTHESES,
            );
            if init.kind() != Kind::Identifier || read_symbol(self.checker, init)? != target {
                continue;
            }
            let binding = node.name()?;
            let symbol = self.checker.symbol_at(binding)?;
            self.private_uses(symbol).ok()?;
            let uses = self.index().uses.get(&symbol)?;
            if uses.iter().any(|&used| {
                !matches!(
                    sink(used),
                    Sink::Callee(call)
                        if call.kind() == Kind::CallExpression
                            && call.as_call_expression().expression() == used
                )
            }) {
                return None;
            }
            aliases.push(node);
        }
        Some(aliases)
    }

    /// Every direct call of a closed module function by its declared name.
    fn closed_direct_caller_invocations(&mut self, function: P<Node>) -> Option<Vec<P<Node>>> {
        if function.kind() != Kind::FunctionDeclaration
            || function.body().is_none()
            || !function
                .parent()
                .is_some_and(|parent| parent.kind() == Kind::SourceFile)
            || function.modifier_flags().contains(ModifierFlags::Export)
            || function.modifier_flags().contains(ModifierFlags::Async)
            || is_generator(function)
        {
            return None;
        }
        if function
            .parameters()
            .iter()
            .any(|&parameter| tsrs_ast::is_this_parameter(parameter))
        {
            return None;
        }
        let name = function.name()?;
        let symbol = self.checker.symbol_at(name)?;
        if self.only_named(symbol)? != function {
            return None;
        }
        if !self.held_caller_aliases(function)?.is_empty() {
            return None;
        }
        let uses = self.index().uses.get(&symbol)?;
        let mut calls = Vec::new();
        for &used in uses {
            match sink(used) {
                Sink::Callee(call)
                    if call.kind() == Kind::CallExpression
                        && call.as_call_expression().expression() == used =>
                {
                    calls.push(call);
                }
                _ => return None,
            }
        }
        if self.index().with_arguments.contains(&function) {
            return None;
        }
        let set: HashSet<_> = calls.iter().copied().collect();
        if set.len() != calls.len() {
            return None;
        }
        Some(calls)
    }

    /// Every call of a closed module function by name or through its held aliases.
    fn closed_ordinary_caller_invocations(&mut self, function: P<Node>) -> Option<Vec<P<Node>>> {
        if function.kind() != Kind::FunctionDeclaration
            || function.body().is_none()
            || !function
                .parent()
                .is_some_and(|parent| parent.kind() == Kind::SourceFile)
            || function.modifier_flags().contains(ModifierFlags::Export)
            || function.modifier_flags().contains(ModifierFlags::Async)
            || is_generator(function)
        {
            return None;
        }
        if function
            .parameters()
            .iter()
            .any(|&parameter| tsrs_ast::is_this_parameter(parameter))
        {
            return None;
        }
        let name = function.name()?;
        let symbol = self.checker.symbol_at(name)?;
        if self.only_named(symbol)? != function {
            return None;
        }
        let holders = self.held_caller_aliases(function)?;
        let alias_initializers: HashSet<P<Node>> = holders
            .iter()
            .filter_map(|&holder| {
                Some(crate::wrappers::skip_outer_expressions(
                    holder.initializer()?,
                    crate::wrappers::PARENTHESES,
                ))
            })
            .collect();
        let uses = self.index().uses.get(&symbol)?;
        let mut calls = Vec::new();
        for &used in uses {
            if let Sink::Callee(call) = sink(used) {
                if call.kind() != Kind::CallExpression
                    || call.as_call_expression().expression() != used
                {
                    return None;
                }
                calls.push(call);
            } else if alias_initializers.contains(&used) {
                continue;
            } else {
                return None;
            }
        }
        for holder in holders {
            let symbol = self.checker.symbol_at(holder.name()?)?;
            for &used in self.index().uses.get(&symbol)? {
                if let Sink::Callee(call) = sink(used) {
                    if call.kind() != Kind::CallExpression
                        || call.as_call_expression().expression() != used
                    {
                        return None;
                    }
                    calls.push(call);
                } else {
                    return None;
                }
            }
        }
        if self.index().with_arguments.contains(&function) {
            return None;
        }
        let set: HashSet<_> = calls.iter().copied().collect();
        if set.len() != calls.len() {
            return None;
        }
        Some(calls)
    }

    fn tag_parameter_arguments_with<F>(
        &mut self,
        parameter: P<Node>,
        calls: F,
        unassigned: bool,
    ) -> Option<(usize, Vec<P<Node>>)>
    where
        F: FnOnce(&mut Self, P<Node>) -> Option<Vec<P<Node>>>,
    {
        if parameter.kind() != Kind::Parameter
            || tsrs_ast::is_this_parameter(parameter)
            || parameter
                .as_parameter_declaration()
                .dot_dot_dot_token()
                .is_some()
        {
            return None;
        }
        let function = parameter.parent()?;
        let calls = calls(self, function)?;
        if calls.is_empty() {
            return None;
        }
        let parameters = function.parameters();
        let at = parameters.iter().position(|&each| each == parameter)?;
        self.parameter_binding(parameter)?;
        if unassigned {
            self.unassigned_parameter(parameter)?;
        }
        let default = parameter.as_parameter_declaration().initializer();
        let mut arguments = Vec::with_capacity(calls.len());
        for call in calls {
            if !Self::fixed_call(function, call) {
                return None;
            }
            let given = call.arguments().len();
            if given > parameters.len()
                || parameters[given..].iter().any(|&later| {
                    later != parameter
                        && later.kind() == Kind::Parameter
                        && !tsrs_ast::is_this_parameter(later)
                        && later
                            .as_parameter_declaration()
                            .dot_dot_dot_token()
                            .is_none()
                        && later.question_token().is_none()
                        && later.as_parameter_declaration().initializer().is_none()
                })
            {
                return None;
            }
            let argument = match call.arguments().get(at).copied() {
                Some(value) => Some(value),
                None if call.arguments().len() <= at => default,
                None => None,
            };
            arguments.push(argument?);
        }
        Some((at, arguments))
    }

    fn tag_parameter_arguments_direct(
        &mut self,
        parameter: P<Node>,
    ) -> Option<(usize, Vec<P<Node>>)> {
        self.tag_parameter_arguments_with(parameter, Self::closed_direct_caller_invocations, true)
    }
}

/// Closed direct incoming arguments, without subsequent parameter writes.
pub(in crate::check) fn tag_parameter_arguments_direct(
    checker: &mut Checker,
    nodes: &[P<Node>],
    names: &mut Names,
    parameter: P<Node>,
) -> Option<(usize, Vec<P<Node>>)> {
    let (mut flow, index, spelled) = names.walk(checker, nodes);
    let result = flow.tag_parameter_arguments_direct(parameter);
    *index = flow.index;
    *spelled = flow.spelled;
    result
}

/// Shared by the allocation census and the printable formal projection.
pub fn incoming_record_arguments(
    checker: &mut Checker,
    nodes: &[P<Node>],
    names: &mut Names,
    parameter: P<Node>,
) -> Option<Vec<P<Node>>> {
    tag_parameter_arguments_direct(checker, nodes, names, parameter)
        .map(|(_, arguments)| arguments)
        .or_else(|| stable_parameter_arguments(checker, nodes, names, parameter))
}

/// A module or lexical `const` used only as incoming call arguments.
pub(in crate::check) fn const_binding_is_closed_argument(
    checker: &mut Checker,
    nodes: &[P<Node>],
    symbol: P<Symbol>,
) -> bool {
    let mut names = Names::default();
    let (mut flow, index, spelled) = names.walk(checker, nodes);
    let admitted = flow.const_binding_is_closed_argument(symbol);
    *index = flow.index;
    *spelled = flow.spelled;
    admitted
}

/// Whether a parameter is only initialized by its incoming arguments and has
/// no writes, escapes or member replacements in its function body.
pub(in crate::check) fn parameter_has_no_observable_writes(
    checker: &mut Checker,
    nodes: &[P<Node>],
    names: &mut Names,
    parameter: P<Node>,
) -> bool {
    closed_record_parameter(checker, nodes, names, parameter, false)
}

/// A copied identity can also return the parameter when every result site
/// has independently selected the same physical record projection.
pub fn closed_record_parameter(
    checker: &mut Checker,
    nodes: &[P<Node>],
    names: &mut Names,
    parameter: P<Node>,
    returns_input: bool,
) -> bool {
    let (mut flow, index, spelled) = names.walk(checker, nodes);
    let admitted = flow.parameter_closed_for_record_projection(parameter, returns_input);
    *index = flow.index;
    *spelled = flow.spelled;
    admitted
}

/// The part of its receiver that `method` stores a value in.
fn element_step(method: Method) -> Step {
    if method.sets_entry() {
        Step::MapValue
    } else {
        Step::Element
    }
}

/// Where `argument` stands among those of `call`; `None` after a spread, which takes any number.
pub fn position_of(call: P<Node>, argument: P<Node>) -> Option<usize> {
    for (at, &given) in call.arguments().iter().enumerate() {
        if given.kind() == Kind::SpreadElement {
            return None;
        }
        if given == argument {
            return Some(at);
        }
    }
    None
}

fn object_type(checker: &mut Checker) -> Option<P<Type>> {
    let object = checker.get_global_symbol_exported("Object", tsrs_ast::SymbolFlags::Type, None)?;
    Some(checker.get_declared_type_of_symbol_exported(object))
}

fn is_instance_tested(node: P<Node>) -> bool {
    node.parent().is_some_and(|parent| {
        parent.kind() == Kind::BinaryExpression && {
            let binary = parent.as_binary_expression();
            binary.operator_token().kind() == Kind::InstanceOfKeyword && binary.left() == node
        }
    })
}

pub(in crate::check) fn is_primitive_at(checker: &mut Checker, node: P<Node>) -> bool {
    fn primitive(ty: P<Type>) -> bool {
        if ty.flags().intersects(TypeFlags::Union) {
            return ty.types().iter().all(|&member| primitive(member));
        }
        ty.flags().intersects(TypeFlags::Primitive)
    }
    primitive(element_types::type_at(checker, node))
}

/// Whether nothing of the object that `literal` makes runs with it as `this` unless called by
/// name. Why no member that `Object` names: a conversion to text or to a number calls it,
/// whatever function it holds.
pub(in crate::check) fn is_plain_container(checker: &mut Checker, literal: P<Node>) -> bool {
    plain_container_properties(checker, literal).is_some()
}

/// The same checked own layout, for a consumer that also needs actual
/// property producers rather than the eligibility bit alone.
pub fn plain_container_properties(
    checker: &mut Checker,
    literal: P<Node>,
) -> Option<Vec<(String, P<Node>)>> {
    let properties = ordinary_container_properties(checker, literal)?;
    properties
        .iter()
        .all(|(_, value)| value.kind() != Kind::MethodDeclaration)
        .then_some(properties)
}

/// Actual named own properties with no accessor or implicit Object conversion.
fn ordinary_container_properties(
    checker: &mut Checker,
    literal: P<Node>,
) -> Option<Vec<(String, P<Node>)>> {
    let (properties, object) = plain_properties(literal).zip(object_type(checker))?;
    properties
        .iter()
        .all(|(name, _)| {
            !crate::check::PROTOTYPE_KEYS.contains(&name.as_str())
                && checker
                    .get_property_of_type_exported(object, name)
                    .is_none()
        })
        .then_some(properties)
}
