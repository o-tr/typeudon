//! Actual Behaviour wire array guarantees and the corresponding caller requirements.
//! Both directions are checked against the same final exported signature.
use super::*;
use typeudon_hir::flow::{FieldKey, Index, Receiver, Repeated, WriteKind};
use typeudon_hir::visit::{self, Visit};
use typeudon_hir::{
    BehaviourMethodAbi, ScalarArrayResult, ScalarArrayResultPair, ScalarArrayTransfer,
};

/// Proof of all paired scalar leaves of the selected published result.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScalarArrayResultProof {
    pub provider_prefix: String,
    pub label: String,
    pub signature: String,
    pub receipt: ScalarArrayResult,
    pub requires_hole_free_arguments: bool,
}

/// One declaration lookup for all result receipts, only when an export carries one.
struct ResultSlots<'p> {
    entries: HashSet<(FunctionId, &'p str)>,
    fields: HashMap<FieldId, Option<ValueType>>,
}
impl<'p> ResultSlots<'p> {
    fn new(program: &'p Program) -> Self {
        let mut fields = HashMap::default();
        for field in &program.fields {
            fields
                .entry(field.identity)
                .and_modify(|ty| *ty = None)
                .or_insert(Some(field.ty));
        }
        Self {
            entries: program
                .entries
                .iter()
                .map(|entry| (entry.method, entry.label.name()))
                .collect(),
            fields,
        }
    }
}

fn array_source(array: &Expr) -> Option<BindingId> {
    if let Some((left, right)) = array.logical_operands(LogicalOperator::Coalesce)
        && right
            .direct_array_literal()
            .is_some_and(|(_, items)| items.is_empty())
    {
        return left.direct_local();
    }
    array.direct_local()
}

fn paired_operand<'p>(
    index: &Index<'p>,
    slots: &ResultSlots<'p>,
    receipt: &ScalarArrayResult,
    pair: ScalarArrayResultPair,
    root_type: ValueType,
    unit: typeudon_hir::flow::UnitId,
    neighbours: &HashMap<ScalarArrayResultPair, (&Stmt, &Stmt)>,
) -> Option<&'p Expr> {
    let read = |(field, copy): (FieldId, ExprId)| {
        let [write] = index.field(FieldKey::Behavior(field)).writes.as_slice() else {
            return None;
        };
        let value = write.value?;
        let (target, arguments) = value.direct_construction()?;
        let [array] = arguments else {
            return None;
        };
        if write.unit != unit || write.receiver != Receiver::Implicit
            || write.kind != WriteKind::Assign(AssignmentOperator::Assign)
            || value.id != copy || index.repeated().iter().any(|repeat| {
                matches!(repeat, Repeated::Expr(id) if [write.expr, value.id, array.id].contains(id))
            }) { return None; }
        Some((write.expr, target, array))
    };
    let (written, positions, array) = read(pair.positions)?;
    let (flagged, presence, flags) = read(pair.presence)?;
    let (first, next) = neighbours.get(&pair)?;
    if first.direct_eval()?.id != written || next.direct_eval()?.id != flagged {
        return None;
    }
    if index
        .repeated()
        .iter()
        .any(|repeat| matches!(repeat, Repeated::Stmt(id) if [first.id, next.id].contains(id)))
    {
        return None;
    }
    let (kind, direct) = positions.scalar_wire_positions_kind()?;
    if direct != receipt.direct
        || direct && root_type != ValueType::array(ArrayElementKind::Scalar(kind.element()))
    {
        return None;
    }
    let source = array_source(array)?;
    if *presence != NewTarget::NativeArrayOfPresence || array_source(flags)? != source {
        return None;
    }
    // Both copies must read the same stable value and use the same absent fallback.
    if array.direct_local().is_some() != flags.direct_local().is_some()
        || receipt.direct && source != receipt.binding
    {
        return None;
    }
    let field_type = |id| slots.fields.get(&id).copied().flatten();
    if field_type(pair.positions.0)? != ValueType::native_array(kind)
        || field_type(pair.presence.0)?
            != (ValueType {
                null: true,
                ..ValueType::native_array(NativeArrayKind::Boolean)
            })
    {
        return None;
    }
    Some(array)
}

/// Authenticate the entire published scalar result layout; no subset can
/// lend the method-wide result guarantee. Density comes only from the actual
/// operands of these writes, never from a declared nested array type.
fn result_operands<'p>(
    index: &Index<'p>,
    slots: &ResultSlots<'p>,
    method: &BehaviourMethodAbi,
    receipt: &ScalarArrayResult,
) -> Option<Vec<&'p Expr>> {
    let program = index.program();
    let wrapper = program.functions.get(&receipt.wrapper)?;
    if !slots
        .entries
        .contains(&(receipt.wrapper, method.label.as_str()))
        || receipt.pairs.is_empty()
    {
        return None;
    }
    let unit =
        index.sole_local_initialization(receipt.binding, receipt.initializer, receipt.wrapper)?;
    let (position, initializer) =
        wrapper
            .body
            .statements
            .iter()
            .enumerate()
            .find_map(|(position, stmt)| {
                let [initializer] = stmt.direct_declarations() else {
                    return None;
                };
                (initializer.binding.id == receipt.binding).then_some((position, initializer))
            })?;
    if initializer.initializer.id != receipt.initializer
        || hir::actions::explicit_project_call(&initializer.initializer) != Some(receipt.handler)
    {
        return None;
    }
    let suffix = &wrapper.body.statements[position + 1..];
    if receipt.direct && (suffix.len() != 2 || receipt.pairs.len() != 1) {
        return None;
    }
    let published = hir::behaviour_result::published_scalar_pairs(suffix);
    let neighbours: HashMap<_, _> = published
        .iter()
        .map(|pair| (pair.receipt, pair.statements))
        .collect();
    if neighbours.len() != published.len() {
        return None;
    }
    let actual: HashSet<_> = receipt.pairs.iter().copied().collect();
    if actual.len() != receipt.pairs.len() || actual.len() != neighbours.len() {
        return None;
    }
    receipt
        .pairs
        .iter()
        .map(|&pair| {
            paired_operand(
                index,
                slots,
                receipt,
                pair,
                initializer.binding.declared,
                unit,
                &neighbours,
            )
        })
        .collect()
}

/// Use only the existing array-layout presence owner, after actual wrapper authentication.
fn result_proofs(
    program: &Program,
    facts: &facts::ProgramFacts<'_>,
) -> Vec<ScalarArrayResultProof> {
    let Some(export) = &program.behaviour_export_abi else {
        return Vec::new();
    };
    if !export
        .methods
        .iter()
        .any(|method| method.scalar_array_result.is_some())
    {
        return Vec::new();
    }
    let slots = ResultSlots::new(program);
    let mut occurrences: HashMap<&str, usize> = HashMap::default();
    for method in &export.methods {
        *occurrences.entry(method.signature.as_str()).or_default() += 1;
    }
    let mut proved: Vec<_> = export
        .methods
        .iter()
        .filter_map(|method| {
            let receipt = method.scalar_array_result.as_ref()?;
            if occurrences.get(method.signature.as_str()) != Some(&1) {
                return None;
            }
            let operands = result_operands(&facts.index, &slots, method, receipt)?;
            let layout = &facts.array_layout;
            let unconditional = operands
                .iter()
                .all(|operand| layout.never_lacking_result(operand, false));
            let contracted = method
                .received_arrays
                .iter()
                .any(|copy| layout.requires_hole_free(*copy));
            if !(unconditional
                || contracted
                    && operands
                        .iter()
                        .all(|operand| layout.never_lacking_result(operand, true)))
            {
                return None;
            }
            Some(ScalarArrayResultProof {
                provider_prefix: export.own_prefix.clone(),
                label: method.label.clone(),
                signature: method.signature.clone(),
                receipt: receipt.clone(),
                requires_hole_free_arguments: !unconditional,
            })
        })
        .collect();
    proved.sort_by(|left, right| {
        (&left.label, &left.signature).cmp(&(&right.label, &right.signature))
    });
    proved
}

/// What the analyses of a program settle about the arrays its behaviour calls exchange.
#[derive(Clone, Debug, Default)]
pub struct WireContracts {
    /// The call helpers every array of which the density solve proves free of holes. Their `calls`
    /// entry has the hole-free forms too.
    pub hole_free_calls: HashSet<FunctionId>,
    /// The call helpers whose semantic array use needs a matched result capability.
    pub result_presence_calls: HashSet<FunctionId>,
}

#[derive(Default)]
pub(super) struct Crossing {
    /// The exported signatures that admit only callers which hand over no array with a hole.
    required: Vec<String>,
    pub(super) result_presence: Vec<ScalarArrayResultProof>,
    pub(super) wire: WireContracts,
}

impl WireContracts {
    pub(super) fn new(program: &Program, facts: &facts::ProgramFacts<'_>) -> Self {
        struct Copies<'a> {
            layout: &'a analysis::array_layout::Analysis,
            hole_free: bool,
        }
        impl Visit for Copies<'_> {
            fn expr(&mut self, expr: &Expr) {
                if let ExprKind::New { target, arguments } = &expr.kind {
                    match target.scalar_array_transfer() {
                        Some(ScalarArrayTransfer::Sent) => {
                            self.hole_free &= arguments.first().is_some_and(|array| {
                                self.layout.contracted_hole_free_to_send(array)
                            })
                        }
                        Some(ScalarArrayTransfer::SentLeaves) => {
                            self.hole_free &=
                                arguments.first().and_then(Expr::direct_local).is_some_and(
                                    |binding| self.layout.descriptor_present_on_entry(binding),
                                )
                        }
                        _ => {}
                    }
                }
                visit::walk_expr(self, expr);
            }
        }
        let hole_free_calls = program
            .behaviour_call_abis
            .keys()
            .copied()
            .filter(|id| {
                program.functions.get(id).is_some_and(|function| {
                    // A descriptor has no Sent reconstruction. Require its
                    // own presence proof even when there are no copied arrays.
                    let inputs = &program.behaviour_call_abis[id].foreign_element_writes;
                    let present = inputs.iter().all(|&position| {
                        function.parameters.get(position + 1).is_some_and(|p| {
                            !matches!(
                                p.ty.payload,
                                Some(PayloadKind::Array(_) | PayloadKind::Object(_))
                            ) || facts.array_layout.descriptor_present_on_entry(p.binding)
                        })
                    });
                    let mut copies = Copies {
                        layout: &facts.array_layout,
                        hole_free: present,
                    };
                    visit::function(&mut copies, function);
                    copies.hole_free
                })
            })
            .collect();
        Self {
            hole_free_calls,
            result_presence_calls: facts.array_layout.demanded_result_calls().clone(),
        }
    }
}

impl Crossing {
    pub(super) fn new(program: &Program, facts: &facts::ProgramFacts<'_>) -> Self {
        Self {
            result_presence: result_proofs(program, facts),
            wire: WireContracts::new(program, facts),
            required: program
                .behaviour_export_abi
                .iter()
                .flat_map(|export| &export.methods)
                .filter(|method| {
                    method
                        .received_arrays
                        .iter()
                        .any(|copy| facts.array_layout.requires_hole_free(*copy))
                })
                .map(|method| method.signature.clone())
                .collect(),
        }
    }

    /// The calls of the program. One that proves its arrays also takes the form of each signature
    /// that requires it.
    pub(super) fn calls(&self, program: &Program) -> Vec<typeudon_hir::BehaviourCallAbi> {
        program
            .behaviour_call_abis
            .iter()
            .map(|(id, call)| {
                let mut call = call.clone();
                if self.wire.hole_free_calls.contains(id) {
                    call.accept_hole_free();
                }
                call.requires_result_presence = self.wire.result_presence_calls.contains(id);
                call
            })
            .collect()
    }

    pub(super) fn required(&self) -> Vec<String> {
        self.required.clone()
    }
}
