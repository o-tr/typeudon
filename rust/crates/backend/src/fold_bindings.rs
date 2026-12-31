//! The externs a compile-time fold may run, and one-call evaluation of them on constants.
use typeudon_fold_core::udon_type::{Class, UdonType};
use typeudon_fold_core::{Heap, Value};
use typeudon_fold_dotnet_externs::DotnetBindings;
use typeudon_fold_externs::RowBindings;
use typeudon_fold_vm::bridge::Context;
use typeudon_fold_vm::{Binding, Bindings, Purity, Run};

/// The .NET externs first, then the textbook rows; their signatures do not overlap. A row
/// computes only for operands inside its own domain, so a start-time fold and a single-call
/// fold refuse the same calls.
pub(crate) struct FoldBindings;

impl Bindings for FoldBindings {
    fn operand_layout(&self, signature: &str) -> Option<typeudon_fold_vm::abi::OperandLayout> {
        use typeudon_fold_vm::abi::OperandLayout;
        match typeudon_externs::effect(signature).reads {
            typeudon_externs::Reads::All => Some(OperandLayout::InputsOnly),
            typeudon_externs::Reads::ResultOnly => Some(OperandLayout::ResultLast),
            typeudon_externs::Reads::None => None,
        }
    }

    fn affine_operation(&self, signature: &str) -> Option<typeudon_fold_vm::AffineOperation> {
        DotnetBindings.affine_operation(signature)
    }

    /// `Debug.Log` writes to the console and nothing the program reads back, so a fold records
    /// each call and the start replays it. Which operand it logs is the only thing that matters.
    fn replayable_arguments(&self, signature: &str) -> Option<usize> {
        typeudon_externs::effect(signature).console_log.then_some(1)
    }

    fn bind(&self, signature: &str) -> Option<Binding> {
        typeudon_externs::entry(signature)?;
        if let Some(binding) = DotnetBindings.bind(signature) {
            return Some(binding);
        }
        RowBindings.bind(signature)
    }
}

/// The result of `signature` on constant `arguments`, when the call is foldable outright: pure,
/// with a result the language or public documentation defines for every operand. A call that
/// faults or has no result for these operands is left to run at run time.
pub(crate) fn call(signature: &str, arguments: &[Value]) -> Option<Value> {
    let binding = FoldBindings.bind(signature)?;
    if !binding.foldable || binding.purity != Purity::Pure {
        return None;
    }
    match binding.run {
        Run::Compute {
            arguments: count,
            compute,
        } => (count == arguments.len()).then(|| compute(arguments))?,
        Run::Entry(entry) => {
            if entry.argument_count != arguments.len() + 1 {
                return None;
            }
            let mut heap = Heap::new(entry.argument_count as u32).ok()?;
            for (index, value) in arguments.iter().enumerate() {
                heap.set(index as u32, value.clone(), core_type(value)?)
                    .ok()?;
            }
            let output = arguments.len() as u32;
            heap.set(output, Value::Null, "System.Object").ok()?;
            let mut context = Context { heap, host: () };
            let slots: Vec<u32> = (0..entry.argument_count as u32).collect();
            (entry.handler)(&mut context, &slots).ok()?;
            context.heap.get_value(output).ok()
        }
    }
}

/// The .NET name of the slot an argument is read from: a primitive or string the header spells.
fn core_type(value: &Value) -> Option<&'static str> {
    UdonType::of(value)
        .filter(|row| row.write.is_some() && matches!(row.class, Class::Primitive | Class::Text))
        .map(|row| row.core)
}
