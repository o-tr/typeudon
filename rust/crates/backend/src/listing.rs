//! The text of a program, assembled from its parts, so that a pass that edits the program edits the
//! instruction list and the heap, and asks for the text only to hand it to the fold VM or to emit it.
//!
//! Why a layout and not the finished text: the passes after code generation, and folding, work on
//! [`Instruction`]s. Recovering an instruction from a printed line by its indentation or prefix
//! ties them to the printing format, so the text is only ever produced from the parts here.

use crate::instruction::{EntryLabel, ExportLabels, HeapSlot, Instruction, SlotId};
use typeudon_hir::HashSet;

#[derive(Default)]
struct ByteCount(usize);

impl std::fmt::Write for ByteCount {
    fn write_str(&mut self, s: &str) -> std::fmt::Result {
        self.0 += s.len();
        Ok(())
    }
}

/// A directive at the top of the data section.
pub(crate) enum Directive {
    Export(String),
    Sync(String, typeudon_hir::SyncMode),
}

/// A slot declared outside the heap.
pub(crate) struct Declaration {
    pub symbol: String,
    pub ty: String,
}

/// What the text of a program holds besides its code.
pub(crate) struct Layout {
    pub directives: Vec<Directive>,
    /// The declaration that follows the heap's own.
    pub trailer: Option<Declaration>,
    /// How many of the heap's slots the program declares; a slot after them is the fold's.
    pub declared: usize,
    /// Slots that hold the program itself.
    pub owner: HashSet<SlotId>,
    /// The names of the code section's `.export` lines.
    pub code_exports: Vec<String>,
}

impl Layout {
    fn declare_trailer(&self, text: &mut String) {
        if let Some(trailer) = &self.trailer {
            text.push_str(&format!("    {}: %{}, null\n", trailer.symbol, trailer.ty));
        }
    }

    /// The program the fold VM runs, from the same parts as [`Layout::assemble`]. `None` when the
    /// parts do not make a program: an instruction names a slot that is not declared, or an export
    /// names a label that is not there.
    ///
    /// `slots` is the heap in parts, numbered through: the program's cells and whatever a fold
    /// adds after them, so a caller does not copy the program's to extend it.
    pub fn listing(
        &self,
        slots: &[&[HeapSlot]],
        names: &[EntryLabel<'_>],
        extra_data_exports: &[&str],
        extra_code_exports: &[&str],
        code: &[&[Instruction]],
    ) -> Option<typeudon_fold_vm::Listing> {
        use typeudon_fold_vm::uasm::{
            DataDeclaration, DataInitializer, Op, ParsedDataSection, SyncMode,
        };
        let mut data = ParsedDataSection::default();
        let mut declaration = |symbol: &str, ty: &str, initializer| {
            data.declarations.push(DataDeclaration {
                name: symbol.into(),
                declared_type: ty.into(),
                initializer,
            });
            (data.declarations.len() - 1) as u32
        };
        let count = slots.iter().map(|part| part.len()).sum();
        let mut index = Vec::with_capacity(count);
        for (at, slot) in slots.iter().flat_map(|part| part.iter()).enumerate() {
            if at == self.declared
                && let Some(trailer) = &self.trailer
            {
                declaration(&trailer.symbol, &trailer.ty, DataInitializer::Null);
            }
            let initializer = if self.owner.contains(&SlotId(at)) {
                DataInitializer::This
            } else {
                DataInitializer::Null
            };
            index.push(declaration(&slot.symbol, &slot.ty.name(), initializer));
        }
        if count <= self.declared
            && let Some(trailer) = &self.trailer
        {
            declaration(&trailer.symbol, &trailer.ty, DataInitializer::Null);
        }
        data.metadata
            .exports
            .extend(extra_data_exports.iter().map(|name| name.to_string()));
        for directive in &self.directives {
            match directive {
                Directive::Export(name) => data.metadata.exports.push(name.clone()),
                Directive::Sync(name, mode) => data.metadata.sync.push((
                    name.clone(),
                    match mode {
                        typeudon_hir::SyncMode::None => SyncMode::None,
                        typeudon_hir::SyncMode::Linear => SyncMode::Linear,
                        typeudon_hir::SyncMode::Smooth => SyncMode::Smooth,
                    },
                )),
            }
        }
        let signatures: Vec<String> = code
            .iter()
            .flat_map(|part| part.iter())
            .filter_map(|instruction| match instruction {
                Instruction::Extern(signature, _) => Some(signature.as_str()),
                _ => None,
            })
            .collect::<std::collections::BTreeSet<_>>()
            .into_iter()
            .map(str::to_owned)
            .collect();
        let extern_index: std::collections::HashMap<&str, u32> = signatures
            .iter()
            .enumerate()
            .map(|(at, signature)| (signature.as_str(), at as u32))
            .collect();
        let slot = |slot: &SlotId| index.get(slot.0).copied();
        let mut ops = Vec::with_capacity(code.iter().map(|part| part.len()).sum());
        for instruction in code.iter().flat_map(|part| part.iter()) {
            ops.push(match instruction {
                Instruction::Label(label) => Op::Label(label.0 as u32),
                Instruction::Push(s) => Op::Push(slot(s)?),
                Instruction::Copy => Op::Copy,
                Instruction::Extern(signature, _) => Op::Extern(extern_index[signature.as_str()]),
                Instruction::Jump(label) => Op::Jump(label.0 as u32),
                Instruction::JumpIfFalse(label) => Op::JumpIfFalse(label.0 as u32),
                Instruction::JumpIndirect(s) => Op::JumpIndirect(slot(s)?),
                Instruction::Return => Op::JumpAddress(typeudon_fold_vm::machine::END_ADDRESS),
                Instruction::SaveFrame(_) | Instruction::RestoreFrame(_) => {
                    unreachable!("frame operations must be lowered before the fold")
                }
            });
        }
        let exports = extra_code_exports
            .iter()
            .copied()
            .chain(self.code_exports.iter().map(String::as_str))
            .map(|export| {
                let (label, _) = names.iter().find(|(_, name)| *name == export)?;
                Some((export.to_string(), label.0 as u32))
            })
            .collect::<Option<Vec<_>>>()?;
        Some(typeudon_fold_vm::Listing {
            data: std::sync::Arc::new(data),
            ops,
            signatures,
            exports,
        })
    }

    /// The text of the program: `slots` is the heap, whose first `declared` slots are the program's,
    /// and `extra_*` are exports that precede the program's own.
    pub fn assemble(
        &self,
        slots: &[HeapSlot],
        names: &ExportLabels<'_>,
        extra_data_exports: &[&str],
        extra_code_exports: &[&str],
        code: &[&[Instruction]],
    ) -> String {
        let mut text = String::from(".data_start\n");
        for name in extra_data_exports {
            text.push_str(&format!("    .export {name}\n"));
        }
        for directive in &self.directives {
            match directive {
                Directive::Export(name) => text.push_str(&format!("    .export {name}\n")),
                Directive::Sync(name, mode) => {
                    text.push_str(&format!("    .sync {name}, {}\n", mode.directive()))
                }
            }
        }
        for (index, slot) in slots.iter().enumerate() {
            if index == self.declared {
                self.declare_trailer(&mut text);
            }
            // `this` is a UASM literal the VM binds itself; typed initializers cannot express it.
            let literal = if self.owner.contains(&SlotId(index)) {
                "this"
            } else {
                "null"
            };
            text.push_str(&format!("    {}: %{}, {literal}\n", slot.symbol, slot.ty));
        }
        if slots.len() <= self.declared {
            self.declare_trailer(&mut text);
        }
        text.push_str(".data_end\n.code_start\n");
        for name in extra_code_exports {
            text.push_str(&format!("    .export {name}\n"));
        }
        for name in &self.code_exports {
            text.push_str(&format!("    .export {name}\n"));
        }
        // Count with the printer itself so changes to label or operand spelling cannot
        // leave us doubling the entire buffer on the last few instructions.
        const END: &str = ".code_end\n";
        let mut bytes = ByteCount::default();
        for part in code {
            crate::instruction::render_into(&mut bytes, part, slots, names)
                .expect("counting bytes cannot fail");
        }
        text.reserve_exact(bytes.0 + END.len());
        for part in code {
            crate::instruction::render_into(&mut text, part, slots, names)
                .expect("writing to a String cannot fail");
        }
        text.push_str(END);
        text
    }
}
