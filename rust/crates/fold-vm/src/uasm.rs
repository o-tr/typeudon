//! The reader of the UASM this compiler emits.
//!
//! Public documentation describes symbols and operations but does not define a
//! complete lexer, bytecode widths or heap allocation. The loader therefore
//! accepts only the forms this compiler emits and refuses everything else, so a
//! program it cannot read is left unfolded.

fn source_lines(source: &str) -> impl Iterator<Item = Option<&str>> {
    source.split_inclusive('\n').map(|line| {
        line.strip_suffix('\n')
            .map(|line| line.strip_suffix('\r').unwrap_or(line))
    })
}

fn split_data_code(source: &str) -> Option<(&str, &str)> {
    let mut offset = 0;
    for line in source.split_inclusive('\n') {
        if line == ".data_end\n" || line == ".data_end\r\n" {
            return Some((&source[..offset], &source[offset + line.len()..]));
        }
        offset += line.len();
    }
    None
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AssemblyUnsupported;

impl std::fmt::Display for AssemblyUnsupported {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Udon assembly syntax, name resolution and layout are not established")
    }
}

impl std::error::Error for AssemblyUnsupported {}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SyncMode {
    None,
    Linear,
    Smooth,
}

/// Emitted data directives, without assigning them runtime meaning.
/// Each vector preserves its own order; ordering between exports and syncs is not retained.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DataMetadata {
    pub exports: Vec<String>,
    pub sync: Vec<(String, SyncMode)>,
}

/// A declaration as emitted in a data section, before runtime initialization.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DataDeclaration {
    pub name: String,
    pub declared_type: String,
    pub initializer: DataInitializer,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DataInitializer {
    Null,
    This,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ParsedDataSection {
    pub declarations: Vec<DataDeclaration>,
    pub metadata: DataMetadata,
}

/// Parse exactly one emitted data section, preserving declaration order and
/// raw type names. No heap layout or initialization behavior is inferred.
///
/// The public MIT UdonSharp source at revision
/// aecbdbb7fc52c6f53fec2f4d314f0c11ffddb40c supplies the directive layout
/// and sync modes (AssemblyModule.cs) and the `this` initializer form (Value.cs):
/// https://github.com/vrchat-community/UdonSharp/blob/aecbdbb7fc52c6f53fec2f4d314f0c11ffddb40c/Packages/com.vrchat.UdonSharp/Editor/Compiler/Assembly/AssemblyModule.cs
/// https://github.com/vrchat-community/UdonSharp/blob/aecbdbb7fc52c6f53fec2f4d314f0c11ffddb40c/Packages/com.vrchat.UdonSharp/Editor/Compiler/Emit/Value.cs
pub fn parse_data_section(source: &str) -> Result<ParsedDataSection, AssemblyUnsupported> {
    use std::collections::HashSet;
    fn name(s: &str) -> bool {
        !s.is_empty() && s.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
    }
    let mut lines = source_lines(source);
    if lines.next().flatten() != Some(".data_start") {
        return Err(AssemblyUnsupported);
    }
    let mut result = ParsedDataSection::default();
    let mut names = HashSet::new();
    let mut exports = HashSet::new();
    let mut syncs = HashSet::new();
    let mut declarations_started = false;
    loop {
        let line = lines.next().flatten().ok_or(AssemblyUnsupported)?;
        if line == ".data_end" {
            break;
        }
        let text = line.strip_prefix("    ").ok_or(AssemblyUnsupported)?;
        if let Some(id) = text.strip_prefix(".export ") {
            if declarations_started || !name(id) || !exports.insert(id.to_owned()) {
                return Err(AssemblyUnsupported);
            }
            result.metadata.exports.push(id.to_owned());
        } else if let Some(sync) = text.strip_prefix(".sync ") {
            let (id, mode) = sync.split_once(", ").ok_or(AssemblyUnsupported)?;
            let mode = match mode {
                "none" => SyncMode::None,
                "linear" => SyncMode::Linear,
                "smooth" => SyncMode::Smooth,
                _ => return Err(AssemblyUnsupported),
            };
            if declarations_started || !name(id) || !syncs.insert(id.to_owned()) {
                return Err(AssemblyUnsupported);
            }
            result.metadata.sync.push((id.to_owned(), mode));
        } else {
            declarations_started = true;
            let (id, rest) = text.split_once(": %").ok_or(AssemblyUnsupported)?;
            let (ty, literal) = rest.split_once(", ").ok_or(AssemblyUnsupported)?;
            let initializer = match literal {
                "null" => DataInitializer::Null,
                "this" => DataInitializer::This,
                _ => return Err(AssemblyUnsupported),
            };
            if !name(id) || !name(ty) || !names.insert(id.to_owned()) {
                return Err(AssemblyUnsupported);
            }
            result.declarations.push(DataDeclaration {
                name: id.to_owned(),
                declared_type: ty.to_owned(),
                initializer,
            });
        }
    }
    if lines.next().is_some()
        || exports
            .iter()
            .chain(syncs.iter())
            .any(|id| !names.contains(id))
    {
        return Err(AssemblyUnsupported);
    }
    Ok(result)
}

/// An assembled program with declaration-order local heap slots. The caller
/// supplies heap values separately; declarations and directives remain intact.
#[derive(Debug)]
pub struct ParsedProgram {
    pub program: crate::machine::Program,
    pub data: std::sync::Arc<ParsedDataSection>,
    pub exports: std::collections::HashMap<String, u32>,
}

/// One instruction of a [`Listing`]. Labels, slots and calls are named by index, so a producer
/// that holds instructions needs no text between itself and the VM.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    /// A label of this id marks the address of the instruction that follows.
    Label(u32),
    /// Index into the declarations of the data section.
    Push(u32),
    Nop,
    Pop,
    Copy,
    /// Index into [`Listing::signatures`].
    Extern(u32),
    Jump(u32),
    JumpIfFalse(u32),
    /// A jump to an address the text names, such as the end jump documented on the public VRChat
    /// page "Udon VM and Assembly".
    JumpAddress(u32),
    JumpIfFalseAddress(u32),
    JumpIndirect(u32),
}

/// A program before it is placed in memory: the data section, the code and the names that the
/// emitted text gives them. Why not only text: the compiler holds instructions, and printing them
/// for the VM to read back made every pass that edits the program depend on the printing format.
#[derive(Clone, Debug, Default)]
pub struct Listing {
    /// Shared with each program prepared from the listing, which reads it and never edits it.
    pub data: std::sync::Arc<ParsedDataSection>,
    pub ops: Vec<Op>,
    /// The signatures of the externs the code calls, sorted and without duplicates.
    pub signatures: Vec<String>,
    /// The names of the code section's exports and the labels they stand at.
    pub exports: Vec<(String, u32)>,
}

/// Read emitted UASM into a [`Listing`].
pub fn parse_listing(source: &str) -> Result<Listing, AssemblyUnsupported> {
    use std::collections::{BTreeSet, HashMap, HashSet};

    let (data_text, code_text) = split_data_code(source).ok_or(AssemblyUnsupported)?;
    let data = parse_data_section(&format!("{data_text}.data_end\n"))?;
    let slots: HashMap<&str, u32> = data
        .declarations
        .iter()
        .enumerate()
        .map(|(i, d)| {
            Ok((
                d.name.as_str(),
                u32::try_from(i).map_err(|_| AssemblyUnsupported)?,
            ))
        })
        .collect::<Result<_, AssemblyUnsupported>>()?;
    let mut lines = source_lines(code_text);
    if lines.next().flatten() != Some(".code_start") {
        return Err(AssemblyUnsupported);
    }
    let mut signatures = BTreeSet::new();
    enum Pending {
        Ready(Op),
        Jump(bool, String),
        Extern(String),
    }
    let mut pending = Vec::new();
    let mut export_names = Vec::new();
    let mut exported = HashSet::new();
    let mut label_ids: HashMap<String, u32> = HashMap::new();
    let valid_name =
        |s: &str| !s.is_empty() && s.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_');
    loop {
        let line = lines.next().flatten().ok_or(AssemblyUnsupported)?;
        if line == ".code_end" {
            break;
        }
        if let Some(name) = line.strip_prefix("    .export ") {
            if !valid_name(name) || !exported.insert(name.to_owned()) {
                return Err(AssemblyUnsupported);
            }
            export_names.push(name.to_owned());
            continue;
        }
        if let Some(name) = line.strip_prefix("    ").and_then(|s| s.strip_suffix(':')) {
            let id = u32::try_from(label_ids.len()).map_err(|_| AssemblyUnsupported)?;
            if !valid_name(name) || label_ids.insert(name.to_owned(), id).is_some() {
                return Err(AssemblyUnsupported);
            }
            pending.push(Pending::Ready(Op::Label(id)));
            continue;
        }
        if line.starts_with("# ") {
            continue;
        }
        let text = line.strip_prefix("        ").ok_or(AssemblyUnsupported)?;
        pending.push(if let Some(name) = text.strip_prefix("PUSH, ") {
            Pending::Ready(Op::Push(*slots.get(name).ok_or(AssemblyUnsupported)?))
        } else if let Some(name) = text.strip_prefix("JUMP_INDIRECT, ") {
            Pending::Ready(Op::JumpIndirect(
                *slots.get(name).ok_or(AssemblyUnsupported)?,
            ))
        } else if let Some(signature) = text
            .strip_prefix("EXTERN, \"")
            .and_then(|s| s.strip_suffix('"'))
        {
            signatures.insert(signature.to_owned());
            Pending::Extern(signature.to_owned())
        } else {
            match text {
                "NOP" => Pending::Ready(Op::Nop),
                "POP" => Pending::Ready(Op::Pop),
                "COPY" => Pending::Ready(Op::Copy),
                _ => {
                    let (conditional, target) =
                        if let Some(t) = text.strip_prefix("JUMP_IF_FALSE, ") {
                            (true, t)
                        } else if let Some(t) = text.strip_prefix("JUMP, ") {
                            (false, t)
                        } else {
                            return Err(AssemblyUnsupported);
                        };
                    if let Some(digits) = target.strip_prefix("0x") {
                        if digits.len() != 8 || !digits.bytes().all(|c| c.is_ascii_hexdigit()) {
                            return Err(AssemblyUnsupported);
                        }
                        let n = u32::from_str_radix(digits, 16).map_err(|_| AssemblyUnsupported)?;
                        Pending::Ready(if conditional {
                            Op::JumpIfFalseAddress(n)
                        } else {
                            Op::JumpAddress(n)
                        })
                    } else if !valid_name(target) {
                        return Err(AssemblyUnsupported);
                    } else {
                        Pending::Jump(conditional, target.to_owned())
                    }
                }
            }
        });
    }
    if lines.next().is_some() {
        return Err(AssemblyUnsupported);
    }
    let signatures: Vec<String> = signatures.into_iter().collect();
    let index: HashMap<&str, u32> = signatures
        .iter()
        .enumerate()
        .map(|(i, s)| (s.as_str(), i as u32))
        .collect();
    let mut ops = Vec::with_capacity(pending.len());
    for item in pending {
        ops.push(match item {
            Pending::Ready(op) => op,
            Pending::Extern(signature) => Op::Extern(index[signature.as_str()]),
            Pending::Jump(conditional, name) => {
                let target = *label_ids.get(&name).ok_or(AssemblyUnsupported)?;
                if conditional {
                    Op::JumpIfFalse(target)
                } else {
                    Op::Jump(target)
                }
            }
        });
    }
    let exports = export_names
        .into_iter()
        .map(|n| {
            let id = *label_ids.get(&n).ok_or(AssemblyUnsupported)?;
            Ok((n, id))
        })
        .collect::<Result<Vec<_>, AssemblyUnsupported>>()?;
    Ok(Listing {
        data: data.into(),
        ops,
        signatures,
        exports,
    })
}

impl Listing {
    /// Place the program in memory with caller-provided extern operand IDs, one for each of
    /// [`Listing::signatures`] by name. Slot numbers are local to this result and follow
    /// declaration order, not SDK addresses.
    pub fn assemble(
        &self,
        externs: &[(String, u32)],
    ) -> Result<ParsedProgram, AssemblyUnsupported> {
        use crate::machine::{END_ADDRESS, Instruction as I, LocatedInstruction};
        use std::collections::{HashMap, HashSet};
        use typeudon_fold_core::code::instruction_width;

        u32::try_from(self.data.declarations.len()).map_err(|_| AssemblyUnsupported)?;
        let extern_map: HashMap<&str, u32> =
            externs.iter().map(|(s, id)| (s.as_str(), *id)).collect();
        if extern_map.len() != externs.len()
            || externs
                .iter()
                .map(|(_, id)| *id)
                .collect::<HashSet<_>>()
                .len()
                != externs.len()
        {
            return Err(AssemblyUnsupported);
        }
        // Every instruction's address, and every label's: the one placement of the program.
        let mut labels: HashMap<u32, u32> = HashMap::new();
        let mut addresses = Vec::new();
        let mut address = 0u32;
        for op in &self.ops {
            let width = match op {
                Op::Label(id) => {
                    if labels.insert(*id, address).is_some() {
                        return Err(AssemblyUnsupported);
                    }
                    continue;
                }
                Op::Nop | Op::Pop | Op::Copy => instruction_width(false),
                Op::Push(_)
                | Op::JumpIndirect(_)
                | Op::Extern(_)
                | Op::Jump(_)
                | Op::JumpIfFalse(_)
                | Op::JumpAddress(_)
                | Op::JumpIfFalseAddress(_) => instruction_width(true),
            };
            addresses.push(address);
            address = address
                .checked_add(width)
                .filter(|&a| a < END_ADDRESS)
                .ok_or(AssemblyUnsupported)?;
        }
        if addresses.is_empty() || labels.values().any(|&a| a == address) {
            return Err(AssemblyUnsupported);
        }
        let label = |id: &u32| labels.get(id).copied().ok_or(AssemblyUnsupported);
        let slot = |slot: &u32| {
            ((*slot as usize) < self.data.declarations.len())
                .then_some(*slot)
                .ok_or(AssemblyUnsupported)
        };
        let target = |address: u32| {
            addresses
                .binary_search(&address)
                .map(|_| address)
                .map_err(|_| AssemblyUnsupported)
        };
        // A jump ends where it lands, a conditional one also falls through, and the address of
        // an indirect jump is a run-time value.
        let mut located = Vec::with_capacity(addresses.len());
        for op in &self.ops {
            let next = addresses.get(located.len() + 1).copied();
            let falls_through = || next.ok_or(AssemblyUnsupported);
            let jump = |address: u32| {
                if address == END_ADDRESS {
                    Ok(I::Jump(address))
                } else {
                    target(address).map(I::Jump)
                }
            };
            let instruction = match op {
                Op::Label(_) => continue,
                Op::Push(cell) => falls_through().and(slot(cell)).map(I::Push)?,
                Op::JumpIndirect(cell) => I::JumpIndirect(slot(cell)?),
                Op::Nop => falls_through().map(|_| I::Nop)?,
                Op::Pop => falls_through().map(|_| I::Pop)?,
                Op::Copy => falls_through().map(|_| I::Copy)?,
                Op::Extern(index) => {
                    falls_through()?;
                    let signature = self
                        .signatures
                        .get(*index as usize)
                        .ok_or(AssemblyUnsupported)?;
                    I::Extern(
                        *extern_map
                            .get(signature.as_str())
                            .ok_or(AssemblyUnsupported)?,
                    )
                }
                Op::Jump(id) => jump(label(id)?)?,
                Op::JumpIfFalse(id) => {
                    falls_through()?;
                    I::JumpIfFalse(target(label(id)?)?)
                }
                Op::JumpAddress(address) => jump(*address)?,
                Op::JumpIfFalseAddress(address) => {
                    falls_through()?;
                    I::JumpIfFalse(target(*address)?)
                }
            };
            located.push(LocatedInstruction {
                address: addresses[located.len()],
                next,
                instruction,
            });
        }
        let exports = self
            .exports
            .iter()
            .map(|(name, id)| Ok((name.clone(), label(id)?)))
            .collect::<Result<HashMap<_, _>, AssemblyUnsupported>>()?;
        if exports.len() != self.exports.len() {
            return Err(AssemblyUnsupported);
        }
        Ok(ParsedProgram {
            program: crate::machine::Program::new(located).map_err(|_| AssemblyUnsupported)?,
            data: self.data.clone(),
            exports,
        })
    }
}

/// Assemble emitted UASM using caller-provided extern operand IDs. Slot numbers
/// are local to this result and follow declaration order, not SDK addresses.
/// This parses assembly only; it does not initialize a heap or interpret metadata.
pub fn assemble_emitted(
    source: &str,
    externs: &[(String, u32)],
) -> Result<ParsedProgram, AssemblyUnsupported> {
    parse_listing(source)?.assemble(externs)
}
