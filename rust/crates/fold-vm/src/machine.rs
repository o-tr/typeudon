// Conservative execution model. The end address (0xFFFFFFFC) is the end jump documented on the public
// VRChat page "Udon VM and Assembly" (https://creators.vrchat.com/worlds/udon/vm-and-assembly/);
// instruction widths are `typeudon_fold_core::code`; the rest is based on the public Udon VM
// documentation.
// Instruction positions and initial heap values are supplied by the caller:
// the public documentation does not specify encoding or allocation order.

pub const END_ADDRESS: u32 = 0xffff_fffc;

/// Deepest operand stack a program may build. This is an implementation limit that keeps
/// a PUSH loop from exhausting host memory, not a measured Udon limit.
pub const MAX_STACK_DEPTH: usize = 1 << 20;

#[derive(Clone, Debug, PartialEq)]
pub enum Instruction {
    Nop,
    Push(u32),
    Pop,
    JumpIfFalse(u32),
    Jump(u32),
    Extern(u32),
    Annotation(u32),
    JumpIndirect(u32),
    Copy,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    DuplicateAddress(u32),
    ReservedAddress,
    MissingAddress(u32),
    StackUnderflow,
    StackOverflow,
    HeapIndex(u32),
    Uninitialized(u32),
    ExpectedBool(u32),
    ExpectedUInt32(u32),
    ExternUnsupported,
    ExternRejected,
    NoFallthrough(u32),
    UnsupportedEndAddress,
}

/// A position and its explicitly supplied fallthrough address. Positions are
/// bytecode addresses, not inferred instruction indexes.
#[derive(Clone, Debug)]
pub struct LocatedInstruction {
    pub address: u32,
    pub next: Option<u32>,
    pub instruction: Instruction,
}

#[derive(Clone, Debug)]
pub struct Program {
    instructions: Vec<LocatedInstruction>,
    // Emitted UASM uses word-aligned, densely packed addresses. Arbitrary sparse
    // programs keep the sorted vector alone rather than allocating by address.
    word_index: Option<Vec<usize>>,
}

impl Program {
    /// The explicitly supplied instructions in address order.
    pub fn instructions(&self) -> impl Iterator<Item = &LocatedInstruction> {
        self.instructions.iter()
    }

    /// Find an instruction at an explicitly supplied address.
    pub fn instruction_at(&self, address: u32) -> Option<&LocatedInstruction> {
        if let Some(index) = &self.word_index {
            if !address.is_multiple_of(4) {
                return None;
            }
            return self.instructions.get(*index.get(address as usize / 4)?);
        }
        self.instructions
            .binary_search_by_key(&address, |op| op.address)
            .ok()
            .map(|index| &self.instructions[index])
    }

    /// Whether a jump to `address` ends the program: only the `END_ADDRESS` sentinel does. Any other
    /// address without an instruction is a fault, so a fold that reaches it is abandoned and the
    /// compiler keeps the original code; the address layouts a runtime accepts beyond the sentinel
    /// are not something folding may rely on.
    pub fn ends_at(&self, address: u32) -> bool {
        address == END_ADDRESS
    }

    pub fn new(instructions: impl IntoIterator<Item = LocatedInstruction>) -> Result<Self, Error> {
        let mut instructions: Vec<_> = instructions.into_iter().collect();
        if instructions.iter().any(|op| op.address == END_ADDRESS) {
            return Err(Error::ReservedAddress);
        }
        instructions.sort_unstable_by_key(|op| op.address);
        if let Some(pair) = instructions
            .windows(2)
            .find(|pair| pair[0].address == pair[1].address)
        {
            return Err(Error::DuplicateAddress(pair[0].address));
        }
        let word_index = instructions.last().and_then(|last| {
            let words = last.address as usize / 4 + 1;
            if words > instructions.len().saturating_mul(4)
                || instructions.iter().any(|op| !op.address.is_multiple_of(4))
            {
                return None;
            }
            let mut index = vec![usize::MAX; words];
            for (i, op) in instructions.iter().enumerate() {
                index[op.address as usize / 4] = i;
            }
            Some(index)
        });
        Ok(Self {
            instructions,
            word_index,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    Running,
    Halted,
}
