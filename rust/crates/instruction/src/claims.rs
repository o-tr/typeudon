//! The facts a test run checks: what the compiler proved of the cells of a call, carried on the
//! call itself so that it follows the call wherever the passes move it.
use crate::{Instruction, Signature, width};

/// What holds of the cell `operand` of a call, counted back from the last one pushed (which is 0
/// and the result of a call that has one), before the call runs or, when `after`, once it has run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Claim {
    pub operand: usize,
    pub after: bool,
    pub holds: Holds,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Holds {
    /// An integer from `min` to `max`.
    Range { min: i64, max: i64 },
    /// A reference that is not null.
    Present,
    /// The Boolean false.
    False,
    /// The Boolean true.
    True,
    /// One of these Numbers, each as the bits of its Double.
    OneOf(Box<[u64]>),
    /// A string of ASCII characters only.
    Ascii,
    /// One of the values of a type, as the items `literal_reads` spells them.
    Among(Box<str>),
}

/// The claims as the lines of the artifact's section name them.
impl std::fmt::Display for Holds {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Range { min, max } => write!(f, "range {min} {max}"),
            Self::Present => f.write_str("present"),
            Self::False => f.write_str("false"),
            Self::True => f.write_str("true"),
            Self::OneOf(values) => {
                f.write_str("oneof")?;
                values.iter().try_for_each(|bits| write!(f, " {bits:x}"))
            }
            Self::Ascii => f.write_str("ascii"),
            Self::Among(values) => write!(f, "among {values}"),
        }
    }
}

impl Signature {
    pub fn claim(&mut self, claim: Claim) {
        let mut claims = self
            .claims
            .take()
            .map_or_else(Vec::new, |claims| claims.0.into_vec());
        if !claims.contains(&claim) {
            claims.push(claim);
        }
        self.claims = Some(Box::new(crate::SignatureClaims(claims.into_boxed_slice())));
    }

    /// What the flags the passes go by say of the result of this call.
    fn flagged(&self) -> impl Iterator<Item = Claim> {
        let sum = Holds::Range {
            min: 0,
            max: i32::MAX.into(),
        };
        [
            self.is_non_negative().then_some(sum),
            self.is_present().then_some(Holds::Present),
            self.is_false().then_some(Holds::False),
        ]
        .into_iter()
        .flatten()
        .map(|holds| Claim {
            operand: 0,
            after: true,
            holds,
        })
    }
}

/// The last instructions of `code[..end]` without their claims, to tell later whether the code
/// there is still the code a fact was recorded after.
pub fn code_mark(code: &[Instruction], end: usize) -> Option<Box<[Instruction]>> {
    let mut mark: Box<[Instruction]> = code.get(end.saturating_sub(4)..end)?.into();
    for instruction in &mut mark {
        if let Some(signature) = instruction.called_mut() {
            signature.claims = None;
        }
    }
    Some(mark)
}

/// `instruction` for a place it did not come from, where the tests that proved its claims need
/// not have run: a pass that runs a call ahead of them takes it through here.
pub(crate) fn unclaimed(instruction: &Instruction) -> Instruction {
    let mut moved = instruction.clone();
    if let Some(signature) = moved.called_mut() {
        signature.claims = None;
    }
    moved
}

impl Instruction {
    /// The signature of the call, when this is one.
    pub fn called_mut(&mut self) -> Option<&mut Signature> {
        match self {
            Self::Extern(signature, _) => Some(signature),
            Self::Label(_)
            | Self::Push(_)
            | Self::Copy
            | Self::Jump(_)
            | Self::JumpIfFalse(_)
            | Self::JumpIndirect(_)
            | Self::Return
            | Self::SaveFrame(_)
            | Self::RestoreFrame(_) => None,
        }
    }

    pub(crate) fn called(&self) -> Option<&Signature> {
        match self {
            Self::Extern(signature, _) => Some(signature),
            Self::Label(_)
            | Self::Push(_)
            | Self::Copy
            | Self::Jump(_)
            | Self::JumpIfFalse(_)
            | Self::JumpIndirect(_)
            | Self::Return
            | Self::SaveFrame(_)
            | Self::RestoreFrame(_) => None,
        }
    }
}

/// Every claim of the code with the address of its `EXTERN`, in address order. Call after
/// `resolve_addresses` succeeded, which proves every address fits.
pub fn extern_claims(code: &[Instruction]) -> Vec<(u32, Claim)> {
    let mut address = 0u32;
    let mut claims = Vec::new();
    for instruction in code {
        claims.extend(instruction.called().into_iter().flat_map(|call| {
            let ranged = call
                .claims
                .iter()
                .flat_map(|claims| claims.0.iter().cloned());
            ranged
                .chain(call.flagged())
                .map(move |claim| (address, claim))
        }));
        address += width(instruction);
    }
    claims
}
