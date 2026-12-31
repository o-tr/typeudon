//! VM that executes against a core heap it owns. Target error and rollback semantics are unobserved.
use crate::machine::{END_ADDRESS, Error, Instruction, Program, Step};
use typeudon_fold_core::{Heap, Value};

pub trait ExternHost {
    type Error;
    fn execute(
        &mut self,
        operand: u32,
        heap: &mut Heap,
        stack: &mut Vec<u32>,
    ) -> Result<(), Self::Error>;

    /// Run the host while preserving the entire operand stack on error. The
    /// default makes no assumptions about what a host does to its stack.
    /// Implementations that defer all stack mutations until success may
    /// override this method to avoid copying it. Heap and host side effects
    /// on error are deliberately not rolled back.
    fn execute_with_stack_rollback(
        &mut self,
        operand: u32,
        heap: &mut Heap,
        stack: &mut Vec<u32>,
    ) -> Result<(), Self::Error> {
        let mut working = stack.clone();
        self.execute(operand, heap, &mut working)?;
        *stack = working;
        Ok(())
    }
}

pub struct Machine {
    pub heap: Heap,
    pub stack: Vec<u32>,
    pub pc: u32,
}

#[derive(Debug)]
pub enum ManagedError<E> {
    Vm(Error),
    Heap(typeudon_fold_core::Error),
    Extern(E),
}

impl Machine {
    pub fn new(heap: Heap, entry: u32) -> Self {
        Self {
            heap,
            stack: Vec::new(),
            pc: entry,
        }
    }

    /// The program counter rests on the end sentinel; stepping again changes nothing.
    pub fn is_halted(&self, program: &Program) -> bool {
        program.ends_at(self.pc)
    }

    pub fn step<H: ExternHost>(
        &mut self,
        program: &Program,
        host: &mut H,
    ) -> Result<Step, ManagedError<H::Error>> {
        self.execute_step(program, host)
    }

    fn execute_step<H: ExternHost>(
        &mut self,
        program: &Program,
        host: &mut H,
    ) -> Result<Step, ManagedError<H::Error>> {
        if self.is_halted(program) {
            return Ok(Step::Halted);
        }
        let op = program
            .instruction_at(self.pc)
            .ok_or(ManagedError::Vm(Error::MissingAddress(self.pc)))?;
        // Stack effects are committed only after every check passes, so a failed step leaves
        // the machine unchanged without copying the whole stack on each instruction.
        let depth = self.stack.len();
        let operand = |n: usize| {
            depth
                .checked_sub(n)
                .map(|i| self.stack[i])
                .ok_or(ManagedError::Vm(Error::StackUnderflow))
        };
        let fallthrough = || {
            op.next
                .ok_or(ManagedError::Vm(Error::NoFallthrough(self.pc)))
        };
        let mut pops = 0;
        let mut push = None;
        let mut copy = None;
        let next = match op.instruction {
            Instruction::Nop | Instruction::Annotation(_) | Instruction::Extern(_) => {
                fallthrough()?
            }
            Instruction::Push(index) => {
                if depth >= crate::machine::MAX_STACK_DEPTH {
                    return Err(ManagedError::Vm(Error::StackOverflow));
                }
                push = Some(index);
                fallthrough()?
            }
            Instruction::Pop => {
                operand(1)?;
                pops = 1;
                fallthrough()?
            }
            Instruction::Jump(address) => address,
            Instruction::JumpIfFalse(address) => {
                let index = operand(1)?;
                pops = 1;
                match self.heap.get_value(index).map_err(ManagedError::Heap)? {
                    Value::Bool(false) => address,
                    Value::Bool(true) => fallthrough()?,
                    _ => return Err(ManagedError::Vm(Error::ExpectedBool(index))),
                }
            }
            Instruction::JumpIndirect(index) => {
                match self.heap.get_value(index).map_err(ManagedError::Heap)? {
                    Value::U32(address) => address,
                    _ => return Err(ManagedError::Vm(Error::ExpectedUInt32(index))),
                }
            }
            Instruction::Copy => {
                let destination = operand(1)?;
                let source = operand(2)?;
                pops = 2;
                copy = Some((source, destination));
                fallthrough()?
            }
        };
        let ends = match op.instruction {
            Instruction::Jump(_) => program.ends_at(next),
            Instruction::JumpIndirect(_) => program.ends_at(next),
            _ => false,
        };
        if next == END_ADDRESS && !ends {
            return Err(ManagedError::Vm(Error::UnsupportedEndAddress));
        }
        if !ends && program.instruction_at(next).is_none() {
            return Err(ManagedError::Vm(Error::MissingAddress(next)));
        }
        if let Some((source, destination)) = copy {
            self.heap
                .copy(source, destination)
                .map_err(ManagedError::Heap)?;
        }
        if let Instruction::Extern(operand) = op.instruction {
            host.execute_with_stack_rollback(operand, &mut self.heap, &mut self.stack)
                .map_err(ManagedError::Extern)?;
        } else {
            self.stack.truncate(depth - pops);
            self.stack.extend(push);
        }
        self.pc = next;
        Ok(if ends { Step::Halted } else { Step::Running })
    }
}
