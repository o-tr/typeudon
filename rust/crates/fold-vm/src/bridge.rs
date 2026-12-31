//! Limited VM instruction bridge using the independent core's Heap and Value.
use crate::registry::{DispatchError, Handler, Host, Registry};
use typeudon_fold_core::{Error, Heap, Value};

/// Registry bridge for the core-heap-owned VM.
pub struct ManagedAdapter<H> {
    pub host: Option<H>,
    pub registry: Registry<Context<H>>,
    /// What stands in for the heap while a handler holds it, so a call allocates nothing.
    spare: Option<Heap>,
}

impl<H> crate::managed::ExternHost for ManagedAdapter<H> {
    type Error = Error;
    fn execute(
        &mut self,
        operand: u32,
        heap: &mut Heap,
        stack: &mut Vec<u32>,
    ) -> Result<(), Error> {
        let name = match heap.get_value(operand)? {
            Value::String(name) => name
                .to_rust_string()
                .ok_or("extern operand is not Unicode")?,
            _ => return Err("extern operand is not a string".into()),
        };
        self.execute_named(&name, heap, stack)
    }

    fn execute_with_stack_rollback(
        &mut self,
        operand: u32,
        heap: &mut Heap,
        stack: &mut Vec<u32>,
    ) -> Result<(), Self::Error> {
        self.execute(operand, heap, stack)
    }
}

impl<H> ManagedAdapter<H> {
    pub fn new(host: Option<H>, registry: Registry<Context<H>>) -> Self {
        Self {
            host,
            registry,
            spare: None,
        }
    }

    pub(crate) fn execute_named(
        &mut self,
        name: &str,
        heap: &mut Heap,
        stack: &mut Vec<u32>,
    ) -> Result<(), Error> {
        let start = self.execute_named_uncommitted(name, heap, stack)?;
        stack.truncate(start);
        Ok(())
    }

    /// Perform the handler's heap/host effects, but leave the operand stack
    /// untouched so the caller can still reject a result.
    pub(crate) fn execute_named_uncommitted(
        &mut self,
        name: &str,
        heap: &mut Heap,
        stack: &[u32],
    ) -> Result<usize, Error> {
        let (count, handler) = self
            .registry
            .resolve(name)
            .ok_or_else(|| format!("unregistered extern: {name:?}"))?;
        self.execute_resolved_uncommitted(count, handler, heap, stack)
    }

    /// [`Self::execute_named_uncommitted`] for a handler the caller already looked up.
    pub(crate) fn execute_resolved_uncommitted(
        &mut self,
        count: usize,
        handler: Handler<Context<H>>,
        heap: &mut Heap,
        stack: &[u32],
    ) -> Result<usize, Error> {
        let start = stack.len().checked_sub(count).ok_or("stack underflow")?;
        let host = self.host.take().ok_or("host unavailable")?;
        let mut context = Context {
            heap: std::mem::replace(heap, self.spare.take().unwrap_or_default()),
            host,
        };
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            handler(&mut context, &stack[start..]).map_err(DispatchError::Host)
        }));
        self.spare = Some(std::mem::replace(heap, context.heap));
        self.host = Some(context.host);
        let result = match result {
            Ok(result) => result,
            Err(payload) => std::panic::resume_unwind(payload),
        };
        match result {
            Ok(()) => Ok(start),
            Err(DispatchError::Host(error)) => Err(error),
            Err(error) => Err(format!("{error:?}").into()),
        }
    }
}

pub struct Context<H> {
    pub heap: Heap,
    pub host: H,
}
impl<H> Host for Context<H> {
    type Value = u32;
    type Error = Error;
}
