//! An explicit, host-independent dispatch table for known externs.
// inventory registers each declaration from a load-time constructor, which the workspace's `unsafe_code = "deny"` refuses.
// A crate that calls `declare!` needs the same allowance for its own declarations.
// linkme is not used: it needs the linker's `section$start`/`section$end` symbols, which zig's Mach-O linker
// does not provide, so the darwin cross builds fail to link.
#![allow(unsafe_code)]
use rustc_hash::FxHashMap;

/// The embedding VM owns value semantics and all host-specific failures.
pub trait Host {
    type Value;
    type Error;
}

/// Implementations receive arguments in the order supplied by the caller.
pub type Handler<H> = fn(&mut H, &[<H as Host>::Value]) -> Result<(), <H as Host>::Error>;

/// A registration is explicit: the name is an opaque complete extern signature.
pub struct Entry<H: Host> {
    pub signature: String,
    pub argument_count: usize,
    pub handler: Handler<H>,
}

/// What a call does besides computing its result.
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Purity {
    /// The result depends only on the argument values, and nothing else
    /// observes the call.
    Pure,
    /// The result depends on state the arguments refer to, but the call
    /// writes nothing.
    Reads,
    /// The call writes state or depends on state outside its arguments.
    Writes,
}

impl Purity {
    /// The call neither writes nor lets a callee run, so a caller's state
    /// survives it. This is the re-entrancy question.
    pub fn leaves_state_intact(self) -> bool {
        matches!(self, Purity::Pure | Purity::Reads)
    }
}

/// What an implementation says about one signature it handles. The crate that
/// implements an operation declares it, so a compiler and the VM read the same
/// statement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Declaration {
    pub signature: &'static str,
    pub purity: Purity,
    /// A call with constant arguments may be replaced by its result at
    /// compile time: the result is defined by the language or by public
    /// documentation.
    pub foldable: bool,
    /// The options the operation is bound with; the default for most.
    pub options: DeclaredOptions,
}

/// The options an operation that takes any is bound with
/// (the extern host owns them).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DeclaredOptions {
    /// The call only writes the new object it returns, so a fold run may execute it although its
    /// purity is `Writes`.
    pub run_local: Option<bool>,
    /// The operands that make the call exact although it is not foldable outright.
    pub exactness: Option<crate::Exactness>,
}

impl DeclaredOptions {
    pub fn run_local(&self) -> bool {
        self.run_local.unwrap_or(false)
    }

    pub fn exactness(&self) -> crate::Exactness {
        self.exactness.unwrap_or(crate::Exactness::Never)
    }
}

inventory::collect!(Declaration);

/// Every declaration of every linked implementation crate, in no particular order. A crate adds to
/// it with [`declare!`]; a consumer only has to link the crate.
pub fn declarations() -> impl Iterator<Item = &'static Declaration> {
    inventory::iter::<Declaration>.into_iter()
}

#[doc(hidden)]
pub use inventory;

/// Declares one signature an implementation handles, at the implementation.
///
/// The signature is a constant expression, so a family of signatures that differ in a type name
/// can be declared with `concat!`.
/// A trailing `options { field: value, .. }` binds the operation with those
/// options.
#[macro_export]
macro_rules! declare {
    ($purity:ident, $foldable:literal, $signature:expr) => {
        $crate::declare!($purity, $foldable, $signature, options {});
    };
    (
        $purity:ident, $foldable:literal, $signature:expr,
        options { $($option:ident : $value:expr),* }
    ) => {
        $crate::inventory::submit! {
            $crate::Declaration {
                signature: $signature,
                purity: $crate::Purity::$purity,
                foldable: $foldable,
                options: $crate::DeclaredOptions {
                    $($option: Some($value),)*
                    ..$crate::DeclaredOptions {
                        run_local: None,
                        exactness: None,
                    }
                },
            }
        }
    };
}

/// Declares the effects of a call that runs on the target, without supplying a fold evaluator.
/// The empty operation is deliberately unbound by the fold host. The declaration is not a
/// statement of availability on any particular runtime.
#[macro_export]
macro_rules! declare_runtime {
    ($purity:ident, [$($signature:expr),* $(,)?]) => {
        $($crate::declare!($purity, false, $signature);)*
    };
}

#[derive(Debug, PartialEq, Eq)]
pub enum RegistrationError {
    EmptySignature,
    DuplicateSignature(String),
}

#[derive(Debug, PartialEq, Eq)]
pub enum DispatchError<E> {
    UnknownSignature(String),
    ArgumentCount { expected: usize, actual: usize },
    Host(E),
}

pub struct Registry<H: Host> {
    entries: FxHashMap<String, (usize, Handler<H>)>,
}

impl<H: Host> Clone for Registry<H> {
    fn clone(&self) -> Self {
        Self {
            entries: self.entries.clone(),
        }
    }
}

impl<H: Host> Default for Registry<H> {
    fn default() -> Self {
        Self {
            entries: FxHashMap::default(),
        }
    }
}

impl<H: Host> Registry<H> {
    pub fn new() -> Self {
        Self::default()
    }

    /// All signatures registered by the host, in deterministic order.
    pub fn signatures(&self) -> Vec<String> {
        let mut signatures: Vec<_> = self.entries.keys().cloned().collect();
        signatures.sort_unstable();
        signatures
    }

    /// The caller-supplied argument count, without interpreting the signature.
    pub fn argument_count(&self, signature: &str) -> Option<usize> {
        self.entries.get(signature).map(|(count, _)| *count)
    }

    /// The argument count and handler of `signature`, for a caller that dispatches by itself.
    pub(crate) fn resolve(&self, signature: &str) -> Option<(usize, Handler<H>)> {
        self.entries.get(signature).copied()
    }

    /// A copy of one registration, for moving it into another registry.
    pub fn entry(&self, signature: &str) -> Option<Entry<H>> {
        self.entries
            .get_key_value(signature)
            .map(|(signature, (argument_count, handler))| Entry {
                signature: signature.clone(),
                argument_count: *argument_count,
                handler: *handler,
            })
    }

    /// Duplicate registration fails without changing the previous entry.
    pub fn register(&mut self, entry: Entry<H>) -> Result<(), RegistrationError> {
        use std::collections::hash_map::Entry as MapEntry;
        if entry.signature.is_empty() {
            return Err(RegistrationError::EmptySignature);
        }
        match self.entries.entry(entry.signature) {
            MapEntry::Occupied(e) => Err(RegistrationError::DuplicateSignature(e.key().clone())),
            MapEntry::Vacant(e) => {
                e.insert((entry.argument_count, entry.handler));
                Ok(())
            }
        }
    }

    pub fn dispatch(
        &self,
        host: &mut H,
        signature: &str,
        args: &[H::Value],
    ) -> Result<(), DispatchError<H::Error>> {
        let (count, handler) = self
            .entries
            .get(signature)
            .ok_or_else(|| DispatchError::UnknownSignature(signature.to_owned()))?;
        if args.len() != *count {
            return Err(DispatchError::ArgumentCount {
                expected: *count,
                actual: args.len(),
            });
        }
        handler(host, args).map_err(DispatchError::Host)
    }
}
