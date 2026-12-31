//! Externs whose behaviour differs between the Unity scripting backends. The emitted program is the
//! same for both; only the answer the VM gives at run time differs, so the compiler cannot absorb
//! the difference. Each entry states a compatibility limitation.
//!
//! Why not reject a program that reaches one of these: the input that exposes the difference is rare,
//! and rejecting would stop every program that merely calls `Mathf.Abs(int)`.
use serde::Serialize;
use std::collections::BTreeSet;
use typeudon_externs::KnownExtern;
use typeudon_instruction::Instruction;

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Warning {
    pub code: String,
    pub message: String,
}

const DIVERGENT_EXTERNS: &[(&str, &str, &str)] = &[(
    KnownExtern::MathfAbsInt32.signature(),
    "runtime-divergence/mathf-abs-int32",
    "Mathf.Abs(int) of Int32.MinValue throws OverflowException, as the .NET documentation of \
     Math.Abs(int) states; Unity runtime results are not guaranteed to agree",
)];

/// The warnings for the divergent externs `code` calls, in table order.
pub(crate) fn collect(code: &[Instruction]) -> Vec<Warning> {
    let called: BTreeSet<&str> = code
        .iter()
        .filter_map(|instruction| match instruction {
            Instruction::Extern(signature, _) => Some(signature.as_str()),
            _ => None,
        })
        .collect();
    DIVERGENT_EXTERNS
        .iter()
        .filter(|(signature, _, _)| called.contains(signature))
        .map(|(_, code, message)| Warning {
            code: (*code).to_owned(),
            message: (*message).to_owned(),
        })
        .collect()
}

/// One warning per public method the exported surface leaves out, in declaration order.
pub(crate) fn unexported(methods: &[typeudon_hir::UnexportedMethod]) -> Vec<Warning> {
    methods
        .iter()
        .map(|method| Warning {
            code: "export/method-left-out".to_owned(),
            message: format!(
                "public method `{}` is not exported, so a caller in another program cannot run it: {}",
                method.name, method.reason
            ),
        })
        .collect()
}
