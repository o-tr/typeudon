//! The layout of Udon code, shared by the compiler that emits a program and the loader that
//! reads one back.

/// The bytes an instruction takes in the program, as the public MIT UdonSharp repository at
/// revision aecbdbb7fc52c6f53fec2f4d314f0c11ffddb40c emits them (see NOTICE).
pub const fn instruction_width(has_operand: bool) -> u32 {
    if has_operand { 8 } else { 4 }
}
