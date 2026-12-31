//! Integer text conversion and the invariant culture. Only the culture-free `ToString()` has a handler, which the fold VM runs
//! like the other string-producing externs; the format-provider and format-string overloads and
//! `Parse` have none. A call that returns a
//! managed string charges the process-wide live text budget, so it writes.
use crate::{Handler, declare_handled};
use typeudon_fold_vm::declare;

macro_rules! integer_text {
    ($ty:literal) => {
        declare_handled!(
            Handler::IntegerToString,
            Writes,
            false,
            concat!("System", $ty, ".__ToString__SystemString")
        );
        declare_handled!(
            Handler::IntegerToStringInvariant,
            Writes,
            false,
            concat!(
                "System",
                $ty,
                ".__ToString__SystemIFormatProvider__SystemString"
            ),
            options { run_local: true }
        );
        declare!(
            Writes,
            false,
            concat!("System", $ty, ".__ToString__SystemString__SystemString")
        );
        declare!(
            Pure,
            false,
            concat!("System", $ty, ".__Parse__SystemString__System", $ty)
        );
    };
}

integer_text!("Int32");
integer_text!("Int64");
integer_text!("UInt32");
integer_text!("UInt64");

declare_handled!(
    Handler::CultureInvariant,
    Pure,
    false,
    "SystemGlobalizationCultureInfo.__get_InvariantCulture__SystemGlobalizationCultureInfo",
    options { run_local: true }
);
