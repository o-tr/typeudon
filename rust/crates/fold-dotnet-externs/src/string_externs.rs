//! `System.String` members and the other text externs.
//!
//! Every call that returns a managed string charges the process-wide live text budget, so it
//! can fail on strings held outside its arguments and a success changes which later allocation
//! fails: it writes. `ToCharArray` reserves the array from the heap budget in the same way.
//! Only the string length and the two equality operators fold: the language defines them.
use crate::{Handler, declare_handled};

/// The longest string `String.Concat` and `String.Join` build.
pub const MAX_STRING_UNITS: usize = 1_048_576;

declare_handled!(
    Handler::StringToCharArray,
    Writes,
    false,
    "SystemString.__ToCharArray__SystemInt32_SystemInt32__SystemCharArray",
    options { run_local: true }
);
declare_handled!(
    Handler::StringToCharArrayWhole,
    Writes,
    false,
    "SystemString.__ToCharArray__SystemCharArray",
    options { run_local: true }
);
declare_handled!(
    Handler::StringLength,
    Pure,
    true,
    "SystemString.__get_Length__SystemInt32"
);
declare_handled!(
    Handler::StringEquality,
    Pure,
    true,
    "SystemString.__op_Equality__SystemString_SystemString__SystemBoolean"
);
declare_handled!(
    Handler::StringInequality,
    Pure,
    true,
    "SystemString.__op_Inequality__SystemString_SystemString__SystemBoolean"
);
declare_handled!(
    Handler::StringSubstring,
    Writes,
    false,
    "SystemString.__Substring__SystemInt32_SystemInt32__SystemString",
    options { run_local: true }
);
declare_handled!(
    Handler::StringReplace,
    Writes,
    false,
    "SystemString.__Replace__SystemString_SystemString__SystemString"
);
declare_handled!(
    Handler::StringCompareOrdinal,
    Pure,
    false,
    "SystemString.__CompareOrdinal__SystemString_SystemInt32_SystemString_SystemInt32_SystemInt32__SystemInt32"
);
declare_handled!(
    Handler::StringIndexOfOrdinal,
    Pure,
    false,
    "SystemString.__IndexOf__SystemString_SystemInt32_SystemStringComparison__SystemInt32"
);
declare_handled!(
    Handler::StringTrim,
    Writes,
    false,
    "SystemString.__Trim__SystemCharArray__SystemString"
);
declare_handled!(
    Handler::StringTrimStart,
    Writes,
    false,
    "SystemString.__TrimStart__SystemCharArray__SystemString"
);
declare_handled!(
    Handler::StringTrimEnd,
    Writes,
    false,
    "SystemString.__TrimEnd__SystemCharArray__SystemString"
);
declare_handled!(
    Handler::StringToLowerInvariant,
    Writes,
    false,
    "SystemString.__ToLowerInvariant__SystemString"
);
declare_handled!(
    Handler::StringToUpperInvariant,
    Writes,
    false,
    "SystemString.__ToUpperInvariant__SystemString"
);
declare_handled!(
    Handler::CharToString,
    Writes,
    true,
    "SystemChar.__ToString__SystemChar__SystemString",
    options { run_local: true }
);
declare_handled!(
    Handler::StringConcat,
    Writes,
    false,
    "SystemString.__Concat__SystemString_SystemString__SystemString",
    options { run_local: true }
);
declare_handled!(
    Handler::StringJoin,
    Writes,
    false,
    "SystemString.__Join__SystemString_SystemStringArray__SystemString",
    options { run_local: true }
);
