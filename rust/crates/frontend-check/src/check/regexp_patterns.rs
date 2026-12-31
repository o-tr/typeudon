//! The names of the library's `RegExp` members, and of the string methods that take a pattern.

/// The members of the library's `RegExp` and `String` that the lowerings handle.
#[derive(Clone, Copy, PartialEq, Eq)]
enum LibraryCall {
    Test,
    Exec,
    Replace,
    ReplaceAll,
    Split,
    Match,
    MatchAll,
    Search,
}

/// The name of each member of `LibraryCall`.
const LIBRARY_CALLS: [(&str, LibraryCall); 8] = [
    ("test", LibraryCall::Test),
    ("exec", LibraryCall::Exec),
    ("replace", LibraryCall::Replace),
    ("replaceAll", LibraryCall::ReplaceAll),
    ("split", LibraryCall::Split),
    ("match", LibraryCall::Match),
    ("matchAll", LibraryCall::MatchAll),
    ("search", LibraryCall::Search),
];

/// Whether `name` is the member name of the library's `RegExp.prototype.test`. A syntactic
/// prefilter for the typed lowering; the checker still authenticates the resolved declaration.
pub fn is_test_member(name: &str) -> bool {
    is_library_member(LibraryCall::Test, name)
}

pub fn is_exec_member(name: &str) -> bool {
    is_library_member(LibraryCall::Exec, name)
}

pub fn is_search_member(name: &str) -> bool {
    is_library_member(LibraryCall::Search, name)
}

pub fn is_replace_member(name: &str) -> bool {
    is_library_member(LibraryCall::Replace, name)
}

pub fn is_replace_all_member(name: &str) -> bool {
    is_library_member(LibraryCall::ReplaceAll, name)
}

pub fn is_split_member(name: &str) -> bool {
    is_library_member(LibraryCall::Split, name)
}

pub fn is_match_member(name: &str) -> bool {
    is_library_member(LibraryCall::Match, name)
}

pub fn is_match_all_member(name: &str) -> bool {
    is_library_member(LibraryCall::MatchAll, name)
}

/// The metadata members a match array read exposes to the typed metadata lowering.
pub const METADATA_MEMBERS: [&str; 3] = ["index", "input", "groups"];

pub fn is_index_or_input_member(name: &str) -> bool {
    METADATA_MEMBERS[..2].contains(&name)
}

pub fn is_groups_member(name: &str) -> bool {
    METADATA_MEMBERS[2..].contains(&name)
}

/// The index of `name` in `METADATA_MEMBERS`, for the default-library interface scan.
pub fn metadata_member_index(name: &str) -> Option<usize> {
    METADATA_MEMBERS.iter().position(|member| *member == name)
}

fn is_library_member(call: LibraryCall, name: &str) -> bool {
    LIBRARY_CALLS
        .iter()
        .any(|(member, known)| *known == call && *member == name)
}

/// A supported RegExp member a value lowers through the checked helper class.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RegExpValueMember {
    Source,
    Flags,
    Global,
    IgnoreCase,
    Multiline,
    DotAll,
    Unicode,
    UnicodeSets,
    Sticky,
    LastIndex,
    ToString,
}

pub const VALUE_MEMBERS: [(&str, RegExpValueMember); 11] = [
    ("source", RegExpValueMember::Source),
    ("flags", RegExpValueMember::Flags),
    ("global", RegExpValueMember::Global),
    ("ignoreCase", RegExpValueMember::IgnoreCase),
    ("multiline", RegExpValueMember::Multiline),
    ("dotAll", RegExpValueMember::DotAll),
    ("unicode", RegExpValueMember::Unicode),
    ("unicodeSets", RegExpValueMember::UnicodeSets),
    ("sticky", RegExpValueMember::Sticky),
    ("lastIndex", RegExpValueMember::LastIndex),
    ("toString", RegExpValueMember::ToString),
];

/// Names by which the default library declares regular expression results.
/// The syntax gate keeps the written check even for shadowed names. Only
/// a binding to the declarations below permits a type projection.
pub const MATCH_ARRAYS: [&str; 2] = ["RegExpExecArray", "RegExpMatchArray"];

pub fn is_match_array_name(name: &str) -> bool {
    MATCH_ARRAYS.contains(&name)
}
