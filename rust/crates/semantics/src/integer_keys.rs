//! Canonical array-index and numeric-key spelling shared by the checker, the
//! lowering's key producers and the HIR record-order analysis.

/// Whether `name` is an array index (ECMAScript 6.1.7): the canonical text of an integer from 0 to
/// 2^32 - 2. Property enumeration lists these first, in ascending order.
pub fn is_array_index(name: &str) -> bool {
    !name.is_empty()
        && name.bytes().all(|byte| byte.is_ascii_digit())
        && (name == "0" || !name.starts_with('0'))
        && name.parse::<u32>().is_ok_and(|index| index != u32::MAX)
}

/// Whether `name` is written with digits, `.` and `-` only: the text of a key such as `01`, `1.5`
/// or `-1`, which is a string key like any other but no identifier. Why not every key that is no
/// identifier: a name with other characters would reach the names of the generated program.
pub fn is_numeric_text(name: &str) -> bool {
    !name.is_empty()
        && name
            .bytes()
            .all(|byte| byte.is_ascii_digit() || matches!(byte, b'.' | b'-'))
}

/// Puts the array-index keys first, in ascending order, and keeps the other keys in the order they
/// came: the order in which a listing of properties visits them.
pub fn order_keys<T>(keys: &mut [T], name: impl Fn(&T) -> &str) {
    keys.sort_by_key(|key| {
        let name = name(key);
        match name.parse::<u32>() {
            Ok(index) if is_array_index(name) => (0, index),
            _ => (1, 0),
        }
    });
}
