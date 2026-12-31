//! Exact authored numeric token conversion, shared by the checker and source evaluation.
/// The value of a numeric literal's text, without its separators: `NaN` when it is not a number.
pub fn numeric_literal_value(text: &str) -> f64 {
    if let Some((radix, digits)) = [
        (16, "0x"),
        (16, "0X"),
        (8, "0o"),
        (8, "0O"),
        (2, "0b"),
        (2, "0B"),
    ]
    .into_iter()
    .find_map(|(radix, prefix)| text.strip_prefix(prefix).map(|digits| (radix, digits)))
    {
        prefixed_value(digits, radix)
    } else {
        text.parse::<f64>().unwrap_or(f64::NAN)
    }
}

/// The digits of a hexadecimal, octal or binary literal as the number they round to: the top 64
/// bits with the rest folded into a sticky low bit, so the one conversion to `f64` rounds
/// to nearest even as the specification does, however many digits there are.
fn prefixed_value(digits: &str, radix: u32) -> f64 {
    if digits.is_empty() {
        return f64::NAN;
    }
    // Leading zeros carry no bits, and must not use up the 64 that are kept.
    let digits = digits.trim_start_matches('0');
    let bits_per_digit = radix.trailing_zeros();
    let mut leading = 0u64;
    let mut dropped = 0i32;
    let mut sticky = false;
    let mut seen = 0u32;
    for digit in digits.chars() {
        let Some(value) = digit.to_digit(radix) else {
            return f64::NAN;
        };
        if seen < 64 {
            let take = bits_per_digit.min(64 - seen);
            let spare = bits_per_digit - take;
            leading = (leading << take) | u64::from(value >> spare);
            sticky |= value & ((1 << spare) - 1) != 0;
            seen += take;
            dropped += i32::try_from(spare).expect("a digit has few bits");
        } else {
            sticky |= value != 0;
            dropped += i32::try_from(bits_per_digit).expect("a digit has few bits");
        }
    }
    (leading | u64::from(sticky)) as f64 * 2f64.powi(dropped)
}
