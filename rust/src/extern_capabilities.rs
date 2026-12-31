//! Optional caller-provided target capability manifest; not part of compiler admission.
use anyhow::{Result, ensure};
use std::collections::HashSet;

#[derive(Debug)]
pub struct ExternCapabilities {
    exact: HashSet<String>,
    patterns: Vec<String>,
}

impl ExternCapabilities {
    /// One signature or wildcard pattern per line. An optional tab-separated suffix is metadata
    /// for the caller; blank lines and comments beginning with '#' are ignored. '*' matches any
    /// substring, including the empty string.
    pub fn parse(text: &str) -> Result<Self> {
        let mut exact = HashSet::new();
        let mut patterns = Vec::new();
        for (index, line) in text.lines().enumerate() {
            if line.trim().is_empty() || line.trim_start().starts_with('#') {
                continue;
            }
            let signature = line.split('\t').next().unwrap_or_default();
            ensure!(
                !signature.is_empty() && !signature.chars().any(char::is_whitespace),
                "invalid extern capability at line {}",
                index + 1
            );
            if signature.contains('*') {
                patterns.push(signature.to_owned());
            } else {
                exact.insert(signature.to_owned());
            }
        }
        Ok(Self { exact, patterns })
    }

    pub fn supports(&self, signature: &str) -> bool {
        self.exact.contains(signature)
            || self
                .patterns
                .iter()
                .any(|pattern| matches_pattern(pattern, signature))
    }
}

fn matches_pattern(pattern: &str, signature: &str) -> bool {
    let mut parts = pattern.split('*');
    let Some(first) = parts.next() else {
        return false;
    };
    let Some(last) = parts.next_back() else {
        return first == signature;
    };
    let Some(mut rest) = signature
        .strip_prefix(first)
        .and_then(|s| s.strip_suffix(last))
    else {
        return false;
    };
    for part in parts {
        let Some((_, tail)) = rest.split_once(part) else {
            return false;
        };
        rest = tail;
    }
    true
}
