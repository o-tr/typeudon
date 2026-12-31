//! A type spelling is a DAG of source fragments, not a string per checker type.
//! All concatenations record their expanded size without visiting their children again.
use std::{fmt, sync::Arc};
use typeudon_hir::HashSet;

#[derive(Clone)]
pub struct Spelling(Arc<Node>);

struct Node {
    len: usize,
    primitive: bool,
    body: Body,
}

enum Body {
    Text(String),
    Parts(Vec<Spelling>),
}

impl From<String> for Spelling {
    fn from(text: String) -> Self {
        Self::leaf(text, false)
    }
}

impl From<&str> for Spelling {
    fn from(text: &str) -> Self {
        text.to_owned().into()
    }
}

impl Spelling {
    /// A fragment, for which the writer says whether it is made only of primitive keywords and
    /// the punctuation and plain property names around them. Why the writer says and the text is
    /// not read back: a fragment is only built from a checker type, which knows what it wrote.
    pub(super) fn leaf(text: impl Into<String>, primitive: bool) -> Self {
        let text = text.into();
        Self(Arc::new(Node {
            len: text.len(),
            primitive,
            body: Body::Text(text),
        }))
    }

    /// A fragment that writes no name: punctuation, or a primitive keyword.
    pub(super) fn syntax(text: &'static str) -> Self {
        Self::leaf(text, true)
    }

    pub fn concat(parts: impl IntoIterator<Item = Self>) -> Self {
        let mut parts: Vec<_> = parts.into_iter().filter(|part| !part.is_empty()).collect();
        if parts.len() == 1 {
            return parts.pop().expect("one part");
        }
        Self(Arc::new(Node {
            len: parts
                .iter()
                .fold(0usize, |len, part| len.saturating_add(part.len())),
            primitive: parts.iter().all(Self::is_primitive),
            body: Body::Parts(parts),
        }))
    }

    pub(super) fn join(parts: impl IntoIterator<Item = Self>, separator: &'static str) -> Self {
        let separator = Self::syntax(separator);
        let mut joined = Vec::new();
        for part in parts {
            if !joined.is_empty() {
                joined.push(separator.clone());
            }
            joined.push(part);
        }
        Self::concat(joined)
    }

    pub fn len(&self) -> usize {
        self.0.len
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub(super) fn is_primitive(&self) -> bool {
        self.0.primitive
    }

    // The only suffix removed by the writer is a whole union member. Walk just the
    // trailing fragments, not the expansion of the fields before it.
    pub(super) fn without_undefined(&self) -> Self {
        let suffix = b" | undefined";
        let mut pending = vec![self];
        let mut left = suffix.len();
        while let Some(part) = pending.pop() {
            match &part.0.body {
                Body::Parts(parts) => pending.extend(parts),
                Body::Text(text) => {
                    let take = left.min(text.len());
                    if text.as_bytes()[text.len() - take..] != suffix[left - take..left] {
                        return self.clone();
                    }
                    left -= take;
                    if left == 0 {
                        return self.trim_end(suffix.len());
                    }
                }
            }
        }
        self.clone()
    }

    fn trim_end(&self, mut bytes: usize) -> Self {
        match &self.0.body {
            Body::Text(text) => Self::leaf(&text[..text.len() - bytes], self.0.primitive),
            Body::Parts(parts) => {
                let mut kept = parts.clone();
                while bytes != 0 {
                    let last = kept.pop().expect("suffix fits");
                    if last.len() <= bytes {
                        bytes -= last.len();
                    } else {
                        kept.push(last.trim_end(bytes));
                        break;
                    }
                }
                Self::concat(kept)
            }
        }
    }

    fn chunks(&self) -> impl Iterator<Item = &str> {
        let mut pending = vec![self];
        std::iter::from_fn(move || {
            while let Some(part) = pending.pop() {
                match &part.0.body {
                    Body::Text(text) => return Some(text.as_str()),
                    Body::Parts(parts) => pending.extend(parts.iter().rev()),
                }
            }
            None
        })
    }

    /// Append only to the final admitted output, without intermediate expansions.
    pub fn write_to(&self, output: &mut String) {
        for chunk in self.chunks() {
            output.push_str(chunk);
        }
    }
}

// Compare byte ranges of two DAGs. Splitting only at child boundaries lets equal shared
// subranges reuse the result even when the two spellings group their fragments differently.
type Compared = HashSet<(*const Node, usize, *const Node, usize, usize)>;

fn part_at(node: &Spelling, mut offset: usize) -> (&Spelling, usize, usize) {
    if let Body::Parts(parts) = &node.0.body {
        for part in parts {
            if offset < part.len() {
                return (part, offset, part.len() - offset);
            }
            offset -= part.len();
        }
        unreachable!("offset lies in the spelling");
    }
    (node, offset, node.len() - offset)
}

fn narrow(mut node: &Spelling, mut start: usize, len: usize) -> (&Spelling, usize) {
    while matches!(&node.0.body, Body::Parts(_)) {
        let (part, offset, available) = part_at(node, start);
        if available < len {
            break;
        }
        node = part;
        start = offset;
    }
    (node, start)
}

fn ranges_equal(
    a: &Spelling,
    start_a: usize,
    b: &Spelling,
    start_b: usize,
    len: usize,
    seen: &mut Compared,
) -> bool {
    if len == 0 {
        return true;
    }
    let (a, start_a) = narrow(a, start_a, len);
    let (b, start_b) = narrow(b, start_b, len);
    if Arc::ptr_eq(&a.0, &b.0) && start_a == start_b {
        return true;
    }
    if !seen.insert((Arc::as_ptr(&a.0), start_a, Arc::as_ptr(&b.0), start_b, len)) {
        return true;
    }
    if let (Body::Text(a), Body::Text(b)) = (&a.0.body, &b.0.body) {
        return a.as_bytes()[start_a..start_a + len] == b.as_bytes()[start_b..start_b + len];
    }
    let mut done = 0;
    while done < len {
        let (a, start_a, available_a) = part_at(a, start_a + done);
        let (b, start_b, available_b) = part_at(b, start_b + done);
        let take = available_a.min(available_b).min(len - done);
        if !ranges_equal(a, start_a, b, start_b, take, seen) {
            return false;
        }
        done += take;
    }
    true
}

// Saturated lengths cannot be emitted even with an unlimited budget. Comparing
// them structurally is sufficient: retaining an extra unrenderable union member
// cannot turn an unrenderable spelling into an admitted one.
fn oversized_equal(a: &Spelling, b: &Spelling, seen: &mut Compared) -> bool {
    if Arc::ptr_eq(&a.0, &b.0) {
        return true;
    }
    if a.len() != b.len() {
        return false;
    }
    if a.len() != usize::MAX {
        return ranges_equal(a, 0, b, 0, a.len(), seen);
    }
    if !seen.insert((Arc::as_ptr(&a.0), 0, Arc::as_ptr(&b.0), 0, usize::MAX)) {
        return true;
    }
    match (&a.0.body, &b.0.body) {
        (Body::Parts(a), Body::Parts(b)) => {
            a.len() == b.len() && a.iter().zip(b).all(|(a, b)| oversized_equal(a, b, seen))
        }
        _ => false,
    }
}

impl PartialEq for Spelling {
    fn eq(&self, other: &Self) -> bool {
        oversized_equal(self, other, &mut HashSet::default())
    }
}
impl Eq for Spelling {}

impl fmt::Display for Spelling {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Diagnostics must not themselves expand an arbitrarily large inferred type.
        if self.len() > 1024 {
            return write!(f, "<type spelling of {} bytes>", self.len());
        }
        for chunk in self.chunks() {
            f.write_str(chunk)?;
        }
        Ok(())
    }
}
