//! A set of small numbers, kept as the 64-bit words that have a member. Why not a tree or a hash
//! set: a fixpoint over such sets does little but unions of sets that mostly hold the same members, which
//! are one pass over the words here. Why the empty words are left out: there is a set per heap
//! cell, and most hold one or two members.

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct SiteSet {
    /// The words with a member, each with its position, in ascending order.
    words: Vec<(u32, u64)>,
    len: usize,
}

fn place(member: u32) -> (u32, u64) {
    (member / 64, 1 << (member % 64))
}

impl SiteSet {
    pub fn len(&self) -> usize {
        self.len
    }

    /// Whether `member` was not in the set.
    pub fn insert(&mut self, member: u32) -> bool {
        let (word, bit) = place(member);
        match self.words.binary_search_by_key(&word, |held| held.0) {
            Ok(at) if self.words[at].1 & bit != 0 => return false,
            Ok(at) => self.words[at].1 |= bit,
            Err(at) => self.words.insert(at, (word, bit)),
        }
        self.len += 1;
        true
    }

    pub fn contains(&self, member: u32) -> bool {
        let (word, bit) = place(member);
        self.words
            .binary_search_by_key(&word, |held| held.0)
            .is_ok_and(|at| self.words[at].1 & bit != 0)
    }

    /// The members in ascending order.
    pub fn iter(&self) -> impl Iterator<Item = u32> + '_ {
        self.words.iter().flat_map(|&(word, bits)| {
            std::iter::successors((bits != 0).then_some(bits), |bits| {
                let rest = bits & (bits - 1);
                (rest != 0).then_some(rest)
            })
            .map(move |bits| word * 64 + bits.trailing_zeros())
        })
    }

    pub fn intersects(&self, other: &Self) -> bool {
        let mut others = other.words.iter().peekable();
        self.words.iter().any(|&(word, bits)| {
            while others.next_if(|other| other.0 < word).is_some() {}
            others
                .peek()
                .is_some_and(|other| other.0 == word && other.1 & bits != 0)
        })
    }

    /// Adds the members of `other` and says whether one was new.
    pub fn extend(&mut self, other: &Self) -> bool {
        let before = self.len;
        let mut at = 0;
        let mut absent = 0;
        for &(word, bits) in &other.words {
            while self.words.get(at).is_some_and(|held| held.0 < word) {
                at += 1;
            }
            match self.words.get_mut(at) {
                Some(held) if held.0 == word => {
                    self.len += (bits & !held.1).count_ones() as usize;
                    held.1 |= bits;
                }
                _ => absent += 1,
            }
        }
        if absent > 0 {
            self.add_words(other, absent);
        }
        self.len != before
    }

    /// Adds the words of `other` that this set has not, `absent` in number.
    fn add_words(&mut self, other: &Self, absent: usize) {
        let mut merged = Vec::with_capacity(self.words.len() + absent);
        let mut held = self.words.iter().copied().peekable();
        for &(word, bits) in &other.words {
            while let Some(earlier) = held.next_if(|held| held.0 < word) {
                merged.push(earlier);
            }
            if held.peek().is_none_or(|held| held.0 != word) {
                merged.push((word, bits));
                self.len += bits.count_ones() as usize;
            }
        }
        merged.extend(held);
        self.words = merged;
    }
}
