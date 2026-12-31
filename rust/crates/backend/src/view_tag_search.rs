use super::object::SHAPE_HEADER_OFFSET;
use super::*;
use typeudon_externs::KnownExtern;

/// Fewer arms are cheaper as the chain of tests that the `if` statements make: a chain pays a read
/// of the header, a comparison and a branch for each arm it passes, and the search a comparison
/// and a branch for each level plus one equality at its leaf.
const MIN_ARMS: usize = 6;

/// `if (view is A) a; else if (view is B) b; ... else tail` over one variable.
struct IfChain<'e> {
    receiver: &'e Expr,
    /// Whether a test reads a member of the receiver. Why any: an absent receiver fails the
    /// tests before it and reaches it.
    member: bool,
    arms: Vec<(&'e [HeaderId], &'e Stmt)>,
    tail: Option<&'e Stmt>,
}

fn if_chain<'e>(test: &'e Expr, yes: &'e Stmt, no: Option<&'e Stmt>) -> Option<IfChain<'e>> {
    let mut arms = Vec::new();
    let mut binding = None;
    let mut receiver = None;
    let mut reads_member = false;
    let (mut test, mut yes, mut no) = (test, yes, no);
    loop {
        let ExprKind::ViewIs {
            value,
            headers,
            member,
        } = &test.kind
        else {
            return None;
        };
        let ExprKind::Local(local) = value.kind else {
            return None;
        };
        if *binding.get_or_insert(local) != local {
            return None;
        }
        receiver.get_or_insert(&**value);
        reads_member |= *member;
        // No header can enter an empty membership arm. Skipping it also preserves the
        // nonempty input invariant of the header search when every written test is empty.
        if !headers.is_empty() {
            arms.push((headers.as_slice(), yes));
        }
        match no.map(|statement| &statement.kind) {
            Some(StmtKind::If {
                test: next_test,
                yes: next_yes,
                no: next_no,
            }) => (test, yes, no) = (next_test, next_yes, next_no.as_deref()),
            _ => break,
        }
    }
    (arms.len() >= MIN_ARMS).then_some(IfChain {
        receiver: receiver?,
        member: reads_member,
        arms,
        tail: no,
    })
}

struct Search<'e> {
    actual: SlotId,
    flag: SlotId,
    end: LabelId,
    default: LabelId,
    /// The label of an arm that several headers enter.
    shared: Vec<Option<LabelId>>,
    arms: Vec<&'e Stmt>,
}

impl Emitter<'_> {
    /// An `if` chain over the header of one variable, as a search over the sorted headers that
    /// reads the header once. Returns whether the chain was emitted. Why the search ends in an
    /// equality: the tail has no header here, so a header outside every tested arm must reach the
    /// tail and not the arm whose range it falls in. Why an arm named by several headers is
    /// entered by a jump: its code exists once.
    pub(super) fn view_if_search(
        &mut self,
        test: &Expr,
        yes: &Stmt,
        no: Option<&Stmt>,
    ) -> Result<bool> {
        if self.storage.readiness.is_some() {
            return Ok(false);
        }
        let Some(chain) = if_chain(test, yes, no) else {
            return Ok(false);
        };
        let receiver = self.expression(chain.receiver)?;
        if chain.member {
            super::object::require_present(receiver)?;
        }
        // Why not a view of one class: the chain decides its tests without the header, which an
        // object no view tells apart does not store.
        let Some(PayloadKind::View(view)) = receiver.ty.payload else {
            return Ok(false);
        };
        if self.objects.views[&view].implementations.len() == 1 {
            return Ok(false);
        }
        // The first arm that names a header answers for it, as the chain would.
        let mut headers = Vec::<(u32, usize)>::new();
        for (arm, (names, _)) in chain.arms.iter().enumerate() {
            for header in names.iter() {
                let number = self.header_numbers.number(*header);
                if !headers.iter().any(|(seen, _)| *seen == number) {
                    headers.push((number, arm));
                }
            }
        }
        headers.sort_unstable();
        let default = self.label();
        let end = self.label();
        // An absent view is none of the arms.
        self.branch_if_absent(receiver, default);
        let receiver = receiver.present();
        let actual = self.read_header_slot();
        let index = self.int32_literal(SHAPE_HEADER_OFFSET);
        self.abi_extern(
            KnownExtern::ObjectGet.signature(),
            &[receiver.slot(), index.0],
            actual,
        );
        let flag = self.temporary(ScalarKind::Boolean);
        self.slots.conditional_results.insert(flag.slot);
        let mut search = Search {
            actual,
            flag: flag.slot,
            end,
            default,
            shared: (0..chain.arms.len())
                .map(|arm| {
                    (headers.iter().filter(|(_, owner)| *owner == arm).count() > 1)
                        .then(|| self.label())
                })
                .collect(),
            arms: chain.arms.iter().map(|(_, statement)| *statement).collect(),
        };
        self.search_headers(&headers, &mut search)?;
        for arm in 0..search.arms.len() {
            if let Some(label) = search.shared[arm] {
                self.mark(&label);
                self.arm_code(&mut search, arm)?;
            }
        }
        self.mark(&search.default);
        if let Some(tail) = chain.tail {
            self.statement(tail)?;
        }
        self.mark(&search.end);
        Ok(true)
    }

    fn arm_code(&mut self, search: &mut Search, arm: usize) -> Result<()> {
        self.statement(search.arms[arm])?;
        self.buffer.code.push(Instruction::Jump(search.end));
        Ok(())
    }

    fn search_headers(&mut self, headers: &[(u32, usize)], search: &mut Search) -> Result<()> {
        if let [(header, arm)] = headers {
            let expected = self.header_number_slot(*header);
            self.abi_extern(
                KnownExtern::UIntEq.signature(),
                &[search.actual, expected],
                search.flag,
            );
            self.push(search.flag);
            self.buffer
                .code
                .push(Instruction::JumpIfFalse(search.default));
            match search.shared[*arm] {
                Some(label) => self.buffer.code.push(Instruction::Jump(label)),
                None => self.arm_code(search, *arm)?,
            }
            return Ok(());
        }
        let (low, high) = headers.split_at(headers.len() / 2);
        let bound = self.header_number_slot(high[0].0);
        self.abi_extern(
            KnownExtern::UIntLess.signature(),
            &[search.actual, bound],
            search.flag,
        );
        let right = self.label();
        self.push(search.flag);
        self.buffer.code.push(Instruction::JumpIfFalse(right));
        self.search_headers(low, search)?;
        self.mark(&right);
        self.search_headers(high, search)
    }
}
