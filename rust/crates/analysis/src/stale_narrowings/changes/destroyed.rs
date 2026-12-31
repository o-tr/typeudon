//! Unity objects across a suspension. The object can be destroyed while the function waits, and
//! the checker keeps the type it narrowed, so after an `await` a read typed without `null` needs a
//! new test. So does a read after a `yield` of a held generator, whose caller may wait, and a read
//! by a function kept to run later of a variable it captured (`Program::captured_unity_reads`). Only storage goes stale: what a host property or a call answers is read at that
//! moment.
//!
//! A test of the place (`!== null`, truthiness, `??`, `?.`) makes it fresh again. Copying a stale
//! object into a variable or field is not a use; the copy is stale until tested.
//!
//! Why no frame slicing here: a slice budget is only admitted for code with no host effects, which
//! cannot touch a Unity object, so `await` is the only suspension that reaches one.
use super::flow::{NULLISH, Path, Present, Root, State, Walk, path, place_path, presence};
use crate::hir::{
    visit_mut::{self, VisitMut},
    *,
};
use typeudon_hir::actions::{expr_waits, waits};
use typeudon_hir::{HashMap, HashSet, Unsupported};

/// What the walk knows of the Unity objects of one program.
pub(super) struct Unity<'a> {
    reads: &'a HashSet<ExprId>,
    /// The calls that may answer no Unity object.
    captured: &'a HashSet<ExprId>,
    /// Whether the function being walked captured an array or record that holds Unity objects:
    /// an element it takes from any array may then be one of them.
    kept_elements: bool,
    signatures: &'a HashMap<FunctionId, Vec<ValueType>>,
    /// Whether the function being walked returns a value that admits `null`.
    returns_nullable: bool,
    /// The locals given a Unity object inside an expression, as the compiler's temporary of a
    /// lowered `?.` is: the checker never typed their reads, so each counts as one of `reads`.
    holders: HashSet<BindingId>,
    /// The expression of the statement being walked, whose value nothing takes.
    pub(super) statement: Option<ExprId>,
    /// The functions called after a suspension, or by a function that kept a Unity object: what
    /// they take out of an array or record may have been destroyed since the caller tested it.
    pub(super) called_late: HashSet<FunctionId>,
    /// The `await`s walked so far.
    pub(super) awaits: usize,
    pub(super) destroyed: HashSet<ExprId>,
}

/// Which of the two missing values a literal is. Why apart: `!== undefined` says nothing of
/// `null`, and both may be declared.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Nullish {
    Null,
    Undefined,
}

pub(super) fn nullish(expr: &Expr) -> Option<Nullish> {
    match &expr.kind {
        ExprKind::Literal(Literal::Null) => Some(Nullish::Null),
        ExprKind::Literal(Literal::Undefined) => Some(Nullish::Undefined),
        _ => None,
    }
}

impl<'a> Unity<'a> {
    pub(super) fn new(
        reads: &'a HashSet<ExprId>,
        captured: &'a HashSet<ExprId>,
        signatures: &'a HashMap<FunctionId, Vec<ValueType>>,
    ) -> Self {
        Self {
            reads,
            captured,
            kept_elements: false,
            signatures,
            returns_nullable: false,
            holders: HashSet::default(),
            statement: None,
            called_late: HashSet::default(),
            awaits: 0,
            destroyed: HashSet::default(),
        }
    }

    pub(super) fn enter(&mut self, function: &Function) {
        self.returns_nullable = matches!(
            function.return_kind,
            ReturnKind::Value(ty) if ty.nullable()
        );
    }

    /// The places `function` reads of a variable it captured.
    pub(super) fn captured_places(&mut self, function: &mut Function) -> HashSet<Path> {
        let mut places = Places {
            captured: self.captured,
            reads: self.reads,
            found: HashSet::default(),
            holders: false,
        };
        for value in function.parameter_defaults_mut() {
            places.expr(value);
        }
        for statement in &mut function.body.statements {
            places.stmt(statement);
        }
        self.kept_elements = places.holders;
        places.found
    }

    /// Whether `expr` reads a Unity object that is taken to be present.
    fn relies(&self, expr: &Expr) -> bool {
        self.reads.contains(&expr.id)
            || matches!(&expr.kind, ExprKind::Local(binding) if self.holders.contains(binding))
    }

    /// Takes `expr` back from the uses: it only tests the object, or passes it to where its
    /// type admits `null` or goes stale with it.
    pub(super) fn tested(&mut self, expr: &Expr) {
        let mut sources = Vec::new();
        answers(expr, &mut sources);
        for source in sources {
            self.destroyed.remove(&source.id);
        }
    }
}

struct Places<'a> {
    captured: &'a HashSet<ExprId>,
    reads: &'a HashSet<ExprId>,
    found: HashSet<Path>,
    /// Whether a captured read answers no Unity object itself, only holds some.
    holders: bool,
}

impl VisitMut for Places<'_> {
    fn expr(&mut self, expr: &mut Expr) {
        if self.captured.contains(&expr.id) {
            self.found.extend(path(expr));
            self.holders |= !self.reads.contains(&expr.id);
        }
        visit_mut::walk_expr(self, expr);
    }
}

pub(super) fn unwrapped(expr: &Expr) -> &Expr {
    match &expr.kind {
        ExprKind::ViewUpcast { value, .. } | ExprKind::ViewDowncast { value, .. } => {
            unwrapped(value)
        }
        _ => expr,
    }
}

fn is_unity(ty: Option<ValueType>) -> bool {
    matches!(
        ty.and_then(|ty| ty.payload),
        Some(PayloadKind::Native(NativeKind::External(owner))) if owner.0.unity_object
    )
}

/// The expressions whose value `expr` may answer: what it is, or what it chooses among.
fn answers<'a>(expr: &'a Expr, found: &mut Vec<&'a Expr>) {
    match &expr.kind {
        ExprKind::ViewUpcast { value, .. }
        | ExprKind::ViewDowncast { value, .. }
        | ExprKind::Assign { value, .. } => answers(value, found),
        ExprKind::Logical { left, right, .. } => {
            answers(left, found);
            answers(right, found);
        }
        ExprKind::Conditional { yes, no, .. } => {
            answers(yes, found);
            answers(no, found);
        }
        _ => found.push(expr),
    }
}

/// A getter call: the variable or field it starts from, if any, and the getters called in turn.
pub(super) type Getter = (Option<Path>, Vec<FunctionId>);

/// The getter `expr` calls, where what it reads it from can be named again.
pub(super) fn getter(expr: &Expr) -> Option<Getter> {
    let ExprKind::Call {
        target: CallTarget::Project { function, .. },
        receiver,
        ..
    } = &expr.kind
    else {
        return None;
    };
    let (object, mut called) = match receiver {
        Some(receiver) => {
            let receiver = unwrapped(receiver);
            match path(receiver) {
                Some(object) => (Some(object), Vec::new()),
                None => getter(receiver)?,
            }
        }
        None => (None, Vec::new()),
    };
    called.push(*function);
    Some((object, called))
}

fn local(binding: BindingId) -> Path {
    Path {
        root: Root::Local(binding),
        fields: Vec::new(),
    }
}

impl State {
    pub(super) fn wait(&mut self) {
        self.waited = true;
        self.kept_tests.clear();
        self.rechecked.clear();
        self.tested_getters.clear();
    }

    /// The getters that stay tested where two paths join, as `rechecked_in_both` has places.
    pub(super) fn tested_in_both(left: &Self, right: &Self) -> HashSet<Getter> {
        left.tested_getters
            .iter()
            .filter(|read| !right.waited || right.tested_getters.contains(*read))
            .chain(
                right
                    .tested_getters
                    .iter()
                    .filter(|read| !left.waited || left.tested_getters.contains(*read)),
            )
            .cloned()
            .collect()
    }

    /// Where two paths join, a place stays fresh when each side tested it or never waited.
    pub(super) fn rechecked_in_both(left: &Self, right: &Self) -> HashSet<Path> {
        left.rechecked
            .iter()
            .filter(|place| !right.waited || right.rechecked.contains(*place))
            .chain(
                right
                    .rechecked
                    .iter()
                    .filter(|place| !left.waited || left.rechecked.contains(*place)),
            )
            .cloned()
            .collect()
    }
}

impl Walk<'_> {
    /// Whether the object `read` answers may have been destroyed since it was last tested.
    fn may_be_destroyed(&self, read: &Expr) -> bool {
        self.gone_since_tested(read, true)
    }

    /// Whether a test since the last change has found `read` to be there. Where its type
    /// does not say what it may miss, both must have been excluded.
    pub(super) fn known_present(&self, state: &State, read: &Expr) -> bool {
        let Some(present) = presence(read) else {
            return false;
        };
        let typed = self.admits(read).next().is_some();
        NULLISH
            .into_iter()
            .filter(|&nullish| !typed || self.admits(read).any(|admitted| admitted == nullish))
            .all(|nullish| state.present.contains(&(present.clone(), nullish)))
    }

    /// `may_be_destroyed`, counting with `stored` what the program may have stored since a test.
    fn gone_since_tested(&self, read: &Expr, stored: bool) -> bool {
        let Some(state) = self.state.as_ref() else {
            return false;
        };
        match &read.kind {
            ExprKind::Local(_) | ExprKind::Module(_) | ExprKind::Get { .. } => match path(read) {
                Some(place) => {
                    // Why the declared type: what cannot hold `null` is stored into harmlessly.
                    let holds_absent = self.facts.declared(read).is_none_or(ValueType::nullable);
                    state.unverified.contains(&place)
                        || state.waited && !state.rechecked.contains(&place)
                        // Why a test or a store since the last change that reaches it: the
                        // checker keeps a narrowing across a call and a store by another name.
                        || stored
                            && holds_absent
                            && self.changes_unseen(&place)
                            && !self.known_present(state, read)
                }
                // A field of an object no path names, which no test is kept of. A host
                // property answers at the time it is read.
                None => {
                    matches!(
                        read.kind,
                        ExprKind::Get {
                            target: FieldTarget::Object { .. } | FieldTarget::Behavior(_),
                            ..
                        }
                    ) && stored
                        && self.facts.declared(read).is_none_or(ValueType::nullable)
                        && state.anything_changed()
                }
            },
            // Why no test clears these: nothing names the element or the awaited value again.
            ExprKind::Index(typeudon_hir::IndexRead { array, .. }) => {
                state.waited
                    || self.unity.kept_elements
                    || self.unity.captured.contains(&read.id)
                    || self.elements_hold_absent(array) && state.elements_written()
            }
            // A getter's answer, which the checker narrows as it does a field.
            ExprKind::Call {
                target: CallTarget::Project { .. },
                ..
            } => {
                (state.waited || self.unity.captured.contains(&read.id))
                    && getter(read).is_none_or(|read| !state.tested_getters.contains(&read))
                    || stored && !self.known_present(state, read)
            }
            // These answer an element the array held.
            ExprKind::Call {
                target: CallTarget::Host(HostCall::ArrayPop | HostCall::ArrayShift),
                ..
            } => state.waited || self.unity.kept_elements,
            ExprKind::Await(_) => state.waited || self.unity.captured.contains(&read.id),
            _ => false,
        }
    }

    /// Notes a walked read: a use, unless what holds it takes it back.
    pub(super) fn read(&mut self, expr: &Expr) {
        if waits(expr) {
            self.unity.awaits += 1;
            if let Some(state) = &mut self.state {
                state.wait();
            }
        }
        if self.unity.relies(expr) && self.may_be_destroyed(expr) {
            self.unity.destroyed.insert(expr.id);
        }
    }

    fn refresh(state: &mut Option<State>, operand: &Expr) {
        let operand = unwrapped(operand);
        if let (Some(state), Some(tested)) = (state.as_mut(), getter(operand)) {
            state.tested_getters.insert(tested);
        }
        let place = match &operand.kind {
            ExprKind::Assign { target, .. } => place_path(target),
            _ => path(operand),
        };
        if let (Some(state), Some(place)) = (state, place) {
            state.unverified.remove(&place);
            state.rechecked.insert(place);
        }
    }

    pub(super) fn truth_test(&mut self, expr: &Expr, truthy: &mut Option<State>) {
        self.unity.tested(expr);
        Self::refresh(truthy, expr);
    }

    pub(super) fn null_test(
        &mut self,
        operator: BinaryOperator,
        left: &Expr,
        right: &Expr,
        unequal: &mut Option<State>,
    ) {
        self.unity.tested(left);
        self.unity.tested(right);
        let operand = match (nullish(left).is_some(), nullish(right).is_some()) {
            (false, true) => left,
            (true, false) => right,
            _ => return,
        };
        // A destroyed object reads as `null`, so `!== undefined` answers nothing about it; the
        // loop of an array callback tests its element that way.
        let strict = matches!(
            operator,
            BinaryOperator::StrictEquality | BinaryOperator::StrictInequality
        );
        let undefined = [left, right]
            .iter()
            .any(|side| matches!(side.kind, ExprKind::Literal(Literal::Undefined)));
        if !(strict && undefined) {
            Self::refresh(unequal, operand);
        }
    }

    /// The effect of storing `value` into `place`: the place is as stale as what it is given.
    /// The store is not a use where nothing else takes the value (`alone`).
    pub(super) fn copied(&mut self, place: Option<Path>, value: &Expr, alone: bool) {
        let mut sources = Vec::new();
        self.kept(value, &mut sources);
        // Why stores only of a read typed without `null`: of another, what reads the copy tests it.
        let stale = sources
            .iter()
            .any(|source| self.gone_since_tested(source, self.unity.relies(source)));
        // Why not take such a read back where the copy outlives this function: a caller keeps
        // its test of what was copied over, and nothing tells it what the copy holds.
        let local =
            matches!(&place, Some(Path { root: Root::Local(_), fields }) if fields.is_empty());
        let waited = self.state.as_ref().is_some_and(|state| state.waited);
        if alone && (local || waited || !stale) {
            self.unity.tested(value);
        } else if let Some(&Path {
            root: Root::Local(binding),
            ref fields,
        }) = place.as_ref()
            && fields.is_empty()
            && self.holds_unity(binding)
        {
            self.unity.holders.insert(binding);
        }
        let absent = place.is_some() && self.may_store_absent(value);
        if let (Some(state), Some(place)) = (&mut self.state, place) {
            if !absent && !stale {
                for nullish in NULLISH {
                    state
                        .present
                        .insert((Present::Path(place.clone()), nullish));
                }
            }
            if stale {
                state.rechecked.remove(&place);
                // Why only here: without a wait, nothing else says the copy needs a test.
                if !state.waited {
                    state.unverified.insert(place);
                }
            } else {
                state.unverified.remove(&place);
                state.rechecked.insert(place);
            }
        }
    }

    /// Whether storing `value` may leave no object where it is stored.
    pub(super) fn may_store_absent(&self, value: &Expr) -> bool {
        !self.present.contains(&value.id)
    }

    fn elements_hold_absent(&self, array: &Expr) -> bool {
        !matches!(
            self.facts.declared(array).and_then(|ty| ty.payload),
            Some(PayloadKind::Array(ArrayElementKind::External(_)))
        )
    }

    pub(super) fn declared_from(&mut self, binding: BindingId, initializer: &Expr) {
        self.copied(Some(local(binding)), initializer, true);
    }

    pub(super) fn returned(&mut self, value: &Expr) {
        if self.unity.returns_nullable {
            self.unity.tested(value);
        }
    }

    /// Walks a call, and keeps as a use each object held while a later operand waits.
    pub(super) fn operands(&mut self, expr: &mut Expr) {
        let before = self.unity.awaits;
        visit_mut::walk_expr(self, expr);
        let (receiver, arguments) = match &expr.kind {
            ExprKind::Call {
                receiver,
                arguments,
                ..
            } => (receiver.as_deref(), arguments),
            ExprKind::New { arguments, .. } => (None, arguments),
            _ => return,
        };
        let callee = match &expr.kind {
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                ..
            }
            | ExprKind::New {
                target: NewTarget::Constructor { function, .. },
                ..
            } => Some(function),
            _ => None,
        };
        if let Some(function) = callee
            && (self.unity.kept_elements || self.state.as_ref().is_some_and(|state| state.waited))
        {
            self.unity.called_late.insert(*function);
        }
        // An argument of a parameter that admits `null` is tested by the callee.
        if let Some(function) = callee
            && let Some(parameters) = self.unity.signatures.get(function)
        {
            for (parameter, argument) in parameters.iter().zip(arguments) {
                if parameter.nullable() {
                    self.unity.tested(argument);
                }
            }
        }
        if before == self.unity.awaits {
            return;
        }
        let operands: Vec<_> = receiver.into_iter().chain(arguments).collect();
        for (index, operand) in operands.iter().enumerate() {
            if operands[index + 1..].iter().any(|later| expr_waits(later)) {
                self.held(operand);
            }
        }
    }

    fn holds_unity(&self, binding: BindingId) -> bool {
        is_unity(self.declared_type(binding))
    }

    pub(super) fn holds_unity_field(&self, field: FieldId) -> bool {
        is_unity(self.facts.fields.get(&field).copied())
    }

    /// Takes `function` as entered after a suspension: each parameter was tested by the caller,
    /// which passed it, and nothing it holds was.
    pub(super) fn entered_late(state: &mut State, function: &Function) {
        state.waited = true;
        state.rechecked.extend(
            function
                .parameters
                .iter()
                .map(|parameter| local(parameter.binding)),
        );
    }

    /// Takes `binding` as a new element of an array walked by `for of`.
    pub(super) fn element_bound(&mut self, binding: BindingId) {
        if self.unity.kept_elements
            && let Some(state) = &mut self.state
        {
            state.forget_tests(binding);
            let place = local(binding);
            state.rechecked.remove(&place);
            state.unverified.insert(place);
        }
    }

    /// The expressions of `answers` that may hand on an object nothing has tested. Why not the
    /// left of `??`, `||` and `&&` that admits `null`: the operator tests it, and a destroyed
    /// object reads as `null`, so it is answered only when that is right. One read without `null`
    /// stays, as it is not certain that the test is made, and so does an `await`, whose value was
    /// looked at before the wait.
    fn kept<'e>(&self, expr: &'e Expr, found: &mut Vec<&'e Expr>) {
        match &expr.kind {
            ExprKind::Logical { left, right, .. } => {
                let mut tested = Vec::new();
                answers(left, &mut tested);
                found.extend(tested.into_iter().filter(|source| {
                    self.unity.relies(source) || matches!(source.kind, ExprKind::Await(_))
                }));
                self.kept(right, found);
            }
            ExprKind::ViewUpcast { value, .. }
            | ExprKind::ViewDowncast { value, .. }
            | ExprKind::Assign { value, .. } => self.kept(value, found),
            ExprKind::Conditional { yes, no, .. } => {
                self.kept(yes, found);
                self.kept(no, found);
            }
            _ => found.push(expr),
        }
    }

    /// Counts as a use each object `operand` may answer, which is kept while something waits.
    fn held(&mut self, operand: &Expr) {
        let mut sources = Vec::new();
        answers(operand, &mut sources);
        for source in sources {
            if self.unity.relies(source) {
                self.unity.destroyed.insert(source.id);
            }
        }
    }

    /// `object.field = await ..` evaluates the object before it waits.
    pub(super) fn held_across(&mut self, target: &Place, value: &Expr) {
        if let Place::Field {
            receiver: Some(receiver),
            ..
        } = target
            && expr_waits(value)
        {
            self.held(receiver);
        }
    }
}

/// The first use in the order the program is written.
pub(super) struct First<'a> {
    pub(super) reads: &'a HashSet<ExprId>,
    pub(super) found: Option<Origin>,
}

impl VisitMut for First<'_> {
    fn expr(&mut self, expr: &mut Expr) {
        if self.found.is_none() && self.reads.contains(&expr.id) {
            self.found = Some(expr.origin);
        }
        visit_mut::walk_expr(self, expr);
    }
}

pub(super) fn refusal(origin: Origin) -> Unsupported {
    Unsupported {
        shapes: Vec::new(),
        reason: "a Unity object is used after an `await`, after a `yield` of a held generator, in a function kept to run later, or after a call or assignment that may have set it to `null`, without testing it again there: it may be gone, and a destroyed object reads as `null`. Test it at that point (`if (x === null) return;` or `x?.member`), or copy it into a `const` before the call and test and use the `const`; read an array element into a `const` first"
            .to_string(),
        ask: None,
        origin,
    }
}
