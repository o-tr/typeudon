//! Relations between two fields of one object that every write of the field keeps: a cursor that
//! never passes the end of its typed-array field, a length that stays within a capacity.
//!
//! ```ts
//! class Reader { position = 0; constructor(private readonly input: Uint8Array) {} }
//! class Buffer { length = 0; constructor(private readonly capacity: number) { this.bytes = new Uint8Array(capacity); } }
//! ```
//!
//! A candidate is `small <= bound` with `small` a mutable number field and `bound` the length of a
//! typed-array field or a number field that only the constructor writes. It is an invariant when
//! the constructor starts the field at or below the least the bound can be, and every other
//! write of the field (`=`, `+=`, `++`, ...), made on `this`, leaves the sum at or below the bound
//! given what the walk knows at that write and the candidates themselves. Each write is checked at
//! the moment it is made, so the relation holds between any two statements and survives every
//! call and loop. The constructor is closed to project code, so no method runs on an object
//! whose fields it has not finished.
//!
//! A bound field that is the length of a typed array made from it (`this.bytes = new
//! Uint8Array(capacity)`) is itself a relation, `capacity <= bytes.length`, which no later write
//! touches, so the two chain: `length <= capacity <= bytes.length`.
use super::*;
use lengths::Reference;
use relations::{Form, Term};
use typeudon_hir::write::{Change, Operand};

type Key = (ShapeId, FieldId);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum Bound {
    Length(FieldId),
    Field(FieldId),
}

/// `small <= bound`, for the fields of the same object.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) struct Invariant {
    pub(super) shape: ShapeId,
    pub(super) small: FieldId,
    pub(super) bound: Bound,
    /// Whether every write of `small` outside the constructor stores nothing above zero or is the
    /// unit advance covered by a store at it into the bound array: every position below it was then
    /// stored at, whatever the array held before. What was stored may be `undefined`.
    pub(super) appended: bool,
}

impl Invariant {
    fn term(&self, bound: Bound) -> Term {
        let of = |field| Reference::Field(Box::new(Reference::This), self.shape, field);
        match bound {
            Bound::Length(field) => Term::Length(of(field)),
            Bound::Field(field) => Term::Value(of(field)),
        }
    }
    /// The array field whose length the invariant keeps the field `small` of `shape` below.
    pub(super) fn cursor_of(&self, shape: ShapeId, small: FieldId) -> Option<FieldId> {
        match self.bound {
            Bound::Length(array) if self.shape == shape && self.small == small => Some(array),
            _ => None,
        }
    }
    /// The cursor field of the array field `array` below which every position was stored at.
    pub(super) fn appended_cursor(&self, shape: ShapeId, array: FieldId) -> Option<FieldId> {
        match self.bound {
            Bound::Length(field) if self.appended && self.shape == shape && field == array => {
                Some(self.small)
            }
            _ => None,
        }
    }
    /// `small - bound`, which the invariant keeps at most zero.
    fn gap(&self) -> Form {
        let small = Term::Value(Reference::Field(
            Box::new(Reference::This),
            self.shape,
            self.small,
        ));
        let mut form = Form::term(small);
        // Two single terms with coefficient one cannot overflow.
        let _ = form.add(&Form::term(self.term(self.bound)), -1);
        form
    }
    /// The relation as `sum(terms) <= bound`, for the walk of a function other than the
    /// constructor of the shape.
    pub(super) fn fact(&self) -> (Form, i64) {
        (self.gap(), 0)
    }
    /// Whether the store of the object field `target` keeps the relation, given the form of the
    /// value it stores and what the walk knows before the store.
    pub(super) fn kept(&self, walk: &Walk<'_>, stored: &Form, state: &State) -> bool {
        if self.appended {
            if stored.terms().is_empty() && stored.addend() <= 0 {
                return true;
            }
            let Bound::Length(array) = self.bound else {
                return false;
            };
            let next = relations::Cursor::Written((self.shape, array), self.small);
            return stored.addend() == 1
                && stored.terms() == [(self.term(Bound::Field(self.small)), 1)]
                && state.relations.cursors().contains(&next);
        }
        let mut gap = stored.clone();
        gap.add(&Form::term(self.term(self.bound)), -1)
            .and_then(|()| walk.upper(&gap, state, relations::DEPTH))
            .is_some_and(|greatest| greatest <= 0)
    }
}

pub(super) struct Entry {
    pub(super) invariant: Invariant,
    /// The stores of the small field outside the constructor.
    stores: Vec<ExprId>,
}

impl Entry {
    /// Whether every store of the last solve kept the relation.
    pub(super) fn holds(&self, analysis: &Analysis) -> bool {
        self.stores
            .iter()
            .all(|store| analysis.invariant_kept(&self.invariant, *store))
    }
}

#[derive(Default)]
struct Inventory {
    /// Every store of an object field: the store, and whether it is in the constructor of the
    /// shape and made on `this`.
    stores: HashMap<Key, Vec<(ExprId, bool, bool)>>,
    initials: HashMap<Key, Vec<ExprId>>,
    /// The values a constructor stores, by field.
    constructed: HashMap<Key, Vec<Expr>>,
    /// The shapes whose constructor runs project code or that a literal builds.
    open: HashSet<ShapeId>,
    /// The locals some assignment or update writes.
    assigned: HashSet<BindingId>,
    /// The assignments of a literal at or below zero to an object field.
    resets: HashSet<ExprId>,
    /// Candidate pairs only. Every advance has to prove the store reached it.
    indexed: HashSet<(Key, FieldId)>,
}

struct Scan<'a> {
    inventory: &'a mut Inventory,
    /// The shape whose constructor is being scanned.
    constructing: Option<ShapeId>,
    /// Whether the code is a function body, whose `this` is the object; a module or static
    /// initializer has none.
    in_function: bool,
}
impl Visit for Scan<'_> {
    fn expr(&mut self, expr: &Expr) {
        match expr.written_place() {
            Some(Place::Local(id)) => {
                self.inventory.assigned.insert(*id);
            }
            Some(Place::Index { array, index }) => {
                if let Some(pair) = indexed_fields(array, index) {
                    self.inventory.indexed.insert(pair);
                }
            }
            Some(Place::Field { .. } | Place::Module(_)) | None => {}
        }
        match &expr.kind {
            ExprKind::Assign {
                target:
                    Place::Field {
                        target: FieldTarget::Object { shape, field },
                        receiver,
                    },
                operator,
                value,
            } => {
                let on_this = self.in_function
                    && receiver
                        .as_deref()
                        .is_none_or(|receiver| matches!(receiver.kind, ExprKind::This));
                let in_constructor = self.constructing == Some(*shape);
                if *operator == AssignmentOperator::Assign
                    && matches!(&value.kind,
                        ExprKind::Literal(Literal::Number(n)) if *n <= 0.0)
                {
                    self.inventory.resets.insert(expr.id);
                }
                self.inventory
                    .stores
                    .entry((*shape, *field))
                    .or_default()
                    .push((expr.id, in_constructor, on_this));
                if in_constructor && *operator == AssignmentOperator::Assign && on_this {
                    self.inventory
                        .constructed
                        .entry((*shape, *field))
                        .or_default()
                        .push((**value).clone());
                }
            }
            ExprKind::Update {
                target:
                    Place::Field {
                        target: FieldTarget::Object { shape, field },
                        receiver,
                    },
                ..
            } => {
                let on_this = self.in_function
                    && receiver
                        .as_deref()
                        .is_none_or(|receiver| matches!(receiver.kind, ExprKind::This));
                self.inventory
                    .stores
                    .entry((*shape, *field))
                    .or_default()
                    .push((expr.id, self.constructing == Some(*shape), on_this));
            }
            ExprKind::Record { shape, .. } => {
                self.inventory.open.insert(*shape);
            }
            ExprKind::Call {
                target: CallTarget::Project { .. },
                ..
            }
            | ExprKind::New {
                target: NewTarget::Constructor { .. } | NewTarget::Ready(_),
                ..
            } => {
                if let Some(shape) = self.constructing {
                    self.inventory.open.insert(shape);
                }
            }
            _ => {}
        }
        visit::walk_expr(self, expr);
    }
}

pub(super) fn indexed_fields(array: &Expr, index: &Expr) -> Option<(Key, FieldId)> {
    let Reference::Field(root, shape, field) = Reference::array(array)? else {
        return None;
    };
    let Reference::Field(owner, other, cursor) = Reference::array(index)? else {
        return None;
    };
    (shape == other && *root == Reference::This && root == owner)
        .then_some(((shape, field), cursor))
}

/// The relations between the fields of one object that the stores may keep.
pub(super) fn candidates(
    program: &Program,
    first: &Analysis,
    carriers: &super::Carriers<'_>,
    mutable: &HashSet<Key>,
    readonly: &HashMap<Key, Range>,
) -> Vec<Entry> {
    let fixed = &carriers.write_effects;
    let unshrunk = carriers.unshrunk.as_ref();
    let mut inventory = Inventory::default();
    let mut constructors = HashMap::<ShapeId, usize>::default();
    for function in program.functions.values() {
        let constructing = (function.kind == CallableKind::Constructor)
            .then_some(function.object_shape)
            .flatten();
        if let Some(shape) = constructing {
            *constructors.entry(shape).or_default() += 1;
            for field in function.object_fields.iter().flatten() {
                if let Some(value) = &field.initializer {
                    inventory
                        .initials
                        .entry((shape, field.identity))
                        .or_default()
                        .push(value.id);
                }
            }
        }
        let mut scan = Scan {
            inventory: &mut inventory,
            constructing,
            in_function: true,
        };
        // An initializer runs before the body, so its stores are the constructor's.
        for field in function.object_fields.iter().flatten() {
            if let Some(value) = &field.initializer {
                scan.expr(value);
            }
        }
        for parameter in &function.parameters {
            if let ParameterInit::Default(value) = &parameter.initialization {
                scan.expr(value);
            }
        }
        for statement in &function.body.statements {
            scan.stmt(statement);
        }
    }
    let mut outside = Scan {
        inventory: &mut inventory,
        constructing: None,
        in_function: false,
    };
    for declaration in &program.modules {
        outside.expr(&declaration.initializer);
    }
    for field in &program.fields {
        if let FieldInitializer::Runtime(value) = &field.initializer {
            outside.expr(value);
        }
    }
    for field in &program.objects.persistent {
        if let Some(value) = &field.initializer {
            outside.expr(value);
        }
    }
    let appends = &carriers.appends;
    let mut found = Vec::new();
    for (shape, fields) in &program.objects.shapes {
        if constructors.get(shape) != Some(&1) || inventory.open.contains(shape) {
            continue;
        }
        let arrays: Vec<FieldId> = fields
            .iter()
            .filter_map(|field| {
                let (identity, ty) = match field {
                    ReadyField::Scalar(field) => (field.identity, field.ty),
                    ReadyField::ConstructedValue { identity, ty, .. } => (*identity, *ty),
                    _ => return None,
                };
                let stores = inventory.stores.get(&(*shape, identity));
                let typed = fixed.fixed_field(*shape, identity)
                    && stores.is_some_and(|stores| stores.len() == 1 && stores[0].1 && stores[0].2);
                // Why a growable array needs no store at all: its length never falls where the
                // program has nothing that shrinks an array, so a cursor at or below it stays
                // so (`appends` covers the store that moves it), and a field written only by
                // its initializer or the constructor starts as one array for every object.
                let growable = unshrunk.is_none_or(|fields| fields.contains(&(*shape, identity)))
                    && matches!(ty.payload, Some(PayloadKind::Array(_)))
                    && stores.is_none_or(|stores| {
                        stores
                            .iter()
                            .all(|(_, in_constructor, on_this)| *in_constructor && *on_this)
                    });
                (typed || growable).then_some(identity)
            })
            .collect();
        if arrays.is_empty() {
            continue;
        }
        let writes_outside = |field: FieldId| {
            inventory
                .stores
                .get(&(*shape, field))
                .into_iter()
                .flatten()
                .any(|(_, in_constructor, _)| !in_constructor)
        };
        // The least the bound field can be, and the greatest the constructor starts the small
        // field at, both from the ranges of the first solve.
        let starts = |field: FieldId| -> Option<i64> {
            let mut top = i64::MIN;
            let key = (*shape, field);
            let initial = inventory.initials.get(&key).into_iter().flatten();
            let stored = inventory
                .stores
                .get(&key)
                .into_iter()
                .flatten()
                .filter(|(_, in_constructor, _)| *in_constructor)
                .map(|(id, ..)| id);
            let mut any = false;
            for range in initial
                .map(|id| first.raw(*id))
                .chain(stored.map(|id| first.stored(*id)))
            {
                let range = range.filter(|range| range.kind == IntegerKind::Number)?;
                top = top.max(range.max);
                any = true;
            }
            any.then_some(top)
        };
        // `capacity <= bytes.length` where the constructor makes `bytes` from `capacity`.
        for array in &arrays {
            let Some(made) = inventory.constructed.get(&(*shape, *array)) else {
                continue;
            };
            let [made] = made.as_slice() else { continue };
            let ExprKind::New {
                target: NewTarget::TypedArray(_),
                arguments,
            } = &made.kind
            else {
                continue;
            };
            let [length] = arguments.as_slice() else {
                continue;
            };
            for (key, _) in readonly.iter().filter(|((s, _), _)| s == shape) {
                let alias =
                    inventory
                        .constructed
                        .get(key)
                        .and_then(|values| match values.as_slice() {
                            [value] => Some(value),
                            _ => None,
                        });
                // Why a local no write touches: the value stored in the field and the length
                // of the array must be the same number, which a reassignment between the two
                // stores would break.
                let same = |a: &Expr, b: &Expr| {
                    matches!((&a.kind, &b.kind),
                            (ExprKind::Local(x), ExprKind::Local(y))
                                if x == y && !inventory.assigned.contains(x))
                };
                if !writes_outside(key.1)
                    && alias.is_some_and(|value| same(value, length))
                    && first.get(length.id).is_some()
                {
                    found.push(Entry {
                        invariant: Invariant {
                            shape: *shape,
                            small: key.1,
                            bound: Bound::Length(*array),
                            appended: false,
                        },
                        stores: Vec::new(),
                    });
                }
            }
        }
        for small in mutable.iter().filter(|(s, _)| s == shape).map(|(_, f)| *f) {
            let stores: Vec<_> = inventory
                .stores
                .get(&(*shape, small))
                .into_iter()
                .flatten()
                .filter(|(_, in_constructor, _)| !in_constructor)
                .collect();
            if stores.is_empty() || stores.iter().any(|(_, _, on_this)| !on_this) {
                continue;
            }
            let ids: Vec<ExprId> = stores.iter().map(|(id, ..)| *id).collect();
            let start = starts(small);
            for array in &arrays {
                if start.is_some_and(|top| top <= 0) {
                    let invariant = Invariant {
                        shape: *shape,
                        small,
                        bound: Bound::Length(*array),
                        appended: ids.iter().all(|id| {
                            appends.get(id) == Some(&(*shape, *array))
                                || inventory.resets.contains(id)
                        }),
                    };
                    // Keep the length candidate independently: an advance inside the
                    // allocation may preserve length without having written anything.
                    if !invariant.appended
                        && !fixed.fixed_field(*shape, *array)
                        && inventory.indexed.contains(&((*shape, *array), small))
                    {
                        found.push(Entry {
                            invariant: Invariant {
                                appended: true,
                                ..invariant
                            },
                            stores: ids.clone(),
                        });
                    }
                    found.push(Entry {
                        invariant,
                        stores: ids.clone(),
                    });
                }
            }
            for (key, range) in readonly
                .iter()
                .filter(|((s, f), _)| s == shape && *f != small && !writes_outside(*f))
            {
                if start.is_some_and(|top| top <= range.min) {
                    found.push(Entry {
                        invariant: Invariant {
                            shape: *shape,
                            small,
                            bound: Bound::Field(key.1),
                            appended: false,
                        },
                        stores: ids.clone(),
                    });
                }
            }
        }
    }
    found
}

impl Walk<'_> {
    /// Records, for each assumed invariant of the field a store writes, whether the stored value
    /// keeps it. `stored` is the form of the value the field holds after the store.
    pub(super) fn record_invariants(
        &mut self,
        store: ExprId,
        field: (ShapeId, FieldId),
        stored: Option<Form>,
        state: &State,
    ) {
        if !state.live {
            return;
        }
        for invariant in self.observed.relations(field.0) {
            if (invariant.shape, invariant.small) != field {
                continue;
            }
            let appended = matches!(invariant.bound, Bound::Length(array)
                if self.carriers.appends.get(&store) == Some(&(invariant.shape, array)));
            let kept = appended
                || stored
                    .as_ref()
                    .is_some_and(|stored| invariant.kept(self, stored, state));
            self.analysis
                .invariants
                .record((*invariant, store), kept.then_some(0));
        }
    }
    /// The value an assignment or update of the object field stores, as a form of the field before.
    pub(super) fn stored_form(&self, expr: &Expr, field: &Reference) -> Option<Form> {
        let old = Form::term(Term::Value(field.clone()));
        let mut kind = None;
        let sum = |sign: i64, amount: Form| {
            let mut form = old.clone();
            form.add(&amount, sign)?;
            Some(form)
        };
        let write = expr.write()?;
        let signed = match write.change {
            Change::Combine(BinaryOperator::Addition, operand) => Some((1, operand)),
            Change::Combine(BinaryOperator::Subtraction, operand) => Some((-1, operand)),
            _ => None,
        };
        match signed {
            Some((sign, Operand::One)) => sum(sign, Form::default().with_constant(1)),
            Some((sign, Operand::Value(value))) => sum(sign, self.linear(value, &mut kind, false)?),
            None => self.linear(write.stored?, &mut kind, true),
        }
    }
}

impl Walk<'_> {
    pub(super) fn record_field_relations(
        &mut self,
        expr: &Expr,
        target: &Place,
        field: (ShapeId, FieldId),
        rewritten: bool,
        state: &State,
    ) {
        if self.observed.relations(field.0).next().is_none() {
            return;
        }
        let Place::Field { target, receiver } = target else {
            return;
        };
        // A write whose right side rewrites the field has no form in terms of what it holds now.
        let stored = field_values::key(*target, receiver.as_deref())
            .filter(|_| !rewritten)
            .and_then(|reference| self.stored_form(expr, &reference));
        self.record_invariants(expr.id, field, stored, state);
    }
}

/// The object fields whose arrays no part of the program shortens, in a program that shortens
/// some array. Why the reads decide: the origins of every array a read of the field can give are
/// allocation sites, and `array_mutation` says whether any of them is ever shrunk.
pub(super) fn unshrunk_fields(
    program: &Program,
    mutation: &crate::array_mutation::Analysis,
) -> HashSet<Key> {
    struct Reads<'a> {
        mutation: &'a crate::array_mutation::Analysis,
        stable: HashMap<Key, bool>,
    }
    impl Visit for Reads<'_> {
        fn expr(&mut self, expr: &Expr) {
            if let ExprKind::Get {
                target: FieldTarget::Object { shape, field },
                ..
            } = &expr.kind
            {
                let stable = self.stable.entry((*shape, *field)).or_insert(true);
                *stable &= self.mutation.stable_expr(expr.id);
            }
            visit::walk_expr(self, expr);
        }
    }
    let mut reads = Reads {
        mutation,
        stable: HashMap::default(),
    };
    visit::program(&mut reads, program);
    reads
        .stable
        .into_iter()
        .filter_map(|(key, stable)| stable.then_some(key))
        .collect()
}

/// The post-increments of a field that index a store into an array field of the same object, by
/// the increment and with the shape and array field. Such a store leaves the array at least as
/// long as the cursor became, so it keeps `cursor <= array.length` where the plain increment
/// cannot show it: the index is read before the store makes room. The stored value must not
/// throw or run code, since it is evaluated after the cursor moved.
pub(super) fn appends(
    program: &Program,
    fixed: &write_effects::Analysis,
) -> HashMap<ExprId, (ShapeId, FieldId)> {
    found_appends(program, &|shape, field| fixed.fixed_field(shape, field))
        .into_iter()
        .map(|(index, array, _)| (index, array))
        .collect()
}

/// The fields that some post-increment store into a growable array field of the same object
/// counts (`appends`), which a loop must keep in the object for the relation to see the count.
pub fn append_cursors(program: &Program) -> HashSet<(ShapeId, FieldId)> {
    // This query reads only the fixed array fields, not any local value domain.
    let fixed = crate::effects::fixed_length_bindings(program, None);
    found_appends(program, &|shape, field| fixed.is_fixed_field(shape, field))
        .into_iter()
        .map(|(_, (shape, _), cursor)| (shape, cursor))
        .collect()
}

fn found_appends(
    program: &Program,
    fixed_field: &dyn Fn(ShapeId, FieldId) -> bool,
) -> Vec<(ExprId, (ShapeId, FieldId), FieldId)> {
    fn on_this(receiver: Option<&Expr>) -> bool {
        receiver.is_none_or(|receiver| matches!(receiver.kind, ExprKind::This))
    }
    fn plain(expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Local(_) | ExprKind::Literal(Literal::Number(_) | Literal::Int32(_)) => true,
            ExprKind::Binary {
                operator:
                    BinaryOperator::Addition
                    | BinaryOperator::Subtraction
                    | BinaryOperator::Multiplication
                    | BinaryOperator::BitwiseAnd
                    | BinaryOperator::BitwiseOR
                    | BinaryOperator::BitwiseXor
                    | BinaryOperator::ShiftLeft
                    | BinaryOperator::ShiftRight
                    | BinaryOperator::ShiftRightZeroFill,
                left,
                right,
            } => plain(left) && plain(right),
            _ => false,
        }
    }
    struct Found<'a>(
        Vec<(ExprId, (ShapeId, FieldId), FieldId)>,
        &'a dyn Fn(ShapeId, FieldId) -> bool,
    );
    impl Visit for Found<'_> {
        fn expr(&mut self, expr: &Expr) {
            if let ExprKind::Assign {
                operator: AssignmentOperator::Assign,
                target: Place::Index { array, index },
                value,
            } = &expr.kind
                && let ExprKind::Get {
                    target: FieldTarget::Object { shape, field },
                    receiver,
                } = &array.kind
                && on_this(receiver.as_deref())
                // Why not a typed array: a store past its end is dropped, so it makes no room.
                && !(self.1)(*shape, *field)
                && let ExprKind::Update {
                    operator: UpdateOperator::Increment,
                    target:
                        Place::Field {
                            target:
                                FieldTarget::Object {
                                    shape: cursor_shape,
                                    field: cursor_field,
                                },
                            receiver: cursor_receiver,
                        },
                    prefix: false,
                } = &index.kind
                && shape == cursor_shape
                && on_this(cursor_receiver.as_deref())
                && plain(value)
            {
                self.0.push((index.id, (*shape, *field), *cursor_field));
            }
            visit::walk_expr(self, expr);
        }
    }
    let mut found = Found(Vec::new(), fixed_field);
    visit::program(&mut found, program);
    found.0
}

/// The field of the receiver that a function returns on every path, so a call is a read of it.
pub(super) fn returned_fields(program: &Program) -> HashMap<FunctionId, (ShapeId, FieldId)> {
    #[derive(Default)]
    struct Returns {
        found: Option<(ShapeId, FieldId)>,
        valid: bool,
    }
    impl Visit for Returns {
        fn stmt(&mut self, stmt: &Stmt) {
            if let StmtKind::Return(value) = &stmt.kind {
                let read = value.as_ref().and_then(|value| match &value.kind {
                    ExprKind::Get {
                        target: FieldTarget::Object { shape, field },
                        receiver,
                    } if receiver
                        .as_deref()
                        .is_none_or(|receiver| matches!(receiver.kind, ExprKind::This)) =>
                    {
                        Some((*shape, *field))
                    }
                    _ => None,
                });
                match (read, self.found) {
                    (Some(read), None) => self.found = Some(read),
                    (Some(read), Some(found)) if read == found => {}
                    _ => self.valid = false,
                }
            }
            visit::walk_stmt(self, stmt);
        }
    }
    program
        .functions
        .iter()
        .filter(|(_, function)| !function.is_async && function.kind == CallableKind::ObjectMethod)
        .filter_map(|(id, function)| {
            let mut returns = Returns {
                valid: true,
                ..Returns::default()
            };
            for statement in &function.body.statements {
                returns.stmt(statement);
            }
            // A body that can end without a return gives `undefined`; only a last statement that
            // returns rules that out without a flow analysis.
            let ends = matches!(
                function.body.statements.last().map(|stmt| &stmt.kind),
                Some(StmtKind::Return(Some(_)))
            );
            (returns.valid && ends).then_some((*id, returns.found?))
        })
        .collect()
}
