//! Where the value of an expression comes from: [`origin`] followed back through the bindings
//! that hand it on and the arrays it is an element of, every write included.

use super::held::writes;
use super::{ObjectUse, Origin, Sink, Written, answered_operands, object_use, origin};
use crate::check::shared_writes::flow::library::Method;
use crate::check::{Checker, HashMap, HashSet, Kind, Node, P};
use crate::wrappers;
use tsrs_ast::{NodeFlags, Symbol};

/// A place a value comes from that the walk does not go behind.
#[derive(Clone, Copy)]
pub enum Source {
    /// What a parameter holds: what its callers, its default and its writes give it.
    Parameter(P<Node>),
    /// What the property of this declaration holds.
    Member(P<Node>),
    /// What a call or `new` gives.
    Made(P<Node>),
    /// A variable on the way, with [`Within`], that something assigns after it is declared.
    Reassigned,
}

/// What the walk does with an element it reads.
#[derive(Clone, Copy)]
pub enum ElementReads {
    /// It does not go behind one.
    Refused,
    /// It follows the array that the element is read from.
    Followed,
    /// It follows them until they are elements of this array.
    Of(Within),
}

/// An array whose own elements are a source the walk stops at.
#[derive(Clone, Copy)]
pub struct Within {
    /// A binding that keeps its value.
    pub(in crate::check) array: P<Symbol>,
    /// Where that binding lives. Why every variable followed must be declared in it: one that
    /// outlives it can hold an element of the array of an earlier call or iteration.
    pub(in crate::check) scope: P<Node>,
}

enum Task {
    /// The sources of this value, or with `true` of the elements of this array.
    Read(P<Node>, bool),
    Finish(P<Node>, bool),
}

#[derive(Clone, Default)]
pub struct Sources {
    /// What each declaration holds after it is declared.
    writes: HashMap<P<Node>, Vec<Written>>,
    /// The variables initialized with an array literal whose elements nothing replaces.
    arrays: HashSet<P<Node>>,
    array_lengths: Vec<P<Node>>,
}

impl Sources {
    /// `array_lengths` are the declarations of the library's array `length`; `nodes` those of
    /// the whole program.
    pub fn new(checker: &mut Checker, nodes: &[P<Node>], array_lengths: &[P<Node>]) -> Self {
        let mut stored: HashMap<P<Node>, Vec<Written>> = HashMap::default();
        for (symbol, written) in writes(checker, nodes) {
            if let Some(declaration) = symbol.value_declaration() {
                stored.entry(declaration).or_default().extend(written);
            }
        }
        let mut sources = Self {
            writes: stored,
            arrays: HashSet::default(),
            array_lengths: array_lengths.to_vec(),
        };
        sources.arrays = sources.unchanged_arrays(checker, nodes);
        sources
    }

    /// What is stored in `declaration` after it is declared.
    pub(in crate::check) fn writes(&self, declaration: P<Node>) -> &[Written] {
        self.writes.get(&declaration).map_or(&[], Vec::as_slice)
    }

    /// Gives `visit` every source of the value of `expression`, or with `elements` of the
    /// elements of the array it is, and whether the walk reached it through a later write or
    /// `after_write` says the caller already did. An element read is followed only where
    /// `element_reads`. `None` where a source is not spelled, or `visit` says so.
    ///
    /// The initializers are walked first and the writes after them. An initializer must have a
    /// source independent of itself; a write may close a cycle through an initialized name. Each
    /// binding schedules its writes once, and no result counts before every pending one
    /// succeeds.
    pub fn of(
        &self,
        checker: &mut Checker,
        expression: P<Node>,
        elements: bool,
        element_reads: ElementReads,
        after_write: bool,
        mut visit: impl FnMut(&mut Checker, Source, bool) -> Option<()>,
    ) -> Option<()> {
        let within = match element_reads {
            ElementReads::Of(within) => Some(within),
            ElementReads::Refused | ElementReads::Followed => None,
        };
        let mut stack = vec![Task::Read(expression, elements)];
        let mut writes = Vec::new();
        let mut active = HashSet::default();
        let mut done = HashSet::default();
        let mut after_write = after_write;
        while let Some(task) = stack.pop().or_else(|| {
            after_write = true;
            writes.pop()
        }) {
            let (value, elements) = match task {
                Task::Read(node, elements) => (node, elements),
                Task::Finish(node, elements) => {
                    active.remove(&(node, elements));
                    done.insert((node, elements));
                    continue;
                }
            };
            // Why: an element is a primitive too, and `a && b` answers a falsy `a`, which
            // [`origin`] leaves out.
            if within.is_some()
                && value.kind() == Kind::BinaryExpression
                && answered_operands(value).is_none()
            {
                return None;
            }
            match origin(value) {
                Origin::Wraps(inner) => stack.push(Task::Read(inner, elements)),
                Origin::Either(one, other) => {
                    stack.push(Task::Read(one, elements));
                    stack.push(Task::Read(other, elements));
                }
                Origin::Stored => {
                    stack.push(Task::Read(value.as_binary_expression().right(), elements))
                }
                Origin::Literal if elements && value.kind() == Kind::ArrayLiteralExpression => {
                    // Consumers also ask about the literal itself, not only its binding.
                    let use_site = wrappers::outer(value, wrappers::TYPED);
                    if !use_site.parent().is_some_and(|owner| {
                        self.arrays.contains(&owner) && owner.initializer() == Some(use_site)
                    }) && !self.reads_elements(checker, use_site)
                    {
                        return None;
                    }
                    let items = value.as_array_literal_expression().elements().nodes();
                    if items.is_empty() {
                        return None;
                    }
                    stack.extend(items.iter().map(|item| Task::Read(*item, false)));
                }
                Origin::Held if value.kind() == Kind::Identifier => {
                    let symbol = super::held::named(checker, value)?;
                    if elements && within.is_some_and(|within| within.array == symbol) {
                        continue;
                    }
                    let declaration = symbol.value_declaration()?;
                    if declaration.kind() == Kind::Parameter && !elements {
                        visit(checker, Source::Parameter(declaration), after_write)?;
                        continue;
                    }
                    if declaration.kind() != Kind::VariableDeclaration
                        || within.is_some_and(|within| !lives_in(declaration, within.scope))
                    {
                        return None;
                    }
                    if done.contains(&(declaration, elements)) {
                        continue;
                    }
                    if !active.insert((declaration, elements))
                        || elements && !self.arrays.contains(&declaration)
                    {
                        return None;
                    }
                    stack.push(Task::Finish(declaration, elements));
                    if let Some(initializer) = declaration.initializer() {
                        stack.push(Task::Read(initializer, elements));
                    } else {
                        let statement = declaration
                            .parent()?
                            .parent()
                            .filter(|node| node.kind() == Kind::ForOfStatement)?;
                        stack.push(Task::Read(
                            statement.as_for_in_or_of_statement().expression(),
                            true,
                        ));
                    }
                    if within.is_some() && !self.writes(declaration).is_empty() {
                        visit(checker, Source::Reassigned, after_write)?;
                    }
                    for written in self.writes(declaration) {
                        let Written::Value(written) = *written else {
                            return None;
                        };
                        writes.push(Task::Read(written, elements));
                    }
                }
                Origin::Held if !elements && value.kind() == Kind::PropertyAccessExpression => {
                    let declaration =
                        super::super::called_body::local_value_symbol(checker, value)?
                            .value_declaration()?;
                    visit(checker, Source::Member(declaration), after_write)?;
                }
                Origin::Held
                    if !elements
                        && !matches!(element_reads, ElementReads::Refused)
                        && value.kind() == Kind::ElementAccessExpression =>
                {
                    stack.push(Task::Read(
                        value.as_element_access_expression().expression(),
                        true,
                    ));
                }
                Origin::Held if within.is_some() && value.kind() == Kind::CallExpression => {
                    let (receiver, method) = array_call(checker, value)?;
                    let own = if elements {
                        method.answers_own_elements()
                    } else {
                        method.answers_an_element()
                    };
                    if !own {
                        return None;
                    }
                    stack.push(Task::Read(receiver, true));
                }
                Origin::Held
                    if !elements
                        && matches!(value.kind(), Kind::CallExpression | Kind::NewExpression) =>
                {
                    visit(checker, Source::Made(value), after_write)?;
                }
                Origin::Held | Origin::Literal | Origin::Each | Origin::Primitive => return None,
            }
        }
        Some(())
    }

    /// Whether the use `use_site` of an array only reads it.
    pub(in crate::check) fn reads_elements(
        &self,
        checker: &mut Checker,
        use_site: P<Node>,
    ) -> bool {
        match object_use(use_site) {
            ObjectUse::Reads(access) if access.kind() == Kind::ElementAccessExpression => true,
            ObjectUse::Reads(access) => super::super::called_body::declared_symbol(checker, access)
                .is_some_and(|symbol| {
                    !symbol.declarations().is_empty()
                        && symbol
                            .declarations()
                            .iter()
                            .all(|node| self.array_lengths.contains(node))
                }),
            ObjectUse::Kept(Sink::Iterated(_)) => true,
            _ => false,
        }
    }

    /// A constant binding alone does not protect an array: element writes, escapes and method
    /// calls can all replace values. Every use but a read rejects it, a reassignment of a
    /// mutable binding included.
    fn unchanged_arrays(&self, checker: &mut Checker, nodes: &[P<Node>]) -> HashSet<P<Node>> {
        let mut arrays: HashSet<_> = nodes
            .iter()
            .copied()
            .filter(|node| {
                node.kind() == Kind::VariableDeclaration
                    && node.initializer().is_some_and(|value| {
                        wrappers::skip_outer_expressions(value, wrappers::TYPED).kind()
                            == Kind::ArrayLiteralExpression
                    })
            })
            .collect();
        if arrays.is_empty() {
            return arrays;
        }
        for node in nodes {
            if node.kind() != Kind::Identifier {
                continue;
            }
            let Some(declaration) = super::held::named(checker, *node)
                .and_then(|symbol| symbol.value_declaration())
                .filter(|declaration| arrays.contains(declaration))
            else {
                continue;
            };
            if declaration.name() != Some(*node) && !self.reads_elements(checker, *node) {
                arrays.remove(&declaration);
            }
        }
        arrays
    }
}

/// The receiver and the method of a call of an array's method.
fn array_call(checker: &mut Checker, call: P<Node>) -> Option<(P<Node>, Method)> {
    let callee = call
        .expression()
        .filter(|callee| callee.kind() == Kind::PropertyAccessExpression)?;
    let access = callee.as_property_access_expression();
    let receiver = access.expression();
    let held = checker.get_type_at_location(receiver);
    if !checker.is_array_type(held) {
        return None;
    }
    Some((receiver, Method::of(access.name().text())?))
}

/// Whether the variable `declaration` is one of `scope`'s own and ends with its block.
fn lives_in(declaration: P<Node>, scope: P<Node>) -> bool {
    declaration
        .parent()
        .is_some_and(|list| list.flags().intersects(NodeFlags::Let | NodeFlags::Const))
        && std::iter::successors(declaration.parent(), |node| node.parent())
            .any(|node| node == scope)
}
