//! The iterators that a class written after the check holds (`tsnormalize/held_iterators.rs`).
//!
//! `const it = g(); it.next();` keeps the activation of `g` in an object. The checker registers the
//! type of `it` as a view whose one member is `next`, and the result of `next()` as the union of
//! the yielded and the finished result; the pass that writes the class adds it as an
//! implementation of the view.
//!
//! Why the variable is given a type of its own: the default library types what a finished iterator
//! answers as what the generator returns, `any` where the author wrote `Generator<T>`, and `any`
//! has no representation. An iterator answers `undefined` once it has answered what the generator
//! returns, so the variable is read as an iterator that returns one of the two, and every type that
//! follows from it (the result of `next()`, its `value`, a variable that keeps either) is the
//! checker's own.
use super::*;
use crate::files::GlobalPosition as _;
use crate::held_body;
use crate::wrappers;

/// The standard iterator result protocol's discriminant field.
pub const RESULT_DONE: &str = "done";

/// What the class of the iterators of one type needs: the view of the iterators and what its
/// `next` answers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Iterator {
    /// The start of the name of the generator.
    pub generator: InstancePosition,
    pub view: crate::hir::ViewId,
    pub next: crate::hir::ViewMemberId,
    /// The type of the parameter of `next`, where the program gives it a value.
    pub sent: Option<ValueType>,
    /// `return` and `throw`, where the program calls them on an iterator of the type.
    pub close: Option<crate::hir::ViewMemberId>,
    pub throw: Option<crate::hir::ViewMemberId>,
    /// The union of the two results.
    pub result: crate::hir::ViewId,
    pub yielded: ShapeId,
    pub finished: ShapeId,
    /// The type of the `value` of a finished result: what the generator returns, or `undefined`.
    pub returned: ValueType,
    /// The type of the `value` of a yielded result, and its field.
    pub value: ValueType,
    pub value_field: crate::hir::FieldId,
    /// The discriminant field of each result arm.
    pub yielded_done: crate::hir::FieldId,
    pub finished_done: crate::hir::FieldId,
}

/// A generator whose iterators the class can hold, with the declarations of the variables.
pub struct Planned {
    generator: P<Node>,
    /// With the call that gives each an iterator, and how each resumes it.
    holders: Vec<(P<Node>, P<Node>, held_generators::Held)>,
    /// The loops over a call and the `yield*` of one that hold an iterator, with the call.
    consumers: Vec<(P<Node>, P<Node>)>,
    /// What the loops over the iterators iterate.
    loops: Vec<P<Node>>,
    /// Whether closing an iterator of the generator where it is suspended runs a `finally`.
    unwinds: bool,
    /// Those of `loops` that may be left before the iterator is done, by their end. An abrupt exit
    /// closes the iterator, which a later `next()` of the variable shows.
    left: HashSet<u32>,
    /// The variables that a `yield` of the generator starts and that a call may give a value.
    received: Vec<P<Node>>,
    /// Whether the body uses the value of a `yield`.
    reads: bool,
    /// What `next(value)` gives a body that uses none of it.
    unread: Vec<P<Node>>,
}

/// The held generators of the source that the class can express, by a checker of the whole source.
/// Adds to `looped` the names of the variables that stand for a loop over their call, and to
/// `methods` the calls of generator methods.
pub(super) fn plan(
    checker: &mut Checker,
    program: &tsrs_compiler::Program,
    file: P<Node>,
    source: &str,
    looped: &mut HashSet<InstancePosition>,
    methods: &mut HashMap<InstanceSpan, InstancePosition>,
) -> anyhow::Result<Vec<Planned>> {
    let mut nodes = Vec::new();
    collect_nodes(file, &mut nodes);
    if !nodes
        .iter()
        .any(|node| held_generators::is_generator(*node))
    {
        return Ok(Vec::new());
    }
    let bodies = held_body::generators(source);
    let loops = held_body::loops(source);
    let unwinds = unwinding_regions(&nodes);
    let inputs = held_generators::Inputs {
        unwinds: &unwinds,
        source,
        bodies: &bodies,
        loops: &loops,
    };
    let mut found = held_generators::holders(checker, program, &nodes, Some(inputs));
    if let Some(name) = &found.overridden {
        typeudon_hir::bail_unsupported!(
            "`{name}()` may run another class's generator method `{name}` here, which is known only at run time: name the class (`Class.{name}()`) or give the methods different names"
        );
    }
    let pairs = found.pairs.iter().flat_map(|pair| [pair.name, pair.read]);
    looped.extend(pairs.filter_map(|name| offset_of(name, source).map(InstancePosition::authored)));
    methods.extend(found.method_calls.iter().filter_map(|(call, generator)| {
        let span = InstanceSpan::authored(offset_of(*call, source)?, call.global_end()?);
        let name = offset_of(generator.name()?, source)?;
        Some((span, InstancePosition::authored(name)))
    }));
    if bodies.is_empty() {
        return Ok(Vec::new());
    }
    // A function declaration can be assigned to where a comment silences the check, and an overload
    // types the call by other parameters than those of the body.
    let assigned = types::assigned_symbols(checker, &nodes);
    let mut planned: Vec<(Planned, held_generators::Held)> = Vec::new();
    let mut plan_of = |generator: P<Node>| -> usize {
        let known = planned
            .iter()
            .position(|(one, _)| one.generator == generator);
        known.unwrap_or_else(|| {
            let one = Planned {
                generator,
                holders: Vec::new(),
                consumers: Vec::new(),
                loops: Vec::new(),
                received: Vec::new(),
                unwinds: false,
                left: HashSet::default(),
                reads: reads_received(generator),
                unread: Vec::new(),
            };
            planned.push((one, held_generators::Held::default()));
            planned.len() - 1
        })
    };
    let variables = std::mem::take(&mut found.variables);
    let variables: Vec<_> = variables
        .into_iter()
        .map(|((generator, call), holder, held)| (plan_of(generator), holder, call, held))
        .collect();
    let consumers = found.consumers.iter();
    let consumers: Vec<_> = consumers
        .map(|consumer| {
            (
                plan_of(consumer.generator),
                consumer.statement,
                consumer.call,
            )
        })
        .collect();
    for (at, holder, call, held) in variables {
        planned[at].1.add(&held);
        planned[at].0.holders.push((holder, call, held));
    }
    for (at, statement, call) in consumers {
        planned[at].0.consumers.push((statement, call));
    }
    // A loop over a variable inside a generator closes that iterator when the generator is closed
    // at a `yield` in it, so the generator consumes the other one as a loop over a call does.
    for (planned, held) in &planned {
        for (holder, _, used) in &planned.holders {
            if !used.loops.is_empty()
                && !held.loops.is_empty()
                && let Some(home) = crate::check::value_flow::running_code(*holder)
                    .filter(|home| held_generators::is_generator(*home))
            {
                found
                    .consumed
                    .entry(home)
                    .or_default()
                    .insert(planned.generator);
            }
        }
    }
    Ok(planned
        .into_iter()
        .filter(|(planned, held)| {
            held.loops.iter().all(|end| loops.contains_key(end))
                && !forwards(&found, planned, held)
                && !assigned.contains(&planned.generator)
                && planned
                    .generator
                    .symbol()
                    .is_some_and(|symbol| symbol.declarations().len() == 1)
                && planned
                    .generator
                    .name()
                    .and_then(|name| offset_of(name, source))
                    .is_some_and(|at| bodies.contains(&at))
        })
        .map(|(mut planned, held)| {
            planned.unwinds = found
                .reached(planned.generator)
                .into_iter()
                .any(|one| unwinds.contains_key(&one));
            let left = held
                .loops
                .iter()
                .filter(|end| loops.get(end) == Some(&true));
            planned.left = left.copied().collect();
            planned.loops = nodes
                .iter()
                .filter(|node| node.kind() == Kind::ForOfStatement)
                .map(|node| node.as_for_in_or_of_statement().expression())
                .filter(|iterated| {
                    let end = iterated.global_end();
                    end.is_some_and(|end| held.loops.contains(&end))
                })
                .collect();
            if !planned.reads {
                planned.unread = nodes
                    .iter()
                    .filter(|node| node.kind() == Kind::CallExpression)
                    .filter_map(|call| call.arguments().first().copied())
                    .filter(|value| {
                        let end = value.global_end();
                        end.is_some_and(|end| held.given.contains(&end))
                    })
                    .collect();
            }
            planned.received = nodes
                .iter()
                .copied()
                .filter(|node| {
                    node.kind() == Kind::VariableDeclaration
                        // Without a value sent it is `undefined`, unless its annotation says more.
                        && (held.sends || node.type_node().is_some())
                        && crate::check::value_flow::running_code(*node) == Some(planned.generator)
                        && node.initializer().is_some_and(|value| {
                            tsrs_ast::skip_parentheses(value).kind() == Kind::YieldExpression
                        })
                })
                .collect();
            planned
        })
        .collect())
}

/// The variables of `planned` that may be given a value, by the start of their name.
pub(super) fn received<'a>(
    planned: &'a [Planned],
    source: &'a str,
) -> impl std::iter::Iterator<Item = InstancePosition> + 'a {
    let received = planned.iter().flat_map(|planned| &planned.received);
    received
        .filter_map(|variable| offset_of(variable.name()?, source).map(InstancePosition::authored))
}

/// What the program gives the generators of `planned` that use none of it.
pub(super) fn unread<'a>(
    planned: &'a [Planned],
    source: &'a str,
) -> impl std::iter::Iterator<Item = InstanceSpan> + 'a {
    let unread = planned.iter().flat_map(|planned| &planned.unread);
    unread.filter_map(|value| {
        Some(InstanceSpan::authored(
            offset_of(*value, source)?,
            value.global_end()?,
        ))
    })
}

/// The types the variables are read as, in the checker that registers the program.
pub fn types(checker: &mut Checker, planned: &[Planned]) -> Vec<(P<tsrs_ast::Symbol>, P<Type>)> {
    // Why one type for each pair of arguments: variables whose annotations name different
    // interfaces of the library hold objects of one class.
    let mut made: Vec<(Vec<P<Type>>, P<Type>)> = Vec::new();
    let mut types = Vec::new();
    // `next()` gives `undefined`, whatever type of value the generator declares to be sent.
    for variable in planned.iter().flat_map(|planned| &planned.received) {
        if let Some(name) = variable.name()
            && let Some(symbol) = checker.get_symbol_at_location_exported(name)
        {
            let ty = checker.get_type_of_symbol_exported(symbol);
            let undefined = checker.get_undefined_type();
            types.push((symbol, checker.get_union_type_exported(&[ty, undefined])));
        }
    }
    let holders = planned.iter().flat_map(|planned| {
        let holders = planned.holders.iter();
        holders.map(move |(holder, call, held)| (planned, *holder, *call, held))
    });
    for (planned, holder, call, used) in holders {
        let Some(symbol) = holder
            .name()
            .and_then(|name| checker.get_symbol_at_location_exported(name))
        else {
            continue;
        };
        let written = checker.get_type_of_symbol_exported(symbol);
        let call = Some(call);
        if let Some(held) = held_type(checker, planned, Some(written), call, used, &mut made) {
            types.push((symbol, held));
        }
    }
    types
}

/// The type that an iterator made by `call` is read as, held by a variable of the type `annotated`
/// if one holds it.
fn held_type(
    checker: &mut Checker,
    planned: &Planned,
    annotated: Option<P<Type>>,
    call: Option<P<Node>>,
    used: &held_generators::Held,
    made: &mut Vec<(Vec<P<Type>>, P<Type>)>,
) -> Option<P<Type>> {
    let made_by = call.map(|call| element_types::type_at(checker, call));
    let mut candidates: Vec<P<Type>> = annotated.into_iter().collect();
    // An annotation without a `next` (`Iterable<T>`) or that is not one interface
    // (`Iterable<T> & Iterator<T>`) says no more than the generator does.
    candidates.extend(made_by);
    let written = candidates.into_iter().filter_map(|written| {
        let target = written
            .object_flags()
            .contains(ObjectFlags::Reference)
            .then(|| written.target())
            .flatten()?;
        checker.get_property_of_type_exported(written, "next")?;
        let arguments = crate::type_arguments(checker, written).to_vec();
        (arguments.len() >= 2).then_some((target, arguments))
    });
    let written: Vec<_> = written.collect();
    // Why the interface of the generator's own type, the last one: the variables of one class have
    // one type, and that of another one may be iterated by a loop, which `Iterator` is not.
    let ([(_, arguments), ..], Some((target, _))) = (&written[..], written.last()) else {
        return None;
    };
    let mut arguments = arguments.clone();
    // Why: the variable is read as this type, so a wider value it was declared to hand out, by an
    // annotation or by what it copies (`const b = a`), has to stay in it: `shared_writes` judges
    // what is written through the variable by it.
    let views = annotated.map_or(Some(Vec::new()), |ty| {
        let ty = checker.get_non_nullable_type(ty);
        declared_views(checker, ty)
    })?;
    for view in views {
        if let Some(&yielded) = view.first()
            && !checker.is_type_assignable_to_exported(yielded, arguments[0])
        {
            if !checker.is_type_assignable_to_exported(arguments[0], yielded) {
                return None;
            }
            arguments[0] = yielded;
        }
        // Why refused and not kept: the returned type decides what a finished result is below,
        // and the sent one is the generator's own, which its body reads.
        if let Some(&returned) = view.get(1)
            && !checker.is_type_assignable_to_exported(returned, arguments[1])
        {
            return None;
        }
        let sent = made_by.and_then(|ty| types::type_argument(checker, ty, 2));
        if let (true, Some(&given), Some(sent)) = (planned.reads, view.get(2), sent)
            && !sent.flags().intersects(TypeFlags::Any | TypeFlags::Unknown)
            && !checker.is_type_assignable_to_exported(given, sent)
        {
            return None;
        }
    }
    // An annotation that leaves out what is returned (`Iterator<T>`) says `any` for it, where
    // the generator may name it.
    if arguments[1].flags().intersects(TypeFlags::Any) {
        let named = written
            .iter()
            .find(|(_, of)| !of[1].flags().intersects(TypeFlags::Any));
        match named {
            Some((_, of)) => arguments[1] = of[1],
            // Why no type for the value: `any` lets the program read it as anything.
            None if used.valued_return || returns_value(checker, planned.generator) => return None,
            None => {}
        }
    }
    let [yielded, returned, rest @ ..] = &arguments[..] else {
        return None;
    };
    // `yield;` answers `undefined` too.
    let yielded = if yielded.flags().intersects(TypeFlags::Void) {
        checker.get_undefined_type()
    } else {
        *yielded
    };
    let returned = if returned
        .flags()
        .intersects(TypeFlags::Any | TypeFlags::Void)
    {
        checker.get_undefined_type()
    } else {
        checker.get_union_type_exported(&[*returned, checker.get_undefined_type()])
    };
    // Why `null` too: results that differ in `done` alone would be one record and no union, and
    // the finished one of them is also an arm of the results of other iterators.
    let returned = if returned == yielded {
        checker.get_union_type_exported(&[returned, checker.get_null_type()])
    } else {
        returned
    };
    let mut arguments = vec![yielded, returned];
    arguments.extend(rest);
    // Why the generator's own: its body reads the value, and a variable may be annotated with a
    // type of fewer values.
    let sent = made_by
        .and_then(|ty| types::type_argument(checker, ty, 2))
        .filter(|_| arguments.len() > 2);
    if let Some(sent) = sent {
        let open = sent.flags().intersects(TypeFlags::Any | TypeFlags::Unknown);
        let undefined = checker.get_undefined_type();
        arguments[2] = if !planned.reads {
            // The pass that writes the class gives `undefined` for what nothing reads, which
            // may be of a type with no representation (`unknown`).
            undefined
        } else if !open {
            checker.get_union_type_exported(&[sent, undefined])
        } else if !used.sends {
            sent
        } else {
            return None;
        };
    }
    Some(match made.iter().find(|(known, _)| *known == arguments) {
        Some((_, held)) => *held,
        None => {
            let held = checker.create_type_reference(*target, &arguments);
            made.push((arguments, held));
            held
        }
    })
}

/// The type arguments of each iterator or iterable of the default library that a value declared
/// `ty` is. None for any other type: its members can name what it hands out in ways not read here.
fn declared_views(checker: &mut Checker, ty: P<Type>) -> Option<Vec<Vec<P<Type>>>> {
    if ty.flags().intersects(TypeFlags::Intersection) {
        let mut views = Vec::new();
        for part in ty.types().to_vec() {
            views.extend(declared_views(checker, part)?);
        }
        return Some(views);
    }
    held_generators::handed_out(checker, ty).map(|arguments| vec![arguments])
}

/// Whether the program gives an iterator of `planned` what its body forwards to another iterator:
/// a `yield*` is written as a loop, which hands on neither a value sent nor an error thrown.
fn forwards(
    found: &held_generators::Holders,
    planned: &Planned,
    held: &held_generators::Held,
) -> bool {
    let reached = found.reached(planned.generator);
    // A `yield*` closed by `return` answers what a `return` of the delegate's `finally` gives in
    // place of the value given, which the loop it is written as discards.
    let replaces = held.closes() && reached.iter().any(|one| returns_in_finally(*one));
    if !held.sends && !held.throws && !replaces {
        return false;
    }
    let delegates = reached.iter().any(|generator| {
        let mut nodes = Vec::new();
        collect_nodes(*generator, &mut nodes);
        nodes.into_iter().any(|node| {
            node.kind() == Kind::YieldExpression
                && node.as_yield_expression().asterisk_token().is_some()
        })
    });
    delegates && (held.throws || replaces || reached.into_iter().any(reads_received))
}

/// Whether a `finally` of `generator` has a `return`.
fn returns_in_finally(generator: P<Node>) -> bool {
    let mut nodes = Vec::new();
    collect_nodes(generator, &mut nodes);
    nodes.into_iter().any(|node| {
        if node.kind() != Kind::ReturnStatement
            || crate::check::value_flow::running_code(node) != Some(generator)
        {
            return false;
        }
        let mut inner = node;
        while let Some(parent) = inner.parent().filter(|parent| *parent != generator) {
            if parent.kind() == Kind::TryStatement
                && parent.as_try_statement().finally_block() == Some(inner)
            {
                return true;
            }
            inner = parent;
        }
        false
    })
}

/// Whether the body of `generator` uses the value of a `yield`.
fn reads_received(generator: P<Node>) -> bool {
    let mut nodes = Vec::new();
    collect_nodes(generator, &mut nodes);
    nodes.into_iter().any(|node| {
        let around = wrappers::outer(node, wrappers::PARENTHESES).parent();
        node.kind() == Kind::YieldExpression
            && around.is_none_or(|parent| parent.kind() != Kind::ExpressionStatement)
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Unwind {
    Cleanup,
    Resumable,
}

/// Follow the regions left by return at each suspension. A handler protects
/// only its try block, never its own cleanup or its own catch. If it can
/// intercept an inner cleanup, the generator can resume during IteratorClose.
fn unwinding_regions(nodes: &[P<Node>]) -> HashMap<P<Node>, Unwind> {
    let mut result = HashMap::default();
    for &node in nodes {
        if node.kind() != Kind::YieldExpression {
            continue;
        }
        let Some(generator) = value_flow::running_code(node) else {
            continue;
        };
        let mut inner = node;
        let mut cleanup = false;
        while let Some(parent) = inner.parent().filter(|parent| *parent != generator) {
            if parent.kind() == Kind::TryStatement {
                let guarded = parent.as_try_statement();
                if cleanup && guarded.try_block() == inner && guarded.catch_clause().is_some() {
                    result.insert(generator, Unwind::Resumable);
                    break;
                }
                if guarded.finally_block().is_some_and(|block| block != inner) {
                    cleanup = true;
                    result.entry(generator).or_insert(Unwind::Cleanup);
                }
            }
            inner = parent;
        }
    }
    result
}

/// Whether a `return` of `generator` gives a value other than `undefined`.
fn returns_value(checker: &mut Checker, generator: P<Node>) -> bool {
    let mut nodes = Vec::new();
    collect_nodes(generator, &mut nodes);
    nodes
        .into_iter()
        .filter(|node| {
            node.kind() == Kind::ReturnStatement
                && crate::check::value_flow::running_code(*node) == Some(generator)
        })
        .filter_map(|node| node.expression())
        .any(|value| !nullability::is_undefined(element_types::type_at(checker, value)))
}

/// A type of the held iterators, resolved in the checker that registers the program.
pub(super) struct Registered {
    generator: P<Node>,
    calls: Vec<P<Node>>,
    loops: Vec<P<Node>>,
    pub ty: P<Type>,
    pub view: crate::hir::ViewId,
    /// The declaration of `next` in the default library.
    pub next: P<Node>,
    pub result: P<Type>,
    /// What a finished result holds, and `return` is given.
    pub returned: P<Type>,
    /// The identity of the view of `result`.
    pub result_at: u32,
    /// What `next` is given, where the program gives it a value.
    pub sent: Option<P<Type>>,
    /// The declarations of `return` and `throw`, where the program calls them on an iterator of
    /// the type. Why only there: a class that throws brings the rules of exceptions to a program
    /// that has none.
    pub close: Option<P<Node>>,
    pub throw: Option<P<Node>>,
    /// Whether an iterator of the type may be of a generator that closing it unwinds.
    unwinds: bool,
    left: HashSet<u32>,
}

pub(super) fn register(
    checker: &mut Checker,
    planned: &[Planned],
    source: &str,
    views: &mut HashMap<P<Type>, crate::hir::ViewId>,
) -> Vec<Registered> {
    let mut registered: Vec<Registered> = Vec::new();
    for planned in planned {
        let variables = planned
            .holders
            .iter()
            .filter_map(|(holder, call, held)| Some((holder.name()?, *call, held, true)));
        let unused = held_generators::Held::default();
        let consumers = planned.consumers.iter();
        let consumers = consumers.map(|(statement, call)| (*statement, *call, &unused, false));
        for (name, call, held, variable) in variables.chain(consumers) {
            let Some(at) = offset_of(name, source) else {
                continue;
            };
            if crate::site::outside_instance_body(at, at + 1) {
                continue;
            }
            let ty = if variable {
                element_types::type_at(checker, name)
            } else {
                match held_type(checker, planned, None, Some(call), held, &mut Vec::new()) {
                    Some(ty) => ty,
                    None => continue,
                }
            };
            let mut member = |used: bool, name: &str| {
                let member = used.then(|| checker.get_property_of_type_exported(ty, name));
                member??.declarations().first().copied()
            };
            // A loop closes the iterator that it leaves early (`record`), by `return`.
            let abrupt = if variable {
                !planned.left.is_empty() || (planned.unwinds && !held.loops.is_empty())
            } else {
                planned.unwinds
            };
            let mut close = member(held.closes() || abrupt, "return");
            let mut throw = member(held.throws, "throw");
            let mut sent = held
                .sends
                .then(|| types::type_argument(checker, ty, 2))
                .flatten();
            let mut unwinds = planned.unwinds;
            // Every implementation of a view has all of its members.
            for known in registered.iter_mut().filter(|known| known.ty == ty) {
                close = close.or(known.close);
                throw = throw.or(known.throw);
                sent = sent.or(known.sent);
                unwinds |= known.unwinds;
            }
            for known in registered.iter_mut().filter(|known| known.ty == ty) {
                (known.close, known.throw, known.sent) = (close, throw, sent);
                known.unwinds = unwinds;
            }
            if let Some(known) = registered
                .iter_mut()
                .find(|known| known.ty == ty && known.generator == planned.generator)
            {
                known.calls.push(call);
                known.left.extend(&planned.left);
                continue;
            }
            // Two generators of one iterator type are two implementations of one view.
            let shared = registered
                .iter()
                .find(|known| known.ty == ty)
                .map(|known| (known.view, known.next, known.result, known.result_at));
            // `types` gave the variable a reference to the interface with its arguments.
            let Some(returned) = types::type_argument(checker, ty, 1) else {
                continue;
            };
            let found = shared.or_else(|| {
                let next = checker.get_property_of_type_exported(ty, "next")?;
                let declaration = *next.declarations().first()?;
                let next = checker.get_type_of_symbol_exported(next);
                let signature = *checker
                    .get_signatures_of_type_exported(next, SignatureKind::Call)
                    .first()?;
                let result = checker.get_return_type_of_signature_exported(signature);
                // Why these offsets: a view is named by where its type is written, which no name
                // of a variable, no loop and no call is.
                Some((
                    crate::hir::ViewId(crate::site::checker_offset(at)),
                    declaration,
                    result,
                    offset_of(call, source)?,
                ))
            });
            let Some((view, next, result, result_at)) = found else {
                continue;
            };
            views.insert(ty, view);
            registered.push(Registered {
                generator: planned.generator,
                calls: vec![call],
                loops: planned.loops.clone(),
                ty,
                view,
                next,
                result,
                returned,
                result_at,
                sent,
                close,
                throw,
                unwinds,
                left: planned.left.clone(),
            });
        }
    }
    registered
}

/// The unions that `next()` answers, which no node of the source writes.
pub(super) fn unions(registered: &[Registered]) -> Vec<(P<Type>, u32)> {
    registered
        .iter()
        .map(|iterator| (iterator.result, iterator.result_at))
        .collect()
}

/// What `types::array_kind` reads besides the records.
type ArrayInputs<'a> = (
    arrays::Targets,
    Option<P<Type>>,
    &'a [(P<Node>, P<Type>, ShapeId)],
);

/// Records what the pass needs to write the classes, once the views and the records exist.
pub(super) fn record(
    checker: &mut Checker,
    registered: &[Registered],
    records: &records::Records,
    members: &HashMap<(crate::hir::ViewId, String), crate::hir::ViewMemberId>,
    (arrays, udon_int, shapes): ArrayInputs<'_>,
    source: &str,
    checked: &mut CheckedSource,
) {
    let mut array = |checker: &mut Checker, node: P<Node>| {
        let ty = element_types::type_at(checker, node);
        types::array_kind(checker, ty, arrays, udon_int, shapes, records).ok()
    };
    for iterator in registered {
        record_loops(checker, iterator.generator, &mut array, source, checked);
        let Some(generator) = iterator
            .generator
            .name()
            .and_then(|name| offset_of(name, source))
        else {
            continue;
        };
        let Some(&result) = records.view_types.get(&iterator.result) else {
            continue;
        };
        // The order of the arms is the checker's; the finished one says `done: true`.
        let (finished, yielded): (Vec<_>, Vec<_>) = iterator
            .result
            .types()
            .to_vec()
            .into_iter()
            .partition(|arm| {
                checker
                    .get_type_of_property_of_type_exported(*arm, RESULT_DONE)
                    .is_some_and(|done| {
                        done == checker.true_type || done == checker.get_true_type()
                    })
            });
        let ([yielded_arm], [finished_arm]) = (&yielded[..], &finished[..]) else {
            continue;
        };
        let (Some(value), Some(yielded), Some(finished)) = (
            checker.get_property_of_type_exported(*yielded_arm, "value"),
            records.shape(checker, *yielded_arm, udon_int),
            records.shape(checker, *finished_arm, udon_int),
        ) else {
            continue;
        };
        let value_of = |shape: ShapeId| {
            let mut fields = records.shapes[&shape].fields.iter();
            fields.find(|field| field.name == value.name())
        };
        let (Some(yielded_value), Some(returned)) = (value_of(yielded), value_of(finished)) else {
            continue;
        };
        let Some(done) = checker.get_property_of_type_exported(*yielded_arm, RESULT_DONE) else {
            continue;
        };
        let done_of = |shape: ShapeId| {
            let mut fields = records.shapes[&shape].fields.iter();
            fields.find(|field| field.name == done.name())
        };
        let (Some(yielded_done), Some(finished_done)) = (done_of(yielded), done_of(finished))
        else {
            continue;
        };
        let member = |name: &str| members.get(&(iterator.view, name.to_owned())).copied();
        let Some(next) = member("next") else {
            continue;
        };
        let held = Iterator {
            generator: InstancePosition::authored(generator),
            view: iterator.view,
            next,
            sent: match &checked.view_facts.views[&iterator.view].members[&next] {
                crate::hir::ViewMember::Method { parameters, .. } => parameters.first().copied(),
                _ => None,
            },
            close: member("return"),
            throw: member("throw"),
            result,
            yielded,
            finished,
            returned: returned.ty,
            value: yielded_value.ty,
            value_field: crate::hir::FieldId(yielded_value.identity),
            yielded_done: crate::hir::FieldId(yielded_done.identity),
            finished_done: crate::hir::FieldId(finished_done.identity),
        };
        for iterated in &iterator.loops {
            if element_types::type_at(checker, *iterated) == iterator.ty
                && let (Some(start), Some(end)) =
                    (offset_of(*iterated, source), iterated.global_end())
            {
                let span = InstanceSpan::authored(start, end);
                checked.held_iterators.loops.insert(span, held);
                if iterator.unwinds || iterator.left.contains(&end) {
                    checked.held_iterators.closing.insert(span);
                }
                if iterator.unwinds {
                    checked.held_iterators.unwinding.insert(span);
                }
            }
        }
        for call in &iterator.calls {
            if let (Some(start), Some(end)) = (offset_of(*call, source), call.global_end()) {
                let span = InstanceSpan::authored(start, end);
                checked.held_iterators.calls.insert(span, held);
                if iterator.unwinds {
                    checked.held_iterators.closing.insert(span);
                    checked.held_iterators.unwinding.insert(span);
                }
            }
        }
    }
}

/// Records the arrays that the loops of `generator` iterate, by the kind `array` gives.
fn record_loops(
    checker: &mut Checker,
    generator: P<Node>,
    array: &mut dyn FnMut(&mut Checker, P<Node>) -> Option<crate::hir::ArrayElementKind>,
    source: &str,
    checked: &mut CheckedSource,
) {
    let mut nodes = Vec::new();
    collect_nodes(generator, &mut nodes);
    for node in nodes {
        let iterated = match node.kind() {
            Kind::ForOfStatement => node.as_for_in_or_of_statement().expression(),
            Kind::YieldExpression if node.as_yield_expression().asterisk_token().is_some() => {
                match node.expression() {
                    Some(operand) => operand,
                    None => continue,
                }
            }
            _ => continue,
        };
        if let (Some(start), Some(end)) = (offset_of(iterated, source), iterated.global_end())
            && let Some(kind) = array(checker, iterated)
        {
            let span = InstanceSpan::authored(start, end);
            let iterated = &mut checked.held_iterators.iterated;
            iterated.insert(span, ValueType::array(kind));
        }
    }
}

/// Refuses a `for await` of `file` over a variable holding an iterator object that is no loop over
/// its call (`looped`): such a loop has the waits, the class of a held iterator none.
/// Why before the registration: it would refuse the type of the variable instead of the loop.
pub(super) fn refuse_awaited(
    checker: &mut Checker,
    file: P<Node>,
    source: &str,
    looped: &HashSet<InstancePosition>,
) -> anyhow::Result<()> {
    typeudon_hir::ensure_supported!(
        !awaits_held(checker, file, source, looped),
        "for await over an iterator that a variable holds is supported only as `const it = generator(...); for await (... of it)`, where the two statements follow each other, nothing else names `it`, the call gives each parameter one argument and the loop variable hides no name the call reads"
    );
    Ok(())
}

fn awaits_held(
    checker: &mut Checker,
    file: P<Node>,
    source: &str,
    looped: &HashSet<InstancePosition>,
) -> bool {
    let mut nodes = Vec::new();
    collect_nodes(file, &mut nodes);
    nodes.into_iter().any(|node| {
        if node.kind() != Kind::ForOfStatement {
            return false;
        }
        let iteration = node.as_for_in_or_of_statement();
        let iterable = tsrs_ast::skip_parentheses(iteration.expression());
        if iteration.await_modifier().is_none() || iterable.kind() != Kind::Identifier {
            return false;
        }
        let stands = checker
            .get_symbol_at_location_exported(iterable)
            .and_then(|symbol| symbol.value_declaration())
            .and_then(|declaration| declaration.name())
            .and_then(|name| offset_of(name, source))
            .is_some_and(|at| looped.contains(&InstancePosition::authored(at)));
        !stands && super::held_generators::is_iterator(checker, iterable)
    })
}
