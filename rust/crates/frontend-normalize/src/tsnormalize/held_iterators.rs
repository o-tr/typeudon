//! The class of an iterator that a variable holds (`check::held_iterators`), written after the
//! type check: `next()` runs the body of the generator from one `yield` to the next.
//!
//! The body is cut at each `yield` and at the head of each statement that holds one; a statement
//! without a `yield` is moved as it is. The steps are an `if` chain on `state` in a `while (true)`,
//! not a `switch`: a jump is `s = n; continue;`, which a `switch` inside the loop would need a
//! label for. `next` sets `state` to a finished one before it runs anything and writes the next
//! state only where it returns a yielded value, so a body that throws leaves a finished iterator.
//!
//! Why the variables stay locals of `next` that are loaded from fields where a call resumes and
//! stored where it suspends, and are not read from the fields in place: the statements keep the
//! nodes and the spans of the source, so every fact the checker has of them holds in the class,
//! and a loop between two `yield`s works on locals. What a later stage proves from the control flow
//! of a function, such as a test for `null` before a `yield`, does not reach the step after it.
//!
//! Why text that is parsed at an offset past everything the checker numbered: see `closure_views`.
//! A statement or an expression of the source stands in the text as a name, which is replaced by
//! its node after the parse.
use super::generator_loops::{Make, PREFIX, Rename, next_number};
use super::*;
use crate::check::{
    MethodSignature, ObjectFieldTarget, ObjectMethodTarget, ParameterSignature, ReturnKind,
    SourceSpan,
    held_iterators::{Iterator, RESULT_DONE},
};
use crate::hir::{
    BuiltinKind, FieldId, FunctionId, PayloadKind, ScalarKind, ShapeId, SuspensionMark, ValueType,
    ViewTarget,
};
use oxc_ast::builder::AstBuilder;
use oxc_ast_visit::{Visit, VisitMut, walk, walk_mut};
use oxc_span::{GetSpan, SourceType};
use std::fmt::Write;
use typeudon_frontend_registration::completions::{self, ExitKind};
use typeudon_frontend_registration::held_body::holds_yield;
use typeudon_frontend_registration::site::{InstancePosition, InstanceSpan};
use typeudon_frontend_registration::top_level;
use typeudon_frontend_support::generics::{FunctionCopy, ProgramCopies};

/// The name that stands for the `n`th node of the source in the text of a class.
const HOLE: &str = "__tu_hole_";

/// The field of the instance of a class whose method made the iterator.
const OWNER: &str = "owner";

/// The end of the name of the iterator in the method of another class that runs its steps.
const HOLDER: &str = "_it";

/// What `throw` of an iterator takes.
const ERROR: ValueType = ValueType::builtin(BuiltinKind::Error);

enum Hole<'a> {
    Statement(Statement<'a>),
    Expression(Expression<'a>),
    Parameters(oxc_allocator::Box<'a, FormalParameters<'a>>),
    Caught(CatchParameter<'a>),
}

/// A generator whose iterators are held, by the start of its name.
struct Generator<'p, 'a> {
    named: u32,
    name: &'p str,
    function: &'p Function<'a>,
    owner: Option<Owner>,
}

/// The class whose instance `this` of a body is. Why the steps run in a method of that class: a
/// member of `this` is a fact of the checker about the class it is written in, and the instance
/// may be a behaviour, whose members no other class reaches.
#[derive(Clone, Copy)]
struct Owner {
    class: ShapeId,
    /// Whether it is a behaviour, whose one instance is the runtime program itself.
    behaviour: bool,
    /// Printable output retains the real receiver even for a behaviour; the runtime
    /// layout has no value for its own behaviour and calls the program directly.
    stored_receiver: bool,
}

#[derive(Clone, Copy)]
pub(super) enum Layout {
    Runtime,
    Printable,
}

/// The generators of the module and of its classes.
fn declared<'p, 'a>(
    program: &'p Program<'a>,
    scoping: &Scoping,
    checked: &CheckedSource,
    layout: Layout,
) -> std::vec::Vec<Generator<'p, 'a>> {
    let functions = generator_loops::module_generators(program).into_values();
    let functions = functions.filter_map(|function| {
        let id = function.id.as_ref()?;
        Some(Generator {
            named: id.span.start,
            name: id.name.as_str(),
            function,
            owner: None,
        })
    });
    let methods = generator_loops::class_generators(program, scoping).into_iter();
    let methods = methods.filter_map(|((class, _, r#static), method)| {
        let PropertyKey::StaticIdentifier(key) = &method.key else {
            return None;
        };
        let class = ShapeId(scoping.symbol_span(class).start);
        let behaviour = checked.object_facts.behaviour_shapes.contains(&class);
        Some(Generator {
            named: key.span.start,
            name: key.name.as_str(),
            function: &method.value,
            owner: (!r#static).then_some(Owner {
                class,
                behaviour,
                stored_receiver: !behaviour || matches!(layout, Layout::Printable),
            }),
        })
    });
    let mut found: std::vec::Vec<_> = functions.chain(methods).collect();
    found.sort_by_key(|generator| generator.named);
    found
}

/// A call that makes a held iterator.
#[derive(Clone, Copy)]
struct Call {
    span: SourceSpan,
    /// Where the `new` that replaces it stands. Why not at the call: the receiver of a method, which
    /// starts there too, may be a `new` itself.
    written: SourceSpan,
}

/// The calls of the program that make a held iterator, by what their class needs.
struct Made<'c> {
    calls: &'c HashMap<InstanceSpan, Iterator>,
    iterators: std::vec::Vec<(Iterator, std::vec::Vec<Call>)>,
}

impl<'a> Visit<'a> for Made<'_> {
    fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
        let span = SourceSpan {
            start: call.span.start,
            end: call.span.end,
        };
        if let Some(site) = InstanceSpan::from_oxc(call.span)
            && let Some(iterator) = self.calls.get(&site)
        {
            let start = match &call.callee {
                Expression::StaticMemberExpression(member) => member.property.span.start,
                _ => span.start,
            };
            let call = Call {
                span,
                written: SourceSpan { start, ..span },
            };
            match self.iterators.iter_mut().find(|(one, _)| one == iterator) {
                Some((_, calls)) => calls.push(call),
                None => self.iterators.push((*iterator, vec![call])),
            }
        }
        walk::walk_call_expression(self, call);
    }
}

/// Writes `for (const x of g()) body` as `{ const it = g(); for (const x of it) body }` where the
/// iterator of `g()` is held, and closes the iterator of a held loop where the loop is left
/// abruptly and that shows. A loop with a `yield` in it that closes nothing is left as it is to the
/// class of its generator.
struct Loops<'x, 'a> {
    allocator: &'a Allocator,
    checked: &'x mut CheckedSource,
    number: usize,
    rewrote: bool,
}

impl<'a> VisitMut<'a> for Loops<'_, 'a> {
    fn visit_statement(&mut self, statement: &mut Statement<'a>) {
        let mut inner = &mut *statement;
        while let Statement::LabeledStatement(labeled) = inner {
            inner = &mut labeled.body;
        }
        let Statement::ForOfStatement(looped) = inner else {
            walk_mut::walk_statement(self, statement);
            return;
        };
        // Why not the statement: the block goes around the labels of the loop.
        walk_mut::walk_for_of_statement(self, looped);
        let call = looped.right.without_parentheses().span();
        let Some(span) = InstanceSpan::from_oxc(call) else {
            return;
        };
        let Some(&iterator) = self.checked.held_iterators.calls.get(&span) else {
            if let Some(&iterator) = self.checked.held_iterators.loops.get(&span)
                && self.checked.held_iterators.closing.contains(&span)
                && let Expression::Identifier(variable) = &looped.right
            {
                let variable = variable.clone_in_with_semantic_ids(self.allocator);
                self.close(statement, iterator, &variable);
            }
            return;
        };
        let closes = self.checked.held_iterators.closing.contains(&span);
        if !closes && holds_yield(&looped.body) {
            return;
        }
        let at = self.checked.view_facts.next_synthetic;
        self.checked.view_facts.next_synthetic += 2;
        let (declared, read) = (Span::new(at, at + 1), Span::new(at + 1, at + 2));
        self.checked.locals.local_types.insert(
            Site::synthetic(declared.start, declared.end),
            ValueType::view(iterator.view),
        );
        let read_at = InstanceSpan::from_oxc(read).expect("synthetic iterator read");
        self.checked.held_iterators.loops.insert(read_at, iterator);
        let name = self
            .allocator
            .alloc_str(&format!("{PREFIX}{}_h", self.number));
        self.number += 1;
        self.rewrote = true;
        let builder = AstBuilder::new(self.allocator);
        let variable = Expression::new_identifier(read, name, &builder);
        let call = std::mem::replace(&mut looped.right, variable);
        let declarator = VariableDeclarator::new(
            SPAN,
            BindingPattern::new_binding_identifier(declared, name, &builder),
            None::<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>>,
            Some(call),
            false,
            &builder,
        );
        let held = Statement::new_variable_declaration(
            SPAN,
            VariableDeclarationKind::Const,
            oxc_allocator::Vec::from_array_in([declarator], &builder),
            false,
            &builder,
        );
        let around = statement.span();
        if closes {
            let read = IdentifierReference::boxed(read, name, &builder);
            self.close(statement, iterator, &read);
        }
        let looped = std::mem::replace(statement, Statement::new_empty_statement(SPAN, &builder));
        *statement = Statement::new_block_statement(
            around,
            oxc_allocator::Vec::from_array_in([held, looped], &builder),
            &builder,
        );
    }
}

impl<'a> Loops<'_, 'a> {
    fn close(
        &mut self,
        looped: &mut Statement<'a>,
        iterator: Iterator,
        variable: &IdentifierReference<'a>,
    ) {
        let Some(close) = iterator.close else {
            return;
        };
        self.rewrote = true;
        let builder = AstBuilder::new(self.allocator);
        let make = Make {
            builder: &builder,
            allocator: self.allocator,
        };
        let allocator = self.allocator;
        let checked = &mut *self.checked;
        let closing = {
            let at = checked.view_facts.next_synthetic;
            checked.view_facts.next_synthetic += 2;
            let span =
                InstanceSpan::from_oxc(Span::new(at, at + 2)).expect("synthetic iterator close");
            let called = (iterator.view, close);
            checked.view_facts.view_calls.insert(span, called);
            let receiver = Expression::Identifier(oxc_allocator::Box::new_in(
                variable.clone_in_with_semantic_ids(allocator),
                &allocator,
            ));
            let member = Expression::new_static_member_expression(
                Span::new(at, at + 1),
                receiver,
                IdentifierName::new(Span::new(at + 1, at + 2), "return", &builder),
                false,
                &builder,
            );
            let call = Expression::new_call_expression(
                Span::new(at, at + 2),
                member,
                None::<oxc_allocator::Box<'a, TSTypeParameterInstantiation<'a>>>,
                oxc_allocator::Vec::new_in(&allocator),
                false,
                &builder,
            );
            Statement::new_expression_statement(SPAN, call, &builder)
        };
        let inner = std::mem::replace(looped, Statement::new_empty_statement(SPAN, &builder));
        *looped = make.close_held(checked, self.number, inner, closing);
        self.number += 1;
    }
}

/// Whether the actual held calls of this program name a behaviour's generator.
/// The same owner and held-call inventory select the class written below.
pub(super) fn needs_printable_owner(
    program: &Program<'_>,
    scoping: &Scoping,
    checked: &CheckedSource,
) -> bool {
    if checked.held_iterators.calls.is_empty() {
        return false;
    }
    // Avoid the actual call walk for ordinary held generators: only the same
    // declared owner authority can establish the need for the printable layout.
    let targets: HashSet<_> = checked
        .held_iterators
        .calls
        .values()
        .map(|iterator| iterator.generator)
        .collect();
    let behaviour_generators: HashSet<_> = declared(program, scoping, checked, Layout::Runtime)
        .into_iter()
        .filter(|generator| {
            generator.owner.is_some_and(|owner| owner.behaviour)
                && targets.contains(&InstancePosition::from_oxc(generator.named))
        })
        .map(|generator| InstancePosition::from_oxc(generator.named))
        .collect();
    if behaviour_generators.is_empty() {
        return false;
    }
    let mut made = Made {
        calls: &checked.held_iterators.calls,
        iterators: std::vec::Vec::new(),
    };
    made.visit_program(program);
    made.iterators
        .iter()
        .any(|(iterator, _)| behaviour_generators.contains(&iterator.generator))
}

fn function_copy_by_name_start(
    copies: Option<&ProgramCopies>,
    named: u32,
) -> Option<&FunctionCopy> {
    copies?
        .functions
        .iter()
        .find(|copy| copy.name_start() == named)
}

/// The template name offset a held iterator names. Copied instantiations are
/// matched through the checker-recorded declaration identity instead.
fn iterator_template(generator_named: u32, copies: Option<&ProgramCopies>) -> u32 {
    function_copy_by_name_start(copies, generator_named)
        .map(|copy| copy.declaration.0)
        .unwrap_or(generator_named)
}

fn calls_for_copy(calls: &[Call], copy: Option<&FunctionCopy>) -> std::vec::Vec<Call> {
    let Some(copy) = copy else {
        return calls.to_vec();
    };
    calls
        .iter()
        .copied()
        .filter(|call| copy.calls.iter().any(|site| site.0 == call.span.start))
        .collect()
}

pub(super) struct RetainedInputs<'a> {
    copies: Option<&'a ProgramCopies>,
    roots: &'a super::retained_source::RootTypes,
}

impl<'a> RetainedInputs<'a> {
    pub(super) fn new(
        copies: Option<&'a ProgramCopies>,
        roots: &'a super::retained_source::RootTypes,
    ) -> Self {
        Self { copies, roots }
    }
}

pub(super) fn normalize<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    scoping: Scoping,
    checked: &mut CheckedSource,
    layout: Layout,
    bindings: &mut Bindings,
    retained: RetainedInputs<'_>,
) -> anyhow::Result<Scoping> {
    let copies = retained.copies;
    if checked.held_iterators.calls.is_empty() {
        return Ok(without_unnamed(program, scoping));
    }
    let Some(mut number) = next_number(program) else {
        return Ok(scoping);
    };
    let mut loops = Loops {
        allocator,
        checked,
        number,
        rewrote: false,
    };
    loops.visit_program(program);
    number = loops.number;
    let scoping = if loops.rewrote {
        generator_loops::rebuilt(program)
    } else {
        scoping
    };
    // Why the calls of the program and not every fact: the body of a generic function is checked
    // as written too, and only its copies are left.
    let mut made = Made {
        calls: &checked.held_iterators.calls,
        iterators: std::vec::Vec::new(),
    };
    made.visit_program(program);
    let iterators = made.iterators;
    let mut generators = std::vec::Vec::new();
    for generator in declared(program, &scoping, checked, layout) {
        let copy = function_copy_by_name_start(copies, generator.named);
        let template = iterator_template(generator.named, copies);
        for (iterator, calls) in &iterators {
            if iterator.generator != InstancePosition::from_oxc(template) {
                continue;
            }
            let calls = calls_for_copy(calls, copy);
            if calls.is_empty() {
                continue;
            }
            let function = generator.function.clone_in_with_semantic_ids(allocator);
            let named = (generator.name.to_owned(), generator.owner);
            generators.push((function, named, (*iterator, calls)));
        }
    }
    let base = checked.view_facts.next_synthetic;
    let mut text = " ".repeat(base as usize);
    let mut holes = std::vec::Vec::new();
    let mut classes = std::vec::Vec::new();
    for (function, named, iterator) in generators {
        let written = Class::write(
            (allocator, &scoping, checked),
            number,
            (function, named, &iterator.0),
            &mut holes,
        );
        if let Some(class) = written {
            text.push_str(&class.text);
            classes.push((class, iterator));
            number += 1;
        }
    }
    if classes.is_empty() {
        return Ok(without_unnamed(program, scoping));
    }
    let text: &'a str = allocator.alloc_str(&text);
    let mut parsed = oxc_parser::Parser::new(allocator, text, SourceType::ts())
        .parse()
        .program;
    checked.view_facts.next_synthetic = u32::try_from(text.len()).unwrap_or(u32::MAX - 1) + 1;
    let mut written = parsed.body.iter().filter_map(|statement| match statement {
        Statement::ClassDeclaration(class) => Some(class.as_ref()),
        _ => None,
    });
    for (class, (iterator, calls)) in &classes {
        let declaration = written
            .next()
            .expect("a class was written for each generator");
        let steps = class.owner.and_then(|_| written.next());
        record(
            checked,
            (declaration, steps),
            class,
            iterator,
            calls,
            &mut bindings.output_held_discriminants,
        );
        checked.suspension_points.extend(&class.marks);
    }
    drop(written);
    let mut fill = Fill {
        holes: holes
            .into_iter()
            .enumerate()
            .map(|(index, node)| (format!("{HOLE}{index}"), node))
            .collect(),
        spans: classes
            .iter()
            .flat_map(|(class, _)| &class.locals)
            .filter_map(|local| Some((local.name.clone(), local.declared?)))
            .collect(),
    };
    fill.visit_program(&mut parsed);
    let mut calls = Calls {
        allocator,
        unread: &checked.held_iterators.unread,
        classes: classes
            .iter()
            .flat_map(|(class, (_, calls))| {
                let name: &'a str = allocator.alloc_str(&class.name);
                let instance = class.owner.is_some_and(|owner| owner.stored_receiver);
                calls
                    .iter()
                    .map(move |call| (call.span, (call.written, name, instance)))
            })
            .collect(),
    };
    let mut objects: HashMap<u32, String> = HashMap::default();
    let add_class = |objects: &mut HashMap<u32, String>, class: &oxc_ast::ast::Class<'_>| {
        if class.type_parameters.is_some() {
            return;
        }
        if let Some(id) = &class.id {
            objects.insert(id.span.start, id.name.to_string());
        }
    };
    for class in top_level::classes(program) {
        add_class(&mut objects, class);
    }
    for statement in &parsed.body {
        if let Statement::ClassDeclaration(class) = statement {
            add_class(&mut objects, class);
        }
    }
    let mut views: HashMap<u32, std::vec::Vec<String>> = HashMap::default();
    for (_, (iterator, _)) in &classes {
        let Some(facts) = checked.view_facts.views.get(&iterator.view) else {
            continue;
        };
        let mut shapes: std::vec::Vec<u32> =
            facts.implementations.keys().map(|shape| shape.0).collect();
        shapes.sort_unstable();
        let mut names: std::vec::Vec<String> = std::vec::Vec::with_capacity(shapes.len());
        let mut complete = !shapes.is_empty();
        for shape in shapes {
            if let Some(name) = objects.get(&shape) {
                names.push(name.clone());
            } else {
                complete = false;
                break;
            }
        }
        if complete {
            views.entry(iterator.view.0).or_insert(names);
        }
    }
    let nominal = super::synthesized_functions::NominalNames {
        objects: Some(&objects),
        views: Some(&views),
        native_owner: None,
    };
    let mut types = GeneratedTypes {
        allocator,
        checked,
        base,
        names: &nominal,
        roots: retained.roots,
        optional_parameters: &mut bindings.output_optional_parameters,
        record_accessors: &mut bindings.output_record_accessors,
    };
    let at = program
        .body
        .iter()
        .take_while(|statement| matches!(statement, Statement::ImportDeclaration(_)))
        .count();
    let mut added = std::vec::Vec::new();
    let mut parsed = parsed.body.into_iter();
    for (class, (iterator, _)) in &classes {
        let mut declaration = parsed
            .next()
            .expect("a class was written for each generator");
        if let Some(owner) = class.owner
            && let Some(Statement::ClassDeclaration(mut steps)) = parsed.next()
        {
            let owner = top_level::classes_mut(program)
                .find(|class| {
                    class
                        .id
                        .as_ref()
                        .is_some_and(|id| id.span.start == owner.class.0)
                })
                .expect("the method was found in its class");
            types.annotate(&mut declaration, Some((owner, &mut steps)), class, iterator)?;
            owner.body.body.extend(steps.unbox().body.unbox().body);
        } else {
            types.annotate(&mut declaration, None, class, iterator)?;
        }
        added.push(declaration);
    }
    program.body.splice(at..at, added);
    HolderTypes {
        allocator,
        checked,
        names: &nominal,
        rewritten: &mut bindings.rewritten_held_annotations,
    }
    .visit_program(program);
    calls.visit_program(program);
    let mut scoping = generator_loops::rebuilt(program);
    while generator_loops::prune(program, &scoping, checked, true) {
        scoping = generator_loops::rebuilt(program);
    }
    Ok(scoping)
}

/// Context of the checked synthetic declarations that `record` installed. Project
/// them through the shared generated-type annotation writer, not through a
/// generated name or the erased source spelling. The retained owner, iterator and
/// view identities in scope are the only names a generated nominal type can print;
/// a generic or unregistered one is not a name for an uninstantiated carrier.
struct GeneratedTypes<'a, 'c, 'n, 'o> {
    allocator: &'a Allocator,
    checked: &'c CheckedSource,
    base: u32,
    names: &'n super::synthesized_functions::NominalNames<'n>,
    roots: &'n super::retained_source::RootTypes,
    optional_parameters: &'o mut HashSet<SourceSpan>,
    record_accessors: &'o mut HashMap<SourceOffset, std::vec::Vec<(usize, SourceOffset)>>,
}

impl<'a> GeneratedTypes<'a, '_, '_, '_> {
    fn annotate(
        &mut self,
        declaration: &mut Statement<'a>,
        steps: Option<(&oxc_ast::ast::Class<'a>, &mut oxc_ast::ast::Class<'a>)>,
        class: &Class,
        iterator: &Iterator,
    ) -> anyhow::Result<()> {
        let Statement::ClassDeclaration(generated) = declaration else {
            return Ok(());
        };
        let mut steps = steps.map(|(_, steps)| steps);
        self.annotate_class(generated.as_mut(), true, class, iterator);
        if let Some(steps) = steps.as_mut() {
            self.annotate_class(steps, false, class, iterator);
        }
        let recursive = Self::recursive(class);
        let locals: HashMap<&str, &Local> = class
            .locals
            .iter()
            .filter(|local| {
                recursive
                    || (!local.inner
                        && field_needs_annotation(local.ty)
                        && local.declared.is_none_or(|span| {
                            retained_projection(self.checked, self.roots, span, local.ty).is_some()
                        }))
            })
            .map(|local| (local.name.as_str(), local))
            .collect();
        if !locals.is_empty() {
            let builder = AstBuilder::new(self.allocator);
            let mut annotations = LocalAnnotations {
                builder: &builder,
                base: self.base,
                locals: &locals,
                names: self.names,
                checked: self.checked,
                roots: self.roots,
            };
            annotations.visit_class(generated.as_mut());
            if let Some(steps) = steps.as_mut() {
                annotations.visit_class(steps);
            }
        }
        let builder = AstBuilder::new(self.allocator);
        for element in &mut generated.body.body {
            let ClassElement::PropertyDefinition(field) = element else {
                continue;
            };
            let PropertyKey::StaticIdentifier(key) = &field.key else {
                continue;
            };
            let Some((_, ty, project)) = class
                .fields
                .iter()
                .find(|(name, _, _)| name == key.name.as_str())
            else {
                continue;
            };
            if !*project || field.type_annotation.is_some() {
                continue;
            }
            let site = SourceOffset(key.span.start);
            if self.checked.object_facts.field_types.get(&site) != Some(ty) {
                continue;
            }
            let signature = ParameterSignature {
                ty: *ty,
                stable_reference: false,
                never: false,
            };
            let projection = self.field_projection(class, key.name.as_str(), *ty);
            let exact = projection.and_then(|projection| {
                super::synthesized_functions::held_storage_annotation(projection, *ty, &builder)
            });
            if exact.is_some()
                && let Some(crate::check::type_projection::PrintableType::RegisteredCallableRecord(
                    record,
                )) = projection
            {
                let renamed = record.accessor_members();
                if !renamed.is_empty() {
                    self.record_accessors.insert(site, renamed);
                }
            }
            field.type_annotation = exact.or_else(|| {
                super::synthesized_functions::annotation(&signature, &builder, Some(self.names))
            });
        }
        if let Some(reason) = class.exact_new_fields {
            // This whole held layout only became available through a new
            // authenticated source home. Every generated starter that needs a type
            // must actually have the common checked annotation, including
            // erased/opaque transports whose carrier cannot expose the record
            // that reaches them. Do not publish an inferred never or any.
            let annotated: HashSet<&str> = generated
                .body
                .body
                .iter()
                .filter_map(|element| {
                    let ClassElement::PropertyDefinition(field) = element else {
                        return None;
                    };
                    let PropertyKey::StaticIdentifier(key) = &field.key else {
                        return None;
                    };
                    field.type_annotation.as_ref().map(|_| key.name.as_str())
                })
                .collect();
            let exact = class
                .fields
                .iter()
                .all(|(name, _, project)| !*project || annotated.contains(name.as_str()));
            typeudon_hir::ensure_supported!(exact, "{}", reason.diagnostic());
        }
        Ok(())
    }

    fn field_projection(
        &self,
        class: &Class,
        field: &str,
        carrier: ValueType,
    ) -> Option<&crate::check::type_projection::PrintableType> {
        retained_projection(
            self.checked,
            self.roots,
            *class.field_sources.get(field)?,
            carrier,
        )
    }

    fn recursive(class: &Class) -> bool {
        class
            .fields
            .iter()
            .any(|(_, ty, _)| matches!(ty.payload, Some(PayloadKind::View(_))))
    }

    fn annotate_class(
        &mut self,
        current: &mut oxc_ast::ast::Class<'a>,
        is_iterator_class: bool,
        class: &Class,
        iterator: &Iterator,
    ) {
        let builder = AstBuilder::new(self.allocator);
        let recursive = Self::recursive(class);
        for element in &mut current.body.body {
            let ClassElement::MethodDefinition(method) = element else {
                continue;
            };
            let optional_method =
                is_iterator_class && method.kind != MethodDefinitionKind::Constructor;
            let start = SourceOffset(method.key.span().start);
            let signature = if method.kind == MethodDefinitionKind::Constructor {
                self.checked
                    .project_calls
                    .constructor_signatures
                    .get(&start)
            } else {
                self.checked.project_calls.method_signatures.get(&start)
            };
            let Some(signature) = signature else { continue };
            if recursive
                && method.value.return_type.is_none()
                && matches!(
                    signature.return_kind,
                    ReturnKind::Value(ty)
                        if ty.payload == Some(PayloadKind::View(iterator.result))
                )
            {
                method.value.return_type = super::synthesized_functions::result_annotation(
                    iterator,
                    &self.checked.object_facts.record_shapes,
                    &builder,
                    Some(self.names),
                );
            }
            let given = &mut method.value.params.items;
            if given.len() != signature.parameters.len() {
                continue;
            }
            for (parameter, registered) in given.iter_mut().zip(&signature.parameters) {
                let span = parameter.pattern.span();
                // The original parameters spliced into a constructor retain their authored
                // annotation. Only this pass's synthetic parameter has the registered receipt.
                if parameter.type_annotation.is_none()
                    && span.start >= self.base
                    && self
                        .checked
                        .locals
                        .local_types
                        .get(&Site::synthetic(span.start, span.end))
                        == Some(&registered.ty)
                    && let Some(annotation) = super::synthesized_functions::annotation(
                        registered,
                        &builder,
                        Some(self.names),
                    )
                {
                    parameter.type_annotation = Some(annotation);
                    // `next` and `return` are callable without their optional value,
                    // and the generated cleanup calls `return()` with none. Record the
                    // printed optional marker without changing lowered call semantics.
                    if optional_method && registered.ty != ERROR {
                        self.optional_parameters.insert(SourceSpan {
                            start: span.start,
                            end: span.end,
                        });
                    }
                }
            }
        }
    }
}

/// The same actual source declaration projection is consumed by the frame
/// field and its generated local starter. A known class home is selected
/// only for the exact checked local carrier.
fn retained_projection<'p>(
    checked: &'p CheckedSource,
    roots: &'p super::retained_source::RootTypes,
    span: Span,
    carrier: ValueType,
) -> Option<&'p crate::check::type_projection::PrintableType> {
    let site = checked.locals.ident_site_of_oxc_decl(span)?;
    checked
        .locals
        .printable_record_storage
        .get(&site)
        .or_else(|| {
            (checked.locals.local_types.get(&site) == Some(&carrier))
                .then(|| roots.class_projection(carrier))?
        })
}

struct LocalAnnotations<'a, 'n> {
    builder: &'n AstBuilder<'a>,
    base: u32,
    locals: &'n HashMap<&'n str, &'n Local>,
    names: &'n super::synthesized_functions::NominalNames<'n>,
    checked: &'n CheckedSource,
    roots: &'n super::retained_source::RootTypes,
}

impl<'a> LocalAnnotations<'a, '_> {
    fn starter_projection(
        &self,
        id: &BindingIdentifier<'a>,
        local: &Local,
        initial: &Expression<'a>,
    ) -> Option<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>> {
        // The writer registered its unread synthetic starter before replacing
        // the declaration span with the original binding. The actual source
        // binding plus that starter receipt, not the name or null spelling,
        // authenticates the generated local that will receive a later value.
        let payload = local.ty.payload?;
        if local.inner
            || local.declared != Some(id.span)
            || self
                .checked
                .held_iterators
                .unset
                .get(&Site::of_oxc_span(initial.span()))
                != Some(&payload)
        {
            return None;
        }
        let projection = retained_projection(self.checked, self.roots, id.span, local.ty)?;
        super::synthesized_functions::exact_annotation(projection, local.ty, self.builder)
    }
}

impl<'a> VisitMut<'a> for LocalAnnotations<'a, '_> {
    fn visit_variable_declarator(&mut self, declarator: &mut VariableDeclarator<'a>) {
        if let BindingPattern::BindingIdentifier(id) = &declarator.id
            && declarator.type_annotation.is_none()
            && let Some(local) = self.locals.get(id.name.as_str())
            && field_needs_annotation(local.ty)
        {
            declarator.type_annotation = declarator
                .init
                .as_ref()
                .and_then(|initial| self.starter_projection(id, local, initial))
                .or_else(|| {
                    // A generated local has no authored declaration to
                    // authenticate a stored-source projection. Render its
                    // checked carrier with the shared generated-type writer;
                    // a source local keeps its unchanged starter path.
                    if id.span.start < self.base {
                        return None;
                    }
                    let signature = ParameterSignature {
                        ty: local.ty,
                        stable_reference: false,
                        never: false,
                    };
                    super::synthesized_functions::annotation(
                        &signature,
                        self.builder,
                        Some(self.names),
                    )
                });
        }
        walk_mut::walk_variable_declarator(self, declarator);
    }
}

/// Removes the generators that nothing names any more. Why not only those with a class: the checker
/// discards a function that is never called, and with it the variable that held the iterator.
fn without_unnamed<'a>(program: &mut Program<'a>, scoping: Scoping) -> Scoping {
    fn generator<'p, 'a>(statement: &'p Statement<'a>) -> Option<&'p Function<'a>> {
        match statement {
            Statement::FunctionDeclaration(function) if function.generator => Some(function),
            _ => None,
        }
    }
    if !program.body.iter().any(|one| generator(one).is_some()) {
        return scoping;
    }
    // Why not the scoping given: it still counts the references of the functions removed since.
    let scoping = generator_loops::rebuilt(program);
    let before = program.body.len();
    program.body.retain(|statement| {
        generator(statement)
            .and_then(|function| function.id.as_ref())
            .and_then(|id| id.symbol_id.get())
            .is_none_or(|symbol| scoping.get_resolved_references(symbol).next().is_some())
    });
    if program.body.len() == before {
        return scoping;
    }
    generator_loops::rebuilt(program)
}

/// Records what the lowering reads for a class of the text.
fn record(
    checked: &mut CheckedSource,
    (declaration, steps): (&oxc_ast::ast::Class<'_>, Option<&oxc_ast::ast::Class<'_>>),
    class: &Class,
    iterator: &Iterator,
    made: &[Call],
    discriminants: &mut HashMap<SourceSpan, bool>,
) {
    let shape = ShapeId(
        declaration
            .id
            .as_ref()
            .expect("the class has a name")
            .span
            .start,
    );
    let mut fields: HashMap<&str, FieldId> = HashMap::default();
    let mut constructor = 0;
    // The start of the name of each method, and its parameter.
    let mut methods: HashMap<&str, (u32, Option<Span>)> = HashMap::default();
    for element in &declaration.body.body {
        match element {
            ClassElement::PropertyDefinition(field) => {
                let PropertyKey::StaticIdentifier(key) = &field.key else {
                    unreachable!("the fields of the class are plain names")
                };
                let start = key.span.start;
                let position = class
                    .fields
                    .iter()
                    .position(|(field, _, _)| key.name == field.as_str())
                    .expect("the class declares its own fields");
                let (name, ty, _) = &class.fields[position];
                fields.insert(name, FieldId(start));
                checked
                    .object_facts
                    .field_types
                    .insert(SourceOffset(start), *ty);
            }
            ClassElement::MethodDefinition(method) => {
                if method.kind == MethodDefinitionKind::Constructor {
                    constructor = method.key.span().start;
                    if let Some(owner) = class.owner.filter(|owner| owner.stored_receiver) {
                        let given = method.value.params.items[0].pattern.span();
                        let site = Site::synthetic(given.start, given.end);
                        let ty = ValueType::object(owner.class);
                        checked.locals.local_types.insert(site, ty);
                    }
                } else if let PropertyKey::StaticIdentifier(key) = &method.key {
                    let parameter = method.value.params.items.first();
                    let parameter = parameter.map(|parameter| parameter.pattern.span());
                    methods.insert(key.name.as_str(), (key.span.start, parameter));
                }
            }
            _ => {}
        }
    }
    for local in &class.locals {
        if let Some(declared) = local.declared
            && !local.inner
        {
            let site = Site::synthetic(declared.start, declared.end);
            checked.locals.local_types.insert(site, local.ty);
        }
    }
    let steps = steps.map(|steps| {
        let Some(ClassElement::MethodDefinition(method)) = steps.body.body.first() else {
            unreachable!("the class of the steps has one method")
        };
        method.as_ref()
    });
    let consumed = class.consumed.iter();
    // Each call of these goes on where the generator stopped.
    let resumes = steps.map(|steps| steps.key.span().start);
    let next = methods["next"].0;
    checked
        .resumed_functions
        .extend(std::iter::once(next).chain(resumes).map(FunctionId));
    let mut members = Members {
        checked,
        discriminants,
        tests: false,
        consumed: consumed
            .flat_map(|one| {
                let names = [one.variable.as_str(), one.result.as_str()];
                names.map(|name| (name, &one.iterator))
            })
            .collect(),
        fields: &fields,
        locals: class
            .locals
            .iter()
            .map(|local| (local.name.as_str(), local))
            .collect(),
        iterator,
        methods: &methods,
        holder: steps.and_then(|steps| {
            let holder = steps.value.params.items.first()?;
            holder.pattern.get_identifier_name()
        }),
        shape,
        steps: steps
            .zip(class.owner)
            .map(|(steps, owner)| (steps.key.span().start, owner)),
    };
    members.visit_class(declaration);
    if let Some(steps) = steps {
        members.visit_method_definition(steps);
        let given = steps.value.params.items.iter();
        let types = [Some(ValueType::object(shape)), iterator.sent];
        let mut parameters = std::vec::Vec::new();
        for (given, ty) in given.zip(types.into_iter().flatten()) {
            let span = given.pattern.span();
            let site = Site::synthetic(span.start, span.end);
            checked.locals.local_types.insert(site, ty);
            parameters.push(ParameterSignature {
                ty,
                stable_reference: false,
                never: false,
            });
        }
        checked.project_calls.method_signatures.insert(
            SourceOffset(steps.key.span().start),
            MethodSignature {
                parameters,
                return_kind: ReturnKind::Value(ValueType::view(iterator.result)),
                never: false,
            },
        );
    }
    if let Some(owner) = class
        .owner
        .filter(|owner| owner.behaviour && !owner.stored_receiver)
    {
        let of_behaviours = &mut checked.held_iterators.of_behaviours;
        of_behaviours.insert(shape, owner.class);
    }
    let objects = &mut checked.object_facts;
    objects.source_object_shapes.insert(shape);
    objects.source_constructed_shapes.insert(shape);
    objects.retained_object_shapes.insert(shape);
    let calls = &mut checked.project_calls;
    calls.constructor_signatures.insert(
        SourceOffset(constructor),
        MethodSignature {
            parameters: class.parameters.clone(),
            return_kind: ReturnKind::Void,
            never: false,
        },
    );
    let mut implemented = HashMap::default();
    for (name, member, parameter) in [
        ("next", Some(iterator.next), iterator.sent),
        ("return", iterator.close, Some(iterator.returned)),
        ("throw", iterator.throw, Some(ERROR)),
    ] {
        let Some(member) = member else {
            continue;
        };
        let (method, given) = methods[name];
        if let (Some(ty), Some(given)) = (parameter, given) {
            let site = Site::synthetic(given.start, given.end);
            checked.locals.local_types.insert(site, ty);
        }
        implemented.insert(member, ViewTarget::Method(FunctionId(method)));
        let parameters = parameter.into_iter().map(|ty| ParameterSignature {
            ty,
            stable_reference: false,
            never: false,
        });
        calls.method_signatures.insert(
            SourceOffset(method),
            MethodSignature {
                parameters: parameters.collect(),
                return_kind: ReturnKind::Value(ValueType::view(iterator.result)),
                never: false,
            },
        );
    }
    for Call { written: call, .. } in made {
        objects
            .object_new_shapes
            .insert(InstancePosition::from_oxc(call.start), shape);
        calls.constructor_calls.insert(
            Site::of_oxc_new_span(Span::new(call.start, call.end)),
            FunctionId(constructor),
        );
        checked
            .view_facts
            .view_coercions
            .insert(*call, iterator.view);
    }
    checked
        .view_facts
        .views
        .get_mut(&iterator.view)
        .expect("the checker registered the view of the iterator")
        .implementations
        .insert(shape, implemented);
}

/// The facts of the nodes of the text: the fields read and written, the two results and the
/// variables the text declares for itself.
struct Members<'c> {
    checked: &'c mut CheckedSource,
    discriminants: &'c mut HashMap<SourceSpan, bool>,
    fields: &'c HashMap<&'c str, FieldId>,
    /// The variables that `next` loads and stores.
    locals: HashMap<&'c str, &'c Local>,
    iterator: &'c Iterator,
    /// Whether the walk is in the operand of `!`.
    tests: bool,
    /// The iterators that the steps run, by the variable that holds one and by the constant that
    /// holds its result.
    consumed: HashMap<&'c str, &'c Iterator>,
    /// The start of the name of each method of the class, and its parameter.
    methods: &'c HashMap<&'c str, (u32, Option<Span>)>,
    /// The parameter of the steps that holds the iterator, where another class runs them.
    holder: Option<Ident<'c>>,
    shape: ShapeId,
    /// The start of the name of the method of another class that runs the steps.
    steps: Option<(u32, Owner)>,
}

impl Members<'_> {
    /// Notes a start value that no read sees, in a place of the type `ty`.
    fn starts(&mut self, value: &Expression<'_>, ty: Option<ValueType>) {
        if let Expression::TSNonNullExpression(value) = value
            && let Some(payload) = ty.and_then(|ty| ty.payload)
        {
            self.checked
                .held_iterators
                .unset
                .insert(Site::of_oxc_span(value.span), payload);
        }
    }
}

impl<'a> Visit<'a> for Members<'_> {
    fn visit_assignment_expression(&mut self, assignment: &AssignmentExpression<'a>) {
        if let AssignmentTarget::StaticMemberExpression(member) = &assignment.left {
            let field = self.fields[member.property.name.as_str()];
            let ty = self
                .checked
                .object_facts
                .field_types
                .get(&SourceOffset(field.0))
                .copied();
            self.starts(&assignment.right, ty);
        }
        walk::walk_assignment_expression(self, assignment);
    }

    /// The text calls `this.next()` and the method that runs the steps.
    fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
        let Expression::StaticMemberExpression(member) = &call.callee else {
            unreachable!("the text calls methods alone")
        };
        if let Expression::Identifier(variable) = &member.object
            && let Some(iterator) = self.consumed.get(variable.name.as_str())
        {
            let span = InstanceSpan::from_oxc(call.span).expect("synthetic iterator next");
            let next = (iterator.view, iterator.next);
            self.checked.view_facts.view_calls.insert(span, next);
            return;
        }
        let calls = &mut self.checked.project_calls;
        let site = Site::of_oxc_call(call);
        let own = self.methods.get(member.property.name.as_str());
        match (own, self.steps) {
            (Some((method, _)), _) => {
                calls.method_calls.insert(site, FunctionId(*method));
            }
            (None, Some((steps, owner))) => {
                if !owner.stored_receiver {
                    calls.method_calls.insert(site, FunctionId(steps));
                } else {
                    let target = ObjectMethodTarget {
                        shape: owner.class,
                        method: steps,
                    };
                    calls
                        .object_method_calls
                        .insert(Site::of_oxc(member), target);
                    self.visit_expression(&member.object);
                }
            }
            (None, None) => unreachable!("the text calls methods that it declares"),
        }
    }

    fn visit_static_member_expression(&mut self, member: &StaticMemberExpression<'a>) {
        if matches!(&member.object, Expression::Identifier(name)
            if self.holder.is_some_and(|holder| holder == name.name))
        {
            let field = self.fields[member.property.name.as_str()];
            self.checked.object_facts.object_field_references.insert(
                InstancePosition::from_oxc(member.property.span.start),
                ObjectFieldTarget {
                    shape: self.shape,
                    field: field.0,
                },
            );
            return;
        }
        if let Expression::Identifier(result) = &member.object
            && let Some(iterator) = self.consumed.get(result.name.as_str())
        {
            let read = if self.tests {
                crate::check::variants::Read::Tag {
                    shape: iterator.finished,
                }
            } else {
                crate::check::variants::Read::Field {
                    shape: iterator.yielded,
                    field: iterator.value_field.0,
                }
            };
            let at = SourceOffset(member.property.span.start);
            let reads = &mut self.checked.view_facts.variant_reads;
            reads.insert(at, (read, false));
            return;
        }
        if !matches!(member.object, Expression::ThisExpression(_)) {
            // The one other member of the text is the length of an array that a loop iterates.
            if matches!(&member.object, Expression::Identifier(name)
                if self.locals.contains_key(name.name.as_str()))
            {
                self.checked
                    .arrays
                    .array_lengths
                    .insert(Site::of_oxc(member));
            }
            walk::walk_static_member_expression(self, member);
            return;
        }
        let field = self.fields[member.property.name.as_str()];
        self.checked
            .references
            .field_references
            .insert(Site::synthetic(member.span.start, member.span.end), field);
    }

    /// The text negates `done` of a result alone.
    fn visit_unary_expression(&mut self, unary: &UnaryExpression<'a>) {
        let around =
            std::mem::replace(&mut self.tests, unary.operator == UnaryOperator::LogicalNot);
        walk::walk_unary_expression(self, unary);
        self.tests = around;
    }

    fn visit_object_expression(&mut self, object: &ObjectExpression<'a>) {
        // The generated result construction has one BooleanLiteral: its done discriminant.
        // The value is a generated local, a supplied parameter, or void 0. Source holes
        // are filled later. Select the checked result arm from the same actual literal;
        // only a unique literal has an exact printable receipt.
        let mut discriminator = None;
        let mut unique = true;
        let mut finished = false;
        for property in &object.properties {
            if let ObjectPropertyKind::ObjectProperty(property) = property
                && let Expression::BooleanLiteral(done) = &property.value
            {
                finished |= done.value;
                unique &= discriminator.replace(done).is_none();
            }
        }
        let shape = if finished {
            self.iterator.finished
        } else {
            self.iterator.yielded
        };
        if unique && let Some(done) = discriminator {
            self.discriminants.insert(
                SourceSpan {
                    start: done.span.start,
                    end: done.span.end,
                },
                finished,
            );
        }
        self.checked
            .object_facts
            .record_literals
            .insert(Site::of_oxc_span(object.span), shape);
        self.checked.view_facts.view_coercions.insert(
            SourceSpan {
                start: object.span.start,
                end: object.span.end,
            },
            self.iterator.result,
        );
        walk::walk_object_expression(self, object);
    }

    fn visit_variable_declarator(&mut self, declarator: &VariableDeclarator<'a>) {
        if let BindingPattern::BindingIdentifier(id) = &declarator.id {
            let local = self.locals.get(id.name.as_str()).copied();
            if let (Some(start), Some(local)) = (&declarator.init, local)
                && !local.inner
            {
                self.starts(start, Some(local.ty));
            }
            let ty = match (local, &declarator.init) {
                // One of the body takes the span of its declaration.
                (Some(local), _) => local.declared.is_none().then_some(local.ty),
                (None, Some(Expression::StaticMemberExpression(_))) => {
                    Some(ValueType::plain(ScalarKind::Number))
                }
                (None, Some(Expression::BinaryExpression(_))) => {
                    Some(ValueType::plain(ScalarKind::Number))
                }
                (None, Some(Expression::CallExpression(_))) => {
                    let iterator = self.consumed[id.name.as_str()];
                    Some(ValueType::view(iterator.result))
                }
                (None, Some(_)) => Some(self.iterator.value),
                (None, None) => None,
            };
            if let Some(ty) = ty {
                self.checked
                    .locals
                    .local_types
                    .insert(Site::synthetic(id.span.start, id.span.end), ty);
            }
        }
        walk::walk_variable_declarator(self, declarator);
    }
}

/// Puts the nodes of the source in the place of the names that stand for them.
struct Fill<'a> {
    holes: HashMap<String, Hole<'a>>,
    /// The span of the declaration of each variable of a body, by its name in the class.
    spans: HashMap<String, Span>,
}

impl<'a> VisitMut<'a> for Fill<'a> {
    fn visit_statement(&mut self, statement: &mut Statement<'a>) {
        if let Statement::ExpressionStatement(expression) = statement
            && let Expression::Identifier(name) = &expression.expression
            && let Some(Hole::Statement(node)) = self.holes.remove(name.name.as_str())
        {
            *statement = node;
            return;
        }
        walk_mut::walk_statement(self, statement);
    }

    fn visit_expression(&mut self, expression: &mut Expression<'a>) {
        if let Expression::Identifier(name) = expression
            && let Some(Hole::Expression(node)) = self.holes.remove(name.name.as_str())
        {
            *expression = node;
            return;
        }
        walk_mut::walk_expression(self, expression);
    }

    fn visit_method_definition(&mut self, method: &mut MethodDefinition<'a>) {
        if let Some(last) = method.value.params.items.last()
            && let BindingPattern::BindingIdentifier(name) = &last.pattern
            && let Some(Hole::Parameters(mut node)) = self.holes.remove(name.name.as_str())
        {
            method.value.params.items.pop();
            method.value.params.items.append(&mut node.items);
        }
        walk_mut::walk_method_definition(self, method);
    }

    fn visit_catch_clause(&mut self, clause: &mut CatchClause<'a>) {
        if let Some(CatchParameter {
            pattern: BindingPattern::BindingIdentifier(name),
            ..
        }) = &clause.param
            && let Some(Hole::Caught(node)) = self.holes.remove(name.name.as_str())
        {
            clause.param = Some(node);
        }
        walk_mut::walk_catch_clause(self, clause);
    }

    fn visit_binding_identifier(&mut self, id: &mut BindingIdentifier<'a>) {
        if let Some(span) = self.spans.get(id.name.as_str()) {
            id.span = *span;
        }
    }
}

/// Reads the value that `next` is given where a `yield` was the value (`generator_received`): the
/// step after a `yield` starts there, and the call that runs it is the one that was given it.
struct Received<'x, 'a> {
    allocator: &'a Allocator,
    checked: &'x CheckedSource,
    sent: &'x str,
}

impl<'a> VisitMut<'a> for Received<'_, 'a> {
    fn visit_expression(&mut self, expression: &mut Expression<'a>) {
        if let Expression::UnaryExpression(value) = expression
            && value.operator == UnaryOperator::Void
            && let span = value.span
            && !span.is_empty()
            && let received = &self.checked.project_calls.received_values
            && received.contains(&InstancePosition::from_oxc(span.start))
        {
            let builder = oxc_ast::builder::AstBuilder::new(self.allocator);
            let sent: &'a str = self.allocator.alloc_str(self.sent);
            *expression = Expression::new_identifier(span, sent, &builder);
            return;
        }
        walk_mut::walk_expression(self, expression);
    }
}

/// A held class implements the checked resumption protocol. In particular
/// it need not expose the iterator symbol of the original library interface.
struct HolderTypes<'c, 'a> {
    allocator: &'a Allocator,
    checked: &'c CheckedSource,
    names: &'c super::synthesized_functions::NominalNames<'c>,
    rewritten: &'c mut bool,
}

impl<'a> HolderTypes<'_, 'a> {
    fn project(
        &mut self,
        ty: ValueType,
        annotation: &mut Option<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>>,
    ) {
        if annotation.is_some()
            && let Some(PayloadKind::View(view)) = ty.payload
            && self
                .names
                .views
                .is_some_and(|views| views.contains_key(&view.0))
        {
            let builder = AstBuilder::new(self.allocator);
            if let Some(ty) =
                super::synthesized_functions::value_type(ty, &builder, Some(self.names))
            {
                *annotation = Some(TSTypeAnnotation::boxed(SPAN, ty, &builder));
                *self.rewritten = true;
            }
        }
    }
}

impl<'a> VisitMut<'a> for HolderTypes<'_, 'a> {
    fn visit_function(&mut self, function: &mut Function<'a>, flags: oxc_semantic::ScopeFlags) {
        if let Some(id) = &function.id
            && let Some(signature) = self
                .checked
                .project_calls
                .function_signatures
                .get(&SourceOffset(id.span.start))
            && signature.parameters.len() == function.params.items.len()
        {
            for (parameter, registered) in
                function.params.items.iter_mut().zip(&signature.parameters)
            {
                self.project(registered.ty, &mut parameter.type_annotation);
            }
        }
        walk_mut::walk_function(self, function, flags);
    }
    fn visit_variable_declarator(&mut self, declaration: &mut VariableDeclarator<'a>) {
        if declaration.type_annotation.is_some()
            && let BindingPattern::BindingIdentifier(name) = &declaration.id
            && let Some(ty) = local_type(self.checked, name.span)
        {
            self.project(ty, &mut declaration.type_annotation);
        }
        walk_mut::walk_variable_declarator(self, declaration);
    }
}

/// Makes each call that a variable holds the iterator of an instance of the class.
struct Calls<'c, 'a> {
    allocator: &'a Allocator,
    /// What `next` is given that nothing reads: it is evaluated, and `undefined` is given.
    unread: &'c HashSet<InstanceSpan>,
    /// With where the `new` stands and whether the class keeps the instance that the method is
    /// called on.
    classes: HashMap<SourceSpan, (SourceSpan, &'a str, bool)>,
}

impl<'a> VisitMut<'a> for Calls<'_, 'a> {
    fn visit_expression(&mut self, expression: &mut Expression<'a>) {
        walk_mut::walk_expression(self, expression);
        let span = expression.span();
        let source = SourceSpan {
            start: span.start,
            end: span.end,
        };
        if InstanceSpan::from_oxc(span).is_some_and(|key| self.unread.contains(&key)) {
            let builder = oxc_ast::builder::AstBuilder::new(self.allocator);
            let value = std::mem::replace(expression, Expression::new_null_literal(span, &builder));
            // Why an empty span: the facts of the value are found by its own.
            let at = Span::new(span.end, span.end);
            *expression =
                Expression::new_unary_expression(at, UnaryOperator::Void, value, &builder);
            return;
        }
        let Expression::CallExpression(call) = expression else {
            return;
        };
        let Some((written, class, instance)) = self.classes.get(&source) else {
            return;
        };
        let builder = oxc_ast::builder::AstBuilder::new(self.allocator);
        let callee = Expression::new_identifier(call.callee.span(), *class, &builder);
        let called = std::mem::replace(&mut call.callee, callee.clone_in(self.allocator));
        let mut arguments = std::mem::replace(
            &mut call.arguments,
            oxc_allocator::Vec::new_in(&self.allocator),
        );
        if *instance && let Expression::StaticMemberExpression(member) = called {
            arguments.insert(0, Argument::from(member.unbox().object));
        }
        *expression = Expression::new_new_expression(
            Span::new(written.start, written.end),
            callee,
            None,
            arguments,
            &builder,
        );
    }
}

/// A part of the text of a step.
enum Piece {
    Text(String),
    /// The declaration of a variable, by its position in `Cut::kept`, with its value if it is
    /// given one.
    Declared(usize, Option<String>),
    /// Goes to a step where the test, an expression in the text, is false.
    Unless(String, usize),
    /// The state from which the step is resumed next, and the variables it needs, are stored.
    Suspend(usize),
}

#[derive(Default)]
struct Step {
    pieces: std::vec::Vec<Piece>,
    /// The variables the step names, by their position in `Cut::kept`.
    names: HashSet<usize>,
    /// Those of them it writes.
    writes: HashSet<usize>,
    /// Those of them it declares before it names them otherwise.
    declares: HashSet<usize>,
    /// The steps its statements jump to.
    jumps: HashSet<usize>,
    /// The step that runs after its last statement, where that is reached.
    next: Option<usize>,
    /// The step in which the next call of `next` goes on, where this one ends in a `yield`.
    suspended: Option<usize>,
    /// The innermost region whose loop runs it, unless the loop of `next` does.
    region: Option<usize>,
    /// Whether it is the `exit` of a region, which no jump goes to.
    exit: bool,
}

/// A `try` with a `yield` in it: its steps run in a loop of their own inside a `try` of `next`, so
/// an exception of one of them is caught where the source catches it. A `try` with a `catch` and a
/// `finally` is one region in another. A jump out of the region leaves its loop with the state it
/// goes to.
struct Region {
    parent: Option<usize>,
    /// The step in the `catch` or the `finally` of the `try`.
    exit: usize,
    kind: RegionKind,
}

enum RegionKind {
    /// With the name that stands for the parameter of the `catch`. Why its statements up to the
    /// first `yield` are no steps of the loop: a caught value can be read in its clause alone.
    Catch(Option<String>),
    /// Why a `yield` in it is refused: the statement that suspends would have to leave the
    /// `finally` that a `return` or an exception is waiting for.
    Finally,
}

/// A variable that outlives a step.
struct Local {
    /// Its name in the class.
    name: String,
    /// The span of its declaration, unless the class has it for itself.
    declared: Option<Span>,
    ty: ValueType,
    /// Whether the step that declares it is the only one that names it. It is a variable of that
    /// step then, with the facts the checker has for its declaration.
    inner: bool,
}

/// Where a `break` and a `continue` of a statement that holds a `yield` go.
struct Exit {
    labels: std::vec::Vec<String>,
    /// Whether a `break` without a label leaves it: a labeled block is left by its label alone.
    looped: bool,
    leave: usize,
    again: Option<usize>,
}

/// What the steps of a class load and store.
struct Resumed {
    /// The variable that says whether `return` or `throw` resumes the call, where one does.
    mode: Option<String>,
    /// The steps where `return` runs a `finally`, and those where `throw` runs a `catch` or a
    /// `finally`. At every other one they finish the iterator and nothing of the body runs.
    closed: std::vec::Vec<usize>,
    caught: std::vec::Vec<usize>,
    first: usize,
    /// The parameters that the first step needs.
    started: std::collections::BTreeSet<usize>,
    /// The variables that each step needs in which a call goes on.
    needs: HashMap<usize, std::collections::BTreeSet<usize>>,
    /// Those of them that are loaded in front of the steps.
    common: std::collections::BTreeSet<usize>,
    /// The variables that a call may have written at each step.
    written: HashMap<usize, HashSet<usize>>,
}

/// The text of the class of one generator, with what the facts of its nodes need.
struct Class {
    name: String,
    text: String,
    /// The class whose method the steps are.
    owner: Option<Owner>,
    /// Each field's name, checked carrier, and whether its starter needs an annotation.
    fields: std::vec::Vec<(String, ValueType, bool)>,
    field_sources: HashMap<String, Span>,
    exact_new_fields: Option<ExactLayoutReason>,
    parameters: std::vec::Vec<ParameterSignature>,
    locals: std::vec::Vec<Local>,
    consumed: std::vec::Vec<Consumed>,
    /// `Cut::marks`.
    marks: std::vec::Vec<SourceSpan>,
}

/// An iterator that a loop with a `yield` in it runs.
struct Consumed {
    /// The variable that holds it.
    variable: String,
    /// The constant that each pass keeps the result of its `next()` in.
    result: String,
    iterator: Iterator,
}

/// Newly proved actual source homes share the same generated field gate.
/// The previous receiverless paths have no additional obligation.
#[derive(Clone, Copy)]
enum ExactLayoutReason {
    RecordReceiver,
    LocalEvaluation,
}

impl ExactLayoutReason {
    fn diagnostic(self) -> &'static str {
        match self {
            Self::RecordReceiver => {
                "a newly proved record callable home requires exact printable held storage types"
            }
            Self::LocalEvaluation => {
                "a newly proved local class evaluation requires exact printable held storage types"
            }
        }
    }
}

struct ExactHeldLayout<'s> {
    scoping: &'s Scoping,
    checked: &'s CheckedSource,
    found: Option<ExactLayoutReason>,
}

impl<'a> Visit<'a> for ExactHeldLayout<'_> {
    fn visit_object_property(&mut self, property: &ObjectProperty<'a>) {
        if self.found.is_some() {
            return;
        }
        if self
            .checked
            .accessors
            .literal_methods
            .contains_key(&SourceOffset(property.key.span().start))
            && typeudon_frontend_registration::held_body::record_callable_home(
                property,
                self.scoping,
                &std::collections::HashSet::new(),
            )
            .is_some_and(|home| home.reads_own_receiver)
        {
            self.found = Some(ExactLayoutReason::RecordReceiver);
        } else {
            walk::walk_object_property(self, property);
        }
    }

    fn visit_variable_declarator(&mut self, declaration: &VariableDeclarator<'a>) {
        if self.found.is_some() {
            return;
        }
        if let BindingPattern::BindingIdentifier(id) = &declaration.id
            && self
                .checked
                .locals
                .local_evaluation_environments
                .contains_key(&Site::synthetic(id.span.start, id.span.end))
        {
            self.found = Some(ExactLayoutReason::LocalEvaluation);
        } else {
            walk::walk_variable_declarator(self, declaration);
        }
    }
}

struct Cut<'s, 'a> {
    allocator: &'a Allocator,
    scoping: &'s Scoping,
    checked: &'s CheckedSource,
    exact_new_fields: Option<ExactLayoutReason>,
    number: usize,
    holes: &'s mut std::vec::Vec<Hole<'a>>,
    /// The first of them that is of this generator.
    first_hole: usize,
    /// The variables that outlive a step.
    kept: std::vec::Vec<Local>,
    names: HashMap<SymbolId, &'a str>,
    /// The position in `kept` of each variable of the body.
    positions: HashMap<SymbolId, usize>,
    steps: std::vec::Vec<Step>,
    /// The steps in the order they are written.
    order: std::vec::Vec<usize>,
    /// Whether the end of the step that is being written is not reached.
    left: bool,
    exits: std::vec::Vec<Exit>,
    regions: std::vec::Vec<Region>,
    /// The region whose loop runs the step that is being written.
    region: Option<usize>,
    /// The variable that says that `next` returns for a `yield`, which runs no `finally`.
    suspended: Option<String>,
    /// The step after the last one, where the body has ended.
    end: usize,
    /// The type of the value of a finished result.
    returns: ValueType,
    /// The variable that a `return` with a value writes, once there is one.
    returned: Option<String>,
    /// Whether a `finally` may cancel a `return` that has written it, so that an end without a
    /// value has to write `undefined`.
    cancels: bool,
    /// The parameter of `next`, where it has one.
    sent: Option<String>,
    /// Whether the class has `return` and `throw`.
    closes: bool,
    throws: bool,
    supported: bool,
    /// The loops of steps that a jump names, by their region.
    labeled: HashSet<Option<usize>>,
    /// The class whose method the steps are, and what they name the iterator by.
    owner: Option<Owner>,
    holder: String,
    consumed: std::vec::Vec<Consumed>,
    /// Where the marks of `mark` stand.
    marks: std::vec::Vec<SourceSpan>,
}

impl Class {
    fn write<'a>(
        (allocator, scoping, checked): (&'a Allocator, &Scoping, &CheckedSource),
        number: usize,
        (mut function, (named, owner), iterator): (
            Function<'a>,
            (String, Option<Owner>),
            &Iterator,
        ),
        holes: &mut std::vec::Vec<Hole<'a>>,
    ) -> Option<Self> {
        let mut body = function.body.take()?.unbox();
        let sent = format!("{PREFIX}{number}_sent");
        if iterator.sent.is_some() {
            Received {
                allocator,
                checked,
                sent: &sent,
            }
            .visit_function_body(&mut body);
        }
        let mut exact_layout = ExactHeldLayout {
            scoping,
            checked,
            found: None,
        };
        if !checked.accessors.literal_methods.is_empty()
            || !checked.locals.local_evaluation_environments.is_empty()
        {
            exact_layout.visit_function_body(&body);
        }
        let mut cut = Cut {
            allocator,
            scoping,
            checked,
            exact_new_fields: exact_layout.found,
            number,
            first_hole: holes.len(),
            holes,
            kept: std::vec::Vec::new(),
            names: HashMap::default(),
            positions: HashMap::default(),
            steps: std::vec::Vec::new(),
            order: std::vec::Vec::new(),
            left: false,
            exits: std::vec::Vec::new(),
            regions: std::vec::Vec::new(),
            region: None,
            suspended: None,
            end: 0,
            returns: iterator.returned,
            returned: None,
            sent: iterator.sent.map(|_| sent),
            closes: iterator.close.is_some(),
            throws: iterator.throw.is_some(),
            consumed: std::vec::Vec::new(),
            marks: std::vec::Vec::new(),
            cancels: false,
            supported: true,
            labeled: HashSet::default(),
            holder: match owner {
                Some(_) => format!("{PREFIX}{number}{HOLDER}"),
                None => "this".to_owned(),
            },
            owner,
        };
        let mut parameters = std::vec::Vec::new();
        for parameter in &function.params.items {
            let BindingPattern::BindingIdentifier(id) = &parameter.pattern else {
                return None;
            };
            parameters.push((id.name.to_string(), local_type(cut.checked, id.span)?));
            cut.keep(id);
        }
        // Why the names first: a statement may name a variable that a later one declares, in a
        // loop, and it is moved with the name the class gives it.
        for statement in &body.statements {
            cut.declared(statement);
        }
        let start = cut.step();
        cut.end = cut.step();
        cut.start(start);
        cut.cancels = cancels_returns(&body, cut.closes);
        for statement in body.statements {
            cut.statement(statement, std::vec::Vec::new());
        }
        if cut.cancels && !cut.left {
            let returned = cut.returned();
            cut.write(&format!("{returned} = void 0; "));
        }
        let end = cut.end;
        cut.start(end);
        if !cut.supported {
            return None;
        }
        let name = format!("{PREFIX}{number}_{named}");
        let given = cut.hole(Hole::Parameters(function.params));
        cut.class(name, &parameters, &given)
    }
}

impl<'a> Cut<'_, 'a> {
    fn keep(&mut self, id: &BindingIdentifier<'a>) {
        let (Some(symbol), Some(ty)) = (id.symbol_id.get(), local_type(self.checked, id.span))
        else {
            self.supported = false;
            return;
        };
        let name = self.local(id.name.as_str(), Some(id.span), ty);
        self.positions.insert(symbol, self.kept.len() - 1);
        self.names.insert(symbol, self.allocator.alloc_str(&name));
    }

    /// A class local that no authored declaration owns. `LocalAnnotations`
    /// prints its checked carrier through the shared generated-type writer
    /// when `declared` is none.
    fn local(&mut self, name: &str, declared: Option<Span>, ty: ValueType) -> String {
        let name = format!("{PREFIX}{}_l{}_{name}", self.number, self.kept.len());
        self.kept.push(Local {
            name: name.clone(),
            declared,
            ty,
            inner: false,
        });
        name
    }

    /// Finds the variables declared beside a `yield`, in the scopes that the steps open.
    fn declared(&mut self, statement: &Statement<'a>) {
        match statement {
            Statement::VariableDeclaration(declaration) => self.declare(declaration),
            _ if !holds_yield(statement) => {}
            Statement::BlockStatement(block) => {
                for statement in &block.body {
                    self.declared(statement);
                }
            }
            Statement::IfStatement(choice) => {
                self.declared(&choice.consequent);
                if let Some(alternate) = &choice.alternate {
                    self.declared(alternate);
                }
            }
            Statement::WhileStatement(looped) => self.declared(&looped.body),
            Statement::DoWhileStatement(looped) => self.declared(&looped.body),
            Statement::ForStatement(looped) => {
                if let Some(ForStatementInit::VariableDeclaration(declaration)) = &looped.init {
                    self.declare(declaration);
                }
                self.declared(&looped.body);
            }
            Statement::ForOfStatement(looped) => {
                if let ForStatementLeft::VariableDeclaration(declaration) = &looped.left {
                    self.declare(declaration);
                }
                self.declared(&looped.body);
            }
            Statement::SwitchStatement(choice) => {
                for statement in choice.cases.iter().flat_map(|case| &case.consequent) {
                    self.declared(statement);
                }
            }
            Statement::LabeledStatement(labeled) => self.declared(&labeled.body),
            Statement::TryStatement(guarded) => {
                for statement in &guarded.block.body {
                    self.declared(statement);
                }
                if let Some(handler) = &guarded.handler
                    && handler.body.body.iter().any(holds_yield)
                {
                    for statement in &handler.body.body {
                        self.declared(statement);
                    }
                }
            }
            _ => {}
        }
    }

    fn declare(&mut self, declaration: &VariableDeclaration<'a>) {
        struct Bound<'b, 's, 'a>(&'b mut Cut<'s, 'a>);
        impl<'a> Visit<'a> for Bound<'_, '_, 'a> {
            fn visit_binding_identifier(&mut self, id: &BindingIdentifier<'a>) {
                self.0.keep(id);
            }
            fn visit_expression(&mut self, _: &Expression<'a>) {}
        }
        for declarator in &declaration.declarations {
            Bound(self).visit_binding_pattern(&declarator.id);
        }
    }

    fn step(&mut self) -> usize {
        self.steps.push(Step::default());
        self.steps.len() - 1
    }

    fn current(&mut self) -> &mut Step {
        let current = *self.order.last().expect("the first step was started");
        &mut self.steps[current]
    }

    fn write(&mut self, text: &str) {
        self.current().pieces.push(Piece::Text(text.to_owned()));
    }

    /// Starts writing `step`, which the step before runs into.
    fn start(&mut self, step: usize) {
        if !self.order.is_empty() {
            self.jump(step);
        }
        self.order.push(step);
        self.steps[step].region = self.region;
        self.left = false;
    }

    fn jump(&mut self, step: usize) {
        if !self.left {
            self.current().next = Some(step);
            self.left = true;
        }
    }

    fn hole(&mut self, node: Hole<'a>) -> String {
        self.holes.push(node);
        format!("{HOLE}{}", self.holes.len() - 1)
    }

    /// Notes the variables `node` names and gives them, and its labels, their names in the class.
    fn renamed(&mut self, node: &mut Hole<'a>) {
        struct Reads<'r> {
            scoping: &'r Scoping,
            positions: &'r HashMap<SymbolId, usize>,
            found: HashSet<usize>,
            written: HashSet<usize>,
            /// Whether an access throws, which only a comment that silences the check lets
            /// through: a write to a constant, or an access before the declaration.
            throws: bool,
        }
        impl<'a> Visit<'a> for Reads<'_> {
            fn visit_identifier_reference(&mut self, id: &IdentifierReference<'a>) {
                if let Some(reference) = id.reference_id.get()
                    && let reference = self.scoping.get_reference(reference)
                    && let Some(symbol) = reference.symbol_id()
                    && let Some(&position) = self.positions.get(&symbol)
                {
                    self.found.insert(position);
                    if reference.is_write() {
                        self.written.insert(position);
                        self.throws |= self.scoping.symbol_flags(symbol).is_const_variable();
                    }
                    self.throws |= id.span.start < self.scoping.symbol_span(symbol).start;
                }
            }
        }
        let mut reads = Reads {
            scoping: self.scoping,
            positions: &self.positions,
            found: HashSet::default(),
            written: HashSet::default(),
            throws: false,
        };
        let mut rename = Rename {
            allocator: self.allocator,
            scoping: self.scoping,
            names: &self.names,
            number: self.number,
        };
        match node {
            Hole::Statement(statement) => {
                reads.visit_statement(statement);
                rename.visit_statement(statement);
            }
            Hole::Expression(expression) => {
                reads.visit_expression(expression);
                rename.visit_expression(expression);
            }
            Hole::Parameters(_) | Hole::Caught(_) => {}
        }
        self.supported &= !reads.throws;
        let (found, written) = (reads.found, reads.written);
        self.current().names.extend(found);
        self.current().writes.extend(written);
    }

    fn moved(&mut self, mut node: Hole<'a>) -> String {
        self.renamed(&mut node);
        self.hole(node)
    }

    fn expression(&mut self, expression: Expression<'a>) -> String {
        self.moved(Hole::Expression(expression))
    }

    /// Goes to `step` where `test` is false.
    fn unless(&mut self, test: Expression<'a>, step: usize) {
        // Why a literal needs no test: the end of `while (true)` is not reached from its head.
        if matches!(&test, Expression::BooleanLiteral(literal) if literal.value) {
            return;
        }
        let test = self.expression(test);
        self.current().pieces.push(Piece::Unless(test, step));
    }

    fn statement(&mut self, statement: Statement<'a>, labels: std::vec::Vec<String>) {
        if self.left {
            return;
        }
        if !holds_yield(&statement) {
            match statement {
                Statement::VariableDeclaration(declaration) => {
                    self.declaration(declaration.unbox());
                }
                Statement::EmptyStatement(_) => {}
                other => self.whole(other),
            }
            return;
        }
        match statement {
            Statement::ExpressionStatement(expression) => {
                let mut expression = expression.unbox().expression;
                while let Expression::ParenthesizedExpression(inner) = expression {
                    expression = inner.unbox().expression;
                }
                let Expression::YieldExpression(yielded) = expression else {
                    self.supported = false;
                    return;
                };
                let value = match yielded.unbox().argument {
                    Some(argument) => self.expression(argument),
                    None => "void 0".to_owned(),
                };
                self.suspend(&value);
            }
            Statement::BlockStatement(block) => {
                for statement in block.unbox().body {
                    self.statement(statement, std::vec::Vec::new());
                }
            }
            Statement::IfStatement(choice) => {
                let choice = choice.unbox();
                let (otherwise, after) = (self.step(), self.step());
                self.unless(choice.test, otherwise);
                self.statement(choice.consequent, std::vec::Vec::new());
                if let Some(alternate) = choice.alternate {
                    self.jump(after);
                    self.start(otherwise);
                    self.statement(alternate, std::vec::Vec::new());
                    self.start(after);
                } else {
                    self.start(otherwise);
                }
            }
            Statement::LabeledStatement(labeled) => {
                let labeled = labeled.unbox();
                let mut labels = labels;
                // As the jumps to it are renamed with the statements that hold them.
                labels.push(format!("{PREFIX}{}_l_{}", self.number, labeled.label.name));
                if matches!(
                    labeled.body,
                    Statement::LabeledStatement(_)
                        | Statement::WhileStatement(_)
                        | Statement::DoWhileStatement(_)
                        | Statement::ForStatement(_)
                        | Statement::ForOfStatement(_)
                ) {
                    self.statement(labeled.body, labels);
                    return;
                }
                let leave = self.step();
                self.exits.push(Exit {
                    labels,
                    looped: false,
                    leave,
                    again: None,
                });
                self.statement(labeled.body, std::vec::Vec::new());
                self.exits.pop();
                self.start(leave);
            }
            Statement::WhileStatement(looped) => {
                let looped = looped.unbox();
                let (head, after) = (self.step(), self.step());
                self.start(head);
                self.unless(looped.test, after);
                self.looped(looped.body, labels, after, head);
                self.jump(head);
                self.start(after);
            }
            Statement::DoWhileStatement(looped) => {
                let looped = looped.unbox();
                let (body, test, after) = (self.step(), self.step(), self.step());
                self.start(body);
                self.looped(looped.body, labels, after, test);
                self.start(test);
                self.unless(looped.test, after);
                self.jump(body);
                self.start(after);
            }
            Statement::ForStatement(looped) => {
                let looped = looped.unbox();
                match looped.init {
                    Some(ForStatementInit::VariableDeclaration(declaration)) => {
                        self.declaration(declaration.unbox());
                    }
                    Some(other) => self.effect(other.into_expression()),
                    None => {}
                }
                let (head, update, after) = (self.step(), self.step(), self.step());
                self.start(head);
                if let Some(test) = looped.test {
                    self.unless(test, after);
                }
                self.looped(looped.body, labels, after, update);
                self.start(update);
                if let Some(expression) = looped.update {
                    self.effect(expression);
                }
                self.jump(head);
                self.start(after);
            }
            Statement::ForOfStatement(looped) => self.for_of(looped.unbox(), labels),
            Statement::SwitchStatement(choice) => self.switch(choice.unbox()),
            Statement::TryStatement(guarded) => self.guarded(guarded.unbox()),
            _ => self.supported = false,
        }
    }

    fn guarded(&mut self, guarded: TryStatement<'a>) {
        let after = self.step();
        let outer = self.region;
        // Why a mark: the jump is written as one to a step, which ends the `try` as its end does,
        // while the checker took it straight to where it leads.
        let jumped = std::iter::once(&guarded.block)
            .chain(guarded.handler.as_ref().map(|handler| &handler.body))
            .flat_map(|block| completions::of_statements(&block.body).exits)
            .any(|exit| match exit.kind {
                ExitKind::Break | ExitKind::Continue => true,
                ExitKind::Return => false,
            });
        // Why these: the body of a `catch` with a `yield` is written outside its `try`, while the
        // checker takes a throw out of a `try` with a `catch` alone past every store of the two.
        let thrown = handler_outside(&guarded.block);
        let thrown_on = thrown
            || guarded
                .handler
                .as_ref()
                .is_some_and(|handler| handler_outside(&handler.body));
        let finally = guarded.finalizer.map(|mut finalizer| {
            if thrown_on {
                let mark = self.mark(finalizer.span, SuspensionMark::ThrownInto);
                finalizer.body.insert(0, mark);
            }
            if jumped {
                let mark = self.mark(finalizer.span, SuspensionMark::JumpedThrough);
                finalizer.body.push(mark);
            }
            let exit = self.step();
            self.enter(exit, RegionKind::Finally);
            (exit, finalizer)
        });
        let caught = guarded.handler.map(|handler| {
            let CatchClause {
                param, mut body, ..
            } = handler.unbox();
            if thrown {
                let mark = self.mark(body.span, SuspensionMark::ThrownInto);
                body.body.insert(0, mark);
            }
            let around = self.region;
            let exit = self.step();
            let param = param.map(|param| self.hole(Hole::Caught(param)));
            self.enter(exit, RegionKind::Catch(param));
            (around, exit, body)
        });
        let first = self.step();
        self.start(first);
        for statement in guarded.block.unbox().body {
            self.statement(statement, std::vec::Vec::new());
        }
        self.jump(after);
        if let Some((around, exit, body)) = caught {
            self.exit(around, exit);
            let body = body.unbox();
            if body.body.iter().any(holds_yield) {
                let mut inside = true;
                for statement in body.body {
                    if inside && holds_yield(&statement) && !self.left {
                        let rest = self.step();
                        self.start(rest);
                        inside = false;
                    }
                    self.statement(statement, std::vec::Vec::new());
                }
            } else {
                self.whole(Statement::BlockStatement(oxc_allocator::Box::new_in(
                    body,
                    &self.allocator,
                )));
            }
            self.jump(after);
        }
        if let Some((exit, finalizer)) = finally {
            self.exit(outer, exit);
            self.whole(Statement::BlockStatement(finalizer));
            // Where it ends, what the `finally` interrupted goes on.
            self.left = true;
        }
        self.region = outer;
        self.start(after);
    }

    /// A mark that stands at `span`.
    fn mark(&mut self, span: Span, mark: SuspensionMark) -> Statement<'a> {
        self.marks.push(SourceSpan {
            start: span.start,
            end: span.end,
        });
        Make {
            builder: &AstBuilder::new(self.allocator),
            allocator: self.allocator,
        }
        .mark(span, mark)
    }

    fn enter(&mut self, exit: usize, kind: RegionKind) {
        self.regions.push(Region {
            parent: self.region,
            exit,
            kind,
        });
        self.region = Some(self.regions.len() - 1);
    }

    /// Starts writing `exit`, whose jumps are to steps of the region `around` its own.
    fn exit(&mut self, around: Option<usize>, exit: usize) {
        self.left = true;
        self.region = around;
        self.start(exit);
        self.steps[exit].exit = true;
    }

    /// A loop over an array, as the array iterator of the language runs it: the length is read
    /// before each element, and an element is the one at the index.
    ///
    /// Why the test says more than the length: the index is kept in a field between two calls, and
    /// the proof that it is a position spans all steps of `next`, which the range analysis gives up
    /// on where there are many. The Int32 and its two bounds prove it beside the read. Why not a
    /// read that ends the loop at `undefined`: an element that is a hole would end it too.
    fn for_of(&mut self, looped: ForOfStatement<'a>, labels: std::vec::Vec<String>) {
        let subject = looped.right.span();
        let Some(subject) = InstanceSpan::from_oxc(subject) else {
            self.supported = false;
            return;
        };
        let element = loop_variable(&looped.left)
            .and_then(|id| self.positions.get(&id.symbol_id.get()?))
            .copied();
        let call = looped.right.without_parentheses().span();
        let Some(call) = InstanceSpan::from_oxc(call) else {
            self.supported = false;
            return;
        };
        let held = &self.checked.held_iterators;
        let iterator = held.calls.get(&call).or_else(|| held.loops.get(&call));
        if let (Some(&iterator), Some(element)) = (iterator, element) {
            self.iterated(&iterator, element, looped, labels);
            return;
        }
        let (Some(&array), Some(element)) = (held.iterated.get(&subject), element) else {
            self.supported = false;
            return;
        };
        let array = (self.kept.len(), self.local("array", None, array));
        let number = ValueType::plain(ScalarKind::Number);
        let index = (self.kept.len(), self.local("index", None, number));
        let value = self.expression(looped.right);
        self.write(&format!("{} = {value}; {} = 0; ", array.1, index.1));
        self.names_and_writes(&[array.0, index.0], &[array.0, index.0]);
        let (head, after) = (self.step(), self.step());
        self.start(head);
        let (array_name, index_name) = (&array.1, &index.1);
        let name = self.kept[element].name.clone();
        self.write(&format!("const {name}_at = {index_name} | 0; "));
        let test = format!("({name}_at >= 0 && {name}_at < {array_name}.length)");
        self.current().pieces.push(Piece::Unless(test, after));
        self.declares(element, Some(format!("{array_name}[{name}_at]")));
        self.write(&format!("{index_name} = {name}_at + 1; "));
        self.names_and_writes(&[array.0, index.0, element], &[index.0, element]);
        self.looped(looped.body, labels, after, head);
        self.jump(head);
        self.start(after);
    }

    /// A loop over an iterator that this one holds. It may be left at any step: where that shows,
    /// a `finally` around the loop closes the iterator (`Loops::close`).
    fn iterated(
        &mut self,
        iterator: &Iterator,
        element: usize,
        looped: ForOfStatement<'a>,
        labels: std::vec::Vec<String>,
    ) {
        let position = self.kept.len();
        let variable = self.local("iterator", None, ValueType::view(iterator.view));
        let value = self.expression(looped.right);
        self.write(&format!("{variable} = {value}; "));
        self.names_and_writes(&[position], &[position]);
        let (head, after) = (self.step(), self.step());
        self.start(head);
        let result = format!("{variable}_r");
        self.write(&format!("const {result} = {variable}.next(); "));
        let test = format!("(!{result}.done)");
        self.current().pieces.push(Piece::Unless(test, after));
        self.declares(element, Some(format!("{result}.value")));
        self.names_and_writes(&[position, element], &[element]);
        self.consumed.push(Consumed {
            variable,
            result,
            iterator: *iterator,
        });
        self.looped(looped.body, labels, after, head);
        self.jump(head);
        self.start(after);
    }

    fn declares(&mut self, position: usize, value: Option<String>) {
        let step = self.current();
        if !step.names.contains(&position) {
            step.declares.insert(position);
        }
        step.pieces.push(Piece::Declared(position, value));
    }

    /// Notes the variables that text of the class names, and those of them it writes.
    fn names_and_writes(&mut self, names: &[usize], writes: &[usize]) {
        let step = self.current();
        step.names.extend(names);
        step.writes.extend(writes);
    }

    /// The `switch` stays, to choose a case as it is written, and each case is a jump to the step
    /// that runs its statements.
    fn switch(&mut self, mut choice: SwitchStatement<'a>) {
        let after = self.step();
        let mut bodies = std::vec::Vec::new();
        for case in &mut choice.cases {
            let step = self.step();
            let mut chosen = oxc_allocator::Vec::new_in(&self.allocator);
            chosen.push(jump_to(self.allocator, self.number, step, None));
            bodies.push((step, std::mem::replace(&mut case.consequent, chosen)));
        }
        let chosen = choice.cases.iter().any(|case| case.test.is_none());
        let node = Hole::Statement(Statement::SwitchStatement(oxc_allocator::Box::new_in(
            choice,
            &self.allocator,
        )));
        let hole = self.moved(node);
        self.write(&format!("{hole}; "));
        self.current()
            .jumps
            .extend(bodies.iter().map(|(step, _)| *step));
        if !chosen {
            self.jump(after);
        }
        self.left = true;
        self.exits.push(Exit {
            labels: std::vec::Vec::new(),
            looped: true,
            leave: after,
            again: None,
        });
        for (step, body) in bodies {
            self.start(step);
            for statement in body {
                self.statement(statement, std::vec::Vec::new());
            }
        }
        self.exits.pop();
        self.start(after);
    }

    fn looped(
        &mut self,
        body: Statement<'a>,
        labels: std::vec::Vec<String>,
        leave: usize,
        again: usize,
    ) {
        self.exits.push(Exit {
            labels,
            looped: true,
            leave,
            again: Some(again),
        });
        self.statement(body, std::vec::Vec::new());
        self.exits.pop();
    }

    /// An expression that is run for its effect.
    fn effect(&mut self, expression: Expression<'a>) {
        let builder = oxc_ast::builder::AstBuilder::new(self.allocator);
        let span = expression.span();
        let statement = Statement::new_expression_statement(span, expression, &builder);
        let hole = self.moved(Hole::Statement(statement));
        self.write(&format!("{hole}; "));
    }

    fn declaration(&mut self, declaration: VariableDeclaration<'a>) {
        for declarator in declaration.declarations {
            let BindingPattern::BindingIdentifier(id) = &declarator.id else {
                self.supported = false;
                return;
            };
            let Some(&position) = id
                .symbol_id
                .get()
                .and_then(|symbol| self.positions.get(&symbol))
            else {
                self.supported = false;
                return;
            };
            let value = match declarator.init {
                Some(value) => {
                    let known = std::mem::take(&mut self.current().names);
                    let value = self.expression(value);
                    // `let x = x;` reads the variable before it has a value.
                    self.supported &= !self.current().names.contains(&position);
                    self.current().names.extend(known);
                    Some(value)
                }
                // Why not left out: the variable is `undefined` again at each pass of a loop.
                None if self.kept[position].ty.undefined => Some("void 0".to_owned()),
                None => {
                    self.supported = false;
                    return;
                }
            };
            let writes: &[usize] = if value.is_some() { &[position] } else { &[] };
            self.declares(position, value);
            self.names_and_writes(&[position], writes);
        }
    }

    /// A statement without a `yield`.
    fn whole(&mut self, statement: Statement<'a>) {
        let mut node = Hole::Statement(statement);
        self.renamed(&mut node);
        let Hole::Statement(mut statement) = node else {
            unreachable!("the statement was renamed in place")
        };
        if let Statement::ReturnStatement(returned) = &mut statement
            && (returned.argument.is_some() || self.cancels)
        {
            let variable = self.returned();
            let value = match returned.argument.take() {
                Some(value) => self.hole(Hole::Expression(value)),
                None => "void 0".to_owned(),
            };
            self.write(&format!("{variable} = {value}; "));
        }
        let returned = (self.cancels || returns_value(&statement)).then(|| self.returned());
        let label = self.label(self.region);
        let mut jumps = Jumps {
            allocator: self.allocator,
            label: &label,
            number: self.number,
            exits: &self.exits,
            end: self.end,
            jumps: HashMap::default(),
            taken: std::vec::Vec::new(),
            returned: returned.as_deref(),
            cancels: self.cancels,
            labeled: false,
        };
        jumps.jumps = completions::of_statement(&statement)
            .exits
            .into_iter()
            .map(|exit| {
                let label = exit.label.map(str::to_owned);
                (exit.at, (exit.kind, label, exit.enclosed))
            })
            .collect();
        let exit = jumps.target(&statement);
        if let Some(step) = exit {
            self.jump(step);
            return;
        }
        let throws = matches!(statement, Statement::ThrowStatement(_));
        jumps.visit_statement(&mut statement);
        let Jumps { taken, labeled, .. } = jumps;
        if labeled {
            self.labeled.insert(self.region);
        }
        self.current().jumps.extend(taken);
        let hole = self.hole(Hole::Statement(statement));
        self.write(&format!("{hole}; "));
        self.left = throws;
    }

    /// The label of the loop that runs the steps of `region`.
    fn label(&self, region: Option<usize>) -> String {
        let region = region.map_or(String::new(), |region| region.to_string());
        format!("{PREFIX}{}_m{region}", self.number)
    }

    fn returned(&mut self) -> String {
        if let Some(name) = &self.returned {
            return name.clone();
        }
        let name = self.local("returned", None, self.returns);
        self.returned = Some(name.clone());
        name
    }

    /// The step that runs where one goes to `step`: the first after it that does something. An
    /// empty step whose region is left after it stays, because leaving may run a `finally`.
    fn resolved(&self, mut step: usize) -> usize {
        let mut seen = HashSet::default();
        while self.steps[step].pieces.is_empty()
            && seen.insert(step)
            && let Some(next) = self.steps[step].next
            && self.steps[next].region == self.steps[step].region
        {
            step = next;
        }
        step
    }

    /// Writes the jumps of the moved statements as jumps to the steps that run.
    fn retarget(&mut self) {
        struct Retarget<'t> {
            state: String,
            steps: &'t [usize],
        }
        impl<'a> VisitMut<'a> for Retarget<'_> {
            fn visit_assignment_expression(&mut self, assignment: &mut AssignmentExpression<'a>) {
                if let AssignmentTarget::AssignmentTargetIdentifier(target) = &assignment.left
                    && target.name == self.state.as_str()
                    && let Expression::NumericLiteral(step) = &mut assignment.right
                {
                    step.value = self.steps[step.value as usize] as f64;
                    step.raw = None;
                }
                walk_mut::walk_assignment_expression(self, assignment);
            }
        }
        let steps: std::vec::Vec<usize> = (0..self.steps.len())
            .map(|step| self.resolved(step))
            .collect();
        let mut retarget = Retarget {
            state: format!("{PREFIX}{}_s", self.number),
            steps: &steps,
        };
        for hole in &mut self.holes[self.first_hole..] {
            if let Hole::Statement(statement) = hole {
                retarget.visit_statement(statement);
            }
        }
    }

    /// Leaves out the steps that do nothing and writes a step that only one other runs into at
    /// the end of that one.
    fn joined(&mut self) {
        // Why all of them first: `resolved` follows the `next` that the loop below writes.
        let resolved: std::vec::Vec<usize> = (0..self.steps.len())
            .map(|step| self.resolved(step))
            .collect();
        for (index, step) in self.steps.iter_mut().enumerate() {
            step.jumps = step.jumps.iter().map(|to| resolved[*to]).collect();
            step.suspended = step.suspended.map(|to| resolved[to]);
            for piece in &mut step.pieces {
                if let Piece::Unless(_, to) | Piece::Suspend(to) = piece {
                    *to = resolved[*to];
                }
            }
            // An empty step that is resolved to itself is in a loop without an end that does nothing.
            if !step.pieces.is_empty() || resolved[index] == index {
                step.next = step.next.map(|to| resolved[to]);
            }
        }
        let first = self.resolved(self.order[0]);
        let mut entered: HashMap<usize, usize> = HashMap::from_iter([(first, 2)]);
        let mut pending = vec![first];
        let mut seen = HashSet::default();
        while let Some(step) = pending.pop() {
            if !seen.insert(step) {
                continue;
            }
            let from = &self.steps[step];
            for to in &from.jumps {
                *entered.entry(*to).or_default() += 2;
            }
            for piece in &from.pieces {
                if let Piece::Unless(_, to) | Piece::Suspend(to) = piece {
                    *entered.entry(*to).or_default() += 2;
                    pending.push(*to);
                }
            }
            if let Some(next) = from.next {
                *entered.entry(next).or_default() += 1;
            }
            pending.extend(self.after(step));
        }
        let order = std::mem::take(&mut self.order);
        self.order = vec![first];
        self.order.extend(
            order
                .into_iter()
                .filter(|step| *step != first && *step != self.end && seen.contains(step))
                .filter(|step| !self.steps[*step].exit),
        );
        for step in self.order.clone() {
            while let Some(next) = self.steps[step].next
                && next != step
                && next != self.end
                && entered[&next] == 1
                && self.steps[next].region == self.steps[step].region
            {
                let next = std::mem::take(&mut self.steps[next]);
                let step = &mut self.steps[step];
                step.pieces.extend(next.pieces);
                let declared = next.declares.difference(&step.names).copied();
                step.declares.extend(declared);
                step.names.extend(next.names);
                step.writes.extend(next.writes);
                step.jumps.extend(next.jumps);
                (step.next, step.suspended) = (next.next, next.suspended);
            }
        }
        let steps = &self.steps;
        // Why the first even if it does nothing: every iterator starts there.
        self.order.retain(|step| {
            *step == first || !steps[*step].pieces.is_empty() || steps[*step].next.is_some()
        });
    }

    /// Orders the steps so that a step stands before the one it runs into, the end of a loop
    /// before its head first of all: what falls into the next step tests the state once more, and
    /// a jump tests it from the start of the chain. The first step, which runs once, stands last.
    fn ordered(&mut self) {
        let first = self.order[0];
        let position: HashMap<usize, usize> = self
            .order
            .iter()
            .enumerate()
            .map(|(position, step)| (*step, position))
            .collect();
        let mut chains: std::vec::Vec<std::vec::Vec<usize>> =
            self.order[1..].iter().map(|step| vec![*step]).collect();
        for back in [true, false] {
            for step in &self.order[1..] {
                let Some(next) = self.steps[*step].next else {
                    continue;
                };
                if next == self.end || (position[&next] <= position[step]) != back {
                    continue;
                }
                let from = chains.iter().position(|chain| chain.last() == Some(step));
                let to = chains.iter().position(|chain| chain[0] == next);
                if let (Some(from), Some(to)) = (from, to)
                    && from != to
                {
                    let chain = std::mem::take(&mut chains[to]);
                    chains[from].extend(chain);
                    chains.remove(to);
                }
            }
        }
        self.order = chains.into_iter().flatten().chain([first]).collect();
    }

    /// For each step, the variables whose values a call of `next` that starts there needs, in that
    /// call or in a later one.
    ///
    /// Why a declaration ends the need also for the steps that the step leaves to before it: a
    /// variable is in scope behind its declaration alone, so nothing reads it on the way there.
    fn needed(&self) -> std::vec::Vec<std::collections::BTreeSet<usize>> {
        let mut needed = vec![std::collections::BTreeSet::new(); self.steps.len()];
        let mut changed = true;
        while changed {
            changed = false;
            for index in (0..self.steps.len()).rev() {
                let step = &self.steps[index];
                let mut names: std::collections::BTreeSet<usize> =
                    step.names.iter().copied().collect();
                for next in self.after(index).into_iter().chain(step.suspended) {
                    names.extend(&needed[next]);
                }
                names.retain(|name| !step.declares.contains(name));
                if names.len() > needed[index].len() {
                    needed[index] = names;
                    changed = true;
                }
            }
        }
        needed
    }

    /// The steps that `step` goes to.
    fn targets(&self, step: usize) -> impl std::iter::Iterator<Item = usize> + '_ {
        let step = &self.steps[step];
        let tests = step.pieces.iter().filter_map(|piece| match piece {
            Piece::Unless(_, to) => Some(*to),
            _ => None,
        });
        tests.chain(step.jumps.iter().copied()).chain(step.next)
    }

    /// The steps that may run after `step` in the same call of `next`: those it goes to, those an
    /// exception of it goes to, and after a `finally` those that the steps of its `try` go to.
    fn after(&self, step: usize) -> std::vec::Vec<usize> {
        let mut after: std::vec::Vec<usize> = self.targets(step).collect();
        let mut around = self.steps[step].region;
        while let Some(region) = around {
            after.push(self.regions[region].exit);
            around = self.regions[region].parent;
        }
        let finally = self
            .regions
            .iter()
            .position(|region| region.exit == step && matches!(region.kind, RegionKind::Finally));
        if let Some(finally) = finally {
            for from in 0..self.steps.len() {
                if self.within(from, finally) {
                    after.extend(self.targets(from).filter(|to| !self.within(*to, finally)));
                }
            }
        }
        after
    }

    /// Whether the steps of `region` include `step`.
    fn within(&self, step: usize, region: usize) -> bool {
        let mut around = self.steps[step].region;
        while let Some(one) = around {
            if one == region {
                return true;
            }
            around = self.regions[one].parent;
        }
        false
    }

    /// The region that `region` runs in the loop of `around`: itself or one around it.
    fn beneath(&self, mut region: Option<usize>, around: Option<usize>) -> Option<usize> {
        while let Some(one) = region {
            if self.regions[one].parent == around {
                break;
            }
            region = self.regions[one].parent;
        }
        region
    }

    /// For each step, the variables that a call of `next` may have written where it ends there.
    fn written(&self, entries: &[usize]) -> HashMap<usize, HashSet<usize>> {
        let mut written: HashMap<usize, HashSet<usize>> = HashMap::default();
        let mut pending: std::vec::Vec<(usize, HashSet<usize>)> = entries
            .iter()
            .map(|entry| (*entry, HashSet::default()))
            .collect();
        while let Some((step, before)) = pending.pop() {
            let mut after = before;
            after.extend(&self.steps[step].writes);
            let known = written.get(&step);
            if known.is_some_and(|known| after.is_subset(known)) {
                continue;
            }
            after.extend(known.into_iter().flatten());
            for next in self.after(step) {
                pending.push((next, after.clone()));
            }
            written.insert(step, after);
        }
        written
    }

    fn class(
        mut self,
        name: String,
        parameters: &[(String, ValueType)],
        given: &str,
    ) -> Option<Class> {
        self.retarget();
        self.joined();
        self.ordered();
        let number = self.number;
        let first = *self.order.last()?;
        let needed = self.needed();
        let mut needs: HashMap<usize, std::collections::BTreeSet<usize>> = HashMap::default();
        for step in self.steps.iter().filter_map(|step| step.suspended) {
            needs.insert(step, needed[step].clone());
        }
        let entries: std::vec::Vec<usize> = needs.keys().copied().chain([first]).collect();
        let written = self.written(&entries);
        // What every step that is resumed needs is loaded in front of the steps, which are then
        // the same for a call that starts there and for a jump.
        let mut resumed = needs
            .iter()
            .filter(|(step, _)| **step != self.end)
            .map(|(_, needed)| needed);
        let mut common = resumed.next().cloned().unwrap_or_default();
        for needed in resumed {
            common.retain(|index| needed.contains(index));
        }
        // Only the parameters have a value before the first step.
        let mut started = needed[first].clone();
        started.retain(|index| *index < parameters.len());
        // Why not loaded in the step: a jump to it within the call would load the value of the
        // last `yield` over what the call has written since.
        let jumped: HashSet<usize> = self
            .order
            .iter()
            .copied()
            .chain(self.regions.iter().map(|region| region.exit))
            .flat_map(|step| self.targets(step))
            .collect();
        for (step, needed) in needs.iter().chain([(&first, &started)]) {
            if jumped.contains(step) {
                common.extend(needed);
            }
        }
        let held: std::collections::BTreeSet<usize> = needs
            .values()
            .chain([&started])
            .flatten()
            .copied()
            .collect();
        for (index, local) in self.kept.iter_mut().enumerate() {
            let exits = self.regions.iter().map(|region| &region.exit);
            let steps = self.order.iter().chain(exits);
            let steps = steps.map(|step| &self.steps[*step]);
            let mut naming = steps.filter(|step| step.names.contains(&index));
            local.inner = !held.contains(&index)
                && naming.next().is_some_and(|step| {
                    step.pieces.iter().any(
                        |piece| matches!(piece, Piece::Declared(declared, _) if *declared == index),
                    )
                })
                && naming.next().is_none();
        }
        let mut fields = vec![(
            "state".to_owned(),
            ValueType::plain(ScalarKind::Number),
            false,
        )];
        let owned = self.owner.filter(|owner| owner.stored_receiver);
        fields.extend(owned.map(|owner| (OWNER.to_owned(), ValueType::object(owner.class), false)));
        let kept_fields = fields.len();
        let closed = self.resumed_in(&needs, |kind| matches!(kind, RegionKind::Finally));
        let caught = self.resumed_in(&needs, |_| true);
        let closed = if self.closes {
            closed
        } else {
            std::vec::Vec::new()
        };
        let caught = if self.throws {
            caught
        } else {
            std::vec::Vec::new()
        };
        if !closed.is_empty() {
            self.returned();
            fields.push((
                "sent".to_owned(),
                self.returns,
                field_needs_annotation(self.returns),
            ));
        }
        if !caught.is_empty() {
            fields.push(("raised".to_owned(), ERROR, field_needs_annotation(ERROR)));
        }
        let mode = (!closed.is_empty() || !caught.is_empty()).then(|| {
            let number = ValueType::plain(ScalarKind::Number);
            fields.push(("mode".to_owned(), number, false));
            self.local("mode", None, number)
        });
        let mut field_sources = HashMap::default();
        for index in &held {
            let ty = self.kept[*index].ty;
            // A field initialized from a parameter keeps that parameter's inferred
            // type; only a starter literal of this class can lose a checked type.
            let project = parameters.get(*index).is_none() && field_needs_annotation(ty);
            let name = format!("f{index}");
            if let Some(declared) = self.kept[*index].declared {
                field_sources.insert(name.clone(), declared);
            }
            fields.push((name, ty, project));
        }
        let mut text = format!("class {name} {{ ");
        for (field, _, _) in &fields {
            let _ = write!(text, "{field}; ");
        }
        // Why the instance first: the receiver of a call is evaluated before the arguments.
        let mut parameters_text = std::vec::Vec::new();
        let instance = format!("{PREFIX}{number}_{OWNER}");
        if owned.is_some() {
            parameters_text.push(instance.as_str());
        }
        if !parameters.is_empty() {
            parameters_text.push(given);
        }
        let _ = write!(
            text,
            "constructor({}) {{ this.state = {first}; ",
            parameters_text.join(", ")
        );
        if owned.is_some() {
            let _ = write!(text, "this.{OWNER} = {instance}; ");
        }
        for (field, ty, _) in &fields[kept_fields..fields.len() - held.len()] {
            let _ = write!(text, "this.{field} = {}; ", start_of(*ty));
        }
        for index in &held {
            let start = match parameters.get(*index) {
                Some((parameter, _)) => parameter,
                None => start_of(self.kept[*index].ty),
            };
            let _ = write!(text, "this.f{index} = {start}; ");
        }
        let _ = write!(
            text,
            "}} next({}) {{ ",
            self.sent.as_deref().unwrap_or_default()
        );
        let holder = self.holder.clone();
        let mut steps = String::new();
        let _ = write!(
            steps,
            "let {PREFIX}{number}_s = {holder}.state; {holder}.state = -1; "
        );
        for (index, local) in self.kept.iter().enumerate() {
            let name = &local.name;
            if common.contains(&index) {
                let _ = write!(steps, "let {name} = {holder}.f{index}; ");
            } else if !local.inner {
                let _ = write!(steps, "let {name} = {}; ", start_of(local.ty));
            }
        }
        if let Some(mode) = &mode {
            let _ = write!(steps, "{mode} = {holder}.mode; {holder}.mode = 0; ");
        }
        let resumed = Resumed {
            mode,
            closed,
            caught,
            first,
            started,
            needs,
            common,
            written,
        };
        self.run(None, &resumed, &mut steps);
        let value = self.returned.as_deref().unwrap_or("void 0");
        let _ = write!(steps, "return {{ value: {value}, {RESULT_DONE}: true }}; ");
        if self.owner.is_some() {
            let receiver = match owned {
                Some(_) => format!("this.{OWNER}"),
                None => "this".to_owned(),
            };
            let sent = self.sent.iter().map(|sent| format!(", {sent}"));
            let sent: String = sent.collect();
            let _ = write!(text, "return {receiver}.{name}_next(this{sent}); }} ");
            steps = format!("class {name}_steps {{ {name}_next({holder}{sent}) {{ {steps}}} }}\n");
        } else {
            text.push_str(&steps);
            text.push_str("} ");
            steps.clear();
        }
        self.resumptions(&resumed, &mut text);
        text.push_str("}\n");
        text.push_str(&steps);
        Some(Class {
            name,
            text,
            owner: self.owner,
            fields,
            field_sources,
            exact_new_fields: self.exact_new_fields,
            parameters: owned
                .map(|owner| ValueType::object(owner.class))
                .into_iter()
                .chain(parameters.iter().map(|(_, ty)| *ty))
                .map(|ty| ParameterSignature {
                    ty,
                    stable_reference: false,
                    never: false,
                })
                .collect(),
            locals: self.kept,
            consumed: self.consumed,
            marks: self.marks,
        })
    }

    /// The loop that runs the steps of `region`, which ends where the state is of none of them.
    fn run(&self, region: Option<usize>, resumed: &Resumed, text: &mut String) {
        let state = format!("{PREFIX}{}_s", self.number);
        // The regions inside it stand where the first of their steps does.
        let mut parts: std::vec::Vec<Result<usize, usize>> = std::vec::Vec::new();
        for step in &self.order {
            let of = self.steps[*step].region;
            let part = if of == region {
                Ok(*step)
            } else if let Some(inner) = self.beneath(of, region)
                && self.regions[inner].parent == region
            {
                Err(inner)
            } else {
                continue;
            };
            if !parts.contains(&part) {
                parts.push(part);
            }
        }
        if self.labeled.contains(&region) {
            let _ = write!(text, "{}: ", self.label(region));
        }
        text.push_str("while (true) { ");
        for (position, part) in parts.iter().enumerate() {
            let step = match part {
                Ok(step) => *step,
                Err(inner) => {
                    let steps = self.order.iter().filter(|step| self.within(**step, *inner));
                    let tests: std::vec::Vec<String> =
                        steps.map(|step| format!("{state} === {step}")).collect();
                    let _ = write!(text, "if ({}) {{ ", tests.join(" || "));
                    self.region(*inner, resumed, text);
                    text.push_str("continue; } ");
                    continue;
                }
            };
            let _ = write!(text, "if ({state} === {step}) {{ ");
            let begun = (step == resumed.first).then_some(&resumed.started);
            let loaded: std::collections::BTreeSet<usize> = resumed
                .needs
                .get(&step)
                .into_iter()
                .chain(begun)
                .flatten()
                .copied()
                .collect();
            for index in &loaded {
                if !resumed.common.contains(index) {
                    let local = &self.kept[*index].name;
                    let _ = write!(text, "{local} = {}.f{index}; ", self.holder);
                }
            }
            self.interrupted(step, region, resumed, text);
            self.pieces(step, region, resumed, text);
            if let Some(next) = self.steps[step].next {
                let follows = match parts.get(position + 1) {
                    Some(Ok(step)) => *step == next,
                    Some(Err(inner)) => self.within(next, *inner),
                    None => false,
                };
                if follows {
                    let _ = write!(text, "{state} = {next}; ");
                } else {
                    text.push_str(&self.goes(next, region));
                }
            }
            text.push_str("} ");
        }
        text.push_str("break; } ");
    }

    /// The steps in which a call of `next` goes on and that are in a region of the kind.
    fn resumed_in(
        &self,
        needs: &HashMap<usize, std::collections::BTreeSet<usize>>,
        kind: impl Fn(&RegionKind) -> bool,
    ) -> std::vec::Vec<usize> {
        let mut found: std::vec::Vec<usize> = needs
            .keys()
            .copied()
            .filter(|step| {
                let mut around = self.steps[*step].region;
                while let Some(region) = around {
                    if kind(&self.regions[region].kind) {
                        return true;
                    }
                    around = self.regions[region].parent;
                }
                false
            })
            .collect();
        found.sort_unstable();
        found
    }

    /// What `return` and `throw` do instead of `step`, inside every `try` that is around it.
    fn interrupted(
        &self,
        step: usize,
        region: Option<usize>,
        resumed: &Resumed,
        text: &mut String,
    ) {
        let Some(mode) = &resumed.mode else {
            return;
        };
        if resumed.closed.contains(&step)
            && let Some(returned) = &self.returned
        {
            let leave = self.goes(self.end, region);
            let _ = write!(
                text,
                "if ({mode} === 1) {{ {mode} = 0; {returned} = {}.sent; {leave}}} ",
                self.holder
            );
        }
        if resumed.caught.contains(&step) {
            let _ = write!(
                text,
                "if ({mode} === 2) {{ {mode} = 0; throw {}.raised; }} ",
                self.holder
            );
        }
    }

    /// The methods `return` and `throw`.
    fn resumptions(&self, resumed: &Resumed, text: &mut String) {
        let suspended = |steps: &[usize], sets: &str| {
            if steps.is_empty() {
                return String::new();
            }
            let tests: std::vec::Vec<String> = steps
                .iter()
                .map(|step| format!("this.state === {step}"))
                .collect();
            let tests = tests.join(" || ");
            let nothing = if self.sent.is_some() { "void 0" } else { "" };
            format!("if ({tests}) {{ {sets}return this.next({nothing}); }} ")
        };
        let given = format!("{PREFIX}{}_given", self.number);
        if self.closes {
            let inside = suspended(
                &resumed.closed,
                &format!("this.mode = 1; this.sent = {given}; "),
            );
            let _ = write!(
                text,
                "return({given}) {{ {inside}this.state = -1; return {{ value: {given}, {RESULT_DONE}: true }}; }} "
            );
        }
        if self.throws {
            let inside = suspended(
                &resumed.caught,
                &format!("this.mode = 2; this.raised = {given}; "),
            );
            let _ = write!(
                text,
                "throw({given}) {{ {inside}this.state = -1; throw {given}; }} "
            );
        }
    }

    /// The `try` of `region`.
    fn region(&self, region: usize, resumed: &Resumed, text: &mut String) {
        let Region { parent, exit, kind } = &self.regions[region];
        text.push_str("try { ");
        self.run(Some(region), resumed, text);
        match kind {
            RegionKind::Catch(None) => text.push_str("} catch { "),
            RegionKind::Catch(Some(caught)) => {
                let _ = write!(text, "}} catch ({caught}) {{ ");
            }
            RegionKind::Finally => {
                text.push_str("} finally { ");
                if let Some(suspended) = &self.suspended {
                    let _ = write!(text, "if (!{suspended}) ");
                }
                text.push_str("{ ");
            }
        }
        self.pieces(*exit, *parent, resumed, text);
        if let Some(next) = self.steps[*exit].next {
            let _ = write!(text, "{PREFIX}{}_s = {next}; ", self.number);
        }
        text.push_str(match kind {
            RegionKind::Catch(_) => "} ",
            RegionKind::Finally => "} } ",
        });
    }

    fn pieces(&self, step: usize, region: Option<usize>, resumed: &Resumed, text: &mut String) {
        for piece in &self.steps[step].pieces {
            match piece {
                Piece::Text(piece) => text.push_str(piece),
                Piece::Declared(index, value) => {
                    let Local { name, inner, .. } = &self.kept[*index];
                    let declares = if *inner { "let " } else { "" };
                    if let Some(value) = value {
                        let _ = write!(text, "{declares}{name} = {value}; ");
                    } else if *inner {
                        let _ = write!(text, "let {name}; ");
                    }
                }
                Piece::Unless(test, to) => {
                    let _ = write!(text, "if (!{test}) {{ {}}} ", self.goes(*to, region));
                }
                Piece::Suspend(to) => {
                    for index in &resumed.needs[to] {
                        if resumed.written[&step].contains(index) {
                            let _ = write!(
                                text,
                                "{}.f{index} = {}; ",
                                self.holder, self.kept[*index].name
                            );
                        }
                    }
                    let _ = write!(text, "{}.state = {to}; ", self.holder);
                }
            }
        }
    }

    /// The jump to `step` from the loop of `region`, outside every loop and `switch` of the source.
    fn goes(&self, step: usize, region: Option<usize>) -> String {
        let state = format!("{PREFIX}{}_s", self.number);
        let inside = match region {
            Some(region) => self.within(step, region),
            None => step != self.end,
        };
        match (inside, region) {
            (true, _) => format!("{state} = {step}; continue; "),
            (false, Some(_)) => format!("{state} = {step}; break; "),
            (false, None) => "break; ".to_owned(),
        }
    }

    /// Whether leaving `region` runs a `finally`.
    fn finishes(&self, mut region: Option<usize>) -> bool {
        while let Some(one) = region {
            if matches!(self.regions[one].kind, RegionKind::Finally) {
                return true;
            }
            region = self.regions[one].parent;
        }
        false
    }

    /// `yield argument;`
    fn suspend(&mut self, argument: &str) {
        let resumed = self.step();
        let value = format!("{PREFIX}{}_v", self.number);
        self.write(&format!("const {value} = {argument}; "));
        self.current().pieces.push(Piece::Suspend(resumed));
        if self.finishes(self.region) {
            if self.suspended.is_none() {
                let boolean = ValueType::plain(ScalarKind::Boolean);
                self.suspended = Some(self.local("suspended", None, boolean));
            }
            let suspended = self.suspended.clone().unwrap_or_default();
            self.write(&format!("{suspended} = true; "));
        }
        self.write(&format!(
            "return {{ value: {value}, {RESULT_DONE}: false }}; "
        ));
        self.current().suspended = Some(resumed);
        self.left = true;
        self.start(resumed);
    }
}

fn local_type(checked: &CheckedSource, declaration: Span) -> Option<ValueType> {
    let site = checked.locals.ident_site_of_oxc_decl(declaration)?;
    checked.locals.local_types.get(&site).copied()
}

/// The variable of `for (const x of xs)`.
fn loop_variable<'p, 'a>(left: &'p ForStatementLeft<'a>) -> Option<&'p BindingIdentifier<'a>> {
    let ForStatementLeft::VariableDeclaration(declaration) = left else {
        return None;
    };
    let [declarator] = declaration.declarations.as_slice() else {
        return None;
    };
    match &declarator.id {
        BindingPattern::BindingIdentifier(id) => Some(id),
        _ => None,
    }
}

/// Whether a field starts from a literal whose inferred type would be narrower than its checked
/// carrier. A plain supported scalar starts from a literal of that type; every other carrier
/// needs its checked annotation, while an unsupported one stays as it was.
fn field_needs_annotation(ty: ValueType) -> bool {
    match ty.payload {
        Some(PayloadKind::Scalar(kind)) if !ty.null && !ty.undefined => {
            super::neutral_literal::NeutralLiteral::scalar(kind).is_none()
        }
        _ => true,
    }
}

/// What a variable of the class holds until the step that declares it runs. No step reads it
/// before, so a type that has no literal starts from `null!`, whose printed annotation keeps the
/// checked nominal type when the declaration needs one.
fn start_of(ty: ValueType) -> &'static str {
    use super::neutral_literal::NeutralLiteral;
    if ty.undefined {
        return "void 0";
    }
    if let Some(PayloadKind::Scalar(kind)) = ty.payload
        && let Some(literal) = NeutralLiteral::scalar(kind)
    {
        return literal.source();
    }
    if ty.null { "null" } else { "null!" }
}

/// Writes the jumps of a moved statement that leave it as jumps to a step.
struct Jumps<'x, 'a> {
    allocator: &'a Allocator,
    /// The label of the loop that runs the step of the statement.
    label: &'x str,
    number: usize,
    exits: &'x [Exit],
    end: usize,
    /// The exits of the moved statement, by the address of each.
    jumps: HashMap<usize, (ExitKind, Option<String>, bool)>,
    taken: std::vec::Vec<usize>,
    /// The variable that takes the value of a `return`.
    returned: Option<&'x str>,
    /// `Cut::cancels`.
    cancels: bool,
    labeled: bool,
}

impl<'a> Jumps<'_, 'a> {
    /// The step that `statement`, a jump out of the moved statement, goes to.
    fn target(&self, statement: &Statement<'a>) -> Option<usize> {
        let (kind, label, _) = self.jumps.get(&exit_address(statement)?)?;
        match (kind, label.as_deref()) {
            (ExitKind::Return, _) => Some(self.end),
            (ExitKind::Break, Some(label)) => self.named(label).map(|exit| exit.leave),
            (ExitKind::Break, None) => self
                .exits
                .iter()
                .rev()
                .find(|exit| exit.looped)
                .map(|exit| exit.leave),
            (ExitKind::Continue, Some(label)) => self.named(label).and_then(|exit| exit.again),
            (ExitKind::Continue, None) => self.exits.iter().rev().find_map(|exit| exit.again),
        }
    }

    /// The statement a label names, unless it is inside the moved one.
    fn named(&self, label: &str) -> Option<&Exit> {
        self.exits
            .iter()
            .rev()
            .find(|exit| exit.labels.iter().any(|name| name == label))
    }
}

impl<'a> VisitMut<'a> for Jumps<'_, 'a> {
    fn visit_statement(&mut self, statement: &mut Statement<'a>) {
        if let Some(step) = self.target(statement) {
            self.taken.push(step);
            // Inside a loop of the statement a plain `continue` would go on with that loop, and so
            // inside a labeled block, which `labeled_blocks` makes a loop.
            let inside = exit_address(statement)
                .and_then(|at| self.jumps.get(&at))
                .is_some_and(|&(_, _, enclosed)| enclosed);
            self.labeled |= inside;
            let label = inside.then_some(self.label);
            let mut jump = jump_to(self.allocator, self.number, step, label);
            if let Statement::ReturnStatement(returned) = statement
                && (returned.argument.is_some() || self.cancels)
                && let Some(variable) = self.returned
                && let Statement::BlockStatement(jump) = &mut jump
            {
                let value = returned.argument.take();
                jump.body
                    .insert(0, assignment(self.allocator, variable, value));
            }
            *statement = jump;
            return;
        }
        walk_mut::walk_statement(self, statement);
    }
    // What a function returns leaves that function alone.
    fn visit_function(&mut self, _: &mut Function<'a>, _: oxc_semantic::ScopeFlags) {}
    fn visit_arrow_function_expression(&mut self, _: &mut ArrowFunctionExpression<'a>) {}
}

/// Whether `block` holds a `catch` with a `yield` that is written outside every `try` of its
/// statement. Why not one beside a `finally`: its steps stay in the `try` of that `finally`, where
/// the walk still sees them.
fn handler_outside(block: &BlockStatement<'_>) -> bool {
    struct Found(bool);
    impl<'a> Visit<'a> for Found {
        fn visit_try_statement(&mut self, statement: &TryStatement<'a>) {
            self.0 |= statement.finalizer.is_none()
                && statement
                    .handler
                    .as_ref()
                    .is_some_and(|handler| handler.body.body.iter().any(holds_yield));
            walk::walk_try_statement(self, statement);
        }
        fn visit_function(&mut self, _: &Function<'a>, _: oxc_semantic::ScopeFlags) {}
        fn visit_arrow_function_expression(&mut self, _: &ArrowFunctionExpression<'a>) {}
        fn visit_class(&mut self, _: &oxc_ast::ast::Class<'a>) {}
    }
    let mut found = Found(false);
    found.visit_block_statement(block);
    found.0
}

/// The address an exit of `completions` is known by.
fn exit_address(statement: &Statement<'_>) -> Option<usize> {
    match statement {
        Statement::ReturnStatement(it) => Some(std::ptr::from_ref(&**it).addr()),
        Statement::BreakStatement(it) => Some(std::ptr::from_ref(&**it).addr()),
        Statement::ContinueStatement(it) => Some(std::ptr::from_ref(&**it).addr()),
        _ => None,
    }
}

/// `{ s = step; continue; }`, or `continue` of the labeled loop that runs the steps.
fn jump_to<'a>(
    allocator: &'a Allocator,
    number: usize,
    step: usize,
    label: Option<&str>,
) -> Statement<'a> {
    let label = label.unwrap_or_default();
    let text = format!("{{ {PREFIX}{number}_s = {step}; continue {label}; }}");
    oxc_parser::Parser::new(allocator, allocator.alloc_str(&text), SourceType::ts())
        .parse()
        .program
        .body
        .pop()
        .expect("a jump is a statement")
}

/// `variable = value;`, or `variable = void 0;`.
fn assignment<'a>(
    allocator: &'a Allocator,
    variable: &str,
    value: Option<Expression<'a>>,
) -> Statement<'a> {
    let text = allocator.alloc_str(&format!("{variable} = void 0;"));
    let mut statement = oxc_parser::Parser::new(allocator, text, SourceType::ts())
        .parse()
        .program
        .body
        .pop()
        .expect("an assignment is a statement");
    if let Some(value) = value
        && let Statement::ExpressionStatement(expression) = &mut statement
        && let Expression::AssignmentExpression(assignment) = &mut expression.expression
    {
        assignment.right = value;
    }
    statement
}

/// Whether a `return` in `statement` gives a value.
fn returns_value(statement: &Statement<'_>) -> bool {
    struct Valued(bool);
    impl<'a> Visit<'a> for Valued {
        fn visit_return_statement(&mut self, statement: &ReturnStatement<'a>) {
            self.0 |= statement.argument.is_some();
        }
        fn visit_function(&mut self, _: &Function<'a>, _: oxc_semantic::ScopeFlags) {}
        fn visit_arrow_function_expression(&mut self, _: &ArrowFunctionExpression<'a>) {}
        fn visit_class(&mut self, _: &oxc_ast::ast::Class<'a>) {}
    }
    let mut valued = Valued(false);
    valued.visit_statement(statement);
    valued.0
}

/// Whether a `return` with a value is inside a `try` whose `finally` may end otherwise than the
/// block: a `finally` that breaks or throws cancels the `return`. Where the program calls `return`
/// on the iterator (`closes`), it returns from a `yield`.
fn cancels_returns(body: &FunctionBody<'_>, closes: bool) -> bool {
    struct Cancels {
        found: bool,
        closes: bool,
    }
    impl<'a> Visit<'a> for Cancels {
        fn visit_try_statement(&mut self, statement: &TryStatement<'a>) {
            let returns =
                |inner: &Statement<'a>| returns_value(inner) || (self.closes && holds_yield(inner));
            let handler = statement.handler.iter();
            let mut inside = handler
                .flat_map(|handler| &handler.body.body)
                .chain(&statement.block.body);
            self.found |= statement.finalizer.is_some() && inside.any(returns);
            walk::walk_try_statement(self, statement);
        }
    }
    let mut cancels = Cancels {
        found: false,
        closes,
    };
    cancels.visit_function_body(body);
    cancels.found
}
