//! A class of the source used as a value, refused before the stages that rewrite classes.
//!
//! ECMAScript makes a class a function object: it can be held in a variable or an array, passed,
//! compared, and read for what every function has (`name`, `length`, `prototype`). A class is not
//! a run-time value here: an instance knows its layout, a static member is storage found by the
//! name of the class that declares it, and `instanceof` is a test of the layout. The name of a
//! class is therefore admitted only where no value of the class is needed: as the callee of
//! `new`, as the right operand of `instanceof`, in an `extends` clause, as the object a static
//! member the class declares is reached through, in an export, and as the argument of the
//! compile-time `nameof`, which is the spelling of the name.
//!
//! Why one check here and not the failures of the later stages: those depend on the shape of the
//! hierarchy (a base with a subclass is written under another name, an abstract base becomes an
//! interface, a class without a subclass fails where its type has no storage) and report what the
//! rewritten text lacks, not that the class was used as a value.
//!
//! The use found here is the reason given when the program then fails to compile, and not a
//! refusal of its own (`lower_source`): a use in code that is never lowered compiles, as it did
//! before the check. A use that is lowered fails in a later stage, none of which has a form for
//! a class as a value.
//!
//! Before this scan, `evaluations` gives each execution of a local declaration
//! fresh storage when only the class's own scalar static fields are observed.
mod evaluations;
use crate::check::CheckedSource;
use crate::site::Site;
use crate::wrappers;
pub use evaluations::{LocalEnvironments, local_environments};
use oxc_ast::ast::*;
use oxc_ast_visit::{Visit, walk};
use oxc_semantic::{Scoping, SymbolId};
use oxc_syntax::operator::BinaryOperator;
use oxc_syntax::reference::ReferenceId;
use std::collections::{HashMap, HashSet};
use typeudon_semantics::property_name::property_name;

/// The name of the class whose use as a value comes first in the checked program, `None` when
/// there is none. The checker's symbols decide which identifiers name a class, which calls are
/// the compile-time `nameof` intrinsic, and which `this` expressions are a static member's class.
pub fn find(program: &Program<'_>, scoping: &Scoping, checked: &CheckedSource) -> Option<String> {
    let mut classes = Classes {
        scoping,
        found: HashMap::new(),
        shapes: HashMap::new(),
    };
    classes.visit_program(program);
    if classes.found.is_empty() {
        return None;
    }
    let mut objects = MemberObjects {
        references: HashSet::new(),
        receivers: HashSet::new(),
    };
    objects.visit_program(program);
    // A `this` that is a class is read as the class's name: the name is what a static member is
    // written with once an earlier stage has put it there. The checker recorded each such site
    // and the class it belongs to; a syntax-only scan would misread `this` in a member it does
    // not treat as static.
    let receivers = checked
        .references
        .static_this_receivers
        .iter()
        .filter_map(|(start, shape)| Some((start.0, *classes.shapes.get(&shape.0)?)))
        .collect();
    let mut uses = Uses {
        scoping,
        checked,
        classes: &classes.found,
        member_objects: objects.references,
        member_receivers: objects.receivers,
        receivers,
        admitted_receivers: HashSet::new(),
        admitted: HashSet::new(),
        first: None,
    };
    uses.visit_program(program);
    uses.first.map(|(_, name)| name)
}

/// The class a failed check's text uses as a value, found on a parse of that text with the
/// facts the check recorded before it failed.
pub fn find_source(source: &str, checked: &CheckedSource) -> Option<String> {
    let allocator = oxc_allocator::Allocator::default();
    let parsed = oxc_parser::Parser::new(&allocator, source, oxc_span::SourceType::ts()).parse();
    if !parsed.diagnostics.is_empty() {
        return None;
    }
    let semantic = oxc_semantic::SemanticBuilder::new().build(&parsed.program);
    let scoping = semantic.semantic.into_scoping();
    find(&parsed.program, &scoping, checked)
}

/// The diagnostic for a class used as a value, by the name the class was written by.
pub fn rejection(name: &str) -> anyhow::Error {
    typeudon_hir::Unsupported::reject(format!(
        "the class `{name}` is used as a value, and a class has no run-time value: its name is \
         written only to make an instance (`new {name}(...)`), to test for one (`x instanceof \
         {name}`), to extend it, and to reach a static member it declares (`{name}.member`, or \
         `{name}[\"member\"]` with a string literal or a `const` of one as the key)"
    ))
}

/// What an `extends` clause names.
enum Base {
    /// A class of the source, by the symbol of its name.
    Source(SymbolId),
    /// Anything else: an ambient class of the host, whose static members are not in this text.
    Host,
}

struct ClassFacts {
    name: String,
    base: Option<Base>,
    /// The static members the class declares: a private one by its name with the `#`.
    statics: HashSet<String>,
}

/// The classes of the source, by the symbol of the name.
struct Classes<'s> {
    scoping: &'s Scoping,
    found: HashMap<SymbolId, ClassFacts>,
    /// Each class shape as the checker names it, by the class's symbol.
    shapes: HashMap<u32, SymbolId>,
}

impl<'a> Visit<'a> for Classes<'_> {
    fn visit_class(&mut self, class: &Class<'a>) {
        // An ambient class is the host's: what its name may be used for is the host's contract.
        if let Some(symbol) = class.id.as_ref().and_then(|id| id.symbol_id.get())
            && !class.declare
        {
            self.shapes
                .insert(class.id.as_ref().unwrap().span.start, symbol);
            let base = class.heritage.as_ref().map(|heritage| {
                name(&heritage.expression)
                    .and_then(|base| base.reference_id.get())
                    .and_then(|reference| self.scoping.get_reference(reference).symbol_id())
                    .map_or(Base::Host, Base::Source)
            });
            let statics = class
                .body
                .body
                .iter()
                .filter(|element| element.r#static())
                .filter_map(|element| element.property_key())
                .filter_map(|key| match key {
                    PropertyKey::PrivateIdentifier(name) => Some(format!("#{}", name.name)),
                    _ => property_name(key).map(std::borrow::Cow::into_owned),
                })
                .collect();
            self.found.insert(
                symbol,
                ClassFacts {
                    name: class
                        .id
                        .as_ref()
                        .map_or_else(String::new, |id| id.name.to_string()),
                    base,
                    statics,
                },
            );
        }
        walk::walk_class(self, class);
    }
}

/// The name an expression is, within the wrappers that keep its type.
/// Why not within an assertion as well (`Class as T`): it gives the class the type of a value.
pub fn name<'e, 'a>(expression: &'e Expression<'a>) -> Option<&'e IdentifierReference<'a>> {
    match wrappers::typed(expression) {
        Expression::Identifier(name) => Some(name),
        _ => None,
    }
}

/// The references that are the object of a member access (`Class.member`, `Class["member"]`,
/// `Class.#member`).
struct MemberObjects {
    references: HashSet<ReferenceId>,
    /// Where each `this` that is the object of a member access starts.
    receivers: HashSet<u32>,
}

impl<'a> Visit<'a> for MemberObjects {
    fn visit_member_expression(&mut self, member: &MemberExpression<'a>) {
        self.references
            .extend(name(member.object()).and_then(|name| name.reference_id.get()));
        self.receivers.extend(receiver(member.object()));
        walk::walk_member_expression(self, member);
    }
}

/// Where the `this` an expression is starts, within the wrappers that keep its type.
fn receiver(expression: &Expression<'_>) -> Option<u32> {
    match wrappers::typed(expression) {
        Expression::ThisExpression(this) => Some(this.span.start),
        _ => None,
    }
}

struct Uses<'s> {
    scoping: &'s Scoping,
    checked: &'s CheckedSource,
    classes: &'s HashMap<SymbolId, ClassFacts>,
    /// The references that are the object of a member access.
    member_objects: HashSet<ReferenceId>,
    /// Where each `this` that is the object of a member access starts.
    member_receivers: HashSet<u32>,
    /// The `this` that is a class, by where it starts (`static_receivers`).
    receivers: HashMap<u32, SymbolId>,
    /// The `this` whose place needs no value of the class.
    admitted_receivers: HashSet<u32>,
    /// The references whose place needs no value of the class.
    admitted: HashSet<ReferenceId>,
    /// The use that comes first in the text, with the name it is written by.
    first: Option<(u32, String)>,
}

impl Uses<'_> {
    /// The string the checker recorded for a computed key.
    fn computed_key(&self, key: &Expression<'_>) -> Option<String> {
        self.checked
            .literal_keys
            .constant_strings
            .get(&Site::of_oxc_expr(key))
            .cloned()
    }

    fn class_of(&self, name: &IdentifierReference<'_>) -> Option<SymbolId> {
        let symbol = self
            .scoping
            .get_reference(name.reference_id.get()?)
            .symbol_id()?;
        self.classes.contains_key(&symbol).then_some(symbol)
    }

    /// The class an object is: a name that is one, or a `this` that is one.
    fn object_class(&self, object: &Expression<'_>) -> Option<SymbolId> {
        if let Some(name) = name(object) {
            return self.class_of(name);
        }
        let class = *self.receivers.get(&receiver(object)?)?;
        self.classes.contains_key(&class).then_some(class)
    }

    fn admit(&mut self, expression: &Expression<'_>) {
        self.admitted_receivers.extend(receiver(expression));
        if let Some(reference) = name(expression).and_then(|name| name.reference_id.get()) {
            self.admitted.insert(reference);
        }
    }

    /// Admits `object` as the place a static member named `member` is reached through: a member
    /// the class or a class it extends declares, or one a class of the host it extends may
    /// declare. Why only such a member: `name`, `length` and `prototype`, which every class has
    /// of its own, and what a function inherits (`call`, `bind`) are read from the class as a
    /// value (`FUNCTION_MEMBERS`).
    fn admit_static(&mut self, object: &Expression<'_>, member: &str) {
        let Some(mut class) = self.object_class(object) else {
            return;
        };
        // Why bounded: `class A extends A` is an error the type check reports later.
        for _ in 0..self.classes.len() {
            let Some(facts) = self.classes.get(&class) else {
                // An ambient class declared in this text, which is the host's as well.
                break;
            };
            if facts.statics.contains(member) {
                return self.admit(object);
            }
            match facts.base {
                Some(Base::Source(base)) => class = base,
                Some(Base::Host) => break,
                None => return,
            }
        }
        // The members of a host class are not in this text, so the type check is what tells a
        // member the host declares from one nothing does. What is left is what every class has
        // as the function ECMAScript makes it, which is the class's whatever it extends.
        if !FUNCTION_MEMBERS.contains(&member) {
            self.admit(object);
        }
    }
}

/// The properties ECMAScript gives every class as a function: its own (`length`, `name`,
/// `prototype`) and those of `Function.prototype` and `Object.prototype`, which a read through
/// the class reaches. Why a list and not the type of the member: the stage has no checker, and
/// these are the language's names, the same for every program.
const FUNCTION_MEMBERS: [&str; 20] = [
    "length",
    "name",
    "prototype",
    "apply",
    "arguments",
    "bind",
    "call",
    "caller",
    "constructor",
    "toString",
    "hasOwnProperty",
    "isPrototypeOf",
    "propertyIsEnumerable",
    "toLocaleString",
    "valueOf",
    "__proto__",
    "__defineGetter__",
    "__defineSetter__",
    "__lookupGetter__",
    "__lookupSetter__",
];

impl<'a> Visit<'a> for Uses<'_> {
    fn visit_program(&mut self, program: &Program<'a>) {
        for statement in &program.body {
            // A function of the module that nothing names is dropped with its body before the
            // lowering (`check::unused_functions`), so nothing in it is compiled.
            if let Statement::FunctionDeclaration(function) = statement
                && function.body.is_some()
                && !function.declare
                && let Some(symbol) = function.id.as_ref().and_then(|id| id.symbol_id.get())
                && self.scoping.get_resolved_reference_ids(symbol).is_empty()
                && self.scoping.symbol_redeclarations(symbol).is_empty()
            {
                continue;
            }
            // The plain instance members of a class that is named only for its static members
            // are left out of the program (`collect_classes` in `frontend/catalog.rs`): nothing
            // makes an instance or holds one. Why only this much of that rule: the rest needs the
            // checker, and a use passed over here keeps the diagnostic of the stage it fails in.
            if let Statement::ClassDeclaration(class) = statement
                && class.decorators.is_empty()
                && class.heritage.is_none()
                && let Some(symbol) = class.id.as_ref().and_then(|id| id.symbol_id.get())
                && self
                    .scoping
                    .get_resolved_reference_ids(symbol)
                    .iter()
                    .all(|reference| self.member_objects.contains(reference))
                && self.receivers.iter().all(|(start, receiver)| {
                    *receiver != symbol || self.member_receivers.contains(start)
                })
            {
                for element in &class.body.body {
                    let plain = match element {
                        ClassElement::MethodDefinition(method) => {
                            !method.r#static && !method.computed && method.decorators.is_empty()
                        }
                        ClassElement::PropertyDefinition(field) => {
                            !field.r#static && !field.computed && field.decorators.is_empty()
                        }
                        _ => false,
                    };
                    if !plain {
                        self.visit_class_element(element);
                    }
                }
                continue;
            }
            self.visit_statement(statement);
        }
    }

    fn visit_new_expression(&mut self, new: &NewExpression<'a>) {
        self.admit(&new.callee);
        walk::walk_new_expression(self, new);
    }

    fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
        // The argument of `nameof` is syntax: the call is the spelling of the name, or of the
        // member of `Class.member`, and reads nothing when the program runs.
        if self
            .checked
            .erased
            .nameof_calls
            .contains_key(&Site::of_oxc_call(call))
            && let [argument] = call.arguments.as_slice()
        {
            match argument {
                Argument::Identifier(_) => {
                    if let Some(argument) = argument.as_expression() {
                        self.admit(argument);
                    }
                }
                Argument::ThisExpression(_) => {
                    if let Some(argument) = argument.as_expression() {
                        self.admit(argument);
                    }
                }
                Argument::StaticMemberExpression(member) => self.admit(&member.object),
                _ => {}
            }
        }
        walk::walk_call_expression(self, call);
    }

    fn visit_binary_expression(&mut self, binary: &BinaryExpression<'a>) {
        if binary.operator == BinaryOperator::Instanceof {
            self.admit(&binary.right);
        }
        walk::walk_binary_expression(self, binary);
    }

    fn visit_private_in_expression(&mut self, test: &PrivateInExpression<'a>) {
        // `#member in Class` tests for a static member the class declares, as `Class.#member`
        // reads it; for a member of the instances the class is a value like any other.
        self.admit_static(&test.right, &format!("#{}", test.left.name));
        walk::walk_private_in_expression(self, test);
    }

    fn visit_class(&mut self, class: &Class<'a>) {
        if let Some(heritage) = &class.heritage {
            self.admit(&heritage.expression);
        }
        walk::walk_class(self, class);
    }

    fn visit_static_member_expression(&mut self, member: &StaticMemberExpression<'a>) {
        self.admit_static(&member.object, member.property.name.as_str());
        walk::walk_static_member_expression(self, member);
    }

    fn visit_computed_member_expression(&mut self, member: &ComputedMemberExpression<'a>) {
        // `Class["member"]` and `Class[key]` with a constant key are `Class.member`.
        if let Some(key) = self.computed_key(&member.expression) {
            self.admit_static(&member.object, &key);
        }
        walk::walk_computed_member_expression(self, member);
    }

    fn visit_private_field_expression(&mut self, member: &PrivateFieldExpression<'a>) {
        // A private name is in scope only in the class that declares it.
        self.admit(&member.object);
        walk::walk_private_field_expression(self, member);
    }

    fn visit_export_named_declaration(&mut self, export: &ExportNamedDeclaration<'a>) {
        // An export gives the class to another module, where the same rules hold its uses.
        for specifier in &export.specifiers {
            if let ModuleExportName::IdentifierReference(name) = &specifier.local
                && let Some(reference) = name.reference_id.get()
            {
                self.admitted.insert(reference);
            }
        }
        walk::walk_export_named_declaration(self, export);
    }

    fn visit_export_default_declaration(&mut self, export: &ExportDefaultDeclaration<'a>) {
        if let Some(expression) = export.declaration.as_expression() {
            self.admit(expression);
        }
        walk::walk_export_default_declaration(self, export);
    }

    fn visit_this_expression(&mut self, this: &ThisExpression) {
        let start = this.span.start;
        if let Some(class) = self
            .receivers
            .get(&start)
            .and_then(|class| self.classes.get(class))
            && !self.admitted_receivers.contains(&start)
            && self.first.as_ref().is_none_or(|(first, _)| start < *first)
        {
            self.first = Some((start, class.name.clone()));
        }
    }

    fn visit_identifier_reference(&mut self, name: &IdentifierReference<'a>) {
        let Some(reference) = name.reference_id.get() else {
            return;
        };
        if self.scoping.get_reference(reference).is_value()
            && !self.admitted.contains(&reference)
            && self.class_of(name).is_some()
            && self
                .first
                .as_ref()
                .is_none_or(|(start, _)| name.span.start < *start)
        {
            self.first = Some((name.span.start, name.name.to_string()));
        }
    }
}

/// Refuses a private static brand test whose operand has no binding, and a class inside a
/// base that declares the private static name again. The lookup and result of each allowed test
/// is recorded by the checker.
pub fn refuse_private_in(source: &str) -> anyhow::Result<()> {
    crate::shared_parse::with(source, |syntax| {
        let Some(syntax) = syntax else {
            return Ok(());
        };
        let scoping = oxc_semantic::SemanticBuilder::new()
            .build(&syntax.program)
            .semantic
            .into_scoping();
        refuse_private_in_program(&syntax.program, &scoping)
    })
}

fn refuse_private_in_program(program: &Program<'_>, scoping: &Scoping) -> anyhow::Result<()> {
    for base in program
        .body
        .iter()
        .filter_map(crate::top_level::declared_class)
    {
        if base.id.is_none() {
            continue;
        };
        let names: HashSet<&str> = base
            .body
            .body
            .iter()
            .filter(|element| element.r#static())
            .filter_map(|element| match element.property_key()? {
                PropertyKey::PrivateIdentifier(name) => Some(name.name.as_str()),
                _ => None,
            })
            .collect();
        if names.is_empty() {
            continue;
        }
        let mut found = PrivateInUses {
            scoping,
            names: &names,
            depth: 0,
            failure: None,
        };
        found.visit_class_body(&base.body);
        if let Some(failure) = found.failure {
            typeudon_hir::bail_unsupported!("{failure}");
        }
    }
    Ok(())
}

struct PrivateInUses<'s> {
    scoping: &'s oxc_semantic::Scoping,
    names: &'s HashSet<&'s str>,
    depth: usize,
    failure: Option<&'static str>,
}

impl<'a> Visit<'a> for PrivateInUses<'_> {
    fn visit_class(&mut self, class: &Class<'a>) {
        let declares = class.body.body.iter().any(|element| {
            matches!(element.property_key(),
                Some(PropertyKey::PrivateIdentifier(name)) if self.names.contains(name.name.as_str()))
        });
        if declares {
            self.failure.get_or_insert(
                "an ECMAScript-private static name of a base class is declared again in a class inside it",
            );
            return;
        }
        self.depth += 1;
        walk::walk_class(self, class);
        self.depth -= 1;
    }
    fn visit_private_in_expression(&mut self, test: &PrivateInExpression<'a>) {
        if self.depth == 0 && self.names.contains(test.left.name.as_str()) {
            let bound = match test.right.get_inner_expression() {
                Expression::Identifier(object) => object
                    .reference_id
                    .get()
                    .and_then(|reference| self.scoping.get_reference(reference).symbol_id())
                    .is_some(),
                _ => false,
            };
            if !bound {
                self.failure.get_or_insert(
                    "an ECMAScript-private static member of a base class is not tested with `in` except on a variable",
                );
                return;
            }
        }
        walk::walk_private_in_expression(self, test);
    }
}
