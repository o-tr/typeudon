//! Whether an ordinary field written `name!: T` can be given its type's default without the
//! default ever being observed.
//!
//! The assertion `!` tells TypeScript that the field is assigned before it is read; at run time the
//! field is `undefined` until then, and a read that came first would see that. The default that
//! this compiler stores instead (`0`, `false`) differs from `undefined`, so the field is accepted
//! only when no read can come first, whichever order the events arrive in: every method that
//! mentions the field starts with a statement `this.name = value;`, or is a private method whose
//! every call comes after such a statement, or the constructor assigns the field before anything
//! in it can read it (a constructor runs before every method). A field that this does not establish keeps its
//! diagnostic, because assuming an order of events (`Start` before `Update`) is not something a
//! behaviour guarantees.
use oxc_ast::ast::*;
use oxc_ast_visit::{Visit, walk};
use std::cell::{OnceCell, RefCell};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

/// What a piece of code does with `this`. Every use of `this` that is not `this.member` makes
/// a name reachable from places that this analysis does not see.
#[derive(Default)]
struct Mentions {
    escaped: bool,
    /// The members written as `this.member`, called or not.
    members: HashSet<String>,
    /// The members that are called as `this.member(...)`.
    calls: HashSet<String>,
    /// The property names read from anything but `this`, or named in a destructuring pattern: the
    /// calls of a method of one of these names are not all listed. A name alone only refuses.
    foreign: HashSet<String>,
}

impl<'a> Visit<'a> for Mentions {
    fn visit_this_expression(&mut self, _: &ThisExpression) {
        self.escaped = true;
    }
    fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
        if let Expression::StaticMemberExpression(member) = &call.callee
            && matches!(member.object, Expression::ThisExpression(_))
            && !member.optional
        {
            self.calls.insert(member.property.name.to_string());
            self.members.insert(member.property.name.to_string());
            for argument in &call.arguments {
                self.visit_argument(argument);
            }
            return;
        }
        walk::walk_call_expression(self, call);
    }
    fn visit_static_member_expression(&mut self, member: &StaticMemberExpression<'a>) {
        if matches!(member.object, Expression::ThisExpression(_)) {
            self.members.insert(member.property.name.to_string());
            return;
        }
        self.foreign.insert(member.property.name.to_string());
        walk::walk_static_member_expression(self, member);
    }
    fn visit_computed_member_expression(&mut self, member: &ComputedMemberExpression<'a>) {
        if !matches!(member.object, Expression::ThisExpression(_))
            && let Some(key) = member.static_property_name()
            && let Some(key) = key.as_str()
        {
            self.foreign.insert(key.to_owned());
        }
        walk::walk_computed_member_expression(self, member);
    }
    fn visit_binding_property(&mut self, property: &BindingProperty<'a>) {
        if let PropertyKey::StaticIdentifier(key) = &property.key {
            self.foreign.insert(key.name.to_string());
        }
        walk::walk_binding_property(self, property);
    }
    fn visit_assignment_target_property_identifier(
        &mut self,
        property: &AssignmentTargetPropertyIdentifier<'a>,
    ) {
        self.foreign.insert(property.binding.name.to_string());
        walk::walk_assignment_target_property_identifier(self, property);
    }
    fn visit_assignment_target_property_property(
        &mut self,
        property: &AssignmentTargetPropertyProperty<'a>,
    ) {
        if let PropertyKey::StaticIdentifier(key) = &property.name {
            self.foreign.insert(key.name.to_string());
        }
        walk::walk_assignment_target_property_property(self, property);
    }
}

/// For each method name, the `(calling method, statement)` of every call of it, or `None` when some
/// use of the name is not such a call.
type CallSites = HashMap<String, Option<Vec<(usize, usize)>>>;

/// What has been read of each class of one program, so that a question asked for every field of a
/// class walks its body a bounded number of times. Why keyed by address: every class asked about
/// is borrowed for `'b`, so no other class can take its place while this is alive.
#[derive(Default)]
pub struct ClassIndexes<'b, 'a>(RefCell<HashMap<*const Class<'a>, Rc<ClassIndex<'b, 'a>>>>);

impl<'b, 'a> ClassIndexes<'b, 'a> {
    pub fn of(&self, class: &'b Class<'a>) -> Rc<ClassIndex<'b, 'a>> {
        self.0
            .borrow_mut()
            .entry(std::ptr::from_ref(class))
            .or_insert_with(|| Rc::new(ClassIndex::new(class)))
            .clone()
    }
}

/// The parts of one class, each read when first asked for.
pub struct ClassIndex<'b, 'a> {
    pub class: &'b Class<'a>,
    whole: OnceCell<Mentions>,
    statements: RefCell<HashMap<*const Statement<'a>, Rc<Mentions>>>,
    bodies: RefCell<HashMap<*const FunctionBody<'a>, Rc<Mentions>>>,
    parameters: RefCell<HashMap<*const FormalParameters<'a>, Rc<Mentions>>>,
    values: RefCell<HashMap<*const Expression<'a>, Rc<Mentions>>>,
    returns: RefCell<HashMap<*const Statement<'a>, bool>>,
    this_members: OnceCell<Vec<HashSet<&'b str>>>,
    fields: OnceCell<HashSet<&'b str>>,
    callees: OnceCell<Callees<'a, 'b>>,
    method_escapes: OnceCell<bool>,
    calls_host_member: OnceCell<bool>,
    call_sites: OnceCell<CallSites>,
}

fn cached<K: std::hash::Hash + Eq>(
    cache: &RefCell<HashMap<K, Rc<Mentions>>>,
    key: K,
    visit: impl FnOnce(&mut Mentions),
) -> Rc<Mentions> {
    if let Some(found) = cache.borrow().get(&key) {
        return found.clone();
    }
    let mut mentions = Mentions::default();
    visit(&mut mentions);
    let mentions = Rc::new(mentions);
    cache.borrow_mut().insert(key, mentions.clone());
    mentions
}

/// The members written as `this.name` or `super.name` anywhere in a piece of code, nested
/// functions and classes included.
#[derive(Default)]
struct ThisMembers<'b>(HashSet<&'b str>);

impl<'a: 'b, 'b> Visit<'a> for ThisMembers<'b> {
    fn visit_static_member_expression(&mut self, member: &StaticMemberExpression<'a>) {
        if matches!(
            member.object,
            Expression::ThisExpression(_) | Expression::Super(_)
        ) {
            self.0.insert(member.property.name.as_str());
        }
        walk::walk_static_member_expression(self, member);
    }
}

impl<'b, 'a> ClassIndex<'b, 'a> {
    fn new(class: &'b Class<'a>) -> Self {
        Self {
            class,
            whole: OnceCell::new(),
            statements: RefCell::default(),
            bodies: RefCell::default(),
            parameters: RefCell::default(),
            values: RefCell::default(),
            returns: RefCell::default(),
            this_members: OnceCell::new(),
            fields: OnceCell::new(),
            callees: OnceCell::new(),
            method_escapes: OnceCell::new(),
            calls_host_member: OnceCell::new(),
            call_sites: OnceCell::new(),
        }
    }

    /// The elements of the class that write `this.name` or `super.name` somewhere.
    pub fn elements_naming<'s>(
        &'s self,
        name: &'s str,
    ) -> impl Iterator<Item = &'b ClassElement<'a>> + 's {
        let class = self.class;
        let members = self.this_members.get_or_init(|| {
            class
                .body
                .body
                .iter()
                .map(|element| {
                    let mut found = ThisMembers::default();
                    found.visit_class_element(element);
                    found.0
                })
                .collect()
        });
        class
            .body
            .body
            .iter()
            .zip(members)
            .filter(move |(_, members)| members.contains(name))
            .map(|(element, _)| element)
    }

    fn whole(&self) -> &Mentions {
        self.whole.get_or_init(|| {
            let mut whole = Mentions::default();
            whole.visit_class_body(&self.class.body);
            whole
        })
    }

    fn statement(&self, statement: &Statement<'a>) -> Rc<Mentions> {
        cached(&self.statements, std::ptr::from_ref(statement), |found| {
            found.visit_statement(statement)
        })
    }

    fn body(&self, body: &FunctionBody<'a>) -> Rc<Mentions> {
        cached(&self.bodies, std::ptr::from_ref(body), |found| {
            found.visit_function_body(body)
        })
    }

    fn parameters(&self, parameters: &FormalParameters<'a>) -> Rc<Mentions> {
        cached(&self.parameters, std::ptr::from_ref(parameters), |found| {
            found.visit_formal_parameters(parameters)
        })
    }

    fn value(&self, value: &Expression<'a>) -> Rc<Mentions> {
        cached(&self.values, std::ptr::from_ref(value), |found| {
            found.visit_expression(value)
        })
    }

    fn returns(&self, statement: &Statement<'a>) -> bool {
        *self
            .returns
            .borrow_mut()
            .entry(std::ptr::from_ref(statement))
            .or_insert_with(|| {
                let mut returns = Returns::default();
                returns.visit_statement(statement);
                returns.0
            })
    }
}

/// What a statement does with the field `name` on the paths that run through it.
#[derive(PartialEq)]
enum Flow {
    /// The statement does not mention the field.
    Unmentioned,
    /// Every path that leaves the statement normally has assigned the field, and none read it first.
    Assigns,
    /// Anything else: a read, a path that leaves without assigning, a form this does not follow.
    Other,
}

/// Whether the statement cannot complete normally: it ends in a `return` or `throw`, so nothing after
/// it on that path runs.
pub fn diverges(statement: &Statement<'_>) -> bool {
    match statement {
        Statement::ReturnStatement(_) | Statement::ThrowStatement(_) => true,
        Statement::BlockStatement(block) => block.body.last().is_some_and(diverges),
        Statement::IfStatement(branch) => {
            diverges(&branch.consequent) && branch.alternate.as_ref().is_some_and(diverges)
        }
        _ => false,
    }
}

/// How `statement` treats the field `name`: `this.name = value;` (the value not mentioning it) assigns
/// it; a block assigns it when the first statement that mentions the field does; an `if`/`else`
/// assigns it when each branch either assigns it or cannot complete, and its test does not mention
/// it. Why not loops, `switch`, `try` and labels: a path can leave them without running the
/// assignment, or run it more than once before a read, so one that mentions the field is `Other`.
fn flow<'a>(index: &ClassIndex<'_, 'a>, statement: &Statement<'a>, name: &str) -> Flow {
    if !index.statement(statement).members.contains(name) {
        return Flow::Unmentioned;
    }
    match statement {
        Statement::ExpressionStatement(expression) => {
            let Expression::AssignmentExpression(assign) = &expression.expression else {
                return Flow::Other;
            };
            let AssignmentTarget::StaticMemberExpression(target) = &assign.left else {
                return Flow::Other;
            };
            if assign.operator != AssignmentOperator::Assign
                || !matches!(target.object, Expression::ThisExpression(_))
                || target.property.name != name
            {
                return Flow::Other;
            }
            let mut value = Mentions::default();
            value.visit_expression(&assign.right);
            if value.escaped || value.members.contains(name) {
                Flow::Other
            } else {
                Flow::Assigns
            }
        }
        Statement::BlockStatement(block) => {
            for inner in &block.body {
                match flow(index, inner, name) {
                    Flow::Unmentioned => {}
                    other => return other,
                }
            }
            Flow::Unmentioned
        }
        Statement::IfStatement(branch) => {
            let mut test = Mentions::default();
            test.visit_expression(&branch.test);
            if test.escaped || test.members.contains(name) {
                return Flow::Other;
            }
            let Some(alternate) = &branch.alternate else {
                return Flow::Other;
            };
            let covers = |branch: &Statement<'a>| match flow(index, branch, name) {
                Flow::Assigns => true,
                Flow::Unmentioned => diverges(branch),
                Flow::Other => false,
            };
            if covers(&branch.consequent) && covers(alternate) {
                Flow::Assigns
            } else {
                Flow::Other
            }
        }
        _ => Flow::Other,
    }
}

/// Whether a constructor body contains a `return` of its own. Why not a returning path counted as
/// one that cannot complete, as `diverges` does for a method: a `return` ends the constructor
/// normally, so the instance exists with the field unassigned, where a `throw` leaves no instance.
#[derive(Default)]
struct Returns(bool);

impl<'a> Visit<'a> for Returns {
    fn visit_return_statement(&mut self, _: &ReturnStatement<'a>) {
        self.0 = true;
    }
    // A `return` of a nested function ends that function, not the constructor.
    fn visit_function(&mut self, _: &Function<'a>, _: oxc_semantic::ScopeFlags) {}
    fn visit_arrow_function_expression(&mut self, _: &ArrowFunctionExpression<'a>) {}
}

/// The private methods of the class that cannot read the field `name` when the constructor calls
/// them: neither they nor the methods they call mention the field or use `this` other than as a
/// field of the class or a direct call, and every method they call is one of them. Why only private
/// methods: a class below can override any other, and the override is what the call runs.
/// The names of the fields the class declares, parameter properties of its constructor included.
fn declared_fields<'b>(class: &'b Class<'_>) -> HashSet<&'b str> {
    let mut fields = HashSet::new();
    for element in &class.body.body {
        match element {
            ClassElement::PropertyDefinition(field) => {
                if let PropertyKey::StaticIdentifier(key) = &field.key {
                    fields.insert(key.name.as_str());
                }
            }
            ClassElement::MethodDefinition(method)
                if method.kind == MethodDefinitionKind::Constructor =>
            {
                for parameter in &method.value.params.items {
                    if parameter.has_modifier()
                        && let BindingPattern::BindingIdentifier(binding) = &parameter.pattern
                    {
                        fields.insert(binding.name.as_str());
                    }
                }
            }
            _ => {}
        }
    }
    fields
}

/// Whether every member of `this` that the code mentions is a field of the class or is called
/// directly. Why not any other mention of a member: `(this.read)()`, `this.read.call(this)` and a
/// method kept in a variable run the method without being a call this analysis lists, and a member
/// the class does not declare is code of a class above.
fn only_fields_and_calls(mentions: &Mentions, fields: &HashSet<&str>) -> bool {
    mentions
        .members
        .iter()
        .all(|member| fields.contains(member.as_str()) || mentions.calls.contains(member))
}

fn quiet_methods<'b>(
    index: &ClassIndex<'b, '_>,
    name: &str,
    fields: &HashSet<&str>,
) -> HashSet<&'b str> {
    let mut calls: HashMap<&str, Rc<Mentions>> = HashMap::new();
    for element in &index.class.body.body {
        let ClassElement::MethodDefinition(method) = element else {
            continue;
        };
        let (PropertyKey::StaticIdentifier(key), Some(body)) = (&method.key, &method.value.body)
        else {
            continue;
        };
        if method.kind != MethodDefinitionKind::Method
            || method.r#static
            || method.computed
            || method.accessibility != Some(TSAccessibility::Private)
        {
            continue;
        }
        let parameters = index.parameters(&method.value.params);
        let body = index.body(body);
        let both = [&parameters, &body];
        if both.iter().any(|mentions| {
            mentions.escaped
                || mentions.members.contains(name)
                || !only_fields_and_calls(mentions, fields)
        }) {
            continue;
        }
        // Two methods of one name are overloads of the same body; the last has it.
        // A parameter default that calls is kept with the body's calls.
        let merged = if parameters.calls.is_empty() {
            body
        } else {
            let mut merged = Mentions::default();
            merged
                .calls
                .extend(parameters.calls.iter().chain(&body.calls).cloned());
            Rc::new(merged)
        };
        calls.insert(key.name.as_str(), merged);
    }
    loop {
        let loud: Vec<&str> = calls
            .iter()
            .filter(|(_, mentions)| {
                mentions
                    .calls
                    .iter()
                    .any(|call| !calls.contains_key(call.as_str()))
            })
            .map(|(method, _)| *method)
            .collect();
        if loud.is_empty() {
            return calls.into_keys().collect();
        }
        for method in loud {
            calls.remove(method);
        }
    }
}

/// The private methods of a class that a statement `this.method(...)` of a constructor may run in
/// place of the write, by name. Empty under a class above: its constructor has run by then.
type Callees<'a, 'b> = HashMap<&'b str, &'b Function<'a>>;

fn callees<'a, 'b>(class: &'b Class<'a>) -> Callees<'a, 'b> {
    let mut found = HashMap::new();
    if class.heritage.is_some() {
        return found;
    }
    for element in &class.body.body {
        let ClassElement::MethodDefinition(method) = element else {
            continue;
        };
        if let PropertyKey::StaticIdentifier(key) = &method.key
            && method.kind == MethodDefinitionKind::Method
            && !method.r#static
            && !method.computed
            && method.accessibility == Some(TSAccessibility::Private)
            && method.value.body.is_some()
            // Why not an async or generator method: its body after an `await` or `yield` runs after
            // the constructor has returned, so the call does not assign.
            && !method.value.r#async
            && !method.value.generator
            && method.value.params.rest.is_none()
            && method.value.params.items.iter().all(|parameter| {
                parameter.decorators.is_empty() && {
                    let mut mentions = Mentions::default();
                    mentions.visit_formal_parameter(parameter);
                    !mentions.escaped && mentions.members.is_empty() && mentions.calls.is_empty()
                }
            })
        {
            // Two methods of one name are overloads of the same body; the last has it.
            found.insert(key.name.as_str(), &*method.value);
        }
    }
    found
}

/// The method that a statement `this.method(arguments);` runs, when the arguments neither read the
/// field `name` nor use `this` beyond the fields and the calls of `quiet` methods.
fn assigning_call<'a, 'b>(
    statement: &Statement<'a>,
    name: &str,
    fields: &HashSet<&str>,
    quiet: &HashSet<&str>,
    callees: &Callees<'a, 'b>,
) -> Option<(&'b str, &'b FunctionBody<'a>)> {
    let Statement::ExpressionStatement(expression) = statement else {
        return None;
    };
    let Expression::CallExpression(call) = &expression.expression else {
        return None;
    };
    let Expression::StaticMemberExpression(member) = &call.callee else {
        return None;
    };
    if call.optional || member.optional || !matches!(member.object, Expression::ThisExpression(_)) {
        return None;
    }
    let (key, callee) = callees.get_key_value(member.property.name.as_str())?;
    let body = callee.body.as_deref()?;
    let mut arguments = Mentions::default();
    for argument in &call.arguments {
        arguments.visit_argument(argument);
    }
    (!arguments.escaped
        && !arguments.members.contains(name)
        && arguments
            .calls
            .iter()
            .all(|call| quiet.contains(call.as_str()))
        && only_fields_and_calls(&arguments, fields))
    .then_some((*key, body))
}

/// Whether the statements assign the field before anything can read it: they have no `return`,
/// the first statement that mentions the field assigns it, and no statement up to and including that
/// one uses `this` other than as a field of the class or a direct call of a method in `quiet` (a
/// call in the assigned value runs before the assignment completes, and could read the field
/// first; an accessor is code of the class too). A statement `this.method(arguments);` of a private
/// method that itself assigns the field first in this sense is the assignment: where the method runs
/// is where its body is. `active` holds the methods being followed, so a recursion has none.
fn first_mention_assigns<'a, 'b>(
    index: &ClassIndex<'b, 'a>,
    statements: &[Statement<'a>],
    name: &str,
    fields: &HashSet<&str>,
    quiet: &HashSet<&str>,
    callees: &Callees<'a, 'b>,
    active: &mut HashSet<&'b str>,
) -> bool {
    if statements.iter().any(|statement| index.returns(statement)) {
        return false;
    }
    for statement in statements {
        if let Some((key, body)) = assigning_call(statement, name, fields, quiet, callees) {
            if !active.insert(key) {
                return false;
            }
            let assigns = first_mention_assigns(
                index,
                &body.statements,
                name,
                fields,
                quiet,
                callees,
                active,
            );
            active.remove(key);
            if assigns {
                return true;
            }
        }
        let mentions = index.statement(statement);
        // A getter or setter is no field, so its code is not run as a plain member access.
        if mentions.escaped
            || mentions
                .calls
                .iter()
                .any(|call| !quiet.contains(call.as_str()))
            || !only_fields_and_calls(&mentions, fields)
        {
            return false;
        }
        if mentions.members.contains(name) {
            return flow(index, statement, name) == Flow::Assigns;
        }
    }
    false
}

/// An instance method, with what the analysis needs to know about it.
struct Method<'a, 'b> {
    name: Option<&'b str>,
    /// A private method that is no event and has no decorated parameter: the only kind that
    /// nothing outside the class can call, and so the only kind whose callers can be listed.
    internal: bool,
    /// What the parameters do with `this`: a default is evaluated before the first statement.
    parameters: Rc<Mentions>,
    statements: &'b [Statement<'a>],
}

struct Analysis<'i, 'a, 'b> {
    index: &'i ClassIndex<'b, 'a>,
    methods: Vec<Method<'a, 'b>>,
    /// Per method, the statement index of the write that precedes its first mention of the field.
    writes: HashMap<usize, usize>,
}

impl Analysis<'_, '_, '_> {
    /// Every `this.target(...)` in the class as (calling method, statement index), or `None` when
    /// the method is also named without being called, which could run it anywhere. Why one list
    /// for the class: the methods and their statements are the same for every field.
    fn call_sites(&self, target: &str) -> Option<&[(usize, usize)]> {
        let all = self.index.call_sites.get_or_init(|| {
            let mut all: HashMap<String, Option<Vec<(usize, usize)>>> = HashMap::new();
            for (caller, method) in self.methods.iter().enumerate() {
                // Position 0 is the parameter list, and the statements follow from position 1.
                let positions = std::iter::once(None).chain(method.statements.iter().map(Some));
                for (position, statement) in positions.enumerate() {
                    let mentions = statement.map(|statement| self.index.statement(statement));
                    let mentions = mentions.as_ref().unwrap_or(&method.parameters);
                    for called in &mentions.calls {
                        if let Some(sites) = all
                            .entry(called.clone())
                            .or_insert_with(|| Some(Vec::new()))
                        {
                            sites.push((caller, position));
                        }
                    }
                    for member in mentions.members.difference(&mentions.calls) {
                        all.insert(member.clone(), None);
                    }
                }
            }
            all
        });
        match all.get(target) {
            Some(sites) => sites.as_deref(),
            None => Some(&[]),
        }
    }

    /// Whether the field is assigned when `caller` reaches position `site` (0 is its parameters,
    /// statement `i` is position `i + 1`): by its own write before it, or because `caller` is only ever called after such a write.
    fn guarded(&self, caller: usize, site: usize, visiting: &mut HashSet<usize>) -> bool {
        if self.writes.get(&caller).is_some_and(|&write| site > write) {
            return true;
        }
        self.only_called_after_writes(caller, visiting)
    }

    /// Whether the private method `target` is reached only after the field is assigned.
    fn only_called_after_writes(&self, target: usize, visiting: &mut HashSet<usize>) -> bool {
        let method = &self.methods[target];
        let Some(name) = method.name else {
            return false;
        };
        if !method.internal {
            return false;
        }
        // A cycle of callers has no entry that assigns the field first.
        if !visiting.insert(target) {
            return false;
        }
        let guarded = self.call_sites(name).is_some_and(|sites| {
            sites
                .iter()
                .all(|&(caller, site)| self.guarded(caller, site, visiting))
        });
        visiting.remove(&target);
        guarded
    }
}

/// Whether `field` of `class` is one whose unassigned state nothing observes: a private instance
/// field under a written name, without a decorator, that `assigned_before_read` proves. A
/// decorated field is written by the Inspector or the network, and a `protected` or public one is
/// read by classes that the proof, of one class, does not see.
///
/// Every consumer of a `!` field asks this; what else it needs of the field is its own.
pub fn proven_field<'b, 'a>(
    indexes: &ClassIndexes<'b, 'a>,
    class: &'b Class<'a>,
    field: &PropertyDefinition<'a>,
    entry: Option<&str>,
) -> bool {
    let PropertyKey::StaticIdentifier(name) = &field.key else {
        return false;
    };
    !field.computed
        && !field.r#static
        && field.decorators.is_empty()
        && field.accessibility == Some(TSAccessibility::Private)
        && assigned_before_read(indexes, class, name.name.as_str(), entry)
}

/// Whether the field `name` is assigned before it can be read in every method of `class`.
/// `entry` is the method the host is asked to run directly, if one is selected: it is called by
/// no method of the class, so it is never an internal one.
pub fn assigned_before_read<'b, 'a>(
    indexes: &ClassIndexes<'b, 'a>,
    class: &'b Class<'a>,
    name: &str,
    entry: Option<&str>,
) -> bool {
    let class_index = indexes.of(class);
    // Why this proof is about `this` alone: which other accesses reach the field is a question of
    // the field's identity, which the lowered program answers (`read_off_this`).
    let whole = class_index.whole();
    if whole.escaped {
        return false;
    }
    let mut methods = Vec::new();
    let mut constructor_assigns = false;
    for element in &class.body.body {
        match element {
            ClassElement::MethodDefinition(method) => {
                let Some(body) = &method.value.body else {
                    return false;
                };
                // A static method has no instance: the field must not be mentioned there.
                if method.r#static {
                    let mentions = class_index.body(body);
                    if mentions.escaped || mentions.members.contains(name) {
                        return false;
                    }
                    continue;
                }
                // A constructor runs before any method, so a write in it that nothing can precede
                // assigns the field for all of them.
                if method.kind == MethodDefinitionKind::Constructor {
                    let mentions = class_index.body(body);
                    if mentions.escaped {
                        return false;
                    }
                    // Why not the analysis of the body: a parameter default runs before its first
                    // statement, so any use of `this` there may read the field first.
                    let found = class_index.parameters(&method.value.params);
                    if found.escaped || !found.members.is_empty() || !found.calls.is_empty() {
                        return false;
                    }
                    if mentions.members.contains(name) || !mentions.calls.is_empty() {
                        let fields = class_index.fields.get_or_init(|| declared_fields(class));
                        // Why no method call under a class above: its constructor has run by
                        // then, and code it left reachable (the instance it handed on) could come
                        // back to a reader through a path that names no member of `this`.
                        let quiet = if class.heritage.is_some() {
                            HashSet::new()
                        } else {
                            quiet_methods(&class_index, name, fields)
                        };
                        let callees = class_index.callees.get_or_init(|| callees(class));
                        let mut active = HashSet::new();
                        // A constructor that calls a method without assigning the field is not left
                        // to the method analysis below: it lists the calls of methods, not of the
                        // constructor, so a private reader called from here would look uncalled.
                        if !first_mention_assigns(
                            &class_index,
                            &body.statements,
                            name,
                            fields,
                            &quiet,
                            callees,
                            &mut active,
                        ) {
                            return false;
                        }
                        constructor_assigns = true;
                    }
                    continue;
                }
                let key = match &method.key {
                    PropertyKey::StaticIdentifier(key) if !method.computed => {
                        Some(key.name.as_str())
                    }
                    _ => None,
                };
                let parameters = class_index.parameters(&method.value.params);
                methods.push(Method {
                    name: key,
                    parameters,
                    internal: method.kind == MethodDefinitionKind::Method
                        && method.accessibility == Some(TSAccessibility::Private)
                        && key.is_some_and(|key| {
                            crate::hir::Event::from_method(key).is_none() && Some(key) != entry
                        })
                        && method
                            .value
                            .params
                            .items
                            .iter()
                            .all(|parameter| parameter.decorators.is_empty()),
                    statements: &body.statements,
                });
            }
            // A field initializer runs before any method, so it may neither read the field nor call
            // a method that could reach it.
            ClassElement::PropertyDefinition(field) => {
                if let Some(value) = &field.value {
                    let mentions = class_index.value(value);
                    if mentions.escaped
                        || mentions.members.contains(name)
                        || !mentions.calls.is_empty()
                    {
                        return false;
                    }
                }
            }
            ClassElement::StaticBlock(_) | ClassElement::AccessorProperty(_) => return false,
            _ => {}
        }
    }
    if constructor_assigns {
        return true;
    }
    let escapes = class_index.method_escapes.get_or_init(|| {
        methods.iter().any(|method| {
            method.parameters.escaped
                || method
                    .statements
                    .iter()
                    .any(|statement| class_index.statement(statement).escaped)
        })
    });
    if *escapes {
        return false;
    }
    let mut analysis = Analysis {
        index: &class_index,
        methods,
        writes: HashMap::new(),
    };
    let mut readers = Vec::new();
    for (index, method) in analysis.methods.iter().enumerate() {
        // A parameter default that mentions the field, or calls a method that does, runs before
        // the first statement, so the method cannot start with the write.
        let first = if method.parameters.members.contains(name) {
            Some(0)
        } else {
            method
                .statements
                .iter()
                .position(|statement| class_index.statement(statement).members.contains(name))
                .map(|at| at + 1)
        };
        match first {
            None => {}
            Some(at)
                if at > 0
                    && flow(&class_index, &method.statements[at - 1], name) == Flow::Assigns =>
            {
                analysis.writes.insert(index, at);
            }
            Some(_) => readers.push(index),
        }
    }
    // A method that another object calls (`this.peer.a()`) is reached through a receiver that is
    // not `this`, so its calls are not all found above, and it may lead to a reader (`a` calling
    // `show`). With a reader in the class, any such method makes the field unprovable.
    if !readers.is_empty()
        && analysis
            .methods
            .iter()
            .filter_map(|method| method.name)
            .any(|name| whole.foreign.contains(name))
    {
        return false;
    }
    // A reader is reached only through the calls found above, which a call by name does not
    // show: `this.SendCustomEvent("show")` runs the method `show` without naming it as a call.
    // So a class with a reader that also calls a member of `this` that it does not declare (the
    // host's `SendCustomEvent` and its relatives) cannot be proved.
    if !readers.is_empty() {
        let calls_host_member = class_index.calls_host_member.get_or_init(|| {
            let declared: HashSet<&str> = analysis
                .methods
                .iter()
                .filter_map(|method| method.name)
                .collect();
            let undeclared = |mentions: &Mentions| {
                mentions
                    .calls
                    .iter()
                    .any(|call| !declared.contains(call.as_str()))
            };
            analysis.methods.iter().any(|method| {
                undeclared(&method.parameters)
                    || method
                        .statements
                        .iter()
                        .any(|statement| undeclared(&class_index.statement(statement)))
            })
        });
        if *calls_host_member {
            return false;
        }
    }
    let mut visiting = HashSet::new();
    readers
        .into_iter()
        .all(|reader| analysis.only_called_after_writes(reader, &mut visiting))
}
